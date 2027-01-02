(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for SMT-LIB datatype lemmas. *)

structure SmtDatatypeProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtDatatypeProve"

  fun profile name f x = Profile.profile_with_exn_name name f x

  type metis_retry = (unit -> Thm.thm option) -> unit

  (* A caller with another method saves only the blocked operation. Each
     proof attempt owns the continuation and the rule's original error. *)
  fun with_metis_retry prove fallback =
    let
      val deferred = ref NONE
      val primary = ref NONE
      fun first SmtResource.Budgeted =
            (SmtResource.scoped_rung (fn error => raise error)
              (fn () => SOME (prove (fn retry => deferred := SOME retry)))
              SmtResource.Budgeted
            handle error as Feedback.HOL_ERR _ =>
              (primary := SOME error;
               if Option.isSome (!deferred) then NONE else raise error))
        | first SmtResource.Unbudgeted =
            (case !deferred of NONE => NONE | SOME retry => retry ())
    in
      SmtResource.budget_ladder first [fallback]
      handle error as Feedback.HOL_ERR _ =>
        raise (Option.getOpt (!primary,error))
    end

  fun unsupported t =
    raise ERR "datatype_prove"
      ("unsupported th-lemma shape: theory=datatype; checked replay is only " ^
       "implemented for TypeBase datatype disjointness, injectivity, " ^
       "selector/tester, case-split reconstruction, exhaustiveness, " ^
       "and acyclicity lemmas; conclusion=" ^
       Library.term_to_string t)

  local
    fun closure_for initial =
      let
        val {type_id, ...} = SmtSkeletonProve.new_type_admission_context ()
        (* Initial types are already listed, but may still have unlisted
           arguments. IDs also identify equal, independently built types. *)
        val types = ref (Redblackmap.fromList Int.compare
          (List.map (fn ty => (type_id ty, false)) initial))
        fun visit (ty, tys) =
          let val id = type_id ty in
            case Redblackmap.peek (!types, id) of
              SOME true => tys
            | seen =>
                let
                  val _ = types := Redblackmap.insert (!types, id, true)
                  val tys = if Option.isSome seen then tys else ty :: tys
                in
                  if Type.is_vartype ty then tys
                  else List.foldl visit tys (#2 (Type.dest_type ty))
                end
          end
      in visit end
  in

  fun shared_subterms select t =
    let
      val found = ref []
      fun collect tm = if select tm then found := tm :: !found else ()
      val _ = SmtResource.app_dag collect t
    in List.rev (!found) end

  (* The types of [subterms t], in the order a fold over that list adds
     them.  That list holds every occurrence of a shared subterm, so each
     term object is visited once here instead, children before their
     parent and operands before operators, the list's order.  Objects are
     told apart by pointer: comparing two equal but separately built
     objects walks every path through them. *)
  fun term_types t =
    let
      val visit_type = closure_for []
      val table = ref (Array.array (64, [] : Term.term list))
      val entries = ref 0
      fun insert buckets tm =
        let val index = SmtResource.pointer_bucket (Array.length buckets) tm
        in Array.update (buckets, index, tm :: Array.sub (buckets, index)) end
      fun seen tm =
        List.exists (fn old => Portable.pointer_eq (old, tm))
          (Array.sub (!table,
             SmtResource.pointer_bucket (Array.length (!table)) tm))
      fun add tm =
        let
          val old = !table
          val _ =
            if !entries < 2 * Array.length old then () else
              let val grown = Array.array (2 * Array.length old, [])
              in Array.app (List.app (insert grown)) old; table := grown end
        in insert (!table) tm; entries := !entries + 1 end
      fun visit (tm, tys) =
        if seen tm then tys
        else
          let
            val _ = add tm
            val tys =
              if Term.is_abs tm then visit (Term.body tm, tys)
              else if Term.is_comb tm then
                let val (operator, operand) = Term.dest_comb tm
                in visit (operator, visit (operand, tys)) end
              else tys
          in visit_type (Term.type_of tm, tys) end
    in visit (t, []) end
  end

  fun has_constructors ty =
    case TypeBase.fetch ty of
      NONE => false
    | SOME tyi => not (List.null (TypeBasePure.constructors_of tyi))

  fun type_has_name thy tyop ty =
    let val {Thy, Tyop, ...} = Type.dest_thy_type ty
    in Thy = thy andalso Tyop = tyop end
    handle Feedback.HOL_ERR _ => false

  (* These TypeBase types have an earlier semantic owner in the replay
     ladder.  In particular, [num] must not make every arithmetic or word
     term look like a datatype obligation merely because it occurs as an
     index or subterm.  Lists, products, sums, and options stay here: their
     constructor laws are genuine datatype facts even when another rung
     owns operations over a related theory such as sequences. *)
  fun earlier_rung_type ty =
    ty = Type.bool orelse ty = numSyntax.num orelse
    type_has_name "smtfloat" "smtfp" ty orelse
    type_has_name "smtfloat" "smt_rounding" ty orelse
    type_has_name "binary_ieee" "float" ty

  fun datatype_owned_type ty =
    has_constructors ty andalso not (earlier_rung_type ty)

  fun constructors_of ty =
    case TypeBase.fetch ty of
      NONE => raise ERR "constructors_of" "type is not a datatype"
    | SOME tyinfo => List.map (TypeBasePure.cinst ty)
        (TypeBasePure.constructors_of tyinfo)

  (* HOL has no primitive tester constant.  The checked SMT encoding of a
     tester is its canonical TypeBase case expression. *)
  fun datatype_tester_term ty constructor scrutinee =
    let
      val constructors = constructors_of ty
      val _ = if Term.type_of scrutinee = ty andalso
          List.exists (Term.aconv constructor) constructors then () else
        raise ERR "datatype_tester_term"
          "tester constructor/scrutinee does not belong to datatype instance"
      fun clause constructor' =
        let
          val (doms, _) = boolSyntax.strip_fun (Term.type_of constructor')
          val vars = List.map Term.genvar doms
          val pattern = Term.list_mk_comb (constructor', vars)
          val result =
            if Term.same_const constructor constructor' then boolSyntax.T
            else boolSyntax.F
        in
          (pattern, result)
        end
    in
      TypeBase.mk_case
        (scrutinee, List.map clause constructors)
    end

  (* Inferred endpoints depend on the declaration, not just the scrutinee's
     size. Admit the COMPLETE tester disjunction before any generic prover.
     The continuation belongs to the caller, not a process-wide policy. *)
  fun datatype_split_target admit scrutinee =
    let
      val _ = admit scrutinee
      val ty = Term.type_of scrutinee
      val testers = List.map (fn constructor =>
        let val tester = datatype_tester_term ty constructor scrutinee
            val _ = admit tester
        in tester end) (constructors_of ty)
      val target = boolSyntax.list_mk_disj testers
      val _ = admit target
    in target end

  fun datatype_types t =
    List.filter has_constructors (term_types t)

  (* A read-only syntactic index, NOT a simpset or a matching net. Equality
     patterns are indexed by their endpoint heads too: canonicalisation can
     add EQT wrappers or reverse a negated equality. A schematic head is a
     wildcard. Only admitted theorems become generic rewrite patterns. *)
  fun head_key tm =
    let val head = #1 (boolSyntax.strip_comb tm)
    in if Term.is_const head then
      let val {Thy,Name,...} = Term.dest_thy_const head
      in SOME (Thy ^ "." ^ Name) end
    else NONE end

  fun pattern_keys tm =
    if boolSyntax.is_eq tm then
      let
        val (l,r) = boolSyntax.dest_eq tm
        val keys = List.mapPartial Lib.I (pattern_keys l @ pattern_keys r)
      in if null keys then [head_key tm] else List.map SOME keys end
    else [head_key tm]

  fun rewrite_keys tm =
    if boolSyntax.is_forall tm then
      rewrite_keys (#2 (boolSyntax.dest_forall tm))
    else if boolSyntax.is_conj tm then
      let val (l,r) = boolSyntax.dest_conj tm
      in rewrite_keys l @ rewrite_keys r end
    else if boolSyntax.is_imp_only tm then
      let val (_,r) = boolSyntax.dest_imp_only tm
      in if Term.aconv r boolSyntax.F then [NONE] else rewrite_keys r end
    else if boolSyntax.is_eq tm then
      let val (l,r) = boolSyntax.dest_eq tm
      in pattern_keys
        (if Term.aconv l boolSyntax.T orelse Term.aconv l boolSyntax.F
         then r else l) end
    else if boolSyntax.is_neg tm then
      pattern_keys (boolSyntax.dest_neg tm)
    else if Term.aconv tm boolSyntax.F orelse
        boolSyntax.is_res_forall tm orelse
        (case Lib.total Term.dest_thy_const
            (#1 (boolSyntax.strip_comb tm)) of
           SOME {Thy="marker",Name="Abbrev",...} => true
         | _ => false) then [NONE]
    else pattern_keys tm

  (* Immutable leaf syntax only. Activity and canonical suffix predicates
     are attached from the CURRENT simpset, never frozen in this index. *)
  fun index_fragment fragment =
    let
      val sources = simpLib.frag_rewrites fragment
      val numbered = ListPair.zip
        (List.tabulate (length sources,Lib.I),sources)
      val leaves = List.concat (List.map (fn (source,th) =>
        List.map (fn leaf => (source,leaf)) (Drule.CONJUNCTS th)) numbered)
      val ranked = ListPair.zip (List.tabulate (length leaves,Lib.I),leaves)
      fun add ((rank,entry as (_,th)),index) =
        List.foldl (fn (key,index) =>
          let val saved = Option.getOpt (Redblackmap.peek (index,key),[])
          in Redblackmap.insert (index,key,(rank,entry)::saved) end)
          index (Lib.mk_set (rewrite_keys (Thm.concl th)))
    in List.foldr add (Redblackmap.mkDict (Lib.option_compare String.compare))
         ranked end

  val initial_rewrite_indices = List.map (fn fragment =>
    (fragment,index_fragment fragment))
    (simpLib.ssfrags_of (bossLib.srw_ss ()))

  (* Fixed std_ss conversion keys use bool (BETA/UNWIND) and arithmetic
     (REDUCE). Its remaining fragments contain source rewrites. A namespace
     superset is only a cheap proof of a miss, never matching authority. *)
  val standard_rewrite_theories = Lib.mk_set ("bool" :: "arithmetic" ::
    List.concat (List.map (fn fragment => List.concat
      (List.map (fn law => List.map (#Thy o Term.dest_thy_const)
        (HolKernel.find_terms Term.is_const (Thm.concl law)))
        (simpLib.frag_rewrites fragment)))
      (simpLib.ssfrags_of numLib.std_ss)))

  (* The simpset's source rewrites, fragment by fragment, with zero-based
     source slots. The predicate tests a canonical rewrite's one-based
     suffix against deletions AFTER this particular addition; NONE means
     all suffixes survive. Read-only: no canonicalization is performed. *)
  fun rewrite_sources ss =
    let
      fun tail (_,base) =
          let val last = List.last (String.fields (Lib.equal #".") base)
          in if size last > 0 andalso CharVector.all Char.isDigit last
             then SOME last else NONE end
      fun sources [] _ _ = []
        | sources (simpLib.RULE_EXCLUSIONS exclusions :: rest)
                  deleted suffixes =
            let val patterns = map #pattern exclusions
            in sources rest (patterns @ deleted)
                 (List.mapPartial tail patterns @ suffixes)
            end
        | sources (simpLib.FRAGMENT {fragment=frag,...} :: rest)
                  deleted suffixes =
            let
              val matches = simpLib.prepare_entry_name_match deleted
              fun source (rank,(name,th)) =
                  let
                    fun active suffix = null deleted orelse
                        let
                          val (thypart,base) = case name of
                              NONE => (NONE,"<anonymous>")
                            | SOME {Thy,Name} => (SOME Thy,Name ^ suffix)
                        in not (matches thypart ("rewrite:" ^ base)) end
                    (* Named entries ALWAYS have a generated suffix. Only
                       a prefix covering every child can remove the source
                       before canonicalization. In particular, the accepted
                       key "rewrite:name" matches no child of "name". *)
                    val removed = case name of
                        NONE => not (active "")
                      | SOME {Thy,Name} => List.exists (fn (thy,base) =>
                          (thy = NONE orelse thy = SOME Thy) andalso
                          String.isPrefix ("rewrite:" ^ base ^ ".")
                            ("rewrite:" ^ Name ^ ".")) deleted
                    val selective = List.exists
                      (fn suffix => not (active ("." ^ suffix))) suffixes
                  in if not removed then
                       SOME (rank,th,if selective then
                         SOME (fn n => active ("." ^ Int.toString n))
                         else NONE)
                     else NONE end
              val rewrs = #rewrs (simpLib.dest_ssfrag frag)
              val numbered = ListPair.zip
                (List.tabulate (length rewrs,Lib.I),rewrs)
            in (frag,List.mapPartial source numbered) ::
               sources rest deleted suffixes end
        | sources (_ :: rest) deleted suffixes = sources rest deleted suffixes
      (* dest_simpset lists oldest first; walk newest first so each
         addition sees only the deletions made after it *)
    in sources (rev (#history (simpLib.dest_simpset ss))) [] [] end

  fun index_sources (fragment,sources) =
    let
      val index = case List.find (fn (saved,_) =>
          Portable.pointer_eq (saved,fragment)) initial_rewrite_indices of
          SOME (_,index) => index
        | NONE => index_fragment fragment
      val active = Array.array (length (simpLib.frag_rewrites fragment),NONE)
      val _ = List.app (fn entry as (rank,_,_) =>
        Array.update (active,rank,SOME entry)) sources
    in (index,active) end

  fun constructor_headed tm =
    let
      val (head, _) = boolSyntax.strip_comb tm
      val constructors = constructors_of (Term.type_of tm)
    in
      List.exists (fn constructor => Term.same_const head constructor)
        constructors
    end
    handle Feedback.HOL_ERR _ => false

  fun named_datatype_operands t =
    let
      fun children term =
        if Term.is_comb term then
          let val (operator,operand) = Term.dest_comb term
          in [operator,operand] end
        else []
      fun operand term =
        let val ty = Term.type_of term in
          ty <> Type.bool andalso not (Lib.can Type.dom_rng ty) andalso
          not (constructor_headed term)
        end
    in
      if SmtPointerTable.shared_enough 32 children
        {hint=SmtReplayImport.pointer_code 4,same=Portable.pointer_eq} [t]
      then SmtReplayProof.named_operands operand t
      else NONE
    end

  (* Each invocation supplies its own admission continuation. Declaration
     bundles are projected by kernel CONJUNCT rules before generic matching;
     an unrelated large conjunction must not hide a useful small equation. *)
  fun checked_procedures_using_preflight source_ss local_conversion
      split_conversions preflight checkpoint check =
  let
  (* Admission/Work/observer failures must not become proof-search misses. *)
  exception AdmissionFailure of exn
  (* Simplification visits the same term objects many times; each one is
     checked once by the procedures built here, which keep their check.
     Failures are not cached. A bucket keeps
     only its eight latest terms: equal but distinct objects share a
     bucket, and an unbounded list makes each lookup linear. *)
  val admitted_buckets = 4093
  val admitted = Array.array (admitted_buckets,[] : Term.term list)
  fun admit term =
    let
      val index = SmtResource.pointer_bucket admitted_buckets term
      val bucket = Array.sub (admitted,index)
    in
      if List.exists (fn old => Portable.pointer_eq (old,term)) bucket then ()
      else
        (check term handle primary => raise AdmissionFailure primary;
         Array.update (admitted,index,
           term :: List.take (bucket,Int.min (7,length bucket))))
    end
  fun protect f x = f x handle AdmissionFailure primary => raise primary
  fun admit_thm th = (admit (Thm.concl th);List.app admit (Thm.hyp th))
  (* Traverse consumes conversion sides with kernel congruence/TRANS, not
     as a combined matching operand. Seq keeps each side under its original
     cap; charging their temporary equality wrapper as an input would newly
     refuse a fitting near-cap sequence. Source rewrite patterns above and
     all assumptions/conditions still receive full native admission. *)
  fun admit_conversion th = if not split_conversions then admit_thm th else
    let val (left,right) = boolSyntax.dest_eq (Thm.concl th)
    in List.app admit (left::right::Thm.hyp th) end
  fun fitting th =
    (admit_thm th;true) handle failure as
        AdmissionFailure (Feedback.HOL_ERR detail) =>
      if Feedback.top_structure_of detail = "SmtReplayArithmetic" andalso
         Feedback.message_of detail =
           "arithmetic operator schema exceeds local admission" then false
      else raise failure

  fun add_thm th thms =
    if List.exists (fn th' => Term.aconv (Thm.concl th') (Thm.concl th))
      thms then thms
    else th :: thms

  fun add_thms thms acc = List.foldl (fn (th, acc) => add_thm th acc)
    acc thms

  fun conjuncts th = Drule.CONJUNCTS th handle Feedback.HOL_ERR _ => [th]

  (* Only admitted leaves reach this helper. *)
  fun with_gsym ths = ths @ List.mapPartial (Lib.total Conv.GSYM) ths

  fun harvest_uncached ty =
    let
      val one_one = List.mapPartial (Lib.total TypeBase.one_one_of) [ty]
      val distinct = List.mapPartial (Lib.total TypeBase.distinct_of) [ty]
      val case_defs = List.mapPartial (Lib.total TypeBase.case_def_of) [ty]
      val accessors =
        Option.getOpt (Lib.total TypeBase.accessors_of ty, [])
      val updates = Option.getOpt (Lib.total TypeBase.updates_of ty, [])
      val destructors = case TypeBase.fetch ty of NONE => []
        | SOME tyi => SmtLib.replay_datatype_destructor_theorems tyi
      fun leaves ths = List.filter fitting
        (List.concat (List.map conjuncts ths))
      val one_one_expanded = leaves one_one
      val distinct_expanded = leaves distinct
    in
      one_one_expanded @ with_gsym distinct_expanded @ leaves case_defs @
      leaves (accessors @ updates @ destructors)
    end

  (* Nested instances share the SAME generic TypeBase facts. Project and
     admit those facts once per invocation, not once per type argument.
     Physical identity is only an admission-cache key, never proof evidence.
     Failed checks are not cached; no state survives this local procedure. *)
  val harvested = ref ([] : (TypeBasePure.tyinfo * Thm.thm list) list)
  fun harvest_for_type ty =
    case TypeBase.fetch ty of NONE => []
    | SOME metadata =>
        (case List.find (fn (saved,_) =>
            Portable.pointer_eq (saved,metadata)) (!harvested) of
           SOME (_,facts) => facts
         | NONE =>
             let val facts = harvest_uncached ty
                 val _ = harvested := (metadata,facts) ::
                   List.take (!harvested,Int.min (15,length (!harvested)))
             in facts end)

  fun datatype_rewrite_thms t =
    List.foldl (fn (ty, acc) => add_thms (harvest_for_type ty) acc)
      [] (datatype_types t)

  fun size_thms_for_type ty =
    case Lib.total TypeBase.size_of ty of
      NONE => []
    | SOME (_, th) => List.filter fitting (conjuncts th)

  fun datatype_size_thms t =
    List.foldl (fn (ty, acc) => add_thms (size_thms_for_type ty) acc)
      [] (List.filter datatype_owned_type (datatype_types t))

  (* Large enums omit distinct_of; TypeBase instead installs EnumType's
     representation conversion. Reconstruct that checked proof locally,
     selecting just the two representation equations by syntax. Never give
     the entire declaration bundle to a generic matcher or simplifier. *)
  val enum_facts = ref ([] : (TypeBasePure.tyinfo * Thm.thm list) list)
  fun enum_representation ty =
    case TypeBase.fetch ty of NONE => []
    | SOME metadata =>
        (case List.find (fn (saved,_) =>
            Portable.pointer_eq (saved,metadata)) (!enum_facts) of
           SOME (_,facts) => facts
         | NONE =>
             let
               (* TypeBase resolves and removes the EnumType extra sexp.
                  Its proved representation bundle remains in simpls_of. *)
               val facts = List.concat (List.map conjuncts
                 (#rewrs (TypeBasePure.simpls_of metadata)))
               val _ = enum_facts := (metadata,facts) ::
                 List.take (!enum_facts,Int.min (15,length (!enum_facts)))
             in facts end)

  fun enum_equality tm =
    let
      val (left,right) = boolSyntax.dest_eq tm
      val _ = if Term.is_const left andalso Term.is_const right andalso
          not (earlier_rung_type (Term.type_of left)) andalso
          not (Term.same_const left right) then () else raise Conv.UNCHANGED
      fun equation constructor th =
        case Lib.total (boolSyntax.dest_eq o Thm.concl) th of
          SOME (lhs,rhs) =>
            Term.is_comb lhs andalso Term.aconv (Term.rand lhs) constructor
            andalso numSyntax.is_numeral rhs
        | NONE => false
      (* A fitting distinctness law is both cheaper and more general than
         optional representation reconstruction. In particular its small
         caller cap need not admit the numerals of a high-index enum. *)
      val _ = case Lib.total TypeBase.distinct_of (Term.type_of left) of
          SOME _ => raise Conv.UNCHANGED
        | NONE => ()
      val facts = enum_representation (Term.type_of left)
      fun select constructor =
        case List.find (equation constructor) facts of
          SOME th => (admit_thm th;th)
        | NONE => raise Conv.UNCHANGED
      val lth = select left
      val rth = select right
      val rep = Term.rator (boolSyntax.lhs (Thm.concl lth))
      val _ = if Term.aconv rep (Term.rator (boolSyntax.lhs (Thm.concl rth)))
        then () else raise Conv.UNCHANGED
      val _ = admit rep
      val _ = admit (boolSyntax.mk_eq
        (Term.mk_comb (rep,left),Term.mk_comb (rep,right)))
      val numeric = boolSyntax.mk_eq
        (boolSyntax.rhs (Thm.concl lth),boolSyntax.rhs (Thm.concl rth))
      val _ = List.app admit [tm,numeric]
      val eq = Thm.AP_TERM rep (Thm.ASSUME tm)
      val numeric_eq = Thm.TRANS (Thm.SYM lth) (Thm.TRANS eq rth)
      val _ = admit_thm numeric_eq
      val falsity = Conv.CONV_RULE numLib.REDUCE_CONV numeric_eq
      val _ = admit_thm falsity
      val _ = List.app admit
        [boolSyntax.mk_imp (tm,boolSyntax.F),boolSyntax.mk_neg tm,
         boolSyntax.mk_eq (tm,boolSyntax.F)]
      val result = Drule.EQF_INTRO
        (Thm.NOT_INTRO (Thm.DISCH tm falsity))
      val _ = admit_thm result
    in result end

  (* Preserve pure srw rewrites and the bounded enum conversion above, not
     arbitrary dynamic TypeBase conversions. Ask for candidates at EACH
     redex, including new operators and side conditions. There is no
     all-exported admission/search pass. *)
  val exported_indices = ref NONE
  fun rewrite_indices () =
    let val current = source_ss ()
    in case !exported_indices of
        SOME (saved,indices) =>
          if Portable.pointer_eq (saved,current) then indices
          else fresh_indices current
      | NONE => fresh_indices current
    end
  and fresh_indices current =
    let val indices = List.map index_sources (rewrite_sources current)
        val _ = exported_indices := SOME (current,indices)
    in indices end

  (* Count canonical names for a skipped (oversize) source leaf using
     syntax only. It must still occupy its original suffixes: deleting a
     generated name must not delete a different, fitting sibling instead.
     This mirrors Cond_rewr's cardinality, not its proof construction. *)
  fun rewrite_count (th,control) =
    let
      val bounded = case control of BoundedRewrites.UNBOUNDED => false
        | _ => true
      fun eqcount hypotheses (l,r) =
        let
          val loops = if Term.is_var l then Term.free_in l r
            else HolKernel.can (HolKernel.find_term (Term.aconv l)) r
          fun literal t = Term.aconv t boolSyntax.T orelse
            Term.aconv t boolSyntax.F
          fun member v = List.exists (Term.aconv v) hypotheses
          val safe = not (Term.is_var l) orelse Term.type_of l <> Type.bool
            orelse member l orelse bounded
          val extra = List.exists (fn v => not (member v) andalso
              not (List.exists (Term.aconv v) (Term.free_vars l)))
            (Term.free_vars r)
          val left = if safe andalso not extra then l
            else boolSyntax.mk_eq (l,r)
          val right = if safe andalso not extra then r else boolSyntax.T
          fun simple t = case Lib.total boolSyntax.dest_eq t of
              NONE => true
            | SOME (a,b) =>
                (Term.is_var a andalso Term.is_const b) orelse
                (Term.is_const a andalso Term.is_var b)
        in if loops andalso not bounded then 2
           else if literal l then 1
           else if boolSyntax.is_eq left andalso simple right then 2 else 1
        end
      fun terminal hypotheses conditions tm =
        if boolSyntax.is_eq tm then eqcount hypotheses (boolSyntax.dest_eq tm)
        else if boolSyntax.is_neg tm then
          let val body = boolSyntax.dest_neg tm
          in if boolSyntax.is_eq body then 2
             else if Term.is_var body andalso
                 not (List.exists (Term.aconv body) hypotheses) then 0 else 1
          end
        else if Term.aconv tm boolSyntax.T then 0
        else if Term.is_var tm andalso
            not (List.exists (Term.aconv tm) hypotheses) then 0
        else if head_key tm = SOME "marker.Abbrev" then
          let
            (* Abbrev recursively canonicalizes an UNDISCHed theorem;
               unlike ordinary leaves, its recursive calls see conditions
               as actual hypotheses. *)
            val hypotheses = conditions @ hypotheses
            val body = Term.rand tm
            val (l,r) = boolSyntax.dest_eq body
            fun pointwise (l,r) =
              if Term.is_abs r then
                let
                  val (v,b) = Term.dest_abs r
                  val fresh = Term.variant
                    (hypotheses @ Term.free_varsl [l,r]) v
                  val body = Term.subst [{redex=v,residue=fresh}] b
                in pointwise (Term.mk_comb (l,fresh),body) end
              else (r,l)
            val base = eqcount hypotheses (r,l)
          in if Term.is_abs r then
              base + eqcount hypotheses (pointwise (l,r)) else base end
          handle Feedback.HOL_ERR _ => 0
        else 1
      (* Pay for source-syntax inspection before unbounded metadata queries
         such as FV/occurrence tests. These are not proof operands. Work and
         observer exceptions remain terminal, including on skipped facts. *)
      fun pay [] = ()
        | pay (tm::rest) =
            (admit boolSyntax.T;
             case Term.dest_term tm of
               Term.COMB (f,x) => pay (f::x::rest)
             | Term.LAMB (_,b) => pay (b::rest)
             | _ => pay rest)
      val _ = pay (Thm.concl th :: Thm.hyp th)
      val branch_cache = ref []
      fun branches tm =
        case List.find (fn (saved,_) => Portable.pointer_eq (saved,tm))
            (!branch_cache) of
          SOME (_,n) => n
        | NONE =>
            let
              val n = if boolSyntax.is_conj tm then
                  let val (l,r) = boolSyntax.dest_conj tm
                  in branches l * branches r end
                else if boolSyntax.is_disj tm then
                  let val (l,r) = boolSyntax.dest_disj tm
                  in branches l + branches r end
                else if boolSyntax.is_exists tm then
                  branches (#2 (boolSyntax.dest_exists tm))
                else 1
              val _ = branch_cache := (tm,n) :: !branch_cache
            in n end
      fun negative tm =
        if boolSyntax.is_conj tm then
          let val (l,r) = boolSyntax.dest_conj tm
          in branches l * negative r end
        else if boolSyntax.is_disj tm then
          let val (l,r) = boolSyntax.dest_disj tm
          in negative l + negative r end
        else if boolSyntax.is_exists tm then
          let val (v,b) = boolSyntax.dest_exists tm
              val fresh = Term.variant (Term.free_vars b) v
          in negative (Term.subst [{redex=v,residue=fresh}] b) end
        else terminal [] [] (boolSyntax.mk_neg tm)
      fun has_abbrev tm =
        (admit boolSyntax.T;
         case Term.dest_term tm of
            Term.CONST {Thy,Name,...} => Thy = "marker" andalso Name = "Abbrev"
          | Term.COMB (f,x) => has_abbrev f orelse has_abbrev x
          | Term.LAMB (_,b) => has_abbrev b
          | _ => false)
      fun remove terms hyps = List.filter
        (fn h => not (List.exists (Term.aconv h) terms)) hyps
      fun insert tm hyps =
        if List.exists (Term.aconv tm) hyps then hyps else tm :: hyps
      fun finish hyps ants tm =
        let val remaining = remove ants hyps
            val _ = pay (remaining @ ants)
        in terminal (Term.free_varsl remaining) (Term.free_varsl ants) tm end
      (* Retain actual Hyp terms, not just their FV: native DISCH can remove
         an ORIGINAL hypothesis too. Only hypothesis-free, non-Abbrev paths
         may multiply branch counts without enumerating their contexts. *)
      fun count hyps ants tm =
        (admit boolSyntax.T;
         if boolSyntax.is_conj tm then
          let val (l,r) = boolSyntax.dest_conj tm
          in count hyps ants l + count hyps ants r end
        else if boolSyntax.is_forall tm then
          let val (v,b) = boolSyntax.dest_forall tm
              val _ = pay hyps
              val fresh = Term.variant (Term.free_varsl (b::hyps)) v
          in count hyps ants (Term.subst [{redex=v,residue=fresh}] b) end
        else if boolSyntax.is_res_forall tm then
          let val (v,p,b) = boolSyntax.dest_res_forall tm
          in count hyps ants (boolSyntax.mk_forall (v,
               boolSyntax.mk_imp (boolSyntax.mk_IN (v,p),b))) end
        else if boolSyntax.is_imp_only tm then
          let val (a,b) = boolSyntax.dest_imp_only tm
          in if null (remove ants hyps) andalso not (has_abbrev b) then
               if Term.aconv b boolSyntax.F then negative a
               else let val n = count [] [] b
                    in if n = 0 then 0 else branches a * n end
             else if boolSyntax.is_conj a then
               let val (l,r) = boolSyntax.dest_conj a
               in count (remove [l,r] hyps) ants
                    (boolSyntax.mk_imp (l,boolSyntax.mk_imp (r,b))) end
             else if boolSyntax.is_disj a then
               let val (l,r) = boolSyntax.dest_disj a
               in count (remove [l] hyps) ants (boolSyntax.mk_imp (l,b)) +
                  count (remove [r] hyps) ants (boolSyntax.mk_imp (r,b)) end
             else if boolSyntax.is_exists a then
               let val (v,body) = boolSyntax.dest_exists a
                   val _ = pay hyps
                   val fresh = Term.variant (Term.free_varsl (tm::hyps)) v
                   val body = Term.subst [{redex=v,residue=fresh}] body
               in count (remove [body] hyps) ants
                    (boolSyntax.mk_imp (body,b)) end
             else if Term.aconv b boolSyntax.F then
               (* Native NOT_INTRO preserves actual Hyp; only the outer
                  DISCHes in finish remove accumulated antecedents. *)
               finish hyps ants (boolSyntax.mk_neg a)
             else count (insert a hyps) (a::ants) b
          end
        else finish hyps ants tm)
    in count (Thm.hyp th) [] (Thm.concl th) end

  fun rewrite_fallback_ss () =
    let
      val indices = rewrite_indices ()
      val lists = SmtDatatypeListConv.procedures admit
      val compiled = ref []
      val selected = ref []
      val interrupted = ref NONE
      val controls = ref []
      fun same_leaf (NONE,NONE) = true
        | same_leaf (SOME l,SOME r) = Portable.pointer_eq (l,r)
        | same_leaf _ = false
      fun compile (entry as (_,source,survives),picked) =
        case List.find (fn ((saved,leaf),_) =>
            Portable.pointer_eq (saved,entry) andalso same_leaf (leaf,picked))
            (!compiled) of
          SOME (_,conversions) => (conversions,true)
        | NONE =>
              let
                val complete = ref true
                val (untagged,fresh_control) =
                  BoundedRewrites.dest_tagged_rewrite
                    (Option.getOpt (picked,source))
                (* Canonical siblings of ONE bounded source share its
                   counter; distinct additions of the same theorem do not. *)
                val control = case List.find (fn (saved,_) =>
                    Portable.pointer_eq (saved,entry)) (!controls) of
                    SOME (_,control) => control
                  | NONE => (controls := (entry,fresh_control):: !controls;
                             fresh_control)
                val suffix = ref 0
                fun canonical leaf =
                  if fitting leaf then
                    let
                      val rewrites = Cond_rewr.mk_cond_rewrs (leaf,control)
                      fun keep rewrite =
                        (suffix := !suffix+1;
                         if case survives of NONE => true
                              | SOME active => active (!suffix)
                         then SOME rewrite else NONE)
                    in List.mapPartial keep rewrites end
                  else (complete := false;
                    case survives of NONE => ()
                      | SOME _ => suffix := !suffix +
                          rewrite_count (leaf,control);[])
                fun conversion (th,control) =
                  let val th = Drule.SPEC_ALL th
                  in if not (fitting th) then (complete := false;NONE)
                  else
                    let
                      val left = boolSyntax.lhs
                        (#2 (boolSyntax.strip_imp (Thm.concl th)))
                      val rigid = Term.free_varsl (Thm.hyp th)
                      val bounded = case control of
                          BoundedRewrites.UNBOUNDED => false | _ => true
                      val conv = Cond_rewr.COND_REWR_CONV
                        ("datatype exported rewrite",th) bounded
                      fun apply solver stack tm =
                        let
                          val _ = case control of
                              BoundedRewrites.BOUNDED n =>
                                if !n = 0 then raise Conv.UNCHANGED else ()
                            | _ => ()
                          fun checked_solver assumptions condition =
                            (List.app admit assumptions;admit condition;
                             solver assumptions condition)
                            handle AdmissionFailure primary =>
                              (interrupted := SOME primary;
                               raise Portable.Interrupt)
                          (* Inspect the canonical SPEC_ALL rule before native
                             matching/INST. HOL_ERR means a normal rule miss;
                             failures from admit stay terminal via the outer
                             AdmissionFailure/Interrupt restoration path. *)
                          val _ = case preflight of NONE => ()
                            | SOME inspect => inspect admit th tm
                          val result = conv checked_solver stack tm
                          val _ = admit_conversion result
                          val _ = case control of
                              BoundedRewrites.BOUNDED n => n := !n - 1
                            | _ => ()
                        in result end
                    in SOME (rigid,left,apply) end
                  end
                val conversions = List.mapPartial conversion
                  (List.concat (List.map canonical (conjuncts untagged)))
                val _ = if !complete then
                    compiled := ((entry,picked),conversions) :: !compiled
                  else ()
              in (conversions,!complete) end
      fun candidates tm =
        let
          (* Query syntax is not a declaration: do not strip its quantifiers
             or implications, which may themselves be rewrite heads. *)
          fun keys tm =
            if boolSyntax.is_eq tm then
              let val (l,r) = boolSyntax.dest_eq tm
              in head_key tm :: keys l @ keys r end
            else if boolSyntax.is_neg tm then
              head_key tm :: keys (boolSyntax.dest_neg tm)
            else [head_key tm]
          val keys = List.map SOME
            (Lib.mk_set (List.mapPartial Lib.I (keys tm))) @ [NONE]
          fun add (entry as (rank,_),entries) =
            if List.exists (fn (saved,_) => saved = rank) entries
            then entries else entry::entries
          fun select (index,active) =
            let
              val whole = ref []
              fun resolve (_, (source,leaf)) =
                case Array.sub (active,source) of
                    NONE => NONE
                  | SOME (entry as (_,_,NONE)) => SOME (entry,SOME leaf)
                  | SOME entry =>
                      if Lib.mem source (!whole) then NONE
                      else (whole := source :: !whole;SOME (entry,NONE))
            in List.mapPartial resolve (Listsort.sort
              (fn ((l,_),(r,_)) => Int.compare (l,r))
              (List.foldr (fn (key,entries) => List.foldr add entries
                (Option.getOpt (Redblackmap.peek (index,key),[]))) [] keys))
            end
        in case List.find (fn (saved,_) => saved = keys) (!selected) of
            SOME (_,net) => Ho_Net.lookup tm net
          | NONE =>
              let
                val rules = List.map compile
                  (List.concat (List.map select indices))
                (* Use the SAME specificity and declaration ordering as the
                   native simplifier. No unchecked pattern enters this net. *)
                val net = List.foldr (fn (entry,net) =>
                    Ho_Net.enter entry net) Ho_Net.empty
                  (List.concat (List.map #1 rules))
                val _ = if List.all #2 rules then
                    selected := (keys,net) :: !selected else ()
              in Ho_Net.lookup tm net end
        end
      val standard = simpLib.traversedata_for_ss numLib.std_ss
      val ordinary = Traverse.dest_reducer (hd (#rewriters standard))
      (* Bag's preflight route has no local conversion. Its exported net
         already includes arbitrary user rewrite heads. On a net miss the
         fixed std_ss can only rewrite an abstraction-headed beta redex or
         a constant from its own rule/conversion namespaces. In particular
         it cannot rewrite an unrelated free function or user constructor.
         Keep this conservative namespace test local to that route: the
         other adapters may supply arbitrary local conversions.

         BOOL/UNWIND conversions use bool; REDUCE uses arithmetic (including
         its numeral operators). All other std_ss fragments contain only
         rewrites. Include EVERY namespace in those current source laws,
         not a finite grammar of permitted operands or successful rules. *)
      fun ordinary_head tm =
        let val head = #1 (boolSyntax.strip_comb tm)
        in Term.is_abs head orelse
          (Term.is_const head andalso Lib.mem
            (#Thy (Term.dest_thy_const head)) standard_rewrite_theories) end
      (* A symbolic SUC spine is a REDUCE miss, but its namespace alone
         cannot certify that: std_ss also owns source rewrites. Compile a
         conservative net from those actual sources, not a list of allowed
         SUC operands. Failure to admit a source leaves the filter disabled;
         it must not remove an otherwise supported ordinary attempt. *)
      val suc_patterns = ref NONE
      fun standard_suc_patterns () =
        case !suc_patterns of SOME patterns => patterns
        | NONE =>
          let
            val complete = ref true
            fun canonical source =
              if fitting source then
                let val (law,control) =
                      BoundedRewrites.dest_tagged_rewrite source
                    val rules = Cond_rewr.mk_cond_rewrs (law,control)
                    fun pattern (rule,_) =
                      if fitting rule then
                        let val rule = Drule.SPEC_ALL rule
                        in if fitting rule then
                          let val left = boolSyntax.lhs
                                (#2 (boolSyntax.strip_imp (Thm.concl rule)))
                          in SOME (Term.free_varsl (Thm.hyp rule),left,())
                          end
                        else (complete := false;NONE) end
                      else (complete := false;NONE)
                in List.mapPartial pattern rules end
              else (complete := false;[])
            val patterns = List.concat (List.map canonical
              (List.concat (List.map simpLib.frag_rewrites
                (simpLib.ssfrags_of numLib.std_ss))))
            val net = List.foldr (fn (entry,net) => Ho_Net.enter entry net)
              Ho_Net.empty patterns
            val result = if !complete then SOME net else NONE
            val _ = suc_patterns := SOME result
          in result end
      (* REDUCE accepts exactly numerals and SUC chains of numerals. Keep
         one physical cursor, not a structural term map or a growing scan.
         A cached SUC result also describes its child, so descending as well
         as ascending visits of an unchanged spine take constant work. *)
      val reducible_cursor = ref NONE
      fun reducible tm =
        let
          val _ = admit boolSyntax.T
          val result = case !reducible_cursor of
              SOME (saved,result) =>
                if Portable.pointer_eq (saved,tm) orelse
                    (numSyntax.is_suc saved andalso
                     Portable.pointer_eq (Term.rand saved,tm)) then result
                else compute tm
            | NONE => compute tm
          val _ = reducible_cursor := SOME (tm,result)
        in result end
      and compute tm = numSyntax.is_numeral tm orelse
        (numSyntax.is_suc tm andalso reducible (Term.rand tm))
      fun standard_suc_miss tm =
        if not (numSyntax.is_suc tm) then false
        else case standard_suc_patterns () of NONE => false
          | SOME net => null (Ho_Net.lookup tm net) andalso not (reducible tm)
      fun checked_solver solver assumptions condition =
        (List.app admit assumptions;admit condition;
         solver assumptions condition)
        handle AdmissionFailure primary =>
          (interrupted := SOME primary;raise Portable.Interrupt)
      fun ordinary_step solver stack tm =
        let
          val _ = case preflight of NONE => () | SOME _ =>
            if ordinary_head tm andalso not (standard_suc_miss tm)
            then admit tm else raise Conv.UNCHANGED
          val result = #apply ordinary
            {solver=checked_solver solver,conv=fn _ => Conv.NO_CONV,
             context= #initial ordinary,stack=stack,
             relation=(boolSyntax.equality,Thm.REFL)} tm
          (* The standard reducer may return primitive REFL on the entire
             current input. Discard this no-op before admitting a doubled
             equality wrapper: neither side is a new generic operand. The
             theorem, not pointer identity, remains the proof authority. *)
          val (left,right) = boolSyntax.dest_eq (Thm.concl result)
          val _ = if split_conversions andalso
              Portable.pointer_eq (left,right) then raise Conv.UNCHANGED
            else ()
          val _ = admit_conversion result
        in result end
      fun rewrite solver stack tm =
        let
          val _ = case preflight of NONE => admit tm | SOME _ => ()
          val selected = candidates tm
          val _ = case preflight of NONE => ()
            | SOME _ => admit boolSyntax.T
          fun full_equality () = Conv.CHANGED_CONV (#equality lists) tm
          fun equality () =
            #closed_equality lists tm handle Feedback.HOL_ERR _ =>
              full_equality () | Conv.UNCHANGED => full_equality ()
          fun list_step () =
            #normalise lists tm handle Feedback.HOL_ERR _ => equality ()
              | Conv.UNCHANGED => equality ()
          fun local_step () =
            let val _ = case preflight of NONE => ()
                  | SOME _ => raise Conv.UNCHANGED
                val result = local_conversion tm
                val _ = admit_conversion result
            in result end
            handle Feedback.HOL_ERR _ =>
              if split_conversions then raise Conv.UNCHANGED else list_step ()
              | Conv.UNCHANGED =>
              if split_conversions then raise Conv.UNCHANGED else list_step ()
          fun after_enum () =
            ordinary_step solver stack tm handle Feedback.HOL_ERR _ =>
              local_step () | Conv.UNCHANGED => local_step ()
          fun attempt [] =
                (enum_equality tm handle Feedback.HOL_ERR _ => after_enum ()
                 | Conv.UNCHANGED => after_enum ())
            | attempt (conv::rest) = conv solver stack tm
                handle Feedback.HOL_ERR _ => attempt rest
                     | Conv.UNCHANGED => attempt rest
        in attempt selected end
        handle AdmissionFailure primary =>
          (* Traverse.mapfilter2 discards arbitrary reducer exceptions, but
             propagates Interrupt. Abort immediately and restore the exact
             admission/Work/observer exception outside that boundary. *)
          (interrupted := SOME primary;raise Portable.Interrupt)
      (* Do not put this dispatcher behind std_ss's keyed rewrites. A
         more-specific exported rule (e.g. LENGTH xs + 0) must get its native
         chance before a general standard rule (n + 0) erases that redex.
         Pure srw facts compete in the checked net above; only then try the
         fixed standard root conversions, never a recursive inner SIMP. *)
      val base = List.foldl (fn (proc,ss) =>
          simpLib.++ (ss,simpLib.dproc_ss proc))
        (simpLib.++ (pureSimps.pure_ss,boolSimps.CONG_ss))
        (#dprocs standard)
      val rewrite = case checkpoint of NONE => rewrite
        | SOME check => fn solver => fn stack => fn tm =>
            (check (); rewrite solver stack tm)
      val ss = simpLib.++ (base,simpLib.conv_ss
        {name="admitted datatype exports",key=NONE,trace=2,conv=rewrite})
    in (ss,interrupted) end

  fun with_exported_rewrites prove =
    let
      val (ss,interrupted) = rewrite_fallback_ss ()
      fun restore () = case !interrupted of NONE => ()
        | SOME primary => raise AdmissionFailure primary
      val result = prove ss handle primary => (restore ();raise primary)
      val _ = restore ()
    in result end

  fun with_rewrite_fallback fallback prove thms =
    prove numLib.std_ss thms handle primary as Feedback.HOL_ERR _ =>
      if not fallback then raise primary
      else with_exported_rewrites (fn ss => prove ss thms)

  (* A constructor projection only needs one case law and head beta.
     Leave the supplied field and the other constructor operands alone. *)
  fun selector_equality t =
    let
      fun recognize operation input =
        operation input handle Feedback.HOL_ERR error =>
          if SmtResource.is_limit error then raise Feedback.HOL_ERR error
          else raise Conv.UNCHANGED
      fun project selector field =
        let
          val (case_head,scrutinee,clauses) =
            recognize TypeBase.dest_case selector
          val _ = if constructor_headed scrutinee then ()
            else raise Conv.UNCHANGED
          val (constructor,fields) = boolSyntax.strip_comb scrutinee
          fun selects (pattern,body) =
            let val (head,variables) = boolSyntax.strip_comb pattern in
              Term.same_const head constructor andalso Term.is_var body
              andalso length variables = length fields andalso
              (* If names shadow, the last binder supplies the field. *)
              (case List.find (fn (v,_) => Term.aconv v body)
                 (rev (ListPair.zip (variables,fields))) of
                 SOME (_,value) => Term.aconv value field
               | NONE => false)
            end
          val _ = if List.exists selects clauses then ()
            else raise Conv.UNCHANGED
          fun matches law =
            let
              val (_,body) = boolSyntax.strip_forall (Thm.concl law)
              val (head,args) = boolSyntax.strip_comb (boolSyntax.lhs body)
            in case args of
                operand::_ => Term.same_const head case_head andalso
                  Term.same_const (#1 (boolSyntax.strip_comb operand))
                    constructor
              | [] => false
            end handle Feedback.HOL_ERR _ => false
          val laws = conjuncts
            (recognize TypeBase.case_def_of (Term.type_of scrutinee))
          val law = case List.find matches laws of
              SOME law => Drule.SPEC_ALL law
            | NONE => raise Conv.UNCHANGED
          val _ = if fitting law then () else raise Conv.UNCHANGED
          val applied = recognize (Conv.REWR_CONV law) selector
          val _ = admit_conversion applied
        in Drule.RIGHT_LIST_BETA applied end
      val (left,right) = recognize boolSyntax.dest_eq t
      val theorem = project left right handle Conv.UNCHANGED =>
        Thm.SYM (project right left)
      val _ = admit_conversion theorem
    in
      if Term.aconv (Thm.concl theorem) t then theorem else raise Conv.UNCHANGED
    end

  fun datatype_simp_with_enums rewrites fallback t =
    let
      (* Enum disjointness needs only two small representation equations,
         not the entire set of constructor case laws or a failed size proof.
         Discover checked local rewrites before generic simplification. The
         ordinary ladder remains available if these alone do not suffice. *)
      val enums = List.mapPartial (fn eq =>
        SOME (enum_equality eq) handle Feedback.HOL_ERR _ => NONE
          | Conv.UNCHANGED => NONE)
        (shared_subterms boolSyntax.is_eq t)
      fun ordinary () =
        let val thms = rewrites ()
        in if List.null thms then unsupported t
           else with_rewrite_fallback fallback
             (fn ss => fn facts => simpLib.SIMP_PROVE ss facts t) thms
        end
    in
      if null enums then ordinary ()
      else (simpLib.SIMP_PROVE numLib.std_ss enums t
        handle Feedback.HOL_ERR _ => ordinary ())
    end

  fun datatype_simp_with_rewrites rewrites fallback t =
    (admit t;
     profile "datatype(selector)" selector_equality t
     handle Conv.UNCHANGED => datatype_simp_with_enums rewrites fallback t)

  fun nchotomy_for_term tm =
    let
      val _ = admit tm
      val pattern = TypeBase.nchotomy_of (Term.type_of tm)
      val _ = admit_thm pattern
      (* Check the substituted conclusion before ISPEC's matching/INST.
         Term substitution here constructs syntax only, never a proof. *)
      val (variable,body) = boolSyntax.dest_forall (Thm.concl pattern)
      val types = Type.match_type (Term.type_of variable) (Term.type_of tm)
      val variable = Term.inst types variable
      val body = Term.inst types body
      val _ = admit body
      val target = Term.subst [{redex=variable,residue=tm}] body
      val _ = admit target
    in Drule.ISPEC tm pattern end

  (* The procedures below refute the negated target.  The assumptions of the
     goal are facts, all of them but the newest ones simplified already. *)
  fun datatype_equation tm =
    boolSyntax.is_eq tm andalso
    let val ty = Term.type_of (boolSyntax.lhs tm)
    in ty <> Type.bool andalso has_constructors ty end

  exception Refuted of Thm.thm

  fun simplify_facts conv facts =
    let
      fun collect (fact, rest) =
        let
          val tm = Thm.concl fact
          val _ = admit tm
        in
          if Term.aconv tm boolSyntax.F then raise Refuted fact
          else if Term.aconv tm boolSyntax.T then rest
          else if boolSyntax.is_conj tm then
            collect (Thm.CONJUNCT1 fact, collect (Thm.CONJUNCT2 fact,rest))
          else fact :: rest
        end
      fun simplify (fact,rest) =
        collect (Conv.CONV_RULE (Conv.QCONV conv) fact,rest)
    in List.foldr simplify [] facts end

  (* A split is the only rewrite that replaces a value by a constructor
     throughout the facts. Use its branch theorem only on affected facts. *)
  fun branch_facts conv equation facts =
    let
      val left = boolSyntax.lhs (Thm.concl equation)
      fun replace th =
        if Library.exists_shared_subterm (Term.aconv left) (Thm.concl th)
        then simplify_facts conv [Drule.SUBS [equation] th]
        else [th]
    in List.concat (List.map replace facts) end

  (* Equality classes over the terms already present in the facts. An edge
     carries a proof of equality to its parent. Constructor equations remain
     local to their fields, even when a recursive field is shared. *)
  datatype value = Value of
    {id : int, term : Term.term, parent : (value * Thm.thm) option ref,
     rank : int ref}

  fun value_id (Value {id,...}) = id
  fun value_term (Value {term,...}) = term

  fun close_facts conv inspected facts =
    let
      fun prime fact = boolSyntax.is_eq (Thm.concl fact)
    in
      if not (List.exists prime facts) then []
      else
        let
          val leaves = ref (Redblackmap.mkDict Term.compare)
          val apps = ref (Redblackmap.mkDict
            (Lib.pair_compare (Int.compare, Int.compare)))
          val memo = SmtReplayCanon.new_pointer_table ()
          val nodes = ref []
          val applications = ref []
          val constructor_values = ref []
          val edges = ref []
          val next = ref 0
          fun new term =
            let val value = Value {id = !next, term = term, parent = ref NONE,
                                   rank = ref 0}
            in
              next := !next + 1;
              nodes := value :: !nodes;
              if constructor_headed term then
                constructor_values := value :: !constructor_values else ();
              value
            end
          fun lookup table key make =
            case Redblackmap.peek (!table, key) of
              SOME value => value
            | NONE =>
                let val value = make ()
                in table := Redblackmap.insert (!table, key, value); value end
          fun import term = SmtPointerTable.memo memo term (fn () =>
            if Term.is_comb term then
              let
                val (f,x) = Term.dest_comb term
                val (f,x) = (import f, import x)
              in
                lookup apps (value_id f, value_id x) (fn () =>
                  let val term = new term
                  in applications := (term,f,x) :: !applications; term end)
              end
            else lookup leaves term (fn () => new term))
          fun representative (value as Value {parent,...}) =
            case !parent of
              NONE => (value, NONE)
            | SOME (p,bridge) =>
                let
                  val (root, path) = representative p
                in case path of
                  NONE => (root, SOME bridge)
                | SOME th =>
                    let val proof = Thm.TRANS bridge th
                    in parent := SOME (root,proof); (root,SOME proof) end
                end
          fun root value = value_id (#1 (representative value))
          fun left_path (NONE, th) = th
            | left_path (SOME path, th) = Thm.TRANS (Thm.SYM path) th
          fun right_path (th, NONE) = th
            | right_path (th, SOME path) = Thm.TRANS th path
          fun equality (left,right) =
            right_path (Option.getOpt (#2 (representative left),
              Thm.REFL (value_term left)),
              Option.map Thm.SYM (#2 (representative right)))
          fun merge left right theorem =
            let
              val (l as Value {parent=lp, rank=lr,...}, lpath) =
                representative left
              val (r as Value {parent=rp, rank=rr,...}, rpath) =
                representative right
            in
              if value_id l = value_id r then ()
              else
                let val proof = right_path (left_path (lpath,theorem),rpath)
                in
                  edges := theorem :: !edges;
                  if !lr < !rr then lp := SOME (r, proof)
                  else (rp := SOME (l, Thm.SYM proof);
                        if !lr = !rr then lr := !lr + 1 else ())
                end
            end
          fun equation th =
            let val (left,right) = boolSyntax.dest_eq (Thm.concl th)
            in merge (import left) (import right) th end
          val truth = import boolSyntax.T
          val falsity = import boolSyntax.F
          val fact_terms = ref Term.empty_tmset
          val disequalities = ref []
          fun record_fact fact =
            let val tm = Thm.concl fact in
              if HOLset.member (!fact_terms,tm) then ()
              else
                (fact_terms := HOLset.add (!fact_terms,tm);
                 if boolSyntax.is_eq tm then equation fact
                 else if boolSyntax.is_neg tm then
                   let
                     val atom = boolSyntax.dest_neg tm
                     val () = if boolSyntax.is_eq atom then
                       let val (left,right) = boolSyntax.dest_eq atom in
                         disequalities :=
                           (import left,import right,fact) :: !disequalities
                       end
                       else ()
                   in merge (import atom) falsity (Drule.EQF_INTRO fact) end
                 else merge (import tm) truth (Drule.EQT_INTRO fact))
            end
          val _ = List.app record_fact facts
          val source_inspections = ref (List.mapPartial (fn value =>
            Option.map (fn argument => (value,import argument))
              (inspected (value_term value))) (!nodes))
          fun close () =
            let
              val before_edges = !edges
              val signatures = ref (Redblackmap.mkDict
                (Lib.pair_compare (Int.compare, Int.compare)))
              fun congruence (value,f,x) =
                let val key = (root f,root x) in
                  case Redblackmap.peek (!signatures,key) of
                    NONE => signatures := Redblackmap.insert
                      (!signatures,key,(value,f,x))
                  | SOME (other,g,y) =>
                      if root value = root other then ()
                      else if key = (root g,root y) then
                        merge value other
                          (Thm.MK_COMB (equality (f,g),equality (x,y)))
                      else signatures := Redblackmap.insert
                        (!signatures,key,(value,f,x))
                end
              val _ = List.app congruence (List.rev (!applications))
              val constructors = ref (Redblackmap.mkDict Int.compare)
              fun constructor value =
                let val key = root value in
                  case Redblackmap.peek (!constructors,key) of
                    NONE => constructors := Redblackmap.insert
                      (!constructors,key,value)
                  | SOME other => List.app record_fact
                      (simplify_facts conv [equality (value,other)])
                end
              fun contradict (left,right,fact) =
                if root left = root right then
                  raise Refuted (Thm.MP (Thm.NOT_ELIM fact)
                    (equality (left,right)))
                else ()
              fun expose (value,argument) =
                case Redblackmap.peek (!constructors,root argument) of
                  NONE => true
                | SOME other =>
                    let val tm = value_term value
                        val bridge = Drule.SUBST_CONV
                          [{redex=value_term argument,
                            residue=equality (argument,other)}] tm tm
                        val reduction = Conv.QCONV conv
                          (boolSyntax.rhs (Thm.concl bridge))
                    in equation (Thm.TRANS bridge reduction); false end
              val _ = List.app constructor (!constructor_values)
              val _ = source_inspections :=
                List.filter expose (!source_inspections)
              val _ = List.app contradict (!disequalities)
              val _ = if root truth <> root falsity then () else
                raise Refuted
                  (Thm.EQ_MP (equality (truth,falsity)) boolTheory.TRUTH)
            in
              if Portable.pointer_eq (before_edges,!edges) then !edges
              else close ()
            end
        in close () end
    end

  (* A split consumes inspections of its scrutinee and any comparison with
     a constructor from the goal either simplifies or descends through that
     constructor. The constructors from split equations cannot introduce
     recursive comparisons of their own. Comparisons of finite types may
     split new fields because those types strictly descend. *)
  fun split_search conv pick leaf (split, introduced) facts =
    case pick (split,introduced) (List.map Thm.concl facts) of
      NONE => leaf facts
    | SOME term =>
        let
          val split = HOLset.add (split, term)
          fun branch choice =
            let val tm = Thm.concl choice in
              if boolSyntax.is_disj tm then
                let
                  val (left,right) = boolSyntax.dest_disj tm
                  val right_proof = branch (Thm.ASSUME right)
                  val left_proof = branch (Thm.ASSUME left)
                in Thm.DISJ_CASES choice left_proof right_proof end
              else if boolSyntax.is_exists tm then
                let
                  val (variable,body) = boolSyntax.dest_exists tm
                  val fresh = Term.genvar (Term.type_of variable)
                  val instance = Term.subst [{redex=variable,residue=fresh}]
                    body
                in Thm.CHOOSE (fresh,choice) (branch (Thm.ASSUME instance)) end
              else
                let
                  val value = boolSyntax.rhs tm
                  val replacement = {redex=term,residue=value}
                  fun update (old,set) = HOLset.add
                    (set,Term.subst [replacement] old)
                  val introduced = HOLset.foldl update
                    (HOLset.singleton Term.compare value) introduced
                in
                  split_search conv pick leaf (split,introduced)
                    (branch_facts (conv term) choice facts)
                  handle Refuted falsity => falsity
                end
            end
        in branch (profile "datatype(split)" nchotomy_for_term term) end

  fun refute conv search t =
    let
      fun proof () = search (Term.empty_tmset,Term.empty_tmset)
        (simplify_facts conv [Thm.ASSUME (boolSyntax.mk_neg t)])
      val falsity = proof () handle Refuted th => th
    in Thm.CCONTR t falsity end

  (* The rewrites are added to [ss] once: a split search simplifies many
     facts. *)
  fun simplification ss rewrites =
    simpLib.SIMP_CONV
      (simpLib.++ (ss, simpLib.rewrites
         (boolTheory.DE_MORGAN_THM :: boolTheory.NOT_IMP :: rewrites))) []

  (* A term that a case split can replace by constructor terms: a datatype
     term no constructor heads, over the variables in [free]. *)
  fun splittable free tm =
    let val ty = Term.type_of tm in
      has_constructors ty andalso
      not (constructor_headed tm) andalso
      HOLset.isSubset (SmtReplayImport.FVL_dag [tm] Term.empty_tmset,
                       free)
    end

  fun free_set terms =
    SmtReplayImport.FVL_dag terms Term.empty_tmset

  (* Fewest constructors first, so that the branches stay few. *)
  fun first_split terms =
    let
      fun measure tm = List.length (constructors_of (Term.type_of tm))
      fun better (tm, best as (least, _)) =
        let val here = measure tm
        in if here < least then (here, tm) else best end
    in
      case terms of
        [] => NONE
      | first :: rest =>
          SOME (#2 (List.foldl better (measure first, first) rest))
    end

  (* The laws of the selectors and testers of [ty]. *)
  fun inspector_laws ty =
    case TypeBase.fetch ty of
      NONE => []
    | SOME tyinfo => List.filter fitting (List.concat (List.map conjuncts
        (SmtLib.replay_datatype_destructor_theorems tyinfo @
         TypeBasePure.recognizers_of tyinfo @
         Option.getOpt (Lib.total TypeBase.accessors_of ty, []))))

  (* The selector or tester that [th] is a law of. *)
  fun inspector th =
    let
      val body = #2 (boolSyntax.strip_forall (Thm.concl th))
      val atom = if boolSyntax.is_neg body then boolSyntax.dest_neg body
        else body
      val application = if boolSyntax.is_eq atom then boolSyntax.lhs atom
        else atom
      val (head,argument) = Term.dest_comb application
    in
      if Term.is_const head andalso constructor_headed argument then SOME head
      else NONE
    end handle Feedback.HOL_ERR _ => NONE

  (* The datatype rewrites of [t], with the laws of its selectors and
     testers, and the constants these are about. *)
  fun inspection_rewrites rewrites t =
    let
      val laws = List.concat (List.map inspector_laws (datatype_types t))
    in
      (add_thms laws (rewrites ()), List.mapPartial inspector laws)
    end

  (* An introduced field can have a type absent from the source term. Add
     its constructor laws on the first split at that type. *)
  fun branch_conversion t thms =
    let
      val defaults = simplification numLib.std_ss thms
      val cache = ref (Redblackmap.fromList Type.compare
        (List.map (fn ty => (ty,defaults)) (datatype_types t)))
    in
      fn term =>
        let val ty = Term.type_of term in
          case Redblackmap.peek (!cache,ty) of
            SOME conv => conv
          | NONE =>
              let
                val laws = harvest_for_type ty @ inspector_laws ty
                val conv = simplification numLib.std_ss (add_thms laws thms)
              in cache := Redblackmap.insert (!cache,ty,conv); conv end
        end
    end

  (* The argument of a datatype case expression, selector or tester. *)
  fun inspected inspectors tm =
    if not (Term.is_comb tm) then NONE
    else
      case Lib.total TypeBase.dest_case tm of
        SOME (_,scrutinee,_) => SOME scrutinee
      | NONE =>
          if List.exists (Term.same_const (Term.rator tm)) inspectors
          then SOME (Term.rand tm) else NONE

  (* The size function for [ty]: its own one for a datatype, with those of
     the type arguments, and zero for anything else. *)
  fun size_function ty =
    if not (datatype_owned_type ty) then
      Term.mk_abs (Term.genvar ty, numSyntax.zero_tm)
    else
      let
        fun domains f = #1 (boolSyntax.strip_fun (Term.type_of f))
        val (generic,_) = TypeBase.size_of ty
        val generic = Term.inst
          (Type.match_type (List.last (domains generic)) ty) generic
        val arguments = List.take (domains generic,
          length (domains generic) - 1)
      in
        Term.list_mk_comb (generic,
          List.map (size_function o #1 o Type.dom_rng) arguments)
      end

  (* Eliminate a size variable only when a local equation defines it.
     Normalize both sides after each checked substitution so repeated fields
     accumulate coefficients instead of building repeated arithmetic terms. *)
  fun eliminate_sizes facts =
    let
      val normalize = simpLib.SIMP_CONV
        (simpLib.++ (numLib.std_ss,numSimps.ARITH_NORM_ss))
        [arithmeticTheory.ADD1, arithmeticTheory.LEFT_ADD_DISTRIB,
         arithmeticTheory.RIGHT_ADD_DISTRIB]
      fun linear tm =
        Term.is_var tm orelse numSyntax.is_numeral tm orelse
        (if numSyntax.is_plus tm then
           let val (left,right) = numSyntax.dest_plus tm
           in linear left andalso linear right end
         else if numSyntax.is_mult tm then
           let val (left,right) = numSyntax.dest_mult tm
           in numSyntax.is_numeral left andalso Term.is_var right end
         else false)
      fun simplify th = Conv.CONV_RULE (Conv.QCONV normalize) th
      fun elimination th =
        let
          val tm = Thm.concl th
          fun solves (left,right) =
            Term.is_var left andalso linear right andalso
            not (HolKernel.free_in left right)
        in
          if not (boolSyntax.is_eq tm) then NONE
          else
            let val (left,right) = boolSyntax.dest_eq tm
            in if solves (left,right) then SOME th
               else if solves (right,left) then SOME (Thm.SYM th)
               else NONE end
        end
      fun search pending =
        let
          fun pick saved [] = List.rev saved
            | pick saved (fact :: rest) =
                case elimination fact of
                  NONE => pick (fact :: saved) rest
                | SOME equation =>
                    let
                      val name = boolSyntax.lhs (Thm.concl equation)
                      fun replace th =
                        if HolKernel.free_in name (Thm.concl th) then
                          simplify (Drule.SUBS [equation] th)
                        else th
                    in search (List.map replace (List.revAppend (saved,rest)))
                    end
        in pick [] pending end
    in search (List.map simplify facts) end

  (* The size equations are simultaneous. Name every size application and
     evaluate each constructor at its root, adding a local arithmetic
     equation that refers to the names of its field sizes. *)
  fun size_refutation size_thms facts target =
    let
      val functions = List.mapPartial (fn th =>
        Lib.total (#1 o boolSyntax.strip_comb o boolSyntax.lhs o
          #2 o boolSyntax.strip_forall o Thm.concl) th) size_thms
      val names = ref (Redblackmap.mkDict Term.compare)
      val definitions = ref []
      val sizes = ref (Redblackmap.mkDict Type.compare)
      val evaluate = Conv.FIRST_CONV (List.map Conv.REWR_CONV size_thms)
      fun function ty =
        case Redblackmap.peek (!sizes,ty) of
          SOME f => f
        | NONE =>
            let val f = size_function ty
            in sizes := Redblackmap.insert (!sizes,ty,f); f end
      fun abstract tm =
        if not (Term.is_comb tm) then tm
        else if List.exists (Term.same_const (#1 (boolSyntax.strip_comb tm)))
                  functions then name tm
        else if Term.is_abs (Term.rator tm) then name tm
        else Term.mk_comb (abstract (Term.rator tm), abstract (Term.rand tm))
      and name tm =
        case Redblackmap.peek (!names,tm) of
          SOME variable => variable
        | NONE =>
            let
              val variable = Term.genvar numSyntax.num
              val _ = names := Redblackmap.insert (!names,tm,variable)
              val expansion =
                if Term.is_abs (Term.rator tm) then SOME (Thm.BETA_CONV tm)
                else if constructor_headed (Term.rand tm) then
                  Lib.total evaluate tm else NONE
              val _ = case expansion of
                NONE => ()
              | SOME th =>
                  let val rhs = abstract (boolSyntax.rhs (Thm.concl th))
                  in definitions := (boolSyntax.mk_eq (variable,rhs),th) ::
                       !definitions end
            in variable end
      fun evaluate_root tm =
        if constructor_headed (Term.rand tm) then Conv.QCONV evaluate tm
        else Thm.REFL tm
      val evaluated = ref false
      fun sized fact =
        let val tm = Thm.concl fact in
          if datatype_equation tm andalso
             datatype_owned_type (Term.type_of (boolSyntax.lhs tm))
          then
            let
              val (left,right) = boolSyntax.dest_eq tm
              val f = function (Term.type_of left)
              val l = evaluate_root (Term.mk_comb (f,left))
              val r = evaluate_root (Term.mk_comb (f,right))
              val () =
                if constructor_headed left orelse constructor_headed right
                then evaluated := true else ()
              val th = Thm.TRANS (Thm.SYM l)
                (Thm.TRANS (Thm.AP_TERM f fact) r)
            in SOME (abstract (Thm.concl th),th) end
          else NONE
        end
      val equations = List.mapPartial sized facts
      val _ = !evaluated orelse not (null (!definitions)) orelse
        unsupported target
      val constraints = equations @ !definitions
      val premises = List.map #1 constraints
      val reduced = eliminate_sizes (List.map Thm.ASSUME premises)
      val _ = not (null reduced) orelse unsupported target
      val goal = boolSyntax.list_mk_imp
        (List.map Thm.concl reduced,boolSyntax.F)
      val _ = admit goal
      val refutation = List.foldl (fn (th,proof) => Thm.MP proof th)
        (SmtArithProve.prove goal) reduced
      val proof = Thm.INST (List.map (fn (tm,variable) =>
        {redex=variable,residue=tm}) (Redblackmap.listItems (!names)))
        (List.foldr (fn (premise,th) => Thm.DISCH premise th)
          refutation premises)
    in
      List.foldl (fn ((_,th),implication) => Thm.MP implication th)
        proof constraints
    end

  (* The cycle rule may rely on a tester giving the constructor, or on
     a list constructor expressed as an append in the native sequence sort. *)
  fun refute_cycle rewrites t =
    let
      val (rewrites, inspectors) =
        inspection_rewrites rewrites t
      val size_thms = datatype_size_thms t
      val conv = simplification numLib.std_ss (listTheory.APPEND :: rewrites)
      val inspect = inspected inspectors
      fun pick (split,introduced) facts =
        let
          val eqs = List.filter datatype_equation facts
          val free = free_set facts
          fun relevant tm = List.exists (SmtResource.exists_dag (Term.aconv tm))
            eqs
          fun source_constructor tm = constructor_headed tm andalso
            not (HOLset.member (introduced,tm))
          fun argument fact =
            case Lib.total boolSyntax.dest_neg fact of
              NONE => inspect fact
            | SOME atom =>
                if boolSyntax.is_eq atom then
                  let val (left,right) = boolSyntax.dest_eq atom
                  in if source_constructor left then SOME right
                     else if source_constructor right then SOME left
                     else NONE end
                else inspect atom
        in
          first_split (List.filter
            (fn tm => not (HOLset.member (split,tm)) andalso
                      splittable free tm andalso relevant tm)
            (List.mapPartial argument facts))
        end
      fun leaf facts =
        size_refutation size_thms (close_facts conv inspect facts) t
    in refute conv (split_search (fn _ => conv) pick leaf) t end

  (* A cycle below other connectives: prove the negation of each equation
     with one side inside the other, and simplify the target with these. *)
  fun refute_cyclic_equations rewrites t =
    let
      fun cyclic tm =
        datatype_equation tm andalso
        let val (l,r) = boolSyntax.dest_eq tm in
          not (Term.aconv l r) andalso
          (SmtResource.exists_dag (Term.aconv l) r orelse
           SmtResource.exists_dag (Term.aconv r) l)
        end
      val equations = ref Term.empty_tmset
      val _ = SmtResource.app_dag (fn tm =>
        if cyclic tm then equations := HOLset.add (!equations,tm) else ()) t
      val refuted = List.mapPartial (fn eq =>
        Lib.total (refute_cycle rewrites) (boolSyntax.mk_neg eq))
        (HOLset.listItems (!equations))
    in
      if List.null refuted then unsupported t
      else case List.find (fn th => Term.aconv (Thm.concl th) t) refuted of
        SOME th => th
      | NONE => simpLib.SIMP_PROVE boolSimps.bool_ss refuted t
    end

  fun acyclicity_with_rewrites rewrites t =
    (admit t;
     refute_cycle rewrites t
     handle Feedback.HOL_ERR _ => refute_cyclic_equations rewrites t)

  fun acyclicity_prove t =
    let val facts = Susp.delay (fn () => datatype_rewrite_thms t)
    in acyclicity_with_rewrites (fn () => Susp.force facts) t end

  fun finite_types () =
    let
      val cache = ref (Redblackmap.mkDict Type.compare)
      fun finite seen ty =
        case Redblackmap.peek (!cache,ty) of
          SOME result => result
        | NONE =>
            if List.exists (Lib.equal ty) seen then false
            else
              let
                val result = ty = Type.bool orelse
                  (has_constructors ty andalso List.all (fn constructor =>
                    List.all (finite (ty :: seen))
                      (#1 (boolSyntax.strip_fun (Term.type_of constructor))))
                    (constructors_of ty))
              in cache := Redblackmap.insert (!cache,ty,result); result end
    in finite [] end

  (* Scan the current facts for live inspections and comparisons. A fresh
     field can participate as soon as the enclosing constructor reduces. *)
  fun inspection inspect finite (split,introduced) facts =
    let
      val free = free_set facts
      val seen = SmtReplayCanon.new_pointer_table ()
      val found = ref []
      val candidates = ref split
      fun add tm =
        if not (HOLset.member (!candidates,tm)) andalso splittable free tm
        then (candidates := HOLset.add (!candidates,tm); found := tm :: !found)
        else ()
      fun compared (tm,other) =
        if constructor_headed other andalso
           not (HOLset.member (introduced,other)) andalso
           not (SmtResource.exists_dag (Term.aconv tm) other)
        then add tm else ()
      fun note unit tm =
        case inspect tm of
          SOME arg => add arg
        | NONE =>
            if not unit andalso boolSyntax.is_eq tm then
              let val (l,r) = boolSyntax.dest_eq tm
              in compared (l,r); compared (r,l) end
            else if boolSyntax.is_neg tm andalso
                    boolSyntax.is_eq (boolSyntax.dest_neg tm) then
              let val (l,r) = boolSyntax.dest_eq (boolSyntax.dest_neg tm)
              in
                if finite (Term.type_of l) then
                  (if Term.is_var l then add l else ();
                   if Term.is_var r then add r else ())
                else ()
              end
            else ()
      fun walk tm =
        if not (SmtPointerTable.mark seen tm) then ()
        else descend false tm
      and descend unit tm =
          (note unit tm;
           if Term.is_comb tm then
             (walk (Term.rator tm); walk (Term.rand tm))
           else if Term.is_abs tm then walk (Term.body tm)
           else ())
      val _ = List.app (descend true) facts
    in List.rev (!found) end

  fun exhaustiveness_on (thms,inspectors) fallback t =
    let
      val _ = admit t
      val inspect = inspected inspectors
      val finite = finite_types ()
      val branch_conv = branch_conversion t thms
      val closure_conv = simplification numLib.std_ss thms
      fun search ss =
        let
          fun pick state facts = first_split (inspection inspect finite
            state facts)
          fun leaf facts =
            let val derived = close_facts closure_conv inspect facts
                val rules = List.filter (not o datatype_equation o Thm.concl)
                  (derived @ facts)
                val _ = not (null rules) orelse unsupported t
                val assumptions = List.map Thm.concl rules
                val result = Tactical.TAC_PROOF ((assumptions,boolSyntax.F),
                  Tactical.THEN (bossLib.FULL_SIMP_TAC ss thms,
                    Tactical.NO_TAC))
            in List.foldl (fn (th,proof) => Drule.PROVE_HYP th proof)
                 result rules
            end
        in refute (simplification ss thms)
             (split_search branch_conv pick leaf) t end
    in
      if fallback then with_exported_rewrites search
      else search numLib.std_ss
    end

  fun exhaustiveness_with_fallback fallback t =
    exhaustiveness_on (inspection_rewrites (fn () => datatype_rewrite_thms t) t)
      fallback t

  fun exhaustiveness_prove t = exhaustiveness_with_fallback true t

  fun metis_datatype_rung rewrites t budget =
    let
      val thms = rewrites ()
      fun run target = SmtResource.metis_rung
        (profile "datatype(metis)" (metisLib.METIS_PROVE thms)) target budget
      fun compact () =
        case named_datatype_operands t of
          SOME (goal,restore) =>
            if SmtResource.metis_admits goal then
              Option.map (Thm.INST restore) (run goal)
            else NONE
        | NONE => NONE
    in
      if null thms then unsupported t
      else if budget = SmtResource.Unbudgeted orelse SmtResource.metis_admits t
      then run t
      else
        (* Naming hides the defining equations of the operands. A proof of
           the abstracted goal restores to [t], but a decline leaves [t]
           to the unrestricted pass. *)
        case compact () handle Feedback.HOL_ERR _ => NONE
                             | Conv.UNCHANGED => NONE of
          SOME theorem => SOME theorem
        | NONE =>
            (if SmtResource.in_replay_step () then ()
             else SmtResource.budget_breached ();
             NONE)
    end

  fun datatype_fragment_admits t =
    Library.exists_shared_subterm (datatype_owned_type o Term.type_of) t

  fun require_datatype_fragment t =
    if datatype_fragment_admits t then ()
    else unsupported t

  (* Syntax only: never match an unchecked exported pattern. Constructor
     cycles need size reasoning, not a second generic simp/split search.
     Defer (do not discard) exported rewrites: users may export constructor
     equations too. The direct simp/exhaustiveness APIs keep their fallback. *)
  fun constructor_only t =
    let
      fun allowed tm =
        if Term.is_comb tm then
          (* The traversal will also check any application in operator
             position, so this test need not strip the whole spine. *)
          let val operator = Term.rator tm
          in Term.is_comb operator orelse Term.is_const operator end
        else if not (Term.is_const tm) then true
        else
          let
            val {Thy,Name,...} = Term.dest_thy_const tm
            val (_,range) = boolSyntax.strip_fun (Term.type_of tm)
          in
            (Thy = "min" andalso Name = "=") orelse
            (Thy = "bool" andalso List.exists (fn name => Name = name)
              ["~","/\\","\\/","==>","!","?","T","F"]) orelse
            (has_constructors range andalso
             List.exists (Term.same_const tm) (constructors_of range))
          end
    in not (Library.exists_shared_subterm (not o allowed) t) end

  (* A lemma about a compound case scrutinee, such as
     [x = SOME (THE x) \/ ~IS_SOME x] or record eta for a large conditional
     [x], holds for every value of [x]: split each outermost such scrutinee
     as a fresh variable, then instantiate back.  Smallest-first splitting
     of [x]'s inner scrutinees multiplies the branches. *)
  fun generalized_exhaustiveness fallback t =
    let
      val goal_vars = Term.free_vars t
      fun is_goal_var variable = List.exists (Term.aconv variable) goal_vars
      fun scrutinee tm =
        Option.map (fn (_, x, _) => x) (Lib.total TypeBase.dest_case tm)
      fun candidate x =
        not (Term.is_var x) andalso not (constructor_headed x) andalso
        has_constructors (Term.type_of x) andalso
        List.all is_goal_var (Term.free_vars x)
      val compound =
        List.filter candidate
          (List.mapPartial scrutinee (shared_subterms Term.is_comb t))
      fun inside x y = not (Term.aconv x y) andalso HolKernel.free_in x y
      val outermost = Lib.op_mk_set Term.aconv (List.filter
        (fn x => not (List.exists (inside x) compound)) compound)
      val _ = not (List.null outermost) orelse unsupported t
      val vars = List.map (Term.genvar o Term.type_of) outermost
      val general = Term.subst
        (ListPair.map (fn (x, v) => {redex = x, residue = v})
          (outermost, vars)) t
      val theorem = Thm.INST
        (ListPair.map (fn (v, x) => {redex = v, residue = x})
          (vars, outermost))
        (exhaustiveness_with_fallback fallback general)
    in
      if Term.aconv (Thm.concl theorem) t then theorem else unsupported t
    end
  (* A constructor with datatype fields in a refutation clause can be read
     by size arithmetic before contextual simp substitutes those fields. *)
  fun has_constructor_premise t =
    let
      val positive = SmtReplayCanon.new_pointer_table ()
      val negative = SmtReplayCanon.new_pointer_table ()
      fun has_fields tm = constructor_headed tm andalso
        List.exists (datatype_owned_type o Term.type_of)
          (#2 (boolSyntax.strip_comb tm))
      fun visit holds tm =
        SmtPointerTable.mark (if holds then positive else negative) tm andalso
        (if boolSyntax.is_neg tm then visit (not holds) (boolSyntax.dest_neg tm)
         else if holds andalso boolSyntax.is_conj tm then
           let val (l,r) = boolSyntax.dest_conj tm
           in visit true l orelse visit true r end
         else if not holds andalso boolSyntax.is_disj tm then
           let val (l,r) = boolSyntax.dest_disj tm
           in visit false l orelse visit false r end
         else if not holds andalso boolSyntax.is_imp_only tm then
           let val (l,r) = boolSyntax.dest_imp_only tm
           in visit true l orelse visit false r end
         else if holds andalso datatype_equation tm then
           let val (l,r) = boolSyntax.dest_eq tm
           in has_fields l orelse has_fields r end
         else false)
    in visit false t end

  datatype metis_mode = NoMetis | RetryMetis | DeferMetis of metis_retry

  fun defer_datatype_metis remember run SmtResource.Budgeted =
        (case run SmtResource.Budgeted of
           SOME theorem => SOME theorem
         | NONE => (remember (fn () => run SmtResource.Unbudgeted); NONE))
    | defer_datatype_metis _ _ SmtResource.Unbudgeted = NONE

  (* METIS comes last: a rewrite or a size argument that proves the target
     is far cheaper than a failed search.  [further] rungs run before it. *)
  fun direct_datatype_prove further metis_mode t =
    let val _ = admit t
        val _ = profile "datatype(fragment-precondition)"
          require_datatype_fragment t
        val immediate = not (constructor_only t)
        (* These rungs start from the same term. Reuse its checked rewrite
           facts after a successful collection and retry failed collections. *)
        val collected = Susp.delay (fn () => datatype_rewrite_thms t)
        fun rewrites () = Susp.force collected
        fun simplify fallback = profile "datatype(simp)"
          (datatype_simp_with_rewrites rewrites fallback) t
        val inspection = Susp.delay (fn () => inspection_rewrites rewrites t)
        fun exhaust () = profile "datatype(exhaustiveness)"
          (exhaustiveness_on (Susp.force inspection) true) t
        val inspect_first = Susp.delay (fn () =>
          immediate andalso
          let val (_,inspectors) = Susp.force inspection in
            Library.exists_shared_subterm
              (Option.isSome o inspected inspectors) t
          end)
        fun first () = simplify immediate handle error as Feedback.HOL_ERR _ =>
          if Susp.force inspect_first then exhaust () else raise error
        fun later () =
          if Susp.force inspect_first then unsupported t
          else if immediate then exhaust ()
          else simplify true handle Feedback.HOL_ERR _ => exhaust ()
        fun rung prove = SmtResource.budget_rung prove
        fun metis budget = metis_datatype_rung rewrites t budget
        val search = case metis_mode of
            NoMetis => []
          | RetryMetis => [metis]
          | DeferMetis remember => [defer_datatype_metis remember metis]
        val simplify = rung first
        val size = rung (fn () => profile "datatype(acyclicity)"
          (acyclicity_with_rewrites rewrites) t)
        val (head,next) = if has_constructor_premise t then (size,simplify)
                         else (simplify,size)
    in
      SmtResource.budget_ladder head
        (next :: rung later ::
         List.map (fn prove => rung (fn () => prove t)) further @ search)
      handle Feedback.HOL_ERR _ => unsupported t
    end
  fun datatype_prove t = direct_datatype_prove [] RetryMetis t
  (* Z3's datatype th-lemmas only: also generalize the lemma's outermost
     compound case scrutinees. *)
  fun datatype_prove_generalizing mode t =
    direct_datatype_prove
      [profile "datatype(generalized)" (generalized_exhaustiveness true)] mode t
  (* Rewrite replay meets many targets no datatype procedure proves; a
     METIS search on each of them spends its whole limit, and a later rewrite
     rung proves the target instead. *)
  fun datatype_prove_without_metis t =
    direct_datatype_prove [] NoMetis t

  in
    {prove=protect datatype_prove,
     prove_without_metis=protect datatype_prove_without_metis,
     generalizing_with_retry=fn remember =>
       protect (datatype_prove_generalizing (DeferMetis remember)),
     exhaustiveness=protect exhaustiveness_prove,
     acyclicity=protect acyclicity_prove,
     rewrites=protect datatype_rewrite_thms,
     with_simpset=fn prove => protect (fn () =>
       with_exported_rewrites prove) ()}
  end

  (* Existing clients do not opt into prospective rewrite admission. *)
  fun checked_procedures_using source_ss local_conversion
      split_conversions check =
    checked_procedures_using_preflight source_ss local_conversion
      split_conversions NONE NONE check

  fun checked_procedures check =
    checked_procedures_using bossLib.srw_ss (fn _ => raise Conv.UNCHANGED)
      false check

  (* Replay-local clients can retain their own pure rewrite sources while
     sharing checked redex/condition/result admission and list conversions.
     No update is made to the ambient simpset or TypeBase. *)
  fun with_checked_rewrites_using check source_ss conversion prove =
    #with_simpset
      (checked_procedures_using source_ss conversion true check) prove

  fun with_checked_rewrites_checkpoint checkpoint check source_ss
      conversion prove =
    #with_simpset
      (checked_procedures_using_preflight source_ss conversion true
        NONE (SOME checkpoint) check) prove

  (* The callback receives the protected admission continuation, the
     canonical SPEC_ALL theorem, and the redex. Use admit for terminal
     admission failures; raise HOL_ERR directly to try the next rule. *)
  fun with_checked_rewrites_preflight check source_ss preflight prove =
    #with_simpset
      (checked_procedures_using_preflight source_ss
        (fn _ => raise Conv.UNCHANGED) true (SOME preflight) NONE check) prove

  fun default_admission () = SmtReplayArithmetic.new_shared_term_check
    SmtResource.max_bv_replay_term_nodes
  fun datatype_prove_with_admission admit t =
    #prove (checked_procedures admit) t
  fun acyclicity_prove_with_admission admit t =
    #acyclicity (checked_procedures admit) t
  fun datatype_prove_without_metis_with_admission admit t =
    #prove_without_metis (checked_procedures admit) t
  (* Only the owner constructing the default check receives this prover.
     Caller-supplied admission continues to use the ordinary checked API.
     Retrying uses the same check for the named exhaustion proof; kernel
     INST restores the original source operands. *)
  fun native_datatype_services () =
    let
      val admit = default_admission ()
      fun prove remember t =
        let
          fun retry () =
            (case named_datatype_operands t of
               NONE => NONE
             | SOME (goal,restore) =>
                 SOME (Thm.INST restore (profile "datatype(source-split)"
                   (#exhaustiveness (checked_procedures admit)) goal)))
            handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
        in
          SmtReplayArithmetic.with_native_source_limit admit [t]
            (fn check =>
              #generalizing_with_retry (checked_procedures check) remember t)
            retry
        end
    in {admit=admit,prove=prove} end

  fun datatype_rewrite_thms_with_admission admit t =
    #rewrites (checked_procedures admit) t

  (* The result of normalizing both sides of an equation with the datatype
     rewrites of the whole equation: no admitted datatype facts for the
     equation's types, no side has a datatype redex, or the two checked
     side normalizations. *)
  datatype normalization =
    NoRewrites | NoRedex | Normalized of Thm.thm * Thm.thm

  (* [t] is an equation [l = r].  The caller admits [t]; this function does
     not.  Admission and resource errors propagate unchanged, except that a
     datatype fact over the size limit is dropped (so a tight limit can give
     [NoRewrites]).  With facts, [NoRedex] is returned when neither side is
     changed by one pass of them.  A side the checked traversal leaves
     unchanged is [REFL]. *)
  fun normalize_equation_with_admission admit t =
    let
      val (l, r) = boolSyntax.dest_eq t
      val thms = datatype_rewrite_thms_with_admission admit t
      fun reducible side =
        not (Term.aconv side (boolSyntax.rhs (Thm.concl
          (Conv.QCONV (Rewrite.PURE_ONCE_REWRITE_CONV thms) side))))
      fun normalize side =
        with_checked_rewrites_using admit
          (fn () => simpLib.++ (bossLib.srw_ss (), simpLib.rewrites thms))
          (fn _ => raise Conv.UNCHANGED)
          (fn ss => simpLib.SIMP_CONV ss [] side)
        handle Conv.UNCHANGED => Thm.REFL side
    in
      if List.null thms then NoRewrites
      else if not (reducible l orelse reducible r) then NoRedex
      else
        let
          val l_thm = normalize l
          val r_thm = normalize r
        in Normalized (l_thm, r_thm) end
    end

end
