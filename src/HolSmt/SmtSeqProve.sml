(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-neutral checked replay support for genuine SMT-LIB Seq lemmas. *)

structure SmtSeqProve :> SmtSeqProve =
struct

  val ERR = Feedback.mk_HOL_ERR "SmtSeqProve"

  (* Use the same terminal carrier as the bounded graph adapter, so its
     private callback envelope is removed before outer consumer restoration. *)
  val with_admission_errors = SmtReplayArithmetic.with_admission_errors

  fun is_smtstr_value tm =
    Term.is_comb tm andalso
    let val (head, _) = Term.dest_comb tm in
        Term.is_const head andalso
        let val {Thy, Name, ...} = Term.dest_thy_const head
        in
          Thy = "smtstring" andalso (Name = "SmtStr" orelse Name = "str_inj")
        end
    end

  fun list_element_type tm =
    Lib.total listSyntax.dest_list_type (Term.type_of tm)

  (* String remains on SmtStringProve's carrier.  A list type alone is not
     Seq provenance: ArrayEx lowering can contain list-typed implementation
     artefacts.  Require a sequence operation as well. *)
  val extension_heads =
    ["smt_seq_mapi", "smt_seq_foldli", "smt_seq_last_indexof",
     "smt_seq_to_re", "smt_seq_in_re", "smt_seq_replace_re",
     "smt_seq_replace_re_all", "smt_seq_z3_replace_all"]

  fun is_sequence_head tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm in
      (Thy = "list" andalso List.exists (Lib.equal Name)
        ["APPEND", "LENGTH", "CONS", "NIL", "TAKE", "DROP", "EL",
         "MAP", "FOLDL", "REVERSE", "isPREFIX", "LUPDATE", "LLEX"])
      orelse (Thy = "rich_list" andalso
        List.exists (Lib.equal Name) ["IS_SUBLIST", "IS_SUFFIX"])
      orelse (Thy = "HolSmt" andalso
        List.exists (Lib.equal Name)
          (["smt_seq_nth", "smt_seq_extract", "smt_seq_at",
            "smt_seq_indexof", "smt_seq_replace", "smt_seq_replace_all",
            "smt_seq_update"] @
           extension_heads))
    end

  (* A literal v2w list is a word constructor. Traverse the bit
     expressions, where a genuine sequence operation may still occur. *)
  fun has_seq_type target =
    let
      fun ordinary depth = SmtResource.term_children_under (depth > 0)
      fun children depth term =
        if is_smtstr_value term then []
        else if bitstringSyntax.is_v2w term then
          (case Lib.total (listSyntax.dest_list o Lib.fst o
                            bitstringSyntax.dest_v2w) term of
             SOME (bits, _) => bits
           | NONE => ordinary depth term)
        else ordinary depth term
    in
      SmtResource.contains_with_children children is_sequence_head target
    end

  val with_metis_limit = SmtResource.with_metis_limit

  val list_rewrites = [
    listTheory.APPEND,
    listTheory.APPEND_ASSOC,
    listTheory.APPEND_11,
    listTheory.APPEND_eq_NIL,
    listTheory.CONS_11,
    listTheory.LENGTH_APPEND,
    integerTheory.INT_OF_NUM_ADD,
    listTheory.LENGTH_EQ_0,
    listTheory.LENGTH_EQ_1,
    listTheory.NOT_CONS_NIL,
    listTheory.EL,
    listTheory.MAP_APPEND,
    rich_listTheory.FOLDL_APPEND,
    integerTheory.INT_ADD_COMM,
    HolSmtTheory.smt_seq_nth_def,
    HolSmtTheory.smt_seq_extract_def,
    HolSmtTheory.smt_seq_at_def
  ]

  val seq_ss = simpLib.++ (bossLib.srw_ss(), intSimps.INT_RWTS_ss)

  val seq_rules = SmtSharedSimp.rules
    (simpLib.++ (seq_ss, simpLib.rewrites list_rewrites))

  fun named thy names tm =
    Term.is_const tm andalso
    let val {Thy, Name, ...} = Term.dest_thy_const tm
    in Thy = thy andalso List.exists (Lib.equal Name) names end

  (* Use the sequence regex equations explicitly. The arithmetic and list
     operations in their right-hand sides use the existing evaluator. *)
  val regex_compset = computeLib.add_thms
    [HolSmtTheory.smt_seq_to_re_def,
     HolSmtTheory.smt_seq_in_re_def,
     HolSmtTheory.smt_seq_find_re_def,
     HolSmtTheory.smt_seq_re_prefix_compute,
     HolSmtTheory.smt_seq_replace_re_def,
     HolSmtTheory.smt_seq_replace_re_all_def,
     HolSmtTheory.smt_seq_replace_re_all_aux_compute]
    (computeLib.copy (computeLib.the_compset ()))

  fun closed_extension_conv evaluate heads arity is_value t =
    let
      val (head, args) = boolSyntax.strip_comb t
      val limit = SmtResource.max_bitblast_term_nodes
      val _ =
        if named "HolSmt" heads head andalso List.length args = arity andalso
           SmtResource.term_nodes_up_to limit t <= limit andalso
           List.null (Term.free_vars t)
        then () else raise Conv.UNCHANGED
      val evaluation =
        SmtResource.try_resource_step_time "Sequence" "closed-seq-extension"
          evaluate t
    in
      case evaluation of
        SOME theorem =>
          if is_value (boolSyntax.rhs (Thm.concl theorem)) then theorem
          else raise Conv.UNCHANGED
      | NONE => raise Conv.UNCHANGED
    end
    handle Fail _ => raise Conv.UNCHANGED

  fun ground_regex_replace_conv t =
    let
      val evaluation =
        closed_extension_conv (computeLib.CBV_CONV regex_compset)
          ["smt_seq_replace_re", "smt_seq_replace_re_all"]
          3 listSyntax.is_list t
      val value = boolSyntax.rhs (Thm.concl evaluation)
      val (elements, element_ty) = listSyntax.dest_list value
      fun units [] = listSyntax.mk_nil element_ty
        | units [x] = listSyntax.mk_list ([x], element_ty)
        | units (x :: xs) =
            listSyntax.mk_append (listSyntax.mk_list ([x], element_ty),
              units xs)
      val native = units elements
    in
      (* The Z3 printer spells a multi-element literal as a concatenation.
         Keep the proof parser's matching list expression at the boundary. *)
      if Term.aconv native value then evaluation
      else Thm.TRANS evaluation (Thm.SYM
        (simpLib.SIMP_CONV pureSimps.pure_ss [listTheory.APPEND] native))
    end

  (* SAT on an arbitrary HOL-to-SMT abstraction is not evidence that the
     original query has a model. Here every input operation has the same
     total semantics on its concrete literal operands. *)
  fun ground_seq_regex_satisfiable (assumptions, goal) =
    let
      val query = boolSyntax.list_mk_conj
        (assumptions @ [boolSyntax.mk_neg goal])
      val limit = SmtResource.max_bitblast_term_nodes
      val replacement = ref false

      fun scalar_type ty =
        ty = Type.bool orelse ty = intSyntax.int_ty orelse
        wordsSyntax.is_word_type ty

      fun truth_value tm =
        Term.aconv tm boolSyntax.T orelse Term.aconv tm boolSyntax.F

      fun scalar tm =
        truth_value tm orelse intSyntax.is_int_literal tm orelse
        wordsSyntax.is_word_literal tm

      fun sequence tm =
        let val (head, args) = boolSyntax.strip_comb tm in
          Option.getOpt (Option.map scalar_type (list_element_type tm),
                         false) andalso
          (case args of
             [] => named "list" ["NIL"] head
           | [x, xs] =>
               (named "list" ["CONS"] head andalso
                scalar x andalso sequence xs) orelse
               (named "list" ["APPEND"] head andalso
                sequence x andalso sequence xs)
           | [xs, regex, ys] =>
               named "HolSmt" ["smt_seq_replace_re",
                 "smt_seq_replace_re_all"] head andalso
               (replacement := true; sequence xs andalso language regex
                andalso sequence ys)
           | _ => false)
        end
      and language tm =
        case boolSyntax.strip_comb tm of
          (head, [xs]) =>
            named "HolSmt" ["smt_seq_to_re"] head andalso sequence xs
        | _ => false

      fun boolean tm =
        case Lib.snd (boolSyntax.strip_comb tm) of
          [] => truth_value tm
        | [a] => boolSyntax.is_neg tm andalso boolean a
        | [a, b] =>
            if boolSyntax.is_eq tm then
              (scalar a andalso scalar b) orelse
              (sequence a andalso sequence b) orelse
              (boolean a andalso boolean b)
            else (boolSyntax.is_conj tm orelse boolSyntax.is_disj tm orelse
                  boolSyntax.is_imp tm) andalso boolean a andalso boolean b
        | _ => false
    in
      if SmtResource.term_nodes_up_to limit query > limit orelse
         not (boolean query andalso !replacement)
      then NONE
      else
        case SmtResource.try_resource_step_time "Sequence"
          "ground-seq-regex-sat" (computeLib.CBV_CONV regex_compset) query of
          SOME equation =>
            if Term.aconv (boolSyntax.rhs (Thm.concl equation)) boolSyntax.T
            then
              let
                val witness = Drule.EQT_ELIM equation
                val () = Library.check_oracle_tags "HolSmtLib"
                  "ground Seq regex satisfiability" witness
              in
                if List.null (Thm.hyp witness) then SOME witness else NONE
              end
            else NONE
        | NONE => NONE
    end

  val ground_last_indexof_conv =
    closed_extension_conv bossLib.EVAL ["smt_seq_last_indexof"]
      2 intSyntax.is_int_literal

  val mentions = SmtResource.contains

  fun is_length tm = named "list" ["LENGTH"] tm
  (* Either of the two, in one scan of a term. *)
  fun is_append_or_length tm = named "list" ["APPEND","LENGTH"] tm
  fun is_cons_or_nil tm = named "list" ["CONS", "NIL"] tm
  fun is_access tm =
    named "HolSmt" ["smt_seq_nth", "smt_seq_extract", "smt_seq_at"] tm
    orelse named "list" ["TAKE", "DROP", "EL"] tm

  (* Z3's native Seq certificate uses its internal `seq.eq` and `seq.tail`
     witnesses for the head/tail list fact.  The parser reconstructs them as
     equality and DROP, so one generic theorem handles all element types. *)
  val head_tail_thm = HolSmtTheory.smt_seq_head_tail
  val nth_of_unit_thm = HolSmtTheory.smt_seq_unit_el0
  val nth_unit_thm = HolSmtTheory.smt_seq_nth_unit
  val nth_boundary_thm = HolSmtTheory.smt_seq_nth_boundary
  (* smt_seq_nth s i, the shape nth_boundary_thm is instantiated at *)
  val nth_pattern = boolSyntax.lhs (Thm.concl nth_boundary_thm)
  (* A singleton-for-singleton replacement is a map, independently of
     element values.  This checked shape law avoids repeated suffix/fuel
     discovery on wide concrete sequences. *)
  val replacement_unit_thm = HolSmtTheory.smt_seq_replace_all_unit

  (* The continuation belongs to the current compact replay invocation.
     Hide its exceptions from tactic/search filtering, restoring the exact
     primary exception only after all local alternatives have unwound. *)
  val scalar_compset =
    let
      val local_set = computeLib.copy (computeLib.the_compset ())
      fun remove (((name,thy),_),set) =
        if thy="HolSmt" andalso String.isPrefix "smt_seq_" name then
          computeLib.scrub_const set
            (Term.prim_mk_const {Thy=thy,Name=name})
        else set
      (* Also stop Seq operations introduced by a scalar definition, not
         just operations visible in the original scalar operand. Never
         mutate the ordinary computation set. *)
    in List.foldl remove local_set (computeLib.listItems local_set) end

  val scalar_rewrite_rules = Redblackmap.fromList
    (Portable.pair_compare (String.compare,String.compare))
    (List.map (fn (key,actions) => (key,List.concat (List.map
      (fn clauses.RRules ths => ths | clauses.Conversion _ => []) actions)))
      (computeLib.listItems scalar_compset))

  fun checked_procedures check =
  let
    exception AdmissionFailure of exn
    val interrupted = ref (NONE : exn option)
    val computing_scalars = ref false
    val matching_lists = ref true
    val checkpoint = ref (NONE : (unit -> unit) option)
    fun try_step_time work =
      let
        val budget = SmtResource.max_step_time_for "Sequence"
        fun run check =
          let
            val previous = !checkpoint
            fun restore () = checkpoint := previous
            fun prove () = (checkpoint := SOME check; work ())
          in Portable.finally restore prove () end
      in
        SmtResource.try_step_clock_checking budget run
      end
    fun with_step_time label work =
      case try_step_time work of
        SOME theorem => theorem
      | NONE => SmtResource.raise_step_time_limit "Sequence" label
          (SmtResource.max_step_time_for "Sequence")
    fun admit tm = check tm handle primary => raise AdmissionFailure primary
    fun protect f x = f x handle AdmissionFailure primary =>
      SmtReplayArithmetic.propagate_admission_error primary
    fun theorem th =
      (admit (Thm.concl th);List.app admit (Thm.hyp th);th)
    fun admit_conversion th =
      let
        val (left, right) = boolSyntax.dest_eq (Thm.concl th)
        val _ = List.app admit (left :: right :: Thm.hyp th)
      in th end
    fun checked_tactic tactic (assumptions,goal) =
      (List.app admit (goal::assumptions);tactic (assumptions,goal))
    (* The ordinary simplifier cannot match SUC fuel against a literal
       numeral. Open JUST that numeral at the auxiliary replacement head;
       never recursively evaluate a realized sequence with CBV_CONV. *)
    fun replacement_step tm =
      let
        val (head,args) = boolSyntax.strip_comb tm
        val _ = if named "HolSmt" ["smt_seq_replace_all_aux"] head andalso
            length args = 4 andalso numSyntax.is_numeral (hd args) andalso
            not (Term.aconv (hd args) numSyntax.zero_tm)
          then () else raise Conv.UNCHANGED
        val clause = List.nth
          (Drule.CONJUNCTS HolSmtTheory.smt_seq_replace_all_aux_def,
           if listSyntax.is_nil (List.nth (args,1)) then 1 else 2)
        val _ = admit tm
        val _ = ignore (theorem clause)
        val unfold = Conv.RATOR_CONV (Conv.RATOR_CONV
          (Conv.RATOR_CONV (Conv.RAND_CONV numLib.num_CONV))) tm
        val _ = ignore (theorem unfold)
        val exposed = boolSyntax.rhs (Thm.concl unfold)
        val _ = admit exposed
        val step = theorem (Conv.REWR_CONV clause exposed)
      in theorem (Thm.TRANS unfold step) end
    (* List cancellation is a local shape law, not a reason to normalize
       a whole element DAG. Retain every explicit list constructor and one
       typed occurrence name per opaque element/list segment. Successful
       discovery precedes the single checked INST; Traverse sees only its
       admitted sides afterwards, never matches the realized theorem. *)
    val list_procedures = SmtDatatypeListConv.procedures admit
    fun list_step tm =
      let
        val _ = if !matching_lists then () else raise Conv.UNCHANGED
        val equality = boolSyntax.is_eq tm
        val sides = if equality then
            let val (l,r) = boolSyntax.dest_eq tm
                val _ = if Lib.can listSyntax.dest_list_type (Term.type_of l)
                  then () else raise Conv.UNCHANGED
            in [l,r] end
          else if listSyntax.is_append tm orelse listSyntax.is_snoc tm then
            [tm] else raise Conv.UNCHANGED
        val _ = admit tm
        val bindings = ref (Redblackmap.mkDict Term.compare)
        fun atom term =
          case Redblackmap.peek (!bindings,term) of SOME hole => hole
          | NONE =>
              let val hole = Term.genvar (Term.type_of term)
              in bindings := Redblackmap.insert (!bindings,term,hole);
                 hole end
        fun spine term =
          let val (head,args) = boolSyntax.strip_comb term
          in if named "list" ["APPEND","CONS","SNOC","REVERSE"] head
               andalso not (null args) then
               Term.list_mk_comb (head,List.map (fn arg =>
                 if Type.compare (Term.type_of arg,Term.type_of term)=EQUAL
                 then spine arg else atom arg) args)
             else if listSyntax.is_nil term then term else atom term
          end
        val schema = case List.map spine sides of
            [l,r] => boolSyntax.mk_eq (l,r)
          | [term] => term | _ => raise Conv.UNCHANGED
        val _ = admit schema
        val result = if equality then
            (#closed_equality list_procedures schema
              handle Conv.UNCHANGED => #equality list_procedures schema
                | Feedback.HOL_ERR _ => #equality list_procedures schema)
          else #normalise list_procedures schema
        val _ = if Term.aconv (boolSyntax.lhs (Thm.concl result))
            (boolSyntax.rhs (Thm.concl result)) then raise Conv.UNCHANGED
          else ()
        val _ = if SmtResource.contains Term.is_abs (Thm.concl result)
          then raise Conv.UNCHANGED else ()
        val substitution = List.map (fn (actual,hole) =>
          {redex=hole,residue=actual}) (Redblackmap.listItems (!bindings))
        val result = Thm.INST substitution result
        val (left,right) = boolSyntax.dest_eq (Thm.concl result)
        val _ = List.app admit (left::right::Thm.hyp result)
      in result end
    (* Preserve the old closed element computation (including word/user
       computations), but never pass the surrounding sequence to CBV. The
       sequence spine, recursive fuel and list relationships stay with the
       checked constructor driver above. This is invocation-local policy. *)
    fun scalar_literal tm = numSyntax.is_numeral tm orelse
      intSyntax.is_int_literal tm orelse realSyntax.is_real_literal tm orelse
      wordsSyntax.is_word_literal tm
    fun scalar_operand tm =
      let
        val (head,_) = boolSyntax.strip_comb tm
        (* Compute scalar elements in every rung, not only replacement.
           A scalar computation may consume a list (word_from_bin_list is
           one example). Its admitted operand is not the enclosing sequence
           obligation. Leave list spines, accessors and Boolean structure
           with the checked constructor/rewrite driver. *)
        val _ = if Term.is_comb tm andalso
            not (scalar_literal tm) andalso
            not (Lib.can Type.dom_rng (Term.type_of tm)) andalso
            not (Lib.can listSyntax.dest_list_type (Term.type_of tm)) andalso
            not (named "min" ["=","==>"] head) andalso
            not (named "list" ["LENGTH","EL","HD","LAST","NULL",
              "isPREFIX","FOLDL","FOLDR"] head) andalso
            not (named "rich_list" ["IS_SUBLIST","IS_SUFFIX"] head) andalso
            not (named "HolSmt" ["smt_seq_nth","smt_seq_indexof"] head)
            andalso not (named "bool" ["=","COND","/\\","\\/",
              "==>","~","!","?"] head)
          then () else raise Conv.UNCHANGED
        val _ = if null (Term.free_vars tm) then ()
          else raise Conv.UNCHANGED
        (* A scalar wrapper must not smuggle a recursive Seq computation
           into CBV. Traverse first reduces those children with the checked
           constructor driver. Literal list arguments remain supported. *)
        fun sequence_computation node =
          Term.is_const node andalso
          let val {Thy,Name,...} = Term.dest_thy_const node
          in (Thy="HolSmt" andalso String.isPrefix "smt_seq_" Name) orelse
             (Thy="list" andalso List.exists (Lib.equal Name)
               ["APPEND","LENGTH","TAKE","DROP","EL","MAP","FOLDL",
                "FOLDR","REVERSE","isPREFIX","LUPDATE","HD","LAST",
                "NULL","SNOC"]) orelse
             (Thy="rich_list" andalso List.exists (Lib.equal Name)
               ["IS_SUBLIST","IS_SUFFIX"])
          end
      in if mentions sequence_computation tm then
          raise Conv.UNCHANGED else () end
    fun scalar_step tm =
      let
        val _ = if !computing_scalars then () else raise Conv.UNCHANGED
        val _ = scalar_operand tm
        val _ = admit tm
        val result = Conv.CHANGED_CONV
          (computeLib.CBV_CONV scalar_compset) tm
        val (left,right) = boolSyntax.dest_eq (Thm.concl result)
        val _ = List.app admit (left::right::Thm.hyp result)
      in result end
    (* Optional shape discovery must also compose with small controllers
       (e.g. LENGTH (TAKE (I 0) xs)). Use rewrite equations only: arbitrary
       computation conversions could expand EXP in one opaque native call.
       Every beta/rewrite substitution is prospectively bounded. Exhaustion
       is a private probe miss, never an admission/Work callback failure. *)
    fun bounded_scalar () =
      let
        exception Miss
        exception Exhausted
        val remaining = ref 4096
        val allowance = 128
        fun require true = () | require false = raise Miss
        fun attempt f = SOME (f ()) handle Miss => NONE
        fun fits sigma tm =
          let
            (* Stock dest_abs opens its entire body. Establish the raw
               bound without opening any binder before the substitution
               forecast below uses the native view. *)
            val _ = require (Option.isSome
              (SmtReplayImport.bounded_raw_size allowance tm))
            val left = ref allowance
            fun scan sigma tm =
              let val _ = require (!left > 0)
                  val _ = left := !left - 1
              in if Term.is_var tm then
                   (case List.find
                       (fn {redex,...} => Term.aconv redex tm) sigma of
                      NONE => ()
                    | SOME {residue,...} => scan [] residue)
                 else if Term.is_comb tm then
                   let val (f,x) = Term.dest_comb tm
                   in scan sigma f;scan sigma x end
                 else if Term.is_abs tm then
                   scan sigma (#2 (Term.dest_abs tm))
                 else () end
          in (scan sigma tm;true) end handle Miss => false
        fun types_fit types tm =
          let
            fun annotation ty =
              let val left = ref allowance
                  fun scan substitutions ty =
                    (require (!left > 0);left := !left - 1;
                     if Type.is_vartype ty then
                       (case List.find (fn {redex,...} =>
                           Type.compare (redex,ty)=EQUAL) substitutions of
                          NONE => ()
                        | SOME {residue,...} => scan [] residue)
                     else List.app (scan substitutions)
                       (#2 (Type.dest_type ty)))
              in scan types ty end
            fun walk tm =
              (annotation (Term.type_of tm);
               if Term.is_comb tm then
                 let val (f,x) = Term.dest_comb tm in walk f;walk x end
               else if Term.is_abs tm then
                 let val (v,b) = Term.dest_abs tm in walk v;walk b end
               else ())
          in walk tm;true end handle Miss => false
        fun probe tm =
          let
            val local_left = ref 2048
            fun spend () =
              if !remaining = 0 orelse !local_left = 0 then raise Exhausted
              else (remaining := !remaining - 1;
                    local_left := !local_left - 1)
            fun checked th =
              let val (l,r) = boolSyntax.dest_eq (Thm.concl th)
                  val _ = require (fits [] r)
                  val _ = List.app admit (l::r::Thm.hyp th)
                  val _ = require (not (Term.aconv l r))
              in th end
            fun rewrite tm fact =
              let
                val _ = spend ()
                val _ = require (null (Thm.hyp fact) andalso
                  fits [] (Thm.concl fact))
                val _ = admit (Thm.concl fact)
                val fact = Drule.SPEC_ALL fact
                val (l,r) = case Lib.total boolSyntax.dest_eq
                    (Thm.concl fact) of SOME sides => sides
                  | NONE => raise Miss
                val (sigma,types) = Term.match_term l tm
                  handle Feedback.HOL_ERR _ => raise Miss
                val _ = require (types_fit types (Thm.concl fact))
                val typed_rhs = Term.inst types r
                val _ = require (fits sigma typed_rhs)
                val _ = admit typed_rhs
                val result = Thm.INST sigma (Thm.INST_TYPE types fact)
                val left = boolSyntax.lhs (Thm.concl result)
              in checked (Thm.TRANS (Thm.ALPHA tm left) result) end
            fun root tm =
              if Term.is_comb tm andalso Term.is_abs (Term.rator tm) then
                let val (v,body) = Term.dest_abs (Term.rator tm)
                    val _ = require (fits
                      [{redex=v,residue=Term.rand tm}] body)
                in checked (Thm.BETA_CONV tm) end
              else
                let
                  val head = #1 (boolSyntax.strip_comb tm)
                  val _ = require (Term.is_const head)
                  val {Name,Thy,...} = Term.dest_thy_const head
                  val facts = Option.getOpt
                    (Redblackmap.peek (scalar_rewrite_rules,(Name,Thy)),[])
                  fun first [] = raise Miss
                    | first (th::ths) = rewrite tm th
                        handle Miss => first ths
                in first facts end
            fun step tm =
              let val _ = spend ()
                  val _ = require (fits [] tm)
                  val _ = require (not (scalar_literal tm))
                  val _ = admit tm
                  val direct = attempt (fn () => root tm)
                  fun projection th =
                    let val result = boolSyntax.rhs (Thm.concl th)
                    in scalar_literal result orelse
                       Term.aconv result boolSyntax.T orelse
                       Term.aconv result boolSyntax.F orelse
                       List.exists (Term.aconv result)
                         (#2 (boolSyntax.strip_comb tm)) end
                  fun descend () =
                    if Term.is_comb tm then
                      let val (f,x) = Term.dest_comb tm
                      in case attempt (fn () => step f) of
                          SOME th => checked (Thm.MK_COMB (th,Thm.REFL x))
                        | NONE => checked (Thm.MK_COMB (Thm.REFL f,step x))
                      end
                    else raise Miss
              in case direct of SOME th =>
                   if projection th then th
                   else (descend () handle Miss => th)
                 | NONE => descend () end
            fun normalise tm = case attempt (fn () => step tm) of
                NONE => Thm.REFL tm
              | SOME th => Thm.TRANS th
                  (normalise (boolSyntax.rhs (Thm.concl th)))
            val _ = require (fits [] tm)
            val _ = scalar_operand tm handle Conv.UNCHANGED => raise Miss
            val _ = admit tm
          in SOME (checked (normalise tm)) end
          handle Miss => NONE | Exhausted => NONE
      in probe end

    (* Compute bounded scalar occurrences before asking the list matcher to
       compare spines. Otherwise every element rewrite restarts discovery
       on all the remaining unequal list suffixes. Reuse checked equalities
       for shared syntax; never run a recursive CBV/SIMP on the sequence.
       Application transport is kernel congruence, not matching/INST. *)
    fun scalar_occurrences_raw tm =
      Lib.with_flag (computing_scalars,true) (fn tm =>
      let
        val saved = ref (Redblackmap.mkDict Term.compare)
        fun walk term =
          case Redblackmap.peek (!saved,term) of SOME result => result
          | NONE =>
            let
              val literal = scalar_literal term
              val direct = if literal then NONE else SOME (scalar_step term)
                handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
              (* Only explicit sequence constructors are strict here.
                 In particular, LENGTH/TAKE/COND nested in an element must
                 first use their demand-driven constructor laws, not force
                 values that those laws can discard. Partial applications
                 retain the same head while MK_COMB transports each child. *)
              val (head,_) = boolSyntax.strip_comb term
              val strict = named "list"
                  ["CONS","APPEND","SNOC","REVERSE"] head orelse
                named "HolSmt" ["smt_seq_replace_all"] head
              val result = case direct of SOME th => SOME th
                | NONE => if strict andalso Term.is_comb term then
                    let
                      val (f,x) = Term.dest_comb term
                      val left = walk f val right = walk x
                    in case (left,right) of (NONE,NONE) => NONE
                      | _ =>
                        let
                          val th = Thm.MK_COMB
                            (Option.getOpt (left,Thm.REFL f),
                             Option.getOpt (right,Thm.REFL x))
                        in SOME th end
                    end
                  else NONE
              val _ = saved := Redblackmap.insert (!saved,term,result)
            in result end
        (* The batch selector admits only equalities. Do not recurse into
           arbitrary Boolean elements as though their children were strict. *)
        val (l,r) = boolSyntax.dest_eq tm
        val left = walk l val right = walk r
        val result = case (left,right) of (NONE,NONE) => NONE
          | _ => SOME (Thm.MK_COMB
              (Thm.AP_TERM (Term.rator (Term.rator tm))
                (Option.getOpt (left,Thm.REFL l)),
               Option.getOpt (right,Thm.REFL r)))
        (* MK_COMB only transports the checked scalar equalities. It does
           not match, simplify or open binders on its application operands.
           Admit the completed sides ONCE before the next generic operation,
           rather than rescan every growing list suffix along the way. *)
        val _ = Option.app (fn th =>
          let val (l,r) = boolSyntax.dest_eq (Thm.concl th)
          in List.app admit (l::r::Thm.hyp th) end) result
      in result end) tm
    fun local_step tm =
      (replacement_step tm
        handle Conv.UNCHANGED =>
          (list_step tm handle Conv.UNCHANGED => scalar_step tm
            | Feedback.HOL_ERR _ => scalar_step tm)
          | Feedback.HOL_ERR _ =>
          (list_step tm handle Conv.UNCHANGED => scalar_step tm
            | Feedback.HOL_ERR _ => scalar_step tm))
      handle AdmissionFailure primary =>
        (* Traverse discards arbitrary conversion exceptions. Its supported
           interrupt escape must be translated outside that boundary. *)
        (interrupted := SOME primary;raise Portable.Interrupt)
    fun with_rewrites facts prove =
      let
        fun restore () = case !interrupted of NONE => ()
          | SOME primary =>
              (interrupted := NONE;raise AdmissionFailure primary)
        val _ = List.app (fn th => ignore (theorem th)) facts
        val rewrites = case !checkpoint of
          NONE => SmtDatatypeProve.with_checked_rewrites_using admit
        | SOME check =>
            SmtDatatypeProve.with_checked_rewrites_checkpoint check admit
        val result = rewrites
          (fn () => simpLib.++ (seq_ss,simpLib.rewrites facts))
          local_step prove handle primary => (restore ();raise primary)
        val _ = restore ()
      in result end
    fun simplify_raw facts tm =
      (admit tm;with_rewrites facts (fn ss =>
        admit_conversion (simpLib.SIMP_CONV ss [] tm)))

    (* Keep elements opaque while retaining the checked list relationships.
       The caller selects the non-computational or full demanded procedure. *)
    fun length_step safe term =
          let
            val (head,args) = boolSyntax.strip_comb term
            val _ = if is_length head andalso length args=1 then ()
              else raise Conv.UNCHANGED
            val bindings = ref (Redblackmap.mkDict Term.compare)
            fun atom actual = case Redblackmap.peek (!bindings,actual) of
                SOME hole => hole
              | NONE => let val hole = Term.genvar (Term.type_of actual)
                  in bindings := Redblackmap.insert
                       (!bindings,actual,hole);hole end
            (* The speculative pass uses only shape equations and opaque
               scalar computations and large literals. Small literals keep
               index/constructor relationships without duplicating a large
               beta argument. This is optional discovery, not a new input
               limit. Preserve generic application/binder syntax; there is
               no whitelist of controllers or list wrappers. *)
            fun skeleton bound actual =
              if List.exists (fn v => Term.aconv v actual) bound orelse
                  Term.aconv actual boolSyntax.T orelse
                  Term.aconv actual boolSyntax.F orelse
                  (scalar_literal actual andalso Term.term_size actual <= 32)
                then actual
              else if listSyntax.is_nil actual then actual
              else if not (Lib.can listSyntax.dest_list_type
                    (Term.type_of actual)) andalso
                  not (Lib.can Type.dom_rng (Term.type_of actual)) andalso
                  not (List.exists (fn v => Term.free_in v actual) bound)
                then atom actual
              else if listSyntax.is_cons actual then
                let val (h,t) = listSyntax.dest_cons actual
                in listSyntax.mk_cons
                  (skeleton bound h,skeleton bound t) end
              else if Term.is_abs actual then
                let val (v,body) = Term.dest_abs actual
                    val fresh = Term.variant (Term.all_vars term @ bound @
                      List.map #2 (Redblackmap.listItems (!bindings))) v
                    val body = Term.subst [{redex=v,residue=fresh}] body
                in Term.mk_abs (fresh,skeleton (fresh::bound) body) end
              else if Term.is_comb actual then
                let val (f,x) = Term.dest_comb actual
                in Term.mk_comb (skeleton bound f,skeleton bound x) end
              else if Term.is_const actual andalso
                  Lib.can Type.dom_rng (Term.type_of actual) then actual
              else atom actual
            val shapes = ref (Redblackmap.mkDict Term.compare)
            fun shape actual =
              case Redblackmap.peek (!shapes,actual) of SOME result => result
              | NONE =>
                let val result =
                  if listSyntax.is_cons actual then
                    let val (h,t) = listSyntax.dest_cons actual
                    in listSyntax.mk_cons (atom h,shape t) end
                  else if safe then skeleton [] actual
                  else if Term.is_comb actual andalso
                      not (scalar_literal actual) then
                    let val (f,x) = Term.dest_comb actual
                    in Term.mk_comb (shape f,shape x) end
                  else actual
                  val _ = shapes := Redblackmap.insert
                    (!shapes,actual,result)
                in result end
            val schema = Term.mk_comb (head,shape (hd args))
            val _ = admit schema
            val result = Lib.with_flag (computing_scalars,false)
              (simplify_raw list_rewrites) schema
            val _ = if Term.aconv (boolSyntax.lhs (Thm.concl result))
                (boolSyntax.rhs (Thm.concl result))
              then raise Conv.UNCHANGED else ()
            val result = Thm.INST (List.map (fn (actual,hole) =>
              {redex=hole,residue=actual})
              (Redblackmap.listItems (!bindings))) result
            val (l,r) = boolSyntax.dest_eq (Thm.concl result)
            val _ = if Term.aconv l term then () else
              raise ERR "length_step" "shape restoration changed its source"
            val _ = List.app admit (l::r::Thm.hyp result)
          in result end

    (* First expose guard-independent shapes without computing scalars.
       Then normalize demanded controllers on opaque branch/list operands
       before walking anything those controllers may discard. *)
    fun shape_lengths tm =
      let
        (* Prove only a root projection or constant result on opaque
           operands. Never inspect the list discarded by prefix/TAKE/COND. *)
        fun project term =
          let
            val (head,args) = boolSyntax.strip_comb term
            val conditional = named "bool" ["COND"] head andalso
              length args=3
            val indexed = named "list" ["TAKE","DROP"] head andalso
              length args=2
            val _ = if conditional orelse indexed orelse
                named "list" ["isPREFIX"] head orelse
                named "rich_list" ["IS_SUBLIST","IS_SUFFIX"] head
              then () else raise Conv.UNCHANGED
            val bindings = ref (Redblackmap.mkDict Term.compare)
            fun operand actual =
              if listSyntax.is_nil actual orelse scalar_literal actual
                  orelse Term.aconv actual boolSyntax.T orelse
                  Term.aconv actual boolSyntax.F then actual
              else case Redblackmap.peek (!bindings,actual) of
                  SOME hole => hole
                | NONE => let val hole = Term.genvar (Term.type_of actual)
                    in bindings := Redblackmap.insert
                         (!bindings,actual,hole);hole end
            val schema = Term.list_mk_comb (head,List.map operand args)
            val _ = admit schema
            val proof = Lib.with_flag (computing_scalars,false)
              (simplify_raw (listTheory.isPREFIX_THM :: list_rewrites))
              schema
            val result = boolSyntax.rhs (Thm.concl proof)
            val holes = Redblackmap.listItems (!bindings)
            val _ = if Term.aconv result boolSyntax.T orelse
                Term.aconv result boolSyntax.F orelse
                listSyntax.is_nil result orelse scalar_literal result orelse
                List.exists (fn (_,hole) => Term.aconv result hole) holes
              then () else raise Conv.UNCHANGED
            val proof = Thm.INST (List.map (fn (actual,hole) =>
              {redex=hole,residue=actual}) holes) proof
            val (l,r) = boolSyntax.dest_eq (Thm.concl proof)
            val _ = List.app admit (l::r::Thm.hyp proof)
          in proof end
        (* Only non-computational branch shapes are visited eagerly.
           Recheck projection after child transport, before any controller
           or unreachable scalar is handed to the ordinary simplifier. *)
        val safe_saved = ref (Redblackmap.mkDict Term.compare)
        val scalar_probe = bounded_scalar ()
        fun safe_step term =
          project term handle Conv.UNCHANGED =>
          (length_step true term handle Conv.UNCHANGED =>
            case scalar_probe term of SOME th => th
              | NONE => raise Conv.UNCHANGED)
        fun safe_walk term =
          case Redblackmap.peek (!safe_saved,term) of SOME th => th
          | NONE =>
              let
                val direct = SOME (safe_step term)
                  handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
                val result = case direct of SOME th => SOME th
                  | NONE => if Term.is_comb term andalso
                      not (scalar_literal term) then
                      let
                        val (f,x) = Term.dest_comb term
                        val left = safe_walk f
                        val start = Option.map
                          (fn th => Thm.MK_COMB (th,Thm.REFL x)) left
                        (* A newly exposed controller may erase x. Do not
                           even spend the bounded scalar-probe allowance
                           on that unreachable operand. *)
                        val erased = case start of NONE => NONE
                          | SOME th => SOME (Thm.TRANS th
                              (project (boolSyntax.rhs (Thm.concl th))))
                              handle Conv.UNCHANGED => NONE
                                | Feedback.HOL_ERR _ => NONE
                      in case erased of SOME th => SOME th
                        | NONE =>
                          let val right = safe_walk x
                          in case (left,right) of (NONE,NONE) => NONE
                            | _ => SOME (Thm.MK_COMB
                                (Option.getOpt (left,Thm.REFL f),
                                 Option.getOpt (right,Thm.REFL x))) end
                      end
                    else NONE
                val result = case result of NONE => NONE | SOME th =>
                  let val target = boolSyntax.rhs (Thm.concl th)
                      val rest = SOME (safe_step target)
                        handle Conv.UNCHANGED => NONE
                          | Feedback.HOL_ERR _ => NONE
                  in case rest of NONE => SOME th
                    | SOME rest =>
                        let val proof = Thm.TRANS th rest
                        in case safe_walk (boolSyntax.rhs (Thm.concl rest)) of
                            NONE => SOME proof
                          | SOME final => SOME (Thm.TRANS proof final) end
                  end
                val _ = safe_saved := Redblackmap.insert
                  (!safe_saved,term,result)
              in result end
        val saved = ref (Redblackmap.mkDict Term.compare)
        fun discard_step term =
          project term handle Conv.UNCHANGED =>
          let
            val (head,args) = boolSyntax.strip_comb term
            val _ = if (named "bool" ["COND"] head andalso length args=3)
                orelse (named "list" ["TAKE","DROP"] head andalso
                  length args=2) then () else raise Conv.UNCHANGED
            (* This controller is now demanded, after non-forcing branch
               shape discovery and root projection. Use the complete old
               checked procedure, not a finite controller grammar. Never
               descend into the operands it might erase. *)
            val original = hd args
            val _ = admit original
            val guard = simplify_raw list_rewrites original
            val _ = if Term.aconv original
                (boolSyntax.rhs (Thm.concl guard)) then
                raise Conv.UNCHANGED else ()
            val preparation = List.foldl (fn (arg,th) =>
                Thm.MK_COMB (th,Thm.REFL arg))
              (Thm.MK_COMB (Thm.REFL head,guard)) (tl args)
            val prepared = boolSyntax.rhs (Thm.concl preparation)
            val _ = admit prepared
          in Thm.TRANS preparation (project prepared)
               handle Conv.UNCHANGED => preparation end
        fun walk term =
          case Redblackmap.peek (!saved,term) of SOME result => result
          | NONE =>
            let
              fun length () = SOME (length_step false term)
                handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
              val direct = SOME (discard_step term)
                handle Conv.UNCHANGED => length ()
                  | Feedback.HOL_ERR _ => length ()
              val result = case direct of SOME th =>
                    (case walk (boolSyntax.rhs (Thm.concl th)) of
                       NONE => SOME th
                     | SOME rest => SOME (Thm.TRANS th rest))
                | NONE => if Term.is_comb term andalso
                    not (scalar_literal term) then
                    let
                      val (f,x) = Term.dest_comb term
                      val left = walk f
                      val start = Option.map
                        (fn th => Thm.MK_COMB (th,Thm.REFL x)) left
                      val discarded = case start of NONE => NONE
                        | SOME th => SOME (discard_step
                            (boolSyntax.rhs (Thm.concl th)))
                            handle Conv.UNCHANGED => NONE
                              | Feedback.HOL_ERR _ => NONE
                    in case discarded of SOME th =>
                        let val proof = Thm.TRANS (valOf start) th
                            val rest = walk (boolSyntax.rhs (Thm.concl th))
                        in SOME (case rest of NONE => proof
                          | SOME rest => Thm.TRANS proof rest) end
                      | NONE =>
                        let val right = walk x
                        in case (left,right) of (NONE,NONE) => NONE
                          | _ => SOME (Thm.MK_COMB
                              (Option.getOpt (left,Thm.REFL f),
                               Option.getOpt (right,Thm.REFL x))) end
                    end
                  else NONE
              val _ = saved := Redblackmap.insert (!saved,term,result)
            in result end
      in if mentions is_length tm then
           let val preliminary = safe_walk tm
               val target = case preliminary of NONE => tm
                 | SOME th => boolSyntax.rhs (Thm.concl th)
               val _ = admit target
               val result = case (preliminary,walk target) of
                   (NONE,rest) => rest
                 | (shape,NONE) => shape
                 | (SOME shape,SOME rest) => SOME (Thm.TRANS shape rest)
               val _ = Option.app (fn th =>
                 let val (l,r) = boolSyntax.dest_eq (Thm.concl th)
                 in List.app admit (l::r::Thm.hyp th) end) result
           in result end
         else NONE end
    fun after_shapes conversion tm =
      case shape_lengths tm of NONE => conversion tm
      | SOME shape =>
          let val target = boolSyntax.rhs (Thm.concl shape)
              val rest = conversion target
                handle Conv.UNCHANGED => Thm.REFL target
          in Thm.TRANS shape rest end
    fun simplify facts = after_shapes (simplify_raw facts)
    fun scalar_occurrences tm =
      case shape_lengths tm of NONE => scalar_occurrences_raw tm
      | SOME shape =>
          (case scalar_occurrences_raw (boolSyntax.rhs (Thm.concl shape)) of
             NONE => SOME shape
           | SOME scalar => SOME (Thm.TRANS shape scalar))

    (* Bulk scalar computation is safe only for a plain list equality with
       no shared computation to cancel, or a concrete nonempty replacement
       whose pattern/replacement have no computations. Other searches,
       predicates, accessors and conditionals use demand-driven rewriting:
       rewriting a guard can discard an arbitrarily expensive element.
       This is discovery, never proof authority; list_step still proves the
       result after the checked scalar equalities have been transported. *)
    fun scalar_batch_candidate tm =
      if not (boolSyntax.is_eq tm) then false else
      let
        val (l,r) = boolSyntax.dest_eq tm
        fun spine term =
          if Term.is_var term orelse listSyntax.is_nil term then true
          else if listSyntax.is_cons term then
            spine (#2 (listSyntax.dest_cons term))
          else if listSyntax.is_append term then
            let val (a,b) = listSyntax.dest_append term
            in spine a andalso spine b end
          else if listSyntax.is_reverse term then
            spine (listSyntax.dest_reverse term)
          else if listSyntax.is_snoc term then
            spine (#2 (listSyntax.dest_snoc term))
          else false
        fun computations term saved =
          if scalar_literal term then saved
          else if Lib.can scalar_operand term then Redblackset.add (saved,term)
          else if Term.is_comb term then
            let val (f,x) = Term.dest_comb term
            in computations x (computations f saved) end
          else saved
        fun replacement term =
          let
            val (head,args) = boolSyntax.strip_comb term
            val (source,pattern,residue) = case args of [s,p,r] => (s,p,r)
              | _ => raise Conv.UNCHANGED
            val _ = if named "HolSmt" ["smt_seq_replace_all"] head then ()
              else raise Conv.UNCHANGED
            val (elements,_) = listSyntax.dest_list source
            val (wanted,_) = listSyntax.dest_list pattern
            val _ = ignore (listSyntax.dest_list residue)
          in not (null elements) andalso not (null wanted) andalso
             length wanted <= length elements andalso
             Redblackset.isEmpty (computations pattern
               (computations residue (Redblackset.empty Term.compare)))
          end handle Conv.UNCHANGED => false | Feedback.HOL_ERR _ => false
      in Lib.can listSyntax.dest_list_type (Term.type_of l) andalso
         (spine l orelse replacement l) andalso
         (spine r orelse replacement r) andalso
         not (mentions (fn t => Term.is_abs t orelse
           named "bool" ["COND"] t) tm) andalso
         Redblackset.isEmpty (Redblackset.intersection
           (computations l (Redblackset.empty Term.compare),
            computations r (Redblackset.empty Term.compare)))
      end

  (* Cheap discovery only: flattened constructor tokens can select an
     opaque-element cancellation without evaluating those elements. A
     mismatch must not enter the expensive checked list matcher before
     scalar computation. The selected proof still comes from list_step. *)
  fun structural_candidate t =
    if not (boolSyntax.is_eq t) then false else
    let
      val (l,r) = boolSyntax.dest_eq t
      val _ = if Lib.can listSyntax.dest_list_type (Term.type_of l) then ()
        else raise Conv.UNCHANGED
      val holes = ref (Redblackmap.mkDict Term.compare)
      fun atom tm = case Redblackmap.peek (!holes,tm) of SOME v => v
        | NONE => let val v = Term.genvar (Term.type_of tm)
                  in holes := Redblackmap.insert (!holes,tm,v);v end
      fun walk reversed term rest =
        if listSyntax.is_nil term then rest
        else if listSyntax.is_append term then
          let val (a,b) = listSyntax.dest_append term
          in if reversed then walk true b (walk true a rest)
             else walk false a (walk false b rest) end
        else if listSyntax.is_cons term then
          let val (a,b) = listSyntax.dest_cons term
              val token = (0,atom a)
          in if reversed then walk true b (token::rest)
             else token::walk false b rest end
        else if listSyntax.is_reverse term then
          walk (not reversed) (listSyntax.dest_reverse term) rest
        else if listSyntax.is_snoc term then
          let val (a,b) = listSyntax.dest_snoc term
              val token = (0,atom a)
          in if reversed then token::walk true b rest
             else walk false b (token::rest) end
        else (if reversed then 2 else 1,atom term)::rest
      fun same ([],[]) = true
        | same ((k,a)::xs,(j,b)::ys) =
            k=j andalso Term.compare (a,b)=EQUAL andalso same (xs,ys)
        | same _ = false
    in same (walk false l [],walk false r []) end
    handle Conv.UNCHANGED => false

  fun simp_prove_with rewrites t =
    SmtResource.with_resource_step_time "Sequence" "seq-simp" (fn () =>
      let
        val _ = SmtResource.check_nodes "seq-simp"
          SmtResource.term_nodes_up_to SmtResource.max_bitblast_term_nodes t
        val _ = admit t
        (* Discover a complete constructor/segment cancellation before
           building a general simplifier. This is the same checked list
           procedure used by its fallback, on the same occurrence schema. *)
        fun local_result target = SOME (list_step target)
          handle Conv.UNCHANGED => NONE | Feedback.HOL_ERR _ => NONE
        val structural = if structural_candidate t then local_result t
          else NONE
        fun computing () =
          let
            val residual = case structural of NONE => t
              | SOME th => boolSyntax.rhs (Thm.concl th)
            fun compute () = Lib.with_flag (computing_scalars,true)
              (fn () =>
              let
                val scalars = if scalar_batch_candidate residual then
                    scalar_occurrences residual else NONE
                val target = case scalars of NONE => residual
                  | SOME th => boolSyntax.rhs (Thm.concl th)
                val normalized = if Term.aconv target boolSyntax.T then
                    Thm.REFL target
                  else case local_result target of
                    SOME th =>
                      let val rest = boolSyntax.rhs (Thm.concl th)
                      in if Term.aconv rest boolSyntax.T then th
                         else (Thm.TRANS th (simplify rewrites rest)
                           handle Conv.UNCHANGED => th) end
                  | NONE => (simplify rewrites target
                      handle Conv.UNCHANGED => raise ERR "simp_prove_with"
                        "no rewrite applies to this rung")
              in case scalars of NONE => normalized
                | SOME th => Thm.TRANS th normalized end) ()
            val normalized = compute ()
          in case structural of NONE => normalized
            | SOME th => Thm.TRANS th normalized end
        (* A cancelling opaque element need never be computed. In
           particular its value may exceed this invocation's admission. *)
        val normalized = case structural of SOME th =>
            if Term.aconv (boolSyntax.rhs (Thm.concl th)) boolSyntax.T
            then th else computing ()
          | NONE => computing ()
        val t' = boolSyntax.rhs (Thm.concl normalized)
        val _ = admit t'
        val thm = tautLib.TAUT_PROVE t'
          handle Feedback.HOL_ERR _ => intLib.ARITH_PROVE t'
      in theorem (Thm.EQ_MP (Thm.SYM normalized) thm) end) ()

  fun simp_prove t = simp_prove_with list_rewrites t

  fun nth_unit_prove t =
    let
      val _ = admit t
      val (lhs,rhs) = boolSyntax.dest_eq t
      val (head,args) = boolSyntax.strip_comb lhs
      val (sequence,index) = case args of [s,i] => (s,i)
        | _ => raise Conv.UNCHANGED
      val _ = if named "HolSmt" ["smt_seq_nth"] head andalso
          Term.aconv index ``0:int`` then () else raise Conv.UNCHANGED
      val (elements,ty) = listSyntax.dest_list sequence
      val element = case elements of [x] => x | _ => raise Conv.UNCHANGED
      val _ = List.app admit [element,rhs,index]
      val x = Term.genvar ty
      val y = if Term.compare (element,rhs)=EQUAL then x else Term.genvar ty
      val schema = boolSyntax.mk_eq
        (Term.list_mk_comb (head,[listSyntax.mk_list ([x],ty),index]),y)
      val _ = admit schema
      val _ = ignore (theorem nth_unit_thm)
      val local_proof = theorem (Drule.INST_TY_TERM
        (Term.match_term (Thm.concl nth_unit_thm) schema) nth_unit_thm)
      val result = Thm.INST [{redex=x,residue=element}] local_proof
    in theorem result end
    handle Conv.UNCHANGED => raise ERR "nth_unit_prove"
      "not a singleton nth equality"

  fun nth_boundary_prove t =
    let
      fun is_nth_application tm =
        case boolSyntax.strip_comb tm of
          (head, [_, _]) => named "HolSmt" ["smt_seq_nth"] head
        | _ => false
      val _ = admit t
      val pattern = nth_pattern
      val _ = List.app admit [pattern,Thm.concl nth_boundary_thm]
      val application = HolKernel.find_term is_nth_application t
      val _ = admit application
      val instantiated = theorem (Drule.INST_TY_TERM
        (Term.match_term pattern application) nth_boundary_thm)
      (* Z3 replay can reorder either guard and represent <= as >=. *)
      fun normalize_guard equation =
        if boolSyntax.is_eq equation andalso
           boolSyntax.is_cond (boolSyntax.rhs equation) then
          let
            val guard = Conv.QCONV (simpLib.SIMP_CONV pureSimps.pure_ss
              [boolTheory.DE_MORGAN_THM,
               boolTheory.CONJ_COMM, boolTheory.DISJ_COMM,
               integerTheory.INT_GE, integerTheory.INT_NOT_LT,
               integerTheory.INT_NOT_LE])
          in
            Conv.RAND_CONV (Conv.RATOR_CONV (Conv.RATOR_CONV
              (Conv.RAND_CONV guard))) equation
          end
        else Thm.REFL equation
      fun normalize equation =
        let
          val guard = admit_conversion (normalize_guard equation)
          val guarded = boolSyntax.rhs (Thm.concl guard)
          val rest = Conv.QCONV (simplify []) guarded
        in Thm.TRANS guard rest end
      fun normal_theorem th = Thm.EQ_MP (normalize (Thm.concl th)) th
      val direct = normal_theorem instantiated
      val normalization = normalize t
      val normalized = boolSyntax.rhs (Thm.concl normalization)
      fun mismatch () = raise ERR "nth_boundary_prove"
        "rewrite is not the total nth semantic boundary"
      val proof =
        if Term.aconv (Thm.concl direct) normalized then direct
        else
          let
            val _ = if boolSyntax.is_cond (boolSyntax.rhs t) then ()
                    else mismatch ()
            val swap = Conv.REWR_CONV (Conv.GSYM HolSmtTheory.COND_NEG)
            val flipped = theorem (Thm.TRANS instantiated
              (swap (boolSyntax.rhs (Thm.concl instantiated))))
            val proof = normal_theorem flipped
          in
            if Term.aconv (Thm.concl proof) normalized then proof
            else mismatch ()
          end
    in
      Thm.EQ_MP (Thm.SYM normalization) proof
    end

  val split_law = Library.specialised_law HolSmtTheory.smt_seq_drop_el
  val take_drop = Library.specialised_law listTheory.TAKE_DROP
  val assoc_append =
    Library.specialised_law (Conv.GSYM listTheory.APPEND_ASSOC)
  val num_successor =
    Library.specialised_law HolSmtTheory.smt_seq_num_successor
  val length_zero = Conv.GSYM listTheory.LENGTH_EQ_0
  val split_bool_rules = SmtSharedSimp.rules boolSimps.bool_ss

  (* Fold only adjacent elements and suffixes. The shared walk leaves opaque
     list arguments intact and does not flatten their append spines. *)
  fun indexed_split_prove context t =
    let
      val (antecedents, conclusion) = boolSyntax.strip_imp_only t
      val _ = SmtResource.exists_dag listSyntax.is_el conclusion orelse
        raise ERR "indexed_split_prove" "no indexed element"
      val order = SmtSkeletonProve.new_semantic_order ()
      val index_order = Lib.pair_compare (order, order)
      val compare_fact = SmtReplayTermBridge.nodewise_equality
      val splits = ref (Redblackmap.mkDict index_order)
      val index_equalities = ref (Redblackmap.mkDict index_order)
      val successors = ref (Redblackmap.mkDict index_order)
      val nonzero_facts = ref (Redblackmap.mkDict order)
      fun attempt compute key =
        SOME (compute key)
        handle failure as Feedback.HOL_ERR detail =>
          if SmtResource.is_limit detail then raise failure else NONE
        | Conv.UNCHANGED => NONE
      fun cache table key compute =
        case Redblackmap.peek (!table, key) of
          SOME result => result
        | NONE =>
            let val result = attempt compute key
            in table := Redblackmap.insert (!table, key, result); result end
      fun required _ (SOME result) = result
        | required message NONE = raise ERR "indexed_split_prove" message
      fun with_fact target th =
        Thm.EQ_MP (compare_fact (Thm.concl th) target) th
      fun bound_fact theorem =
        if boolSyntax.is_neg (Thm.concl theorem) then
          case attempt (Conv.RAND_CONV (Conv.REWR_CONV length_zero))
                       (Thm.concl theorem) of
            SOME bridge => Thm.EQ_MP bridge theorem
          | NONE => theorem
        else theorem
      val premises = Susp.delay (fn () => List.concat (List.map
        (SmtSeqEquations.conjunctive_facts o Thm.ASSUME)
        (context @ antecedents)))
      val numeric = Susp.delay (fn () =>
        List.map bound_fact (Susp.force premises))
      fun from prove facts target =
        Drule.LIST_MP facts (prove (boolSyntax.list_mk_imp
          (List.map Thm.concl facts, target)))
      fun arithmetic facts target =
        Lib.tryfind (with_fact target) facts
        handle Feedback.HOL_ERR _ => from SmtArithProve.prove facts target
      fun index_equality left right =
        SmtResource.or_else (fn () => compare_fact left right) (fn () =>
          case attempt reduceLib.ADD_CONV right of
            SOME sum =>
              let val value = boolSyntax.rhs (Thm.concl sum) in
                case attempt (compare_fact left) value of
                  SOME equal => Thm.TRANS equal (Thm.SYM sum)
                | NONE => arithmetic_index left right
              end
          | NONE => arithmetic_index left right)
      and arithmetic_index left right =
        let
          val reverse = order (left, right) = GREATER
          val key = if reverse then (right, left) else (left, right)
          fun orient theorem = if reverse then Thm.SYM theorem else theorem
          val result = cache index_equalities key (fn _ =>
            orient (arithmetic (Susp.force numeric)
              (boolSyntax.mk_eq (left, right))))
        in orient (required "list indices differ" result) end
      fun slice_congruence slice index_eq list_eq = Thm.MK_COMB
        (Thm.AP_TERM (Term.rator (Term.rator slice)) index_eq, list_eq)
      fun slice_equality left right =
        case attempt (compare_fact left) right of
          SOME theorem => theorem
        | NONE =>
            let
              val dest =
                if listSyntax.is_drop left andalso listSyntax.is_drop right
                then listSyntax.dest_drop
                else if listSyntax.is_take left andalso
                        listSyntax.is_take right
                then listSyntax.dest_take
                else raise Conv.UNCHANGED
              val (m, list) = dest left
              val (n, argument) = dest right
              val list_eq = compare_fact list argument
            in slice_congruence left (index_equality m n) list_eq end
      (* Use cancellation to obtain length > 0 from a framed disequality. *)
      fun nonzero list =
        let
          val empty = listSyntax.mk_nil
            (listSyntax.dest_list_type (Term.type_of list))
          val nonempty = boolSyntax.mk_neg (boolSyntax.mk_eq (list, empty))
        in bound_fact (from SmtSeqEquations.cancel_prove
             (Susp.force premises) nonempty) end
      fun split (list, index) =
        let
          val rule = Library.law_specl split_law [list, index]
          val (bound, _) = boolSyntax.dest_imp (Thm.concl rule)
          val established =
            Lib.tryfind (with_fact bound) (Susp.force premises)
            handle Feedback.HOL_ERR _ =>
              let val facts = Susp.force numeric in
                arithmetic facts bound
                handle failure as Feedback.HOL_ERR _ =>
                  (case cache nonzero_facts list nonzero of
                     NONE => raise failure
                   | SOME fact => arithmetic (fact :: facts) bound)
              end
        in Thm.SYM (Thm.MP rule established) end
      fun successor index (actual, expected) =
        index_equality actual expected
        handle Feedback.HOL_ERR _ =>
          let
            val facts = Susp.force numeric
            fun integer () =
              let
                val i = intSyntax.dest_Num index
                val j = intSyntax.dest_Num actual
                val law = Library.law_specl num_successor [i]
                val (guard, _) = boolSyntax.dest_imp (Thm.concl law)
                val law = Thm.MP law (arithmetic facts guard)
                val rhs = intSyntax.mk_plus (i, intSyntax.one_tm)
                val equal = arithmetic facts (boolSyntax.mk_eq (j, rhs))
              in Thm.TRANS (Thm.AP_TERM intSyntax.Num_tm equal) law end
          in integer () end
      fun fold term =
        let
          val (element, suffix) = listSyntax.dest_cons term
          val (index, list) = listSyntax.dest_el element
          val (actual, argument) = listSyntax.dest_drop suffix
          val argument_eq = compare_fact argument list
          val law = required "no bounded list index"
            (cache splits (list, index) split)
          val (_, next) = listSyntax.dest_cons (boolSyntax.lhs (Thm.concl law))
          val (expected, _) = listSyntax.dest_drop next
          val eq = required "suffix is not the successor"
            (cache successors (actual, expected) (successor index))
          val suffix_eq = slice_congruence suffix eq argument_eq
        in Thm.TRANS (Thm.AP_TERM (Term.rator term) suffix_eq) law end
      fun singleton tm =
        let val (head, tail) = listSyntax.dest_cons tm
        in if listSyntax.is_nil tail then SOME head else NONE end
        handle Feedback.HOL_ERR _ => NONE
      fun append term =
        let
          val (left, right) = listSyntax.dest_append term
        in
          case singleton left of
            SOME _ => Conv.REWR_CONV HolSmtTheory.smt_seq_append_singleton term
          | NONE =>
              if listSyntax.is_take left andalso listSyntax.is_drop right then
                let
                  val (m, list) = listSyntax.dest_take left
                  val (n, argument) = listSyntax.dest_drop right
                  val tail = slice_congruence right (index_equality n m)
                    (compare_fact argument list)
                in Thm.TRANS (Thm.AP_TERM (Term.rator term) tail)
                     (Library.law_specl take_drop [m, list]) end
              else if listSyntax.is_append left andalso
                      listSyntax.is_drop right then
                let
                  val (prefix, unit) = listSyntax.dest_append left
                  val _ = Option.isSome (singleton unit)
                    orelse raise Conv.UNCHANGED
                in Library.law_specl assoc_append [prefix, unit, right] end
              else if listSyntax.is_nil left then
                Conv.REWR_CONV (Thm.CONJUNCT1 listTheory.APPEND) term
              else if listSyntax.is_nil right then
                Conv.REWR_CONV listTheory.APPEND_NIL term
              else raise Conv.UNCHANGED
        end
      fun zero_slice prove_zero dest law term =
        let
          val (index, argument) = dest term
          val eq = prove_zero index numSyntax.zero_tm
          val lift = Thm.AP_THM
            (Thm.AP_TERM (Term.rator (Term.rator term)) eq) argument
        in Thm.TRANS lift
             (Conv.REWR_CONV law (boolSyntax.rhs (Thm.concl lift))) end
      val reduce_num = Conv.FIRST_CONV
        (List.map Conv.REWR_CONV
          [integerTheory.NUM_OF_INT, integerTheory.NUM_OF_NEG_INT])
      fun rewrite_node prove_zero term =
        if listSyntax.is_cons term then fold term
        else if listSyntax.is_append term then append term
        else if listSyntax.is_drop term then
          zero_slice prove_zero listSyntax.dest_drop listTheory.DROP_0 term
        else if listSyntax.is_take term then
          zero_slice prove_zero listSyntax.dest_take listTheory.TAKE_0 term
        else if numSyntax.is_suc term then
          Conv.REWR_CONV arithmeticTheory.ADD1 term
        else if numSyntax.is_plus term then reduceLib.ADD_CONV term
        else if intSyntax.is_Num term then reduce_num term
        else if boolSyntax.is_eq term then
          let val (left, right) = boolSyntax.dest_eq term
          in Drule.EQT_INTRO (slice_equality left right) end
        else raise Conv.UNCHANGED
      fun node prove_zero visit term =
        case attempt (rewrite_node prove_zero) term of
          NONE => NONE
        | SOME theorem =>
            (case visit (boolSyntax.rhs (Thm.concl theorem)) of
               SOME further => SOME (Thm.TRANS theorem further)
             | NONE => SOME theorem)
      fun binder visit term =
        let
          val _ = SmtResource.term_children term
          fun body tm = case visit tm of
            SOME theorem => theorem
          | NONE => raise Conv.UNCHANGED
        in SOME (Conv.ABS_CONV body term) end
        handle Conv.UNCHANGED => NONE
      fun normalize prove_zero term =
        case SmtReplayCanon.new_shared_rewriter_with_binders binder
          SmtReplayTermBridge.exact_left {whole = fn _ => fn _ => NONE,
                                         node = node prove_zero} term of
          SOME conversion => conversion
        | NONE => Thm.REFL term
      fun finish normal =
        let
          val target = boolSyntax.rhs (Thm.concl normal)
          val proof =
            if Term.aconv target boolSyntax.T then boolTheory.TRUTH
            else Drule.EQT_ELIM
              (required "no split proof"
                (SmtSharedSimp.normal_form split_bool_rules [] target))
        in Thm.EQ_MP (Thm.SYM normal) proof end
      (* Matching TAKE/DROP indices often close the goal immediately. Only
         ask whether symbolic indices are zero if those folds leave a goal. *)
      val normal = normalize compare_fact conclusion
      val result = case attempt finish normal of
          SOME proof => proof
        | NONE => finish (Thm.TRANS normal
            (normalize index_equality (boolSyntax.rhs (Thm.concl normal))))
    in
      theorem (List.foldr (Lib.uncurry Thm.DISCH) result antecedents)
    end

  fun nth_decomposition_prove t =
    if mentions is_access t then
      (admit t;ignore (theorem head_tail_thm);
       Drule.INST_TY_TERM
         (Term.match_term (Thm.concl head_tail_thm) t) head_tail_thm
       handle Feedback.HOL_ERR _ =>
         let
           fun witness_consequence () =
             let
               val (decomposition, rest) = boolSyntax.dest_imp t
               val (unit_equality, expected) = boolSyntax.dest_imp rest
               val (schema_premise, _) = boolSyntax.dest_imp
                 (Thm.concl nth_of_unit_thm)
               val _ = ignore (theorem nth_of_unit_thm)
               val _ = List.app admit [schema_premise,unit_equality,expected]
               val schema = theorem (Drule.INST_TY_TERM
                 (Term.match_term schema_premise unit_equality)
                 nth_of_unit_thm)
               val consequence = Thm.MP schema (Thm.ASSUME unit_equality)
               val consequence =
                 if Term.aconv (Thm.concl consequence) expected then
                   consequence
                 else
                   let val symmetric = Thm.SYM consequence in
                     if Term.aconv (Thm.concl symmetric) expected then
                       symmetric
                     else raise ERR "nth_decomposition_prove"
                       "singleton witness has the wrong conclusion"
                   end
             in
               Thm.DISCH decomposition
                 (Thm.DISCH unit_equality consequence)
             end
         in
           witness_consequence ()
         end
         handle Feedback.HOL_ERR _ => indexed_split_prove [] t
         handle Feedback.HOL_ERR _ =>
         let
           val normalized = simplify list_rewrites t
             handle Conv.UNCHANGED => Thm.REFL t
           val target = boolSyntax.rhs (Thm.concl normalized)
           val _ = List.app (fn th => ignore (theorem th))
             [head_tail_thm,nth_of_unit_thm]
           val _ = admit target
           val thm =
             if Term.aconv target boolSyntax.T then boolTheory.TRUTH
             else with_metis_limit (fn () => metisLib.METIS_PROVE
               [head_tail_thm, nth_of_unit_thm] target) ()
         in
           Thm.EQ_MP (Thm.SYM normalized) thm
         end)
    else
      raise ERR "nth_decomposition_prove" "not a Seq nth decomposition"

  fun is_prefix_suffix_contains tm =
    named "rich_list" ["IS_SUBLIST", "IS_SUFFIX"] tm orelse
    named "list" ["isPREFIX"] tm

  fun is_indexof_replace tm =
    named "HolSmt"
      ["smt_seq_indexof", "smt_seq_replace", "smt_seq_replace_all"] tm

  fun is_update_reverse tm =
    named "HolSmt" ["smt_seq_update"] tm orelse
    named "list" ["REVERSE", "LUPDATE"] tm

  (* Search witnesses at every append boundary.  Literal lists contribute one
     segment per element, so the search is bounded by the input list length;
     symbolic append trees contribute only their explicit leaves. *)
  fun contains_append_witness_prove t =
    let
      val _ = admit t
      val (head, args) = boolSyntax.strip_comb t
      val _ = named "rich_list" ["IS_SUBLIST"] head orelse
        raise ERR "contains_append_witness_prove" "not a positive IS_SUBLIST"
      val (whole, part) = case args of
          [whole, part] => (whole, part)
        | _ => raise ERR "contains_append_witness_prove"
            "IS_SUBLIST expects two arguments"
      val element_type = valOf (list_element_type whole)
      val empty = listSyntax.mk_list ([], element_type)
      fun segments tm =
        let
          fun collect [] result = List.rev result
            | collect (piece :: pending) result =
                case Lib.total listSyntax.dest_append piece of
                  SOME (left, right) =>
                    collect (left :: right :: pending) result
                | NONE =>
                    case Lib.total listSyntax.dest_list piece of
                      SOME (elements, _) => collect pending
                        (List.foldl (fn (element, acc) =>
                          listSyntax.mk_list ([element], element_type) :: acc)
                          result elements)
                    | NONE => collect pending (piece :: result)
        in
          collect [tm] []
        end
      fun append [] = empty
        | append (first :: rest) =
            List.foldl (fn (next, accumulated) =>
              listSyntax.mk_append (accumulated, next)) first rest
      val pieces = segments whole
      val count = List.length pieces
      fun prove_split (start, remaining) =
        let
          val prefix = append (List.take (pieces, start))
          val suffix = append remaining
        in
          let
            val _ = List.app admit [prefix,suffix]
            val _ = ignore (theorem rich_listTheory.IS_SUBLIST_APPEND)
            val conversion = Conv.REWR_CONV
              rich_listTheory.IS_SUBLIST_APPEND t
            val existential = boolSyntax.rhs (Thm.concl conversion)
            val _ = admit existential
            val (v,body) = boolSyntax.dest_exists existential
            val _ = List.app admit [v,body]
            val inner = Term.subst [{redex=v,residue=prefix}] body
            val _ = admit inner
            val (w,equation) = boolSyntax.dest_exists inner
            val _ = List.app admit [w,equation]
            val equation = Term.subst [{redex=w,residue=suffix}] equation
            val proof = simp_prove_with [listTheory.APPEND_ASSOC] equation
            val inner_proof = theorem (Thm.EXISTS (inner,suffix) proof)
            val proof = theorem (Thm.EXISTS
              (existential,prefix) inner_proof)
          in theorem (Thm.EQ_MP (Thm.SYM conversion) proof) end
        end
      (* Choose literal/shared segment witnesses before blind search. This
         is discovery only: the selected equality and EXISTS steps above
         still prove the claim. Retain the complete original search when
         segment equality itself needs the checked procedure. *)
      val wanted = segments part
      val width = List.length wanted
      fun after_match rest [] = SOME rest
        | after_match [] _ = NONE
        | after_match (x :: xs) (y :: ys) =
            if Term.aconv x y then after_match xs ys else NONE
      fun try_split candidate = SOME (prove_split candidate)
        handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
      val last_match = count - width
      fun scan_starts last visit =
        let
          fun scan start rest =
            if start > last then NONE
            else
              case visit start rest of
                SOME result => SOME result
              | NONE => case rest of
                  [] => NONE
                | _ :: more => scan (start + 1) more
        in scan 0 pieces end
      fun preferred start rest =
        case after_match rest wanted of
          NONE => NONE
        | SOME remaining => try_split (start, remaining)
      fun other_splits start rest =
        let
          val skip_match = start <= last_match andalso
            Option.isSome (after_match rest wanted)
          fun finish distance remaining =
            case if distance = width andalso skip_match then NONE
                 else try_split (start, remaining) of
              SOME result => SOME result
            | NONE => case remaining of
                [] => NONE
              | _ :: more => finish (distance + 1) more
        in finish 0 rest end
    in
      case scan_starts last_match preferred of
        SOME result => result
      | NONE => case scan_starts count other_splits of
          SOME result => result
        | NONE => raise ERR "contains_append_witness_prove"
            "no checked append witness"
    end

  val prefix_suffix_contains_rewrites = list_rewrites @ [
    listTheory.isPREFIX_THM,
    rich_listTheory.IS_SUBLIST,
    rich_listTheory.IS_SUBLIST_APPEND,
    rich_listTheory.IS_SUFFIX,
    rich_listTheory.IS_SUFFIX_APPEND,
    rich_listTheory.IS_PREFIX_IS_SUBLIST,
    rich_listTheory.IS_PREFIX_REFL
  ]

  val indexof_replace_rewrites = list_rewrites @ [
    HolSmtTheory.smt_seq_indexof_def,
    HolSmtTheory.smt_seq_indexof_aux_def,
    HolSmtTheory.smt_seq_replace_def,
    HolSmtTheory.smt_seq_replace_raw_def
  ]

  (* Unfold recursive replacement only for a closed obligation. Use the
     checked redex driver rather than a recursively computing conversion:
     every newly generated list/conditional must be admitted as well. *)
  val replace_all_rewrites = [HolSmtTheory.smt_seq_replace_all_def,
    HolSmtTheory.smt_seq_replace_all_aux_def,listTheory.DROP_compute,
    listTheory.TAKE_compute,listTheory.isPREFIX]

  fun ground_replace_all_prove t =
    (admit t;if List.null (Term.free_vars t) then
      SmtResource.with_resource_step_time "Sequence" "seq-replace-all"
        (fn t =>
          let
            val scalars = if scalar_batch_candidate t then
                scalar_occurrences t else NONE
            val target = case scalars of NONE => t
              | SOME th => boolSyntax.rhs (Thm.concl th)
            fun wide_unit term =
              let
                val (head,args) = boolSyntax.strip_comb term
                val (s,p,r) = case args of [s,p,r] => (s,p,r)
                  | _ => raise Conv.UNCHANGED
                val _ = if named "HolSmt" ["smt_seq_replace_all"] head
                  then () else raise Conv.UNCHANGED
                val (elements,_) = listSyntax.dest_list s
              in length elements >= 8 andalso
                 length (#1 (listSyntax.dest_list p)) = 1 andalso
                 length (#1 (listSyntax.dest_list r)) = 1
              end handle Conv.UNCHANGED => false | Feedback.HOL_ERR _ => false
            val facts = if mentions wide_unit target then
                replacement_unit_thm::listTheory.MAP::
                  (list_rewrites @ replace_all_rewrites)
              else replace_all_rewrites
            fun normalise matching =
              Lib.with_flag (matching_lists,matching) (fn () =>
                let val th = Lib.with_flag (computing_scalars,true)
                      (simplify facts) target
                in if Term.aconv (boolSyntax.rhs (Thm.concl th)) boolSyntax.T
                   then th
                   else raise ERR "ground_replace_all_prove"
                     "constructor simplification did not close" end) ()
            (* Concrete replacement reduces by its constructor laws. Avoid
               rediscovering a full list match at every changing suffix.
               Retain the original matcher for actual proof misses. *)
            val normalized = normalise false
              handle Feedback.HOL_ERR _ => normalise true
                   | Conv.UNCHANGED => normalise true
            val normalized = case scalars of NONE => normalized
              | SOME th => Thm.TRANS th normalized
          in Drule.EQT_ELIM normalized end) t
    else
      raise ERR "ground_replace_all_prove" "replacement is not ground")

  val update_reverse_rewrites = list_rewrites @ [
    HolSmtTheory.smt_seq_update_def,
    integerTheory.INT_SUB,
    listTheory.LUPDATE_def,
    listTheory.REVERSE_DEF
  ]

  fun shape_of t =
    if mentions is_prefix_suffix_contains t then
      "prefix-suffix-contains"
    else if mentions is_indexof_replace t then
      "indexof-replace"
    else if mentions is_update_reverse t then
      "update-reverse"
    else if mentions is_access t then
      "extract-nth"
    else if mentions is_append_or_length t then
      "concat-length"
    else if mentions is_cons_or_nil t then
      "unit-empty"
    else
      "unrecognised"

  fun unsupported t =
    raise ERR "seq_prove"
      ("unsupported th-lemma shape: theory=seq; shape=" ^ shape_of t ^
       "; attempted rungs=[concat-length, unit-empty, extract-nth, " ^
       "prefix-suffix-contains, indexof-replace, update-reverse]; " ^
       "all rungs are bounded by the native list term structure; " ^
       "conclusion=" ^ Library.term_to_string t)

  fun concat_length_prove t =
    if mentions is_append_or_length t then simp_prove t
    else raise ERR "concat_length_prove" "not a concat/length shape"

  fun unit_empty_prove t =
    if mentions is_cons_or_nil t then simp_prove t
    else raise ERR "unit_empty_prove" "not a unit/empty shape"

  fun access_prove t =
    if mentions is_access t then simp_prove t
    else raise ERR "access_prove" "not an extract/nth shape"

  fun prefix_suffix_contains_prove t =
    if mentions is_prefix_suffix_contains t then
      contains_append_witness_prove t
      handle Feedback.HOL_ERR _ =>
        simp_prove_with prefix_suffix_contains_rewrites t
    else
      raise ERR "prefix_suffix_contains_prove"
        "not a prefix/suffix/contains shape"

  fun indexof_replace_prove t =
    if mentions is_indexof_replace t then
      if mentions (named "HolSmt" ["smt_seq_replace_all"]) t then
        ground_replace_all_prove t
      else
        simp_prove_with indexof_replace_rewrites t
    else
      raise ERR "indexof_replace_prove" "not an indexof/replace shape"

  fun update_reverse_prove t =
    if mentions is_update_reverse t then
      simp_prove_with update_reverse_rewrites t
    else
      raise ERR "update_reverse_prove" "not an update/reverse shape"

  fun contextual_today context t =
    (List.app admit (t :: context);
     with_rewrites (List.map Thm.ASSUME context @ list_rewrites)
       (fn ss =>
         let
           val shape = shape_lengths t
           val target = case shape of NONE => t
             | SOME th => boolSyntax.rhs (Thm.concl th)
           val result = theorem (Tactical.TAC_PROOF ((context, target),
             checked_tactic (bossLib.ASM_SIMP_TAC ss [])))
         in
           case shape of NONE => result
           | SOME th => theorem (Thm.EQ_MP (Thm.SYM th) result)
         end))
    handle Feedback.HOL_ERR _ => indexed_split_prove context t

  fun seq_contextual_prove context t =
    if has_seq_type t then
      with_step_time "seq-contextual" (fn () => contextual_today context t)
    else unsupported t

  fun contextual_rung budget context t =
    if not (has_seq_type t) then unsupported t
    else
      case budget of
        SmtResource.Budgeted =>
          try_step_time (fn () => contextual_today context t)
      | SmtResource.Unbudgeted =>
          (List.app admit (t :: context);
           SOME (theorem (SmtSharedSimp.on_normal_form
             seq_rules context contextual_today t)))

  val extension_rewrites = [
    HolSmtTheory.smt_seq_mapi_def,
    HolSmtTheory.smt_seq_mapi_append,
    HolSmtTheory.smt_seq_foldli_def,
    HolSmtTheory.smt_seq_foldli_append,
    HolSmtTheory.smt_seq_last_indexof_empty,
    HolSmtTheory.smt_seq_last_indexof_self,
    HolSmtTheory.smt_seq_in_to_re,
    HolSmtTheory.smt_seq_z3_replace_all_def,
    HolSmtTheory.smt_seq_replace_all_empty,
    HolSmtTheory.smt_seq_replace_all_self,
    HolSmtTheory.smt_seq_replace_all_absent,
    HolSmtTheory.smt_seq_replace_all_id,
    HolSmtTheory.smt_seq_replace_all_nil,
    HolSmtTheory.smt_seq_replace_all_prefix
  ]

  val extension_ground_rewrites = [
    HolSmtTheory.smt_seq_last_indexof_def,
    HolSmtTheory.smt_seq_indexof_aux_def,
    HolSmtTheory.smt_seq_replace_re_def,
    HolSmtTheory.smt_seq_replace_re_all_def,
    HolSmtTheory.smt_seq_replace_re_all_aux_def,
    HolSmtTheory.smt_seq_find_re_def,
    HolSmtTheory.smt_seq_re_prefix_def,
    listTheory.REVERSE_DEF, listTheory.isPREFIX_THM
  ]

  fun extension_prove t =
    let
      val _ = if mentions (named "HolSmt" extension_heads) t then ()
        else raise ERR "extension_prove" "not a Z3 sequence extension"
      fun replace_alias () =
        let
          val bridge = Conv.DEPTH_CONV
            (Conv.REWR_CONV HolSmtTheory.smt_seq_z3_replace_all_def) t
          val target = boolSyntax.rhs (Thm.concl bridge)
        in theorem (Thm.EQ_MP (Thm.SYM bridge)
          (ground_replace_all_prove target)) end
      fun simplify () =
        simp_prove_with
          (list_rewrites @ extension_rewrites @
           (if List.null (Term.free_vars t) then extension_ground_rewrites
            else [])) t
    in
      if mentions (named "HolSmt" ["smt_seq_z3_replace_all"]) t then
        SmtResource.or_else replace_alias simplify
      else simplify ()
    end

  fun typed_today t =
    let
      val _ = admit t
    in
      (* Recursive replacement has its own checked driver. Do not first
         spend the same Work on generic unit/append rungs that lack its
         defining laws, only to rediscover the same suffixes there. *)
      SmtResource.or_else (fn () =>
        if mentions (named "HolSmt" ["smt_seq_replace_all"]) t then
          ground_replace_all_prove t
        else raise ERR "seq_prove" "not a replacement") (fn () =>
      SmtResource.or_else (fn () => Profile.profile_with_exn_name
          "seq(0)(word-equations)" SmtSeqEquations.cancel_prove t) (fn () =>
      SmtResource.or_else (fn () => extension_prove t) (fn () =>
      SmtResource.or_else (fn () => nth_unit_prove t) (fn () =>
      SmtResource.or_else
        (fn () => Profile.profile_with_exn_name
          "seq(0)(nth-boundary)" nth_boundary_prove t)
        (fn () =>
      SmtResource.or_else (fn () => nth_decomposition_prove t) (fn () =>
      SmtResource.or_else (fn () => concat_length_prove t) (fn () =>
      SmtResource.or_else (fn () => unit_empty_prove t) (fn () =>
      SmtResource.or_else (fn () => access_prove t) (fn () =>
      SmtResource.or_else
        (fn () => prefix_suffix_contains_prove t) (fn () =>
      SmtResource.or_else (fn () => indexof_replace_prove t) (fn () =>
      SmtResource.or_else (fn () => update_reverse_prove t)
        (fn () => unsupported t))))))))))))
    end

  fun typed_seq_prove t =
    with_step_time "seq" (fn () =>
      (SmtResource.check_nodes "seq" SmtResource.term_nodes_up_to
         SmtResource.max_bitblast_term_nodes t;
       typed_today t))

  fun seq_rung budget t =
    if not (has_seq_type t) then unsupported t
    else
      case budget of
        SmtResource.Budgeted =>
          let
            val limit = SmtResource.max_bitblast_term_nodes
            fun bounded t =
              if SmtResource.term_nodes_up_to limit t > limit then NONE
              else SOME (typed_today t)
          in
            Option.join (try_step_time (fn () => bounded t))
          end
      | SmtResource.Unbudgeted =>
          (admit t;
           SOME (theorem (SmtSharedSimp.on_normal_form
             seq_rules [] (fn _ => typed_today) t)))

  fun seq_prove t =
    if has_seq_type t then
      SmtResource.or_else (fn () =>
        (admit t; theorem (SmtLawMatch.string_implication t)))
        (fn () => SmtSeqEquations.with_split typed_seq_prove t)
    else unsupported t
  in
    {prove=protect seq_prove,typed=protect typed_seq_prove,
     contextual=fn context =>
       protect (seq_contextual_prove context),
     rung=fn budget => protect (seq_rung budget),
     contextual_rung=fn budget => fn context =>
       protect (contextual_rung budget context)}
  end

  fun default () = checked_procedures
    (SmtReplayArithmetic.new_term_check
      {limit=SmtResource.max_bv_replay_term_nodes,observe=fn () => ()})
  fun seq_prove_with_admission admit = #prove (checked_procedures admit)
  fun typed_seq_prove_with_admission admit =
    #typed (checked_procedures admit)
  fun seq_contextual_prove_with_admission admit =
    #contextual (checked_procedures admit)
  fun seq_prove t = #prove (default ()) t
  fun seq_rung admit = #rung (checked_procedures admit)
  fun contextual_rung admit = #contextual_rung (checked_procedures admit)

end
