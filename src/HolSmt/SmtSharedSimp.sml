(* Copyright (c) 2026 The HOL4 contributors. *)

(* Simplification of a term with shared operands, once per distinct node
   instead of once per occurrence in its tree. *)

structure SmtSharedSimp :> SmtSharedSimp =
struct

  datatype truth = Holds | Fails | Open
  (* A guard: the path's assumptions of it, the innermost first, and the
     computation whose reads hold it *)
  type guard = (Term.term * bool) list ref * int ref
  (* A node's results by the guards their computations read, in read
     order: a branch per guard and truth, so that a lookup tests a guard
     once for all the results that read it at that point *)
  datatype stored =
    Stored of Thm.thm option option ref * (guard * truth * stored) list ref

  fun is_true term = Term.aconv term boolSyntax.T
  fun is_false term = Term.aconv term boolSyntax.F
  fun new_table () =
    SmtPointerTable.new
      {hint = SmtReplayImport.pointer_code 16, initial = 31, plateau = 4093}
  fun value_term values =
    let
      fun is_value term =
        is_true term orelse is_false term orelse
        numSyntax.is_numeral term orelse intSyntax.is_int_literal term orelse
        stringSyntax.is_char_literal term orelse
        (case Lib.total listSyntax.dest_cons term of
           SOME cons =>
             SmtPointerTable.memo values term (fn () => cons_value cons)
         | NONE => listSyntax.is_nil term)
      (* Walk the spine without memoizing suffixes that share a hint. *)
      and cons_value (head, tail) =
        is_value head andalso
        (case Lib.total listSyntax.dest_cons tail of
           SOME cons => cons_value cons
         | NONE => listSyntax.is_nil tail)
    in
      is_value
    end

  (* a variable, constant or value 0 (values stay whole in an abstraction),
     an application 1 + its deepest operand *)
  fun depth is_value term =
    if is_value term then 0
    else if Term.is_comb term then
      1 + List.foldl Int.max 0
        (List.map (depth is_value) (#2 (boolSyntax.strip_comb term)))
    else if Term.is_abs term then 1 + depth is_value (Term.body term)
    else 0

  fun head_name term =
    let val head = #1 (boolSyntax.strip_comb term) in
      if Term.is_const head then
        let val {Thy, Name, ...} = Term.dest_thy_const head
        in SOME (Thy ^ "$" ^ Name) end
      else NONE
    end

  (* the side a rewrite matches, as the simplifier reads the theorem *)
  fun left_side theorem =
    let
      val (_, body) = boolSyntax.strip_forall (Thm.concl theorem)
      val (_, body) = boolSyntax.strip_forall
        (if boolSyntax.is_imp_only body then boolSyntax.rand body else body)
    in
      if boolSyntax.is_eq body then boolSyntax.lhs body
      else if boolSyntax.is_neg body then boolSyntax.dest_neg body
      else body
    end

  type table = (string, int) Redblackmap.dict

  type built = {simpset : simpLib.simpset, table : table option ref}
  (* built on first use, by normal_form: a caller may make its rules on
     every call, and a call that never reaches normal_form builds
     nothing *)
  type rules = {build : unit -> built, cell : unit -> built option ref}

  fun delayed build =
    {build = build, cell = ThreadCell.new (fn () => NONE)} : rules
  fun built ({build, cell} : rules) =
    let val cache = cell () in
      case !cache of
        SOME rules => rules
      | NONE => let val rules = build () in cache := SOME rules; rules end
    end

  fun record is_value (term, table) =
    case head_name term of
      NONE => table
    | SOME name => Redblackmap.insert (table, name,
        Int.max (depth is_value term,
          Option.getOpt (Redblackmap.peek (table, name), 0)))
  fun sides theorem =
    List.map left_side (Drule.CONJUNCTS (Drule.SPEC_ALL theorem))
  val empty = Redblackmap.mkDict String.compare

  fun new simpset : built =
    {simpset = simpset, table = ref NONE}
  fun rules simpset = delayed (fn () => new simpset)

  fun base_table is_value ({simpset, table} : built) =
    case !table of
      SOME table => table
    | NONE =>
        let
          fun fragment (fragment, table) =
            let
              val {rewrs, convs, ac, ...} = simpLib.dest_ssfrag fragment
              val keys = List.mapPartial
                (fn {cd = {key, ...}, ...} => Option.map #2 key) convs
              val lefts = List.concat (List.map (sides o #2) rewrs) @
                List.concat (List.map (fn (a, c) => sides a @ sides c)
                  ac) @ keys
            in List.foldl (record is_value) table lefts end
          val result = List.foldl fragment empty (simpLib.ssfrags_of simpset)
        in table := SOME result; result end

  val cond_cong = Library.specialised_law boolTheory.COND_CONG
  val cond_clauses = Library.specialised_law boolTheory.COND_CLAUSES
  val imp_cong = Library.specialised_law boolTheory.IMP_CONG
  val imp_clauses = Library.specialised_law boolTheory.IMP_CLAUSES
  (* an operation over values, evaluated to a value *)
  fun evaluate is_value term =
    let
      val (head, operands) = boolSyntax.strip_comb term
      val _ = if Term.is_const head andalso not (null operands) andalso
          List.all is_value operands andalso
          not (Lib.can Type.dom_rng (Term.type_of term))
        then () else raise Conv.UNCHANGED
      val theorem = computeLib.EVAL_CONV term
    in
      if is_value (boolSyntax.rhs (Thm.concl theorem)) then theorem
      else raise Conv.UNCHANGED
    end
  fun is_spine term =
    listSyntax.is_append term orelse listSyntax.is_cons term orelse
    listSyntax.is_snoc term
  (* the list operands of a spine node *)
  fun spine_operands term =
    if listSyntax.is_append term then
      let val (a, b) = listSyntax.dest_append term in [a, b] end
    else if listSyntax.is_cons term then [#2 (listSyntax.dest_cons term)]
    else [#2 (listSyntax.dest_snoc term)]
  fun children term =
    if Term.is_comb term then
      let val (operator, operand) = Term.dest_comb term
      in [operator, operand] end
    else []

  fun normal_form rules context target =
    let
      val rules = built rules
      val simpset = #simpset rules
      val is_value = value_term (new_table ())
      val reaches = base_table is_value rules
      val table = new_table ()
      (* One representative per node structure over the same operands: an
         application's is found from its operator's representative and
         its operand itself (an atom's representative), so the nodes with
         one representative differ only along their operator spines, and
         the kernel compares them in a step per spine node.  The nodes a
         rule builds over the operands met before are then shared with the
         equal nodes met before.  A value is its own representative. *)
      val applications = SmtPointerTable.new
        {hint = fn (operator, operand) =>
           Word.+ (SmtReplayImport.pointer_code 16 operator,
                   SmtReplayImport.pointer_code 16 operand),
         initial = 31, plateau = 4093}
      fun same_application ((f, x), (g, y)) =
        Portable.pointer_eq (f, g) andalso Portable.pointer_eq (x, y)
      val atoms = ref (Redblackmap.mkDict Term.compare)
      fun representative term =
        if Term.is_comb term then
          if is_value term then term
          else
            let val (operator, operand) = Term.dest_comb term in
              SmtPointerTable.memo_with same_application applications
                (representative operator,
                 if Term.is_var operand orelse Term.is_const operand
                 then representative operand else operand)
                (fn () => term)
            end
        else if Term.is_abs term then term
        else case Redblackmap.peek (!atoms, term) of
          SOME atom => atom
        | NONE => (atoms := Redblackmap.insert (!atoms, term, term); term)
      (* A guard is found by its representative, never compared as a
         tree. *)
      val guards = new_table ()
      fun guard_of term =
        let val key = representative term in
          case SmtPointerTable.lookup guards key of
            SOME guard => guard
          | NONE =>
              let val guard = (ref [], ref ~1) : guard in
                SmtPointerTable.insert guards key guard; guard
              end
        end
      (* the assumed guards *)
      val path = ref []
      fun assume term holds =
        let val guard as (assumptions, _) = guard_of term in
          path := (term, guard, holds) :: !path;
          assumptions := (term, holds) :: !assumptions;
          assumptions
        end
      fun retract assumptions =
        case !assumptions of
          [] => ()
        | _ :: outer => assumptions := outer
      val _ = List.app (fn term => ignore (assume term true)) context
      fun truth_of ((assumptions, _) : guard) =
        case !assumptions of
          (_, true) :: _ => Holds
        | (_, false) :: _ => Fails
        | [] => Open
      (* the guards the current computation has read, each with the
         computation that held it before *)
      val reads = ref ([] : (guard * truth * int) list)
      val computation = ref 0
      val computations = ref 0
      fun read (guard as (_, holder)) =
        let val truth = truth_of guard in
          if !holder = !computation then ()
          else (reads := (guard, truth, !holder) :: !reads;
                holder := !computation);
          truth
        end
      fun entries term =
        let val key = representative term in
          case SmtPointerTable.lookup table key of
            SOME entries => entries
          | NONE =>
              let val entries = Stored (ref NONE, ref []) in
                SmtPointerTable.insert table key entries; entries
              end
        end
      (* a result whose guards all have their truth here, with them *)
      fun valid (Stored (ref (SOME result), _)) = SOME ([], result)
        | valid (Stored (ref NONE, branches)) =
            let
              fun first [] = NONE
                | first ((guard, truth, below) :: rest) =
                    if truth_of guard <> truth then first rest
                    else case valid below of
                      SOME (guards, result) =>
                        SOME ((guard, truth) :: guards, result)
                    | NONE => first rest
            in first (!branches) end
      fun store (Stored (result, _)) [] value = result := SOME value
        | store (Stored (_, branches)) ((guard, truth) :: guards) value =
            case List.find (fn ((known, _), held, _) =>
                   known = #1 guard andalso held = truth) (!branches) of
              SOME (_, _, below) => store below guards value
            | NONE =>
                let val below = Stored (ref NONE, ref []) in
                  branches := (guard, truth, below) :: !branches;
                  store below guards value
                end
      fun right theorem = boolSyntax.rhs (Thm.concl theorem)
      fun memo term compute =
        if is_value term then NONE else
        let val stored = entries term in
          case valid stored of
            SOME (guards, result) =>
              (List.app (ignore o read o #1) guards; result)
          | NONE =>
              let
                val outer = (!reads, !computation)
                val _ = reads := []
                val _ = computations := !computations + 1
                val _ = computation := !computations
                val result = compute term
                val made = !reads
                val _ = List.app (fn ((_, holder), _, previous) =>
                  holder := previous) made
                val guards = List.foldl (fn ((guard, truth, _), guards) =>
                  (guard, truth) :: guards) [] made
              in
                store stored guards result;
                (* a normal form is its own normal form there *)
                Option.app (fn theorem =>
                  if is_value (right theorem) then ()
                  else store (entries (right theorem)) guards NONE) result;
                reads := #1 outer;
                computation := #2 outer;
                List.app (ignore o read o #1) guards;
                result
              end
        end
      fun current term NONE = term
        | current _ (SOME theorem) = right theorem
      fun reflexive term NONE = Thm.REFL term
        | reflexive _ (SOME theorem) = theorem
      fun under guard holds normal term =
        let
          val outer = !path
          val assumptions = assume guard holds
        in
          normal term before (retract assumptions; path := outer)
        end
      (* The [n]th hole of a type in an abstraction is one variable in
         every abstraction, so that equal abstractions are equal terms and
         the rules' result on one is their result on the other. *)
      val hole_variables = ref (Redblackmap.mkDict
        (Lib.pair_compare (Type.compare, Int.compare)))
      fun hole_variable key =
        case Redblackmap.peek (!hole_variables, key) of
          SOME variable => variable
        | NONE =>
            let val variable = Term.genvar (#1 key) in
              hole_variables :=
                Redblackmap.insert (!hole_variables, key, variable);
              variable
            end
      (* the rules' results by abstraction and assumptions *)
      val results = ref (Redblackmap.mkDict
        (Lib.pair_compare (Term.compare, Lib.list_compare Term.compare)))
      (* Find free variables of the binder islands in an abstract RHS,
         before substituting the original operands back into it. *)
      val no_variables = HOLset.empty Term.compare
      fun scoped_variables term =
        if Term.is_abs term then Term.FVL [term] no_variables
        else if Term.is_comb term then
          let
            val seen = new_table ()
            fun visit node variables =
              if Term.is_var node orelse Term.is_const node orelse
                 not (SmtPointerTable.mark seen node) then variables
              else if Term.is_abs node then Term.FVL [node] variables
              else
                let val (operator, operand) = Term.dest_comb node in
                  visit operand (visit operator variables)
                end
          in visit term no_variables end
        else no_variables
      fun rules_result abstraction assumptions =
        let val key = (abstraction, List.map Thm.concl assumptions) in
          case Redblackmap.peek (!results, key) of
            SOME result => result
          | NONE =>
              let
                val theorem =
                  SOME (simpLib.SIMP_CONV simpset assumptions abstraction)
                  handle Feedback.HOL_ERR _ => NONE
                       | Conv.UNCHANGED => NONE
                val result = case theorem of
                    SOME theorem' =>
                      if Term.aconv (right theorem') abstraction then NONE
                      else SOME (theorem', Susp.delay (fn () =>
                        scoped_variables (right theorem')))
                  | NONE => NONE
              in
                results := Redblackmap.insert (!results, key, result);
                result
              end
        end
      (* the node's rules over its operands abstracted below [reach];
         the path's guards that share a free variable with the abstraction
         are its assumptions, and are read *)
      fun rules_step operands_ready term =
        let
          val reach = case head_name term of
              NONE => 0
            | SOME name => Option.getOpt (Redblackmap.peek (reaches, name), 0)
          val _ = if reach = 0 then raise Conv.UNCHANGED else ()
          val holes = new_table ()
          val bindings = ref []
          val typed = ref (Redblackmap.mkDict Type.compare)
          fun hole operand =
            case SmtPointerTable.lookup holes operand of
              SOME variable => variable
            | NONE =>
                let
                  val ty = Term.type_of operand
                  val n = Option.getOpt (Redblackmap.peek (!typed, ty), 0)
                  val _ = typed := Redblackmap.insert (!typed, ty, n + 1)
                  val variable = hole_variable (ty, n)
                in
                  SmtPointerTable.insert holes operand variable;
                  bindings := {redex = variable, residue = operand} ::
                    !bindings;
                  variable
                end
          (* The abstraction keeps [reach] levels below the node, a list
             equality's spines whole; a node met twice there (or in a
             guard) is one variable, so that it is kept once, not once per
             path to it. *)
          val visits = new_table ()
          fun atomic operand =
            Term.is_var operand orelse Term.is_const operand orelse
            is_value operand orelse Term.is_abs operand
          fun below spine level operand x =
            if spine andalso is_spine operand andalso
               List.exists (fn y => Portable.pointer_eq (x, y))
                 (spine_operands operand)
            then level else level - 1
          fun count spine level operand =
            if atomic operand orelse level = 0 then () else
            case SmtPointerTable.lookup visits operand of
              SOME visited => visited := !visited + 1
            | NONE =>
                (SmtPointerTable.insert visits operand (ref 1);
                 List.app (fn x => count spine
                     (below spine level operand x) x)
                   (#2 (boolSyntax.strip_comb operand)))
          fun cut spine level operand =
            if atomic operand andalso not (Term.is_abs operand)
            then operand
            else case SmtPointerTable.lookup visits operand of
              SOME (ref 1) =>
                let val (head, operands) = boolSyntax.strip_comb operand
                in Term.list_mk_comb (head, List.map (fn x =>
                     cut spine (below spine level operand x) x) operands)
                end
            | _ => hole operand
          val spine = boolSyntax.is_eq term andalso
            Lib.can listSyntax.dest_list_type
              (Term.type_of (boolSyntax.lhs term))
          val _ = count spine reach term
          val _ = List.app (fn (guard, _, _) => count false reach guard)
            (!path)
          val abstraction = cut spine reach term
          val free = Term.free_vars abstraction
          val assumptions = List.mapPartial (fn (guard, known, holds) =>
            let val guard' = cut false reach guard in
              if List.exists (fn v => List.exists (Term.aconv v) free)
                   (Term.free_vars guard')
              then SOME (known, Thm.ASSUME (if holds then guard'
                                          else boolSyntax.mk_neg guard'))
              else NONE
            end) (!path)
          val (theorem, scoped) =
            case rules_result abstraction (List.map #2 assumptions) of
              SOME result => result
            | NONE => raise Conv.UNCHANGED
          val _ = if operands_ready orelse null (!bindings) then ()
            else
              let val variables = Susp.force scoped in
                if List.exists (fn {redex, ...} =>
                    HOLset.member (variables, redex)) (!bindings)
                then raise Conv.UNCHANGED else ()
              end
          (* the result rests on the guards it has as hypotheses only *)
          val _ = List.app (fn (known, assumption) =>
            if HOLset.member (Thm.hypset theorem, Thm.concl assumption)
            then ignore (read known) else ()) assumptions
        in Thm.INST (!bindings) theorem end
      fun skeleton term =
        not (boolSyntax.is_cond term orelse boolSyntax.is_imp_only term)
      (* [term] by a law, its guard [guard_theorem] |- g = g' having
         become T or F *)
      fun chosen normal guard_theorem truth_theorem lift laws pick =
        let
          val guard_truth = case guard_theorem of
              NONE => truth_theorem
            | SOME theorem => Thm.TRANS theorem truth_theorem
          val (law, rest) = pick (is_true (right truth_theorem)) laws
          val step = Thm.TRANS (lift guard_truth) law
        in
          SOME (case rest of
              NONE => step
            | SOME branch =>
                (case normal branch of
                   NONE => step
                 | SOME theorem => Thm.TRANS step theorem))
        end
      (* a guard the path assumes, as the path's term (the kernel compares
         it with [guard'] along their operator spines).  It is read either
         way: a congruence over an open guard is not the normal form where
         the guard is assumed. *)
      fun assumed guard' =
        let val guard as (assumptions, _) = guard_of guard' in
          case (read guard, !assumptions) of
            (Open, _) => NONE
          | (_, []) => NONE
          | (_, (known, holds) :: _) =>
              SOME (Thm.TRANS (Thm.ALPHA guard' known)
                (if holds then Drule.EQT_INTRO (Thm.ASSUME known)
                 else Drule.EQF_INTRO
                   (Thm.ASSUME (boolSyntax.mk_neg known))))
        end
      (* [revisited] takes a congruence |- term = term' with term' rebuilt
         from changed operands to its normal form *)
      fun conditional normal revisited term =
        let
          val (guard, left, right_branch) = boolSyntax.dest_cond term
          val guard_theorem = normal guard
          val guard' = current guard guard_theorem
          val operator = Term.rator (Term.rator (Term.rator term))
          fun lift truth = Thm.AP_THM (Thm.AP_THM
            (Thm.AP_TERM operator truth) left) right_branch
          val laws = Library.law_specl cond_clauses [left, right_branch]
          fun pick true laws = (Thm.CONJUNCT1 laws, SOME left)
            | pick false laws = (Thm.CONJUNCT2 laws, SOME right_branch)
          fun decided truth =
            chosen normal guard_theorem truth lift laws pick
        in
          if is_true guard' orelse is_false guard'
          then decided (Thm.REFL guard')
          else case assumed guard' of
            SOME truth => decided truth
          | NONE =>
              let
                val left_theorem = under guard' true normal left
                val right_theorem = under guard' false normal right_branch
              in
                case (guard_theorem, left_theorem, right_theorem) of
                  (NONE, NONE, NONE) => NONE
                | _ =>
                    let
                      val left' = current left left_theorem
                      val right' = current right_branch right_theorem
                      val law = Library.law_specl cond_cong
                        [guard, guard', left, left', right_branch, right']
                    in
                      SOME (revisited (Thm.MP law (Thm.CONJ
                        (reflexive guard guard_theorem)
                        (Thm.CONJ
                           (Thm.DISCH guard' (reflexive left left_theorem))
                           (Thm.DISCH (boolSyntax.mk_neg guard')
                              (reflexive right_branch right_theorem))))))
                    end
              end
        end
      fun implication normal revisited term =
        let
          val (guard, body) = boolSyntax.dest_imp_only term
          val guard_theorem = normal guard
          val guard' = current guard guard_theorem
          val operator = Term.rator (Term.rator term)
          fun lift truth = Thm.AP_THM (Thm.AP_TERM operator truth) body
          (* (T ==> t = t) /\ (t ==> T = T) /\ (F ==> t = T) /\ ... *)
          val laws = Library.law_specl imp_clauses [body]
          fun pick true laws = (Thm.CONJUNCT1 laws, SOME body)
            | pick false laws =
                (Thm.CONJUNCT1 (Thm.CONJUNCT2 (Thm.CONJUNCT2 laws)), NONE)
          fun decided truth =
            chosen normal guard_theorem truth lift laws pick
        in
          if is_true guard' orelse is_false guard'
          then decided (Thm.REFL guard')
          else case assumed guard' of
            SOME truth => decided truth
          | NONE =>
              case (guard_theorem, under guard' true normal body) of
                (NONE, NONE) => NONE
              | (_, body_theorem) =>
                  let
                    val law = Library.law_specl imp_cong
                      [guard, guard', body, current body body_theorem]
                  in
                    SOME (revisited (Thm.MP law (Thm.CONJ
                      (reflexive guard guard_theorem)
                      (Thm.DISCH guard' (reflexive body body_theorem)))))
                  end
        end
      (* [theorem] |- l = r for l aconv [term]: |- term = r', r' normal *)
      fun continued term theorem =
        let
          val left = boolSyntax.lhs (Thm.concl theorem)
          val theorem = if Portable.pointer_eq (left, term) then theorem
            else Thm.TRANS (Thm.ALPHA term left) theorem
        in
          case engine (right theorem) of
            NONE => theorem
          | SOME rest => Thm.TRANS theorem rest
        end
      and other normal term =
        if boolSyntax.is_cond term then conditional normal revisited term
        else if boolSyntax.is_imp_only term
        then implication normal revisited term
        else NONE
      (* a node rebuilt from changed operands: the rules at it, as at a
         node met in the target (x ==> T, if b then x else x), found
         through its representative when an equal node was rebuilt
         before *)
      and revisited theorem =
        case memo (right theorem) (rewrite true) of
          NONE => theorem
        | SOME rest => Thm.TRANS theorem rest
      and engine term =
        SmtReplayCanon.shared_form
          {skeleton = skeleton, conv = conv, other = other,
           memo = outermost_first} term
      and conv term =
        evaluate is_value term handle Conv.UNCHANGED =>
          continued term (rules_step true term)
      and rewrite operands_ready term =
        Option.map (continued term)
          (SOME (rules_step operands_ready term)
           handle Conv.UNCHANGED => NONE)
      (* A rule may discard or regroup operands without computing their
         values. If its result would put a hole under a binder, compute
         the operands' normal forms before applying it. *)
      and outermost_first term compute =
        memo term (fn term =>
          case rewrite false term of
            NONE => compute term
          | result => result)
    in
      engine target
    end

  fun shared terms =
    SmtPointerTable.shared_enough 8 children
      {hint = SmtReplayImport.pointer_code 16, same = Portable.pointer_eq} terms

  (* The normal-form route of [on_normal_form] for a shared t: Failed
     carries prove's HOL_ERR, and whether it is final (t' = F with no
     context: |- t = F leaves no theorem to find); Declined, the normal
     forms are shared *)
  datatype attempt = Proved of Thm.thm | Failed of exn * bool | Declined

  (* [prove] reads the context too: the sharing test and the tree count
     take it with the term, and a shared context term is given to
     [prove] as its normal form c', its hypothesis c' then proved from
     c, so the theorem has the hypotheses [prove] would give on c.  The
     term's normal form is taken under the c': a context term the rules
     would substitute into the term arrives normalised, not as the tree
     of c. *)
  fun normal_attempt after_refusal rules context prove term =
    let
      fun normal context term =
        case normal_form rules context term of
          SOME theorem => theorem
        | NONE => Thm.REFL term
      val normals = List.map (fn c =>
        if after_refusal orelse shared [c] then normal [] c
        else Thm.REFL c) context
      val context' = List.map (boolSyntax.rhs o Thm.concl) normals
      val theorem = normal context' term
      val term' = boolSyntax.rhs (Thm.concl theorem)
      fun restore (normal, proved) =
        let val c' = boolSyntax.rhs (Thm.concl normal) in
          if Term.aconv (boolSyntax.lhs (Thm.concl normal)) c' orelse
             not (HOLset.member (Thm.hypset proved, c'))
          then proved
          else Drule.PROVE_HYP (Thm.EQ_MP normal
            (Thm.ASSUME (boolSyntax.lhs (Thm.concl normal)))) proved
        end
    in
      (* with a context, [prove] decides which of it the theorem keeps *)
      if not after_refusal andalso null context andalso
         Term.aconv term' boolSyntax.T then
        Proved (Thm.EQ_MP (Thm.SYM theorem) boolTheory.TRUTH)
      else if not (shared (term' :: context')) then
        Proved (List.foldl restore
          (Thm.EQ_MP (Thm.SYM theorem) (prove context' term')) normals)
        handle error as Feedback.HOL_ERR _ =>
          Failed (error, null context andalso Term.aconv term' boolSyntax.F)
      else Declined
    end

  fun attempt_or_original after_refusal rules context prove term =
    case normal_attempt after_refusal rules context prove term of
      Proved theorem => theorem
    | Failed (error, true) => raise error
    | Failed (_, false) => prove context term
    | Declined => prove context term

  fun on_normal_form rules context prove term =
    if shared (term :: context) then
      attempt_or_original false rules context prove term
    else prove context term

  fun after_budget_refusal rules context prove term =
    attempt_or_original true rules context prove term

  (* In the second pass, try a proof over variables for repeated large
     arguments. Count the applications outside binders once and retain
     their child views; opening a delayed term again can copy its children. *)
  fun on_named_operands prove fallback context target =
    let
      datatype operand = Leaf of Term.term | App of view
      withtype view =
        {source : Term.term, operator : operand, argument : operand,
         uses : int ref, tree_size : int, named : Term.term option ref}
      val nodes = SmtPointerTable.new
        {hint = SmtResource.pointer_code, initial = 31, plateau = 4093}
      val limit = SmtResource.max_bitblast_term_nodes
      fun tree_size (Leaf _) = 1
        | tree_size (App {tree_size, ...}) = tree_size
      fun collect source =
        if not (Term.is_comb source) then Leaf source
        else
          let
            val node as {uses, ...} =
              SmtPointerTable.memo nodes source (fn () =>
                let
                  val (operator, argument) = Term.dest_comb source
                  val operator' = collect operator
                  val argument' = collect argument
                in
                  {source = source, operator = operator',
                   argument = argument', uses = ref 0, named = ref NONE,
                   tree_size = Int.min (limit, 1 + tree_size operator' +
                     tree_size argument')}
                end)
          in
            uses := !uses + 1;
            App node
          end
      val root = collect target
      val premises = List.map collect context
      val distinct = SmtPointerTable.size nodes
      val threshold = (limit - distinct) div (2 * Int.max (1, distinct))
      val substitution = ref []
      fun original (Leaf term) = term
        | original (App {source, ...}) = source
      fun name (Leaf term) = term
        | name (App {source, operator, argument, uses, tree_size, named}) =
            case !named of
              SOME term => term
            | NONE =>
                let
                  val term =
                    if !uses > 1 andalso tree_size > threshold then
                      let val variable = Term.genvar (Term.type_of source) in
                        substitution := {redex = variable, residue = source}
                          :: !substitution;
                        variable
                      end
                    else
                      let
                        val rator = name operator
                        val rand = name argument
                      in
                        if Portable.pointer_eq (rator, original operator)
                           andalso Portable.pointer_eq
                             (rand, original argument)
                        then source else Term.mk_comb (rator, rand)
                      end
                in
                  named := SOME term;
                  term
                end
      val compact = name root
      val compact_context = List.map name premises
    in
      case !substitution of
        [] => fallback context target
      | theta =>
          let
            val candidate = SOME (prove compact_context compact)
              handle Feedback.HOL_ERR _ => NONE
          in
            case candidate of
              NONE => fallback context target
            | SOME theorem => Thm.INST theta theorem
          end
    end

end
