structure SmtLawMatch :> SmtLawMatch =
struct

  open HolKernel boolSyntax
  open smtstringTheory

  val ERR = Feedback.mk_HOL_ERR "SmtLawMatch"
  fun miss () = raise ERR "prove" "no associative-unit law applies"

  fun or_else first fallback =
    first () handle Feedback.HOL_ERR error =>
      if SmtResource.is_limit error then raise Feedback.HOL_ERR error
      else fallback ()

  fun first _ [] = miss ()
    | first apply (item :: rest) =
        or_else (fn () => apply item) (fn () => first apply rest)

  fun ty_const thy name = Term.prim_mk_const {Thy = thy, Name = name}
  fun string_const name = ty_const "smtstring" name

  val append = ty_const "list" "APPEND"
  val concat = string_const "smtstr_concat"
  val empty_string = mk_comb
    (string_const "SmtStr", listSyntax.mk_nil numSyntax.num)
  val epsilon = mk_comb (string_const "reglan_to_re", empty_string)
  val membership = string_const "smt_in_re"

  fun unit head =
    if same_const head append then
      SOME (listSyntax.mk_nil
        (listSyntax.dest_list_type (#1 (Type.dom_rng (type_of head)))))
    else if same_const head concat then SOME empty_string
    else if same_const head (string_const "reglan_concat") then SOME epsilon
    else if same_const head (string_const "reglan_union") then
      SOME (string_const "reglan_none")
    else if same_const head (string_const "reglan_inter") then
      SOME (string_const "reglan_all")
    else NONE

  fun operands head nil_term term =
    let
      fun add tm tail =
        if aconv tm nil_term then tail
        else case strip_comb tm of
          (operator, [left, right]) =>
            if same_const head operator then add left (add right tail)
            else tm :: tail
        | _ => tm :: tail
    in add term [] end

  fun segment head nil_term parts =
    let
      fun join [] = nil_term
        | join [part] = part
        | join (part :: rest) = list_mk_comb (head, [part, join rest])
    in join parts end

  (* This term is used only for matching. In particular regrouping a
     RegLan constructor requires an equivalence witness during transport. *)
  fun normal target =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun visit term = SmtPointerTable.memo seen term (fn () =>
        if not (is_comb term) then term
        else
          case strip_comb term of
            (head, [_, _]) =>
              (case unit head of
                 SOME nil_term =>
                   let
                     val parts = operands head nil_term term
                     fun visit_part part = operands head nil_term (visit part)
                   in
                     segment head nil_term (List.concat (map visit_part parts))
                   end
               | NONE => application term)
          | _ => application term)
      and application term =
        let val (operator, argument) = dest_comb term
        in mk_comb (visit operator, visit argument) end
    in visit target end

  (* Keep rigid heads and hide groups that can shrink to a single factor.
     The net only selects candidates, so its variables carry no equalities. *)
  fun key term =
    let
      fun project 0 t = genvar (type_of t)
        | project depth t =
            let val (head, args) = strip_comb t in
              if is_const head andalso not (Option.isSome (unit head))
              then list_mk_comb (head, map (project (depth - 1)) args)
              else genvar (type_of t)
            end
    in project 3 term end

  val premise_normalization = Conv.QCONV (Rewrite.PURE_REWRITE_CONV
    [boolTheory.EQ_CLAUSES, integerTheory.int_ge, integerTheory.int_gt,
     integerTheory.INT_INJ, integerTheory.INT_OF_NUM_LE,
     integerTheory.INT_OF_NUM_LT])

  fun conclusion_form term = rhs (concl (premise_normalization term))

  fun conclusion thm = #2 (strip_imp_only (concl (Drule.SPEC_ALL thm)))

  fun index laws =
    List.foldl (fn (law, net) =>
      Net.insert (key (normal (conclusion_form (conclusion law))), law) net)
      Net.empty laws

  (* Type.match_type_in_context omits identity substitutions. Record them
     here as well so later occurrences cannot rebind the same type. *)
  fun match_type pattern target types =
    Type.match_type_in_context pattern target types
    |> (fn matched =>
      List.foldl (fn (variable, bindings) =>
        if List.exists (fn {redex, ...} => redex = variable) bindings then
          bindings
        else {redex = variable, residue = variable} :: bindings)
        matched (Type.type_vars pattern))

  fun match pattern target (types, terms) continue =
    let
      val types = match_type (type_of pattern) (type_of target) types
      val state = (types, terms)
      fun rigid () =
        if is_comb pattern andalso is_comb target then
          let
            val (p_op, p_arg) = dest_comb pattern
            val (t_op, t_arg) = dest_comb target
          in match p_op t_op state
               (fn bindings => match p_arg t_arg bindings continue)
          end
        else if is_const pattern andalso is_const target andalso
                same_const pattern target then continue state
        else if aconv (Term.inst types pattern) target then continue state
        else miss ()
    in
      if is_var pattern then
        case List.find (fn {redex, ...} => aconv redex pattern) terms of
          SOME {residue, ...} =>
            if aconv residue target then continue state else miss ()
        | NONE =>
            continue (types, {redex = pattern, residue = target} :: terms)
      else
        case strip_comb pattern of
          (head, [_, _]) =>
            (case unit head of
               NONE => rigid ()
             | SOME nil_term =>
                 let
                   val actual_head = Term.inst types head
                   val actual_nil = Term.inst types nil_term
                 in
                   match_segments actual_head actual_nil
                     (operands head nil_term pattern)
                     (operands actual_head actual_nil target) state continue
                 end)
        | _ => rigid ()
    end
  and match_segments head nil_term patterns targets state continue =
    case (patterns, targets) of
      ([], []) => continue state
    | ([], _) => miss ()
    | (pattern :: rest, _) =>
        if is_var pattern then
          let
            fun split prefix suffix =
              or_else
                (fn () => match pattern (segment head nil_term (rev prefix))
                  state (fn next =>
                    match_segments head nil_term rest suffix next continue))
                (fn () => case suffix of
                   [] => miss ()
                 | part :: tail => split (part :: prefix) tail)
          in
            if null rest then match pattern (segment head nil_term targets)
              state continue
            else split [] targets
          end
        else case targets of
          [] => miss ()
        | target :: tail => match pattern target state (fn next =>
            match_segments head nil_term rest tail next continue)

  val equality_au = Conv.QCONV (Rewrite.PURE_REWRITE_CONV
    [Conv.GSYM listTheory.APPEND_ASSOC, listTheory.APPEND_NIL,
     CONJUNCT1 listTheory.APPEND,
     smtstr_concat_assoc, smtstr_concat_nil_left, smtstr_concat_nil_right])

  fun regex left right =
    if aconv left right then SmtRegLanProve.refl_between (left, right)
    else SmtRegLanProve.rewrite (SmtRegLanProve.mk_equiv (left, right))

  val observer_congruences =
    map (fn (name, theorem) => (string_const name, theorem))
      [("smtstr_indexof_re", cpcStringRewriteTheory.indexof_re_cong),
       ("smtstr_replace_re", cpcStringRewriteTheory.replace_re_cong),
       ("smtstr_replace_re_all", cpcStringRewriteTheory.replace_re_all_cong)]

  fun transport left right =
    if aconv left right then REFL left
    else
      case (strip_comb left, strip_comb right) of
        ((lhead, [l1,lre,l3]), (rhead, [r1,rre,r3])) =>
          (case List.find (fn (head, _) =>
             same_const head lhead andalso same_const head rhead)
             observer_congruences of
             SOME (_, schema) =>
               SmtRegLanProve.congruence_with_theorems [schema]
                 [transport l1 r1, regex lre rre, transport l3 r3]
                 (mk_eq (left, right))
           | NONE => transport_application left right)
      | ((lhead, [l1,l2]), (rhead, [r1,r2])) =>
          if same_const lhead SmtRegLanProve.equiv_tm andalso
             same_const rhead SmtRegLanProve.equiv_tm then
            SmtRegLanProve.congruence [regex l1 r1, regex l2 r2]
              (mk_eq (left, right))
          else if same_const lhead membership andalso
                  same_const rhead membership then
            let
              val words = transport l1 r1
              val align = AP_THM (AP_TERM lhead words) l2
              val change = SmtRegLanProve.congruence [regex l2 r2]
                (mk_eq (mk_comb (mk_comb (rhead, r1), l2), right))
            in TRANS align change end
          else transport_application left right
      | _ => transport_application left right
  and transport_application left right =
    let
      val lnorm = equality_au left
      val rnorm = equality_au right
      val lterm = rhs (concl lnorm)
      val rterm = rhs (concl rnorm)
      val middle =
        if aconv lterm rterm then REFL lterm
        else if is_comb lterm andalso is_comb rterm then
          let
            val (l_op, l_arg) = dest_comb lterm
            val (r_op, r_arg) = dest_comb rterm
          in MK_COMB (transport l_op r_op, transport l_arg r_arg) end
        else miss ()
    in TRANS lnorm (TRANS middle (SYM rnorm)) end

  fun arithmetic_condition term =
    if is_neg term then arithmetic_condition (dest_neg term)
    else if is_eq term then
      List.exists (fn ty => Type.compare (type_of (lhs term), ty) = EQUAL)
        [intSyntax.int_ty, numSyntax.num, realSyntax.real_ty]
    else List.exists (fn recognizes => recognizes term)
      [intSyntax.is_less, intSyntax.is_leq,
       numSyntax.is_less, numSyntax.is_leq,
       realSyntax.is_less, realSyntax.is_leq]

  fun condition_facts premises =
    let
      val whole = Susp.delay (fn () =>
        map (Conv.CONV_RULE premise_normalization) premises)
      val leaves = Susp.delay (fn () =>
        List.concat (map SmtSeqEquations.conjunctive_facts
          (List.filter (is_conj o concl) (Susp.force whole))))
      val arithmetic = Susp.delay (fn () =>
        List.filter (arithmetic_condition o concl)
          (Susp.force whole @ Susp.force leaves))
    in {original = premises, whole = whole, leaves = leaves,
        arithmetic = arithmetic} end

  datatype guard_proof = Proved of thm | NeedArithmetic of (unit -> thm)

  fun use_guard (Proved theorem) = theorem
    | use_guard (NeedArithmetic prove) = prove ()

  fun discharge (facts as {original, whole, leaves, arithmetic}) target =
    case List.find (fn theorem => aconv (concl theorem) target) original of
      SOME theorem => Proved theorem
    | NONE =>
        let
          val target_conv = premise_normalization target
          val goal = rhs (concl target_conv)
          fun exact fact =
            case SmtReplayCanon.transport_hypothesis target_conv fact of
              SOME theorem => theorem
            | NONE => miss ()
          fun from_given fact = EQ_MP (SYM target_conv)
            (EQ_MP (transport (concl fact) goal) fact)
          fun checked () =
            Proved (first (fn prove => prove ())
              [fn () => Drule.EQT_ELIM target_conv,
               fn () => first exact (Susp.force whole),
               fn () => first exact (Susp.force leaves),
               fn () => first from_given (Susp.force whole),
               fn () => first from_given (Susp.force leaves)])
          fun from_arithmetic () =
            let
              val facts = Susp.force arithmetic
              val implication = list_mk_imp (map concl facts, goal)
              val result = SmtArithProve.prove_projected_linear implication
            in EQ_MP (SYM target_conv) (Drule.LIST_MP facts result) end
          fun unresolved () =
            case Lib.total dest_conj target of
              SOME (left, right) =>
                let
                  val left = discharge facts left
                  val right = discharge facts right
                in
                  case (left, right) of
                    (Proved l, Proved r) => Proved (CONJ l r)
                  | _ => NeedArithmetic (fn () =>
                      CONJ (use_guard left) (use_guard right))
                end
            | NONE =>
                if arithmetic_condition goal then NeedArithmetic from_arithmetic
                else miss ()
        in or_else checked unresolved end

  fun search net premises defer restore target =
    let
      val target_conv = premise_normalization target
      val normalized = normal (rhs (concl target_conv))
      fun apply law =
        let
          val schema = Drule.SPEC_ALL law
          val (_, result) = strip_imp_only (concl schema)
          val pattern = normal (conclusion_form result)
          fun finish (types, terms) =
            let
              val bindings = map (fn {redex, residue} =>
                {redex = Term.inst types redex, residue = residue}) terms
              val instance = Drule.INST_TY_TERM (bindings, types) schema
              val (guards, result) = strip_imp_only (concl instance)
              val proofs = map (discharge premises) guards
              fun proof () =
                let
                  val derived = Drule.LIST_MP (map use_guard proofs) instance
                  val result_conv = premise_normalization result
                  val bridge = transport (rhs (concl result_conv))
                    (rhs (concl target_conv))
                in restore (EQ_MP
                  (TRANS result_conv (TRANS bridge (SYM target_conv))) derived)
                end
            in
              if List.exists (fn NeedArithmetic _ => true | _ => false) proofs
              then defer proof else proof ()
            end
        in match pattern normalized ([], []) finish end
    in first apply (Net.match (key normalized) net) end

  fun prove net premises target =
    let
      val facts = condition_facts premises
      val waiting = ref ([] : (unit -> thm) list)
      fun defer proof = (waiting := proof :: !waiting; miss ())
      fun attempt restore target = search net facts defer restore target
      fun reverse () =
        if is_eq target then
          let val (left, right) = dest_eq target in
            if aconv left right then miss ()
            else attempt SYM (mk_eq (right, left))
          end
        else
          case Lib.total SmtRegLanProve.dest_equiv target of
            SOME (left, right) =>
              if aconv left right then miss ()
              else attempt SmtRegLanProve.sym
                (SmtRegLanProve.mk_equiv (right, left))
          | NONE => miss ()
    in
      (* Prefer a match proved by the given facts. An unfinished assignment
         retains those proofs and is resumed only if every missing fact
         can be supplied by arithmetic. *)
      or_else (fn () => or_else (fn () => attempt Lib.I target) reverse)
        (fn () => first (fn proof => proof ()) (rev (!waiting)))
    end

  val checked_laws = Susp.delay (fn () =>
    index (Drule.CONJUNCTS cpcStringRewriteTheory.string_laws))

  fun string_laws premises =
    SmtResource.with_resource_step_time "String" "laws" (fn target =>
      (SmtResource.check_nodes "laws" SmtResource.term_nodes_up_to
         SmtResource.max_bitblast_term_nodes target;
       prove (Susp.force checked_laws) premises target))

  fun string_implication target =
    let
      val (guards, result) = strip_imp_only target
      val theorem = string_laws (map ASSUME guards) result
    in List.foldr (fn (guard, proof) => DISCH guard proof) theorem guards end
end
