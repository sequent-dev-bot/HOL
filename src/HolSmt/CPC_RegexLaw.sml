(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_RegexLaw : sig
  val handles : CPC_Proof.law -> bool
  val premise_rule : CPC_Proof.law -> bool
  val fixed_membership : Term.term -> Term.term -> Thm.thm
  val prove : CPC_Proof.law -> (unit -> CPC_Proof.term_provenance list) ->
    Thm.thm list -> Term.term list -> Term.term option -> Thm.thm
end =
struct
  open CPC_Proof cpcStringTheory smtstringTheory
  open boolSyntax Thm Conv Drule

  val ERR = Feedback.mk_HOL_ERR "CPC_RegexLaw"

  fun premise_rule ReInter = true
    | premise_rule ReConcat = true
    | premise_rule ReUnfoldNeg = true
    | premise_rule ReUnfoldNegConcatFixed = true
    | premise_rule _ = false

  fun handles ReEqElim = true
    | handles ReInterInclusion = true
    | handles ReUnionInclusion = true
    | handles StrInReConsume = true
    | handles StrInReConcatStarChar = true
    | handles StrInReSigma = true
    | handles StrInReSigmaStar = true
    | handles StrIndexofReEval = true
    | handles law = premise_rule law

  fun constant theory name = Term.prim_mk_const {Thy = theory, Name = name}
  val string_const = constant "smtstring"
  val member = string_const "smt_in_re"
  val concat = string_const "reglan_concat"
  val equiv = string_const "reglan_equiv"
  val star = string_const "reglan_star"
  val string_concat = string_const "smtstr_concat"
  val length = constant "cpcString" "cpc_re_length"
  val sigma = constant "cpcString" "cpc_sigma_size"

  fun unary head tm =
    let val (operator, argument) = Term.dest_comb tm
    in
      if Term.same_const head operator then argument
      else raise ERR "unary" "unexpected operator"
    end

  fun binary head tm =
    let val (left, right) = Term.dest_comb tm
    in (unary head left, right) end

  fun join head (left, right) = Term.list_mk_comb (head, [left, right])

  fun evaluate operator operand =
    bossLib.EVAL (Term.mk_comb (operator, operand))

  fun right theorem = rhs (concl theorem)

  fun fixed_size regex =
    let
      val theorem = evaluate length regex
      val _ = optionSyntax.dest_some (right theorem)
    in theorem end

  val show_length = Rewrite.PURE_REWRITE_RULE
    [GSYM integerTheory.INT_ADD, GSYM smtstr_len_def]

  fun fixed_membership string regex =
    let
      val fact = fixed_size regex
      val schema = MATCH_MP cpc_re_length_membership fact
      val (membership, _) = dest_imp (concl schema)
      val instance = INST_TY_TERM
        (Term.match_term membership (join member (string, regex))) schema
    in show_length instance end

  (* CPC applications are parsed left-associated. Count the arguments in
     the source occurrence so an explicitly nested first argument stays
     intact when selecting the first child and the rest. *)
  fun components source regex =
    let
      fun take 1 tm tail = tm :: tail
        | take count tm tail =
            let val (left, right) = binary concat tm
            in take (count - 1) left (right :: tail) end
    in
      case source of
        [ApplicationProvenance ("not",
          [ApplicationProvenance ("str.in_re",
            [_, ApplicationProvenance ("re.++", arguments)])])] =>
            if List.length arguments >= 2
            then take (List.length arguments) regex []
            else raise ERR "components" "expected a concatenation"
      | _ =>
          let val (left, right) = binary concat regex in [left, right] end
    end

  fun refl_regex tm =
    PART_MATCH Lib.I reglan_equiv_refl (join equiv (tm, tm))

  (* The parser joins an n-ary application to the left. At each new
     operand, lift the previous cut and rotate once to leave the first
     operand separate. The leaves here are fresh variables. *)
  fun expose_cut left first rest =
    let
      val initial = refl_regex (join concat (left, first))
      fun rotate (next, previous) =
        let
          val lifted = MATCH_MP reglan_concat_equiv
            (CONJ previous (refl_regex next))
          val (_, next_left) = binary equiv (concl lifted)
          val rotation = PART_MATCH (Lib.fst o binary equiv)
            reglan_equiv_concat_assoc next_left
        in MATCH_MP reglan_equiv_trans (CONJ lifted rotation) end
    in List.foldl rotate initial rest end

  val antecedent = Lib.fst o dest_imp

  fun abstract_operand tm =
    let val variable = Term.genvar (Term.type_of tm)
    in (variable, {redex = variable, residue = tm}) end

  fun negative_member string regex = mk_neg (join member (string, regex))

  fun unfold_concat source fixed reverse premise string regex =
    let
      val (word, restore_word) = abstract_operand string
      val actual = if reverse then
          let val (left, right) = binary concat regex in [left, right] end
        else components (source ()) regex
      val (leaves, restore) = ListPair.unzip (List.map abstract_operand actual)
      val (first, second, rest) =
        case leaves of
          first :: second :: rest => (first, second, rest)
        | _ => raise ERR "unfold_concat" "expected a concatenation"
      val cut = expose_cut first second rest
      val (outer, split) = binary equiv (concl cut)
      val initial = negative_member word outer
      val member_equiv = PART_MATCH lhs (MATCH_MP smt_in_re_equiv cut)
        (join member (word, outer))
      val split_premise = EQ_MP (AP_TERM negation member_equiv) (ASSUME initial)
      fun apply schema =
        DISCH initial (MP (PART_MATCH antecedent schema
          (negative_member word split)) split_premise)
      fun finish theorem = MP (INST (restore_word :: restore) theorem) premise
    in
      if fixed then
        let
          val chosen = if reverse then second else first
          val sized = fixed_size
            (if reverse then List.last actual else List.hd actual)
          val n = optionSyntax.dest_some (right sized)
          val index = Term.genvar numSyntax.num
          val side = mk_eq (Term.mk_comb (length, chosen),
                            optionSyntax.mk_some index)
          val schema =
            if reverse then cpc_re_unfold_neg_fixed_rev
            else cpc_re_unfold_neg_fixed
          val conditional = DISCH side (apply (MATCH_MP schema (ASSUME side)))
          val theorem = show_length
            (INST [{redex = index, residue = n}] conditional)
          val theorem = INST (restore_word :: restore) theorem
        in MP (MP theorem sized) premise end
      else finish (apply cpc_re_unfold_neg_concat)
    end

  fun unfold source fixed reverse premise =
    let
      val (string, regex) = binary member (dest_neg (concl premise))
    in
      case if fixed then NONE else Lib.total (unary star) regex of
        SOME r =>
          let
            val (word, restore_word) = abstract_operand string
            val (body, restore_body) = abstract_operand r
            val schema = PART_MATCH antecedent cpc_re_unfold_neg_star
              (negative_member word (Term.mk_comb (star, body)))
          in MP (INST [restore_word, restore_body] schema) premise end
      | NONE => unfold_concat source fixed reverse premise string regex
    end

  fun direction tm =
    if Term.aconv tm T then true
    else if Term.aconv tm F then false
    else raise ERR "direction" "the direction must be a Boolean literal"

  fun inclusion inter target =
    let
      val (left, _) = binary equiv target
      val operator = string_const
        (if inter then "reglan_inter" else "reglan_union")
      val (r, complement) = binary operator left
      val t = unary (string_const "reglan_comp") complement
      val (schema, operands) =
        if inter then (cpc_re_inter_inclusion, (r, t))
        else (cpc_re_union_inclusion, (t, r))
    in MATCH_MP schema (SmtRegLanDecide.subset_prove operands) end

  fun sigma_size regex = evaluate sigma regex

  fun prove_sigma starred left =
    let
      val (_, regex) = binary member left
      val size = sigma_size (if starred then unary star regex else regex)
      val schema =
        if starred then
          let
            val specialized = MATCH_MP cpc_re_sigma_star size
            val condition = Lib.fst (dest_imp (concl specialized))
          in MP specialized (EQT_ELIM (bossLib.EVAL condition)) end
        else MATCH_MP cpc_re_sigma size
      val theorem = PART_MATCH lhs schema left
    in
      if starred then theorem
      else CONV_RULE
        (RAND_CONV (Rewrite.PURE_REWRITE_CONV [boolTheory.COND_CLAUSES]))
        theorem
    end

  fun star_char left target =
    let
      val (word, regex) = binary member left
      val _ = binary string_concat word
      val size = fixed_size (unary star regex)
      val split = MATCH_MP cpc_re_concat_star_char size
      val conv = Rewrite.PURE_REWRITE_CONV [split, boolTheory.CONJ_ASSOC]
      val l = conv left
      val r = conv target
    in TRANS l (TRANS (ALPHA (right l) (right r)) (SYM r)) end

  fun equation ReInterInclusion target = inclusion true target
    | equation ReUnionInclusion target = inclusion false target
    | equation law target =
    let val (left, rhs) = dest_eq target in
      case law of
        ReEqElim => PART_MATCH lhs cpc_re_eq_elim left
      | StrInReConsume =>
          if Term.aconv rhs F then SmtRegLanDecide.empty_residual_conv left
          else SmtRegLanDecide.shifted_equiv (left, rhs)
      | StrInReConcatStarChar => star_char left rhs
      | StrInReSigma => prove_sigma false left
      | StrInReSigmaStar => prove_sigma true left
      | StrIndexofReEval =>
          (case boolSyntax.strip_comb left of
             (head, [_, _, _]) =>
               if Term.same_const head (string_const "smtstr_indexof_re")
               then SmtStringProve.closed_eval_prove target
               else raise ERR "equation" "expected str.indexof_re"
           | _ => raise ERR "equation" "expected str.indexof_re")
      | _ => raise ERR "equation" "expected a regular-expression equation"
    end

  fun prove law sources premises args target =
    case (law, premises, args, target) of
      (ReInter, [left, right], [], _) =>
        MATCH_MP (MATCH_MP cpc_re_inter left) right
    | (ReConcat, [], [], _) => cpc_re_concat_empty
    | (ReConcat, first :: rest, [], _) =>
        List.foldl (fn (right, left) =>
          MATCH_MP (MATCH_MP cpc_re_concat left) right) first rest
    | (ReUnfoldNeg, [premise], [], _) =>
        unfold sources false false premise
    | (ReUnfoldNegConcatFixed, [premise], [rev], _) =>
        unfold sources true (direction rev) premise
    | (_, [], [argument], SOME target) =>
        if Library.same_term target argument then equation law argument
        else raise ERR "prove" "the equation argument differs from the target"
    | _ => raise ERR "prove" "invalid regular-expression rule operands"
end
