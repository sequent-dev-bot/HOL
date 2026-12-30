(* Checked extensional regular-language relations shared by proof formats.
   Source HOL equality on the regex syntax datatype remains intensional. *)

structure SmtRegLanProve =
struct
  val ERR = Feedback.mk_HOL_ERR "SmtRegLanProve"

  val reglan_ty =
    Type.mk_thy_type {Thy = "smtstring", Tyop = "reglan", Args = []}
  val equiv_tm = Term.prim_mk_const
    {Thy = "smtstring", Name = "reglan_equiv"}

  fun mk_equiv (left, right) =
    Term.list_mk_comb (equiv_tm, [left, right])

  fun dest_equiv proposition =
    case boolSyntax.strip_comb proposition of
      (head, [left, right]) =>
        if Term.same_const head equiv_tm then (left, right)
        else raise ERR "dest_equiv" "not regular-language equivalence"
    | _ => raise ERR "dest_equiv" "not regular-language equivalence"

  val is_equiv = Lib.can dest_equiv

  fun proof_equality (left, right) =
    if Type.compare (Term.type_of left, reglan_ty) = EQUAL then
      mk_equiv (left, right)
    else boolSyntax.mk_eq (left, right)

  fun specialize project law =
    let
      val generic = Drule.SPEC_ALL law
      val pattern = project (Thm.concl generic)
    in
      fn target =>
        Drule.INST_TY_TERM (Term.match_term pattern target) generic
    end

  val refl =
    let
      val theorem = Drule.SPEC_ALL smtstringTheory.reglan_equiv_refl
      val variable = #1 (dest_equiv (Thm.concl theorem))
    in fn regex => Thm.INST [{redex = variable, residue = regex}] theorem end

  fun apply law =
    let val instance = specialize (#1 o boolSyntax.dest_imp) law
    in fn premise => Thm.MP (instance (Thm.concl premise)) premise end

  fun new_operand_equality () =
    let val order = Susp.delay SmtReplayTermBridge.new_term_order in
      fn (left, right) => Portable.pointer_eq (left, right) orelse
        (Susp.force order) (left, right) = EQUAL
    end

  val from_equality = apply smtstringTheory.reglan_eq_imp_equiv

  fun refl_between (left, right) =
    if Portable.pointer_eq (left, right) then refl left
    else from_equality (SmtReplayTermBridge.nodewise_equality left right)

  val sym = apply smtstringTheory.reglan_equiv_sym

  val trans =
    let
      val law = Drule.SPEC_ALL smtstringTheory.reglan_equiv_trans
      val (first, second) = boolSyntax.dest_conj
        (#1 (boolSyntax.dest_imp (Thm.concl law)))
      val (a, b) = dest_equiv first
      val (_, c) = dest_equiv second
      fun bind redex residue = {redex = redex, residue = residue}
    in
      fn first => fn second =>
        let
          val (left, middle) = dest_equiv (Thm.concl first)
          val (other, right) = dest_equiv (Thm.concl second)
          val rule = Thm.INST [bind a left, bind b middle, bind c right] law
          val premises = Thm.CONJ first second
        in
          if Portable.pointer_eq (middle, other) then Thm.MP rule premises
          else SmtReplayTermBridge.match_mp rule premises
        end
    end

  val congruence_theorems =
    [smtstringTheory.reglan_eq_imp_equiv,
     smtstringTheory.reglan_equiv_refl,
     smtstringTheory.reglan_equiv_sym,
     smtstringTheory.reglan_equiv_trans,
     smtstringTheory.reglan_equiv_equiv_eq,
     smtstringTheory.reglan_concat_equiv,
     smtstringTheory.reglan_union_equiv,
     smtstringTheory.reglan_inter_equiv,
     smtstringTheory.reglan_diff_equiv,
     smtstringTheory.reglan_comp_equiv,
     smtstringTheory.reglan_star_equiv,
     smtstringTheory.reglan_plus_equiv,
     smtstringTheory.reglan_opt_equiv,
     smtstringTheory.reglan_power_equiv,
     smtstringTheory.reglan_loop_equiv,
     smtstringTheory.reglan_cond_cong,
     smtstringTheory.smt_in_re_equiv_eq,
     smtstringTheory.smt_in_re_cong]

  fun metis facts target =
    SmtResource.with_metis_limit
      (HOLFlags.with_flags [(metisTools.metis_trace, 0)]
        (metisLib.METIS_PROVE facts)) target

  (* Match the constructor shapes without comparing the expanded operands
     at repeated occurrences. The checked conclusion bridge verifies that
     those occurrences agree. *)
  fun match_consequence pattern target =
    let
      val seen = ref Term.empty_tmset
      val copies = ref []
      fun separate term =
        if Term.is_var term then
          if HOLset.member (!seen, term) then
            let val fresh = Term.genvar (Term.type_of term)
            in copies := fresh :: !copies; fresh end
          else (seen := HOLset.add (!seen, term); term)
        else if Term.is_comb term then
          let val (operator, argument) = Term.dest_comb term in
            Term.mk_comb (separate operator, separate argument)
          end
        else term
      val (substitution, types) = Term.match_term (separate pattern) target
      val copies = List.map (Term.inst types) (!copies)
      val bindings = List.filter (fn {redex, ...} =>
        not (List.exists (Term.aconv redex) copies)) substitution
    in
      (bindings, types)
    end

  fun instantiate_congruence schemas premises target =
    let
      val same = new_operand_equality ()
      fun exact proposition =
        case List.find (fn theorem => same (proposition, Thm.concl theorem))
               premises of
          SOME theorem => SmtReplayTermBridge.align_conclusion
            proposition theorem
        | NONE =>
            (case Lib.total boolSyntax.dest_conj proposition of
               SOME (left, right) => Thm.CONJ (exact left) (exact right)
             | NONE =>
                 case Lib.total dest_equiv proposition of
                   SOME pair => refl_between pair
                 | NONE =>
                     let val (left, right) = boolSyntax.dest_eq proposition in
                       SmtReplayTermBridge.nodewise_equality left right
                     end)
      fun instantiate schema =
        let
          val generic = Drule.SPEC_ALL schema
          val (_, consequence) = boolSyntax.strip_imp (Thm.concl generic)
          val instance = Drule.INST_TY_TERM
            (match_consequence consequence target) generic
          val (antecedents, consequence) = boolSyntax.strip_imp
            (Thm.concl instance)
          val bridge = SmtReplayTermBridge.nodewise_equality consequence target
          val theorem = Drule.LIST_MP (List.map exact antecedents) instance
        in Thm.EQ_MP bridge theorem end
    in
      Lib.tryfind instantiate schemas
    end

  fun congruence_with_theorems schemas premises target =
    SmtResource.or_else
      (fn () => instantiate_congruence schemas premises target)
      (fn () => metis (premises @ schemas) target)

  fun congruence premises target =
    congruence_with_theorems congruence_theorems premises target

  fun rewrite target =
    let val (left, right) = dest_equiv target in
      if Portable.pointer_eq (left, right) then refl left
      else SmtResource.or_else
        (fn () => SmtRegLanDecide.equiv_prove (left, right))
        (fn () => instantiate_congruence congruence_theorems [] target)
    end

  val loop_expansion =
    let
      val loop = Term.prim_mk_const {Thy = "smtstring", Name = "reglan_loop"}
      val operand = Term.genvar reglan_ty
      val evaluate = Susp.delay (fn () =>
        computeLib.CBV_CONV (computeLib.add_thms
          [smtstringTheory.reglan_concat_power_def,
           smtstringTheory.reglan_power_union_def,
           smtstringTheory.reglan_power_union_pair_def]
          (computeLib.copy (computeLib.the_compset ()))))
    in
      fn target =>
        let
          val (source, destination) = dest_equiv target
          val (head, args) = boolSyntax.strip_comb source
          val (regex, lo, hi) =
            case args of
              [r, l, h] =>
                if Term.same_const head loop andalso
                   numSyntax.is_numeral l andalso numSyntax.is_numeral h
                then (r, l, h)
                else raise ERR "loop_expansion" "expected an indexed re.loop"
            | _ => raise ERR "loop_expansion" "expected an indexed re.loop"
          val law = Drule.SPECL [operand, lo, hi]
            smtstringTheory.reglan_equiv_loop_powers
          (* Expand the indexed operations without evaluating the operand. *)
          val expanded = Conv.CONV_RULE
            (Conv.RAND_CONV (Susp.force evaluate)) law
          val theorem = Thm.INST [{redex = operand, residue = regex}] expanded
        in
          SmtResource.or_else
            (fn () => SmtReplayTermBridge.align_conclusion target theorem)
            (fn () =>
              let val (_, canonical) = dest_equiv (Thm.concl theorem) in
                trans theorem (rewrite (mk_equiv (canonical, destination)))
              end)
        end
    end

  fun is_conditional_equiv proposition =
    case Lib.total dest_equiv proposition of
      SOME (left, right) =>
        boolSyntax.is_cond left orelse boolSyntax.is_cond right
    | NONE => false

  val conditional_rules = SmtSharedSimp.rules (simpLib.++
    (simpLib.empty_ss,
     simpLib.rewrites [boolTheory.COND_CLAUSES, boolTheory.COND_ID]))

  (* Optional endpoint normalization. The ordinary RegLan prover still
     receives the original terms at its existing call sites. *)
  fun rewrite_conditional target =
    let
      val (left, right) = dest_equiv target
      fun normalize term =
        if boolSyntax.is_cond term then
          SmtSharedSimp.normal_form conditional_rules [] term
        else NONE
    in
      case (normalize left, normalize right) of
        (NONE, NONE) => raise ERR "rewrite_conditional" "unchanged endpoints"
      | (left_eq, right_eq) =>
          let
            val lth = Option.getOpt (left_eq, Thm.REFL left)
            val rth = Option.getOpt (right_eq, Thm.REFL right)
            val l = boolSyntax.rhs (Thm.concl lth)
            val r = boolSyntax.rhs (Thm.concl rth)
          in
            if Portable.pointer_eq (l, r) then
              from_equality (Thm.TRANS lth (Thm.SYM rth))
            else
              let
                val bridge = Thm.MK_COMB (Thm.AP_TERM equiv_tm lth, rth)
                val normalized = boolSyntax.rhs (Thm.concl bridge)
              in Thm.EQ_MP (Thm.SYM bridge) (rewrite normalized) end
          end
    end
end
