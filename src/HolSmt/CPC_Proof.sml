(* Proof reconstruction for cvc5 CPC: proof representation and rule registry. *)

structure CPC_Proof =
struct

  datatype rule_namespace = ProofRule | RareRewrite

  datatype proof_version_support = CVCVersions of string list

  datatype law = XorElim1 | XorElim2 | NotXorElim1 | NotXorElim2
    | ArraysReadOverWriteContra
    | SetsSingletonInj
    | QuantMiniscopeIte
    | ArithMultTangent
    | PairwiseCong
    | DistinctTrue
    | DistinctCardConflict
    | BvPolyNormEq
    | StringLengthNonEmpty
    | ConcatEq
    | ConcatCsplit
    | ConcatSplit
    | ConcatLprop
    | ConcatCprop
    | StringDecompose
    | ExistsStringLength
    | StringCodeInj
    | StringSeqUnitInj
    | StringExt
    | ReInter
    | ReConcat
    | ReUnfoldNeg
    | ReUnfoldNegConcatFixed
    | ReEqElim
    | ReInterInclusion
    | ReUnionInclusion
    | StrInReConsume
    | StrInReConcatStarChar
    | StrInReSigma
    | StrInReSigmaStar
    | StrIndexofReEval
    | BvRepeatElim
    | BvUmuloElim
    | BvSmuloElim
    | UbvToIntElim
    | IntToBvElim

  (* One constructor per registered replay handler, named H followed by the
     handler in CamelCase.  [handler_name] is the string view. *)
  datatype replay_handler =
      HAciNorm | HAlphaEquiv | HAndElim | HAndIntro
      | HArithMultAbsComparison | HArithMultNeg | HArithMultPos
      | HArithMultSign | HArithReduction | HArithRel | HArithRule
      | HArithSumUb | HArithTrichotomy | HArraysExt
      | HArraysReadOverWrite | HArraysSelectConst | HBetaReduce
      | HBvBitwiseSlicing
      | HBvPolyNorm
      | HCnf
      | HCong | HContra | HCoreLaw of law | HDatatype | HDatatypeEq | HDtCycle
      | HDtSplit | HEqRefl
      | HEqResolve | HEquivElim1 | HEquivElim2 | HEvaluate | HExistsElim
      | HFactoring | HFalseElim | HFalseIntro | HHoCong | HImpliesElim
      | HInstantiate | HIntTightLb | HIntTightUb | HIteElim1 | HIteElim2
      | HIteEq | HLambdaElim
      | HModusPonens | HNotAnd | HNotEquivElim1 | HNotEquivElim2
      | HNotImpliesElim1 | HNotImpliesElim2 | HNotIteElim1 | HNotIteElim2
      | HNotNotElim | HNotOrElim | HProcessScope | HQuantDtSplit
      | HQuantRewrite | HQuantUnusedVars | HRefl
      | HReordering | HResolution | HRewrite | HScope | HSeqRewrite
      | HSetsExt | HSetsRewrite | HSkolemize | HSplit | HStepProve | HString
      | HSymm | HTrans
      | HTrueElim | HTrueIntro | HTrust

  fun handler_name h =
    case h of
      HAciNorm => "aci_norm"
    | HAlphaEquiv => "alpha_equiv"
    | HAndElim => "and_elim"
    | HAndIntro => "and_intro"
    | HArithMultAbsComparison => "arith_mult_abs_comparison"
    | HArithMultNeg => "arith_mult_neg"
    | HArithMultPos => "arith_mult_pos"
    | HArithMultSign => "arith_mult_sign"
    | HArithReduction => "arith_reduction"
    | HArithRel => "arith_rel"
    | HArithRule => "arith_rule"
    | HArithSumUb => "arith_sum_ub"
    | HArithTrichotomy => "arith_trichotomy"
    | HArraysExt => "arrays_ext"
    | HArraysReadOverWrite => "arrays_read_over_write"
    | HArraysSelectConst => "arrays_select_const"
    | HBetaReduce => "beta_reduce"
    | HBvBitwiseSlicing => "bv_bitwise_slicing"
    | HBvPolyNorm => "bv_poly_norm"
    | HCnf => "cnf"
    | HCong => "cong"
    | HContra => "contra"
    | HCoreLaw _ => "core_law"
    | HDatatype => "datatype"
    | HDatatypeEq => "datatype_eq"
    | HDtCycle => "dt_cycle"
    | HDtSplit => "dt_split"
    | HEqRefl => "eq_refl"
    | HEqResolve => "eq_resolve"
    | HEquivElim1 => "equiv_elim1"
    | HEquivElim2 => "equiv_elim2"
    | HEvaluate => "evaluate"
    | HExistsElim => "exists_elim"
    | HFactoring => "factoring"
    | HFalseElim => "false_elim"
    | HFalseIntro => "false_intro"
    | HHoCong => "ho_cong"
    | HImpliesElim => "implies_elim"
    | HInstantiate => "instantiate"
    | HIntTightLb => "int_tight_lb"
    | HIntTightUb => "int_tight_ub"
    | HIteElim1 => "ite_elim1"
    | HIteElim2 => "ite_elim2"
    | HIteEq => "ite_eq"
    | HLambdaElim => "lambda_elim"
    | HModusPonens => "modus_ponens"
    | HNotAnd => "not_and"
    | HNotEquivElim1 => "not_equiv_elim1"
    | HNotEquivElim2 => "not_equiv_elim2"
    | HNotImpliesElim1 => "not_implies_elim1"
    | HNotImpliesElim2 => "not_implies_elim2"
    | HNotIteElim1 => "not_ite_elim1"
    | HNotIteElim2 => "not_ite_elim2"
    | HNotNotElim => "not_not_elim"
    | HNotOrElim => "not_or_elim"
    | HProcessScope => "process_scope"
    | HQuantDtSplit => "quant_dt_split"
    | HQuantRewrite => "quant_rewrite"
    | HQuantUnusedVars => "quant_unused_vars"
    | HRefl => "refl"
    | HReordering => "reordering"
    | HResolution => "resolution"
    | HRewrite => "rewrite"
    | HScope => "scope"
    | HSeqRewrite => "seq_rewrite"
    | HSetsExt => "sets_ext"
    | HSetsRewrite => "sets_rewrite"
    | HSkolemize => "skolemize"
    | HSplit => "split"
    | HStepProve => "step_prove"
    | HString => "string"
    | HSymm => "symm"
    | HTrans => "trans"
    | HTrueElim => "true_elim"
    | HTrueIntro => "true_intro"
    | HTrust => "trust"

  type proof_rule = {
    name : string,
    namespace : rule_namespace,
    version_support : proof_version_support,
    replay_handler : replay_handler
  }

  (* The frozen CPC vocabulary was captured and replayed with cvc5 1.3.4.
     These are the versions whose dialect was actually measured; a patch
     release does not change it, so the whole 1.3 series counts as tested.
     Another version is admitted here once its matrix has been recaptured and
     replayed.  Until then it is not rejected: `resolve_version` warns and
     replays it under the nearest measured dialect. *)
  val supported_cvc_versions = ["1.3.4"]

  (* Push negation through the source block and select its variables.
     Keep earlier witnesses as variables in each later predicate. The
     choice equalities justify these placeholders in the resulting proof. *)
  fun cpc_skolem_selection immediate_count theorem =
    let
      val ERR = Feedback.mk_HOL_ERR "CPC_Proof" "cpc_skolem_selection"
      val _ = if immediate_count > 0 then ()
        else raise ERR "expected a positive immediate FORALL binder count"
      val conclusion = Thm.concl theorem
      val quantified =
        if boolSyntax.is_neg conclusion then boolSyntax.dest_neg conclusion
        else raise ERR
          "expected ~FORALL theorem conclusion with at least one binder"
      fun immediate_variables 0 _ variables = List.rev variables
        | immediate_variables remaining tm variables =
            (case Lib.total boolSyntax.dest_forall tm of
               SOME (variable, body) =>
                 immediate_variables (remaining - 1) body
                   (variable :: variables)
             | NONE => raise ERR
                 "immediate FORALL binder count exceeds theorem binder spine")
      val variables = immediate_variables immediate_count quantified []
      fun push_not_foralls [] tm = Conv.ALL_CONV tm
        | push_not_foralls (_ :: rest) tm =
            if boolSyntax.is_neg tm andalso
               boolSyntax.is_forall (boolSyntax.dest_neg tm)
            then
              Conv.THENC
                (Conv.HO_REWR_CONV boolTheory.NOT_FORALL_THM,
                 Conv.BINDER_CONV (push_not_foralls rest)) tm
            else raise ERR "malformed leading ~FORALL binder spine"
      val prenexed = Conv.CONV_RULE
        (push_not_foralls variables) theorem
      fun select_exact [] thm choices =
            {theorem = thm, choices = List.rev choices}
        | select_exact (_ :: rest) thm choices =
            let
              val (variable, body) = boolSyntax.dest_exists (Thm.concl thm)
              val slot = Term.genvar (Term.type_of variable)
              val choice = boolSyntax.mk_select (variable, body)
              val equation = Thm.ASSUME (boolSyntax.mk_eq (choice, slot))
              val template = Term.subst [{redex = variable, residue = slot}]
                body
              val next = Thm.SUBST [{redex = slot, residue = equation}]
                template (Drule.SELECT_RULE thm)
            in select_exact rest next
                 ({redex = slot, residue = choice} :: choices) end
    in
      select_exact variables prenexed []
    end

  fun mk_rule namespace (name, replay_handler) : proof_rule = {
    name = name,
    namespace = namespace,
    version_support = CVCVersions supported_cvc_versions,
    replay_handler = replay_handler
  }

  fun index_first_by_name name_of entries =
    List.foldr (fn (entry, index) =>
      Redblackmap.insert (index, name_of entry, entry))
      (Redblackmap.mkDict String.compare) entries

  (* The registry selects specialized handlers for the measured CPC dialect.
     A rewrite from CPC_RareRules without a specialized handler uses the
     general prover. Other rules need a printed conclusion. *)
  val proof_rule_registry : proof_rule list = [
    mk_rule ProofRule ("refl", HRefl),
    mk_rule ProofRule ("eq-refl", HEqRefl),
    mk_rule ProofRule ("symm", HSymm),
    mk_rule ProofRule ("trans", HTrans),
    mk_rule ProofRule ("cong", HCong),
    mk_rule ProofRule ("pairwise_cong", HCoreLaw PairwiseCong),
    mk_rule ProofRule ("nary_cong", HCong),
    mk_rule ProofRule ("ho_cong", HHoCong),
    mk_rule ProofRule ("beta-reduce", HBetaReduce),
    mk_rule ProofRule ("lambda-elim", HLambdaElim),
    mk_rule ProofRule ("eq_resolve", HEqResolve),
    mk_rule ProofRule ("evaluate", HEvaluate),
    mk_rule ProofRule ("and_elim", HAndElim),
    mk_rule ProofRule ("instantiate", HInstantiate),
    mk_rule ProofRule ("contra", HContra),
    mk_rule ProofRule ("false_intro", HFalseIntro),
    mk_rule ProofRule ("false_elim", HFalseElim),
    mk_rule ProofRule ("distinct-true", HCoreLaw DistinctTrue),
    mk_rule ProofRule ("distinct-card-conflict",
      HCoreLaw DistinctCardConflict),
    mk_rule ProofRule ("distinct_values", HDatatype),
    mk_rule ProofRule ("dt_split", HDtSplit),
    mk_rule ProofRule ("dt-cycle", HDtCycle),
    mk_rule ProofRule ("resolution", HResolution),
    mk_rule ProofRule ("chain_resolution", HResolution),
    mk_rule ProofRule ("chain_m_resolution", HResolution),
    mk_rule ProofRule ("reordering", HReordering),
    mk_rule ProofRule ("arrays_read_over_write_contra",
      HCoreLaw ArraysReadOverWriteContra),
    mk_rule ProofRule ("arrays_ext", HArraysExt),
    mk_rule ProofRule ("arrays-select-const", HArraysSelectConst),
    mk_rule ProofRule ("arrays_read_over_write_1", HArraysReadOverWrite),
    mk_rule ProofRule ("arrays_read_over_write", HArraysReadOverWrite),
    mk_rule ProofRule ("sets_singleton_inj", HCoreLaw SetsSingletonInj),
    mk_rule ProofRule ("sets_ext", HSetsExt),
    mk_rule ProofRule ("trust", HTrust),
    mk_rule ProofRule ("string_eager_reduction", HString),
    mk_rule ProofRule ("string_length_pos", HString),
    mk_rule ProofRule ("string_reduction", HString),
    mk_rule ProofRule ("string_length_non_empty", HCoreLaw StringLengthNonEmpty),
    mk_rule ProofRule ("concat_eq", HCoreLaw ConcatEq),
    mk_rule ProofRule ("concat_csplit", HCoreLaw ConcatCsplit),
    mk_rule ProofRule ("concat_split", HCoreLaw ConcatSplit),
    mk_rule ProofRule ("concat_lprop", HCoreLaw ConcatLprop),
    mk_rule ProofRule ("concat_cprop", HCoreLaw ConcatCprop),
    mk_rule ProofRule ("string_decompose", HCoreLaw StringDecompose),
    mk_rule ProofRule ("exists_string_length", HCoreLaw ExistsStringLength),
    mk_rule ProofRule ("string_code_inj", HCoreLaw StringCodeInj),
    mk_rule ProofRule ("string_seq_unit_inj", HCoreLaw StringSeqUnitInj),
    mk_rule ProofRule ("string_ext", HCoreLaw StringExt),
    mk_rule ProofRule ("concat_unify", HString),
    mk_rule ProofRule ("re_unfold_pos", HString),
    mk_rule ProofRule ("re_inter",
      HCoreLaw ReInter),
    mk_rule ProofRule ("re_concat",
      HCoreLaw ReConcat),
    mk_rule ProofRule ("re_unfold_neg",
      HCoreLaw ReUnfoldNeg),
    mk_rule ProofRule ("re_unfold_neg_concat_fixed",
      HCoreLaw ReUnfoldNegConcatFixed),
    mk_rule RareRewrite ("re-eq-elim",
      HCoreLaw ReEqElim),
    mk_rule RareRewrite ("re-inter-inclusion",
      HCoreLaw ReInterInclusion),
    mk_rule RareRewrite ("re-union-inclusion",
      HCoreLaw ReUnionInclusion),
    mk_rule RareRewrite ("str-in-re-consume",
      HCoreLaw StrInReConsume),
    mk_rule RareRewrite ("str-in-re-concat-star-char",
      HCoreLaw StrInReConcatStarChar),
    mk_rule RareRewrite ("str-in-re-sigma",
      HCoreLaw StrInReSigma),
    mk_rule RareRewrite ("str-in-re-sigma-star",
      HCoreLaw StrInReSigmaStar),
    mk_rule RareRewrite ("str-indexof-re-eval",
      HCoreLaw StrIndexofReEval),
    mk_rule ProofRule ("aci_norm", HAciNorm),
    mk_rule ProofRule ("bv-repeat-elim", HCoreLaw BvRepeatElim),
    mk_rule ProofRule ("bv-umulo-elim", HCoreLaw BvUmuloElim),
    mk_rule ProofRule ("bv-smulo-elim", HCoreLaw BvSmuloElim),
    mk_rule ProofRule ("ubv-to-int-elim", HCoreLaw UbvToIntElim),
    mk_rule ProofRule ("int-to-bv-elim", HCoreLaw IntToBvElim),
    mk_rule ProofRule ("bv_poly_norm", HBvPolyNorm),
    mk_rule ProofRule ("bv_poly_norm_eq", HCoreLaw BvPolyNormEq),
    mk_rule ProofRule ("bv_bitblast_step", HBvPolyNorm),
    mk_rule RareRewrite ("bv-bitwise-slicing", HBvBitwiseSlicing),
    (* Native (Seq A) rules observed in the frozen cvc5 CPC corpus. *)
    mk_rule RareRewrite ("seq-eval-op", HSeqRewrite),
    (* Set rules outside CPC_RareRules with dedicated CPC handlers. *)
    mk_rule RareRewrite ("sets-card-emp", HSetsRewrite),
    mk_rule RareRewrite ("sets-card-singleton", HSetsRewrite),
    mk_rule RareRewrite ("sets-card-union", HSetsRewrite),
    mk_rule RareRewrite ("sets-card-minus", HSetsRewrite),
    mk_rule RareRewrite ("sets-eval-op", HSetsRewrite),
    mk_rule RareRewrite ("sets-insert-elim", HSetsRewrite),
    mk_rule RareRewrite ("exists-elim", HExistsElim),
    mk_rule RareRewrite ("absorb", HRewrite),
    mk_rule RareRewrite ("distinct-elim", HRewrite),
    mk_rule RareRewrite ("re-loop-elim", HString),
    mk_rule RareRewrite ("str-in-re-eval", HString),
    mk_rule RareRewrite ("str-replace-re-all-eval", HString),
    mk_rule RareRewrite ("str-replace-re-eval", HString),
    mk_rule ProofRule ("not_implies_elim2", HNotImpliesElim2),
    mk_rule ProofRule ("not_implies_elim1", HNotImpliesElim1),
    mk_rule ProofRule ("implies_elim", HImpliesElim),
    mk_rule ProofRule ("factoring", HFactoring),
    mk_rule ProofRule ("cnf_implies_neg1", HCnf),
    mk_rule ProofRule ("cnf_implies_neg2", HCnf),
    mk_rule ProofRule ("cnf_implies_pos", HCnf),
    mk_rule ProofRule ("cnf_and_pos", HCnf),
    mk_rule ProofRule ("cnf_and_neg", HCnf),
    mk_rule ProofRule ("cnf_or_neg", HCnf),
    mk_rule ProofRule ("cnf_or_pos", HCnf),
    mk_rule ProofRule ("cnf_equiv_neg1", HCnf),
    mk_rule ProofRule ("cnf_equiv_neg2", HCnf),
    mk_rule ProofRule ("cnf_equiv_pos1", HCnf),
    mk_rule ProofRule ("cnf_equiv_pos2", HCnf),
    mk_rule ProofRule ("cnf_xor_pos1", HCnf),
    mk_rule ProofRule ("cnf_xor_pos2", HCnf),
    mk_rule ProofRule ("cnf_xor_neg1", HCnf),
    mk_rule ProofRule ("cnf_xor_neg2", HCnf),
    mk_rule ProofRule ("cnf_ite_pos1", HCnf),
    mk_rule ProofRule ("cnf_ite_pos2", HCnf),
    mk_rule ProofRule ("cnf_ite_pos3", HCnf),
    mk_rule ProofRule ("cnf_ite_neg1", HCnf),
    mk_rule ProofRule ("cnf_ite_neg2", HCnf),
    mk_rule ProofRule ("cnf_ite_neg3", HCnf),
    mk_rule ProofRule ("xor_elim1", HCoreLaw XorElim1),
    mk_rule ProofRule ("xor_elim2", HCoreLaw XorElim2),
    mk_rule ProofRule ("not_xor_elim1", HCoreLaw NotXorElim1),
    mk_rule ProofRule ("not_xor_elim2", HCoreLaw NotXorElim2),
    mk_rule ProofRule ("not_equiv_elim1", HNotEquivElim1),
    mk_rule ProofRule ("not_equiv_elim2", HNotEquivElim2),
    mk_rule ProofRule ("equiv_elim2", HEquivElim2),
    mk_rule ProofRule ("equiv_elim1", HEquivElim1),
    mk_rule ProofRule ("arith_poly_norm", HArithRule),
    mk_rule ProofRule ("arith_poly_norm_rel", HArithRel),
    mk_rule ProofRule ("arith-elim-lt", HArithRule),
    mk_rule ProofRule ("arith-elim-leq", HArithRule),
    mk_rule ProofRule ("arith-elim-gt", HArithRule),
    mk_rule ProofRule ("arith-leq-norm", HArithRule),
    mk_rule ProofRule ("arith-eq-elim-int", HArithRule),
    mk_rule ProofRule ("skolem_intro", HRefl),
    mk_rule ProofRule ("skolemize", HSkolemize),
    mk_rule ProofRule ("split", HSplit),
    mk_rule ProofRule ("true_elim", HTrueElim),
    mk_rule ProofRule ("true_intro", HTrueIntro),
    mk_rule ProofRule ("ite_eq", HIteEq),
    mk_rule ProofRule ("ite_elim1", HIteElim1),
    mk_rule ProofRule ("ite_elim2", HIteElim2),
    mk_rule ProofRule ("not_ite_elim1", HNotIteElim1),
    mk_rule ProofRule ("not_ite_elim2", HNotIteElim2),
    mk_rule ProofRule ("quant-unused-vars", HQuantUnusedVars),
    mk_rule ProofRule ("quant_var_reordering", HQuantRewrite),
    mk_rule RareRewrite ("quant-merge-prenex", HQuantRewrite),
    mk_rule ProofRule ("quant-dt-split", HQuantDtSplit),
    mk_rule ProofRule ("quant-miniscope-ite", HCoreLaw QuantMiniscopeIte),
    mk_rule ProofRule ("quant-miniscope-and", HQuantRewrite),
    mk_rule ProofRule ("quant-miniscope-or", HQuantRewrite),
    mk_rule ProofRule ("quant-var-elim-eq", HQuantRewrite),
    mk_rule ProofRule ("alpha_equiv", HAlphaEquiv),
    mk_rule ProofRule ("scope", HScope),
    mk_rule ProofRule ("process_scope", HProcessScope),
    mk_rule ProofRule ("not_and", HNotAnd),
    mk_rule ProofRule ("not_or_elim", HNotOrElim),
    mk_rule ProofRule ("not_not_elim", HNotNotElim),
    mk_rule ProofRule ("and_intro", HAndIntro),
    mk_rule ProofRule ("arith_mult_tangent", HCoreLaw ArithMultTangent),
    mk_rule ProofRule ("arith_mult_neg", HArithMultNeg),
    mk_rule ProofRule ("arith_mult_pos", HArithMultPos),
    mk_rule ProofRule ("arith_mult_sign", HArithMultSign),
    mk_rule ProofRule ("arith_trichotomy", HArithTrichotomy),
    mk_rule ProofRule ("arith_reduction", HArithReduction),
    mk_rule ProofRule ("int_tight_lb", HIntTightLb),
    mk_rule ProofRule ("int_tight_ub", HIntTightUb),
    mk_rule ProofRule ("modus_ponens", HModusPonens),
    mk_rule ProofRule ("arith_sum_ub", HArithSumUb),
    mk_rule ProofRule
      ("arith_mult_abs_comparison", HArithMultAbsComparison),
    mk_rule ProofRule ("aci_norm", HAciNorm),
    mk_rule RareRewrite ("distinct-false", HRewrite),
    (* Complete cvc5 1.3.4 datatype rewrite family from Datatypes.eo.  Each
       certificate is a closed datatype equality discharged by the shared
       checked datatype prover. *)
    mk_rule RareRewrite ("dt-inst", HDatatypeEq),
    mk_rule RareRewrite ("dt-collapse-selector", HDatatypeEq),
    mk_rule RareRewrite ("dt-collapse-tester", HDatatypeEq),
    mk_rule RareRewrite ("dt-collapse-tester-singleton", HDatatypeEq),
    mk_rule RareRewrite ("dt-cons-eq", HDatatypeEq),
    mk_rule RareRewrite ("dt-cons-eq-clash", HDatatypeEq),
    mk_rule RareRewrite ("dt-collapse-updater", HDatatypeEq),
    mk_rule RareRewrite ("dt-updater-elim", HDatatypeEq)
  ]

  val unknown_cvc_version = "<unknown>"

  (* Resolves a discovered cvc5 version to the tested version whose CPC
     dialect the registry replays under; see `Library`.  Callers resolve once,
     at the proof-parsing boundary, so `version_supported` below always sees a
     tested version and an unknown or untested cvc5 never fails a proof by
     itself -- it warns and replays under the nearest measured dialect. *)
  fun resolve_version version =
    Library.resolve_solver_version
      {solver = "cvc5", supported = supported_cvc_versions, version = version}

  fun version_supported version (rule : proof_rule) =
    case #version_support rule of
      CVCVersions versions => List.exists (Lib.equal version) versions

  local
    (* Most congruence and transitivity steps match near the head. Keep
       that short search and index the rest of the registry. *)
    val (first_rules, remaining_rules) = Lib.split_after 8 proof_rule_registry
    val rule_index = index_first_by_name
      (#name : proof_rule -> string) remaining_rules
  in
    fun find_registered_rule name =
      case List.find (fn (rule : proof_rule) => #name rule = name)
          first_rules of
        SOME rule => SOME rule
      | NONE => Redblackmap.peek (rule_index, name)
  end

  (* A rewrite rule of cvc5 that has no handler of its own is proved from
     its conclusion alone. *)
  fun lookup_rule version name =
    case (case find_registered_rule name of
            SOME rule => SOME rule
          | NONE =>
              if CPC_RareInstance.is_rule name then
                SOME (mk_rule RareRewrite (name, HStepProve))
              else NONE) of
      SOME rule => if version_supported version rule then SOME rule else NONE
    | NONE => NONE

  fun namespace_name ProofRule = "ProofRule"
    | namespace_name RareRewrite = "RARE rewrite"

  fun registry_lookup_failure version name =
    case find_registered_rule name of
      SOME rule => "CPC proof rule registry lookup failed: " ^
        namespace_name (#namespace rule) ^ " rule " ^ name ^
        " is not supported by cvc5 version " ^ version
    | NONE => "CPC proof rule registry lookup failed: unknown rule " ^ name ^
      " for cvc5 version " ^ version

  datatype conjunction_source =
      ParsedConjunction
    | RecoveredConjunction
    | AndIntroConjunction
    | ProcessScopeConjunction
    | ArithReductionConjunction
    | EqResolveConjunction
    | CongruenceConjunction

  datatype reduction_sort = ReductionInt | ReductionReal

  datatype reduction_source =
      IntegerNumeralDivisor
    | IntegerExpressionDivisor
    | RealDivisionOperands of reduction_sort * reduction_sort

  datatype term_provenance =
      AtomicProvenance
    | ApplicationProvenance of string * term_provenance list
    (* A leading operand of an application that belongs to the operator: an
       index, the selector of a datatype update, or the constructor of a
       tester, as the proof writes it. *)
    | ParameterProvenance of string
    | ArithmeticReductionProvenance of reduction_source
    | BinderProvenance of string * term_provenance
    | BinderBlockProvenance of string * int * term_provenance
    | EqualityProvenance of term_provenance * term_provenance
    | ConjunctionProvenance of
        conjunction_source * term_provenance list
    | UnavailableProvenance of string
    | AmbiguousProvenance of string

  val provenance_bucket_count = 4093

  fun provenance_bucket item =
    let
      (* Bucket hints must stay cheap on wide occurrences or long names:
         a shared occurrence can be looked up once per incoming edge. *)
      fun string_hash string =
        let
          val limit = Int.min (String.size string, 32)
          fun loop index hash =
            if index = limit then hash
            else loop (index + 1)
              ((hash * 33 + Char.ord (String.sub (string, index))) mod
               provenance_bucket_count)
        in loop 0 5381 end
      fun arity 0 _ = 0
        | arity _ [] = 0
        | arity left (_ :: rest) = 1 + arity (left - 1) rest
      val code = case item of
          AtomicProvenance => 0
        | ParameterProvenance name => 59 * string_hash name
        | ArithmeticReductionProvenance _ => 61
        | ApplicationProvenance (head, operands) =>
            17 * string_hash head + arity 8 operands
        | BinderProvenance (head, _) => 31 * string_hash head + 1
        | BinderBlockProvenance (head, size, _) =>
            37 * string_hash head + size
        | EqualityProvenance _ => 41
        | ConjunctionProvenance (_, operands) => 43 + arity 8 operands
        | UnavailableProvenance reason => 47 * string_hash reason
        | AmbiguousProvenance reason => 53 * string_hash reason
    in code mod provenance_bucket_count end

  type located_term = {
    term : Term.term,
    provenance : term_provenance
  }

  (* The [count] operands of a right-associated application of the binary
     operator that [dest] destructs. *)
  fun split_right dest count tm =
    if count <= 1 then [tm]
    else
      let val (first, rest) = dest tm
      in first :: split_right dest (count - 1) rest end

  (* The operands of the conjunction or disjunction [term], in source order.
     Provenance records how many the source application has, so that an
     operand which is itself such a connective stays one operand.  Without
     it the operands are those of the right spine.  A term that is neither
     connective is its only operand. *)
  fun connective_operands ({term, provenance} : located_term) =
    let
      val (dest, arity) =
        if boolSyntax.is_conj term then
          (boolSyntax.dest_conj,
           case provenance of
             ConjunctionProvenance (_, operands) =>
               SOME (List.length operands)
           | _ => NONE)
        else
          (boolSyntax.dest_disj,
           case provenance of
             ApplicationProvenance ("or", operands) =>
               SOME (List.length operands)
           | _ => NONE)
      fun right_spine tm =
        case Lib.total dest tm of
          SOME (first, rest) => first :: right_spine rest
        | NONE => [tm]
    in
      case arity of
        SOME count => split_right dest count term
      | NONE => right_spine term
    end

  (* The Core parser right-associates exactly the operands of each source
     OR application.  Split only that recorded arity; an operand which is
     itself a disjunction remains one occurrence.  Unavailable provenance
     never authorizes flattening the already elaborated HOL term. *)
  fun source_clause_literals ({term, provenance} : located_term) =
      if Term.type_of term <> Type.bool then NONE
      else case provenance of
        ApplicationProvenance ("or", children) =>
          Lib.total
            (split_right boolSyntax.dest_disj (List.length children)) term
      | UnavailableProvenance _ => NONE
      | AmbiguousProvenance _ => NONE
      | AtomicProvenance =>
          if boolSyntax.is_disj term then NONE
          else SOME (if Term.aconv term boolSyntax.F then [] else [term])
      | _ => SOME [term]

  type step = {
    id : string,
    pop_scope : bool,
    conclusion : located_term Susp.susp option,
    (* what the rule states, for a step of a rewrite rule that prints no
       conclusion *)
    instance : located_term Susp.susp option,
    rule : proof_rule,
    premises : string list,
    args : located_term list,
    (* why [args] is empty, for a step of a rewrite rule whose arguments the
       parser could not read as terms *)
    args_error : string option
  }

  (* What a step says its rule proves: the printed conclusion, else the
     instance of a rewrite rule. *)
  fun stated_conclusion ({conclusion, instance, ...} : step) =
    Option.map Susp.force
      (case conclusion of SOME _ => conclusion | NONE => instance)

  datatype command = ASSUME of string * located_term
                   | ASSUME_PUSH of string * located_term
                   | STEP of step

  type proof = {
    commands : command list,
    cvc_version : string,
    with_context : (unit -> Thm.thm) -> Thm.thm
  }

  fun proof_commands (proof : proof) = #commands proof

end
