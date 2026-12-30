(* Copyright (c) 2026 The HOL4 contributors. *)

structure CPC_CoreLaw :> CPC_CoreLaw =
struct
  open CPC_Proof

  val ERR = Feedback.mk_HOL_ERR "CPC_CoreLaw"

  val tangent_laws = Drule.CONJUNCTS cpcCoreTheory.arith_mult_tangent

  fun theorems XorElim1 = [cpcCoreTheory.xor_elim1]
    | theorems XorElim2 = [cpcCoreTheory.xor_elim2]
    | theorems NotXorElim1 = [cpcCoreTheory.not_xor_elim1]
    | theorems NotXorElim2 = [cpcCoreTheory.not_xor_elim2]
    | theorems ArraysReadOverWriteContra =
        [cpcCoreTheory.arrays_read_over_write_contra]
    | theorems SetsSingletonInj =
        [cpcCoreTheory.sets_singleton_inj]
    | theorems QuantMiniscopeIte =
        [cpcCoreTheory.quant_miniscope_ite]
    | theorems ArithMultTangent = tangent_laws
    | theorems PairwiseCong =
        [cpcCoreTheory.pairwise_cong]
    | theorems DistinctTrue =
        [cpcCoreTheory.distinct_true]
    | theorems DistinctCardConflict =
        [cpcCoreTheory.distinct_card_conflict]
    | theorems BvRepeatElim =
        [cpcCoreTheory.word_replicate_identity,
         cpcCoreTheory.word_replicate_concat]
    | theorems BvUmuloElim =
        [cpcCoreTheory.bv_umulo_one, cpcCoreTheory.bv_umulo_bits]
    | theorems BvSmuloElim =
        [cpcCoreTheory.bv_smulo_one, cpcCoreTheory.bv_smulo_bits]
    | theorems UbvToIntElim = [cpcCoreTheory.ubv_to_int_bits]
    | theorems IntToBvElim =
        [cpcCoreTheory.int_to_bv_slice, cpcCoreTheory.int_to_bv_slice_concat,
         cpcCoreTheory.int_to_bv_slice_bit]
    | theorems BvPolyNormEq = [cpcCoreTheory.bv_poly_norm_eq]
    | theorems law = CPC_StringLaw.theorems law

  fun attempt f =
    SOME (f ()) handle Feedback.HOL_ERR error =>
      if SmtResource.is_limit error then raise Feedback.HOL_ERR error
      else NONE

  fun first f [] = raise ERR "prove" "no core law matches the step"
    | first f (law :: rest) =
        case attempt (fn () => f law) of
          SOME result => result
        | NONE => first f rest

  fun exact NONE theorem = theorem
    | exact (SOME target) theorem =
        if Library.same_term target (Thm.concl theorem) then theorem
        else raise ERR "prove" "law conclusion differs from the target"

  fun sized_set theorem = boolSyntax.lhand (Thm.concl theorem)

  (* A constructor's range is a singleton or an injective image of the
     product of its field types. The ranges form a disjoint cover. *)
  fun datatype_size size ty =
    let
      val constructors = SmtDatatypeProve.constructors_of ty
      val constructor_laws =
        List.mapPartial (fn rule => Lib.total rule ty)
          [TypeBase.one_one_of, TypeBase.distinct_of]
      val tuple_laws =
        [pairTheory.FORALL_PROD, pairTheory.EXISTS_PROD,
         pairTheory.FST, pairTheory.SND, pairTheory.PAIR_EQ]
      val membership_laws =
        [pred_setTheory.IN_UNIV, pred_setTheory.IN_IMAGE,
         pred_setTheory.IN_UNION, pred_setTheory.IN_SING]
      val simplify = bossLib.SIMP_TAC (bossLib.srw_ss())
      fun pieces 1 tuple = [tuple]
        | pieces count tuple =
            pairSyntax.mk_fst tuple ::
            pieces (count - 1) (pairSyntax.mk_snd tuple)
      fun range constructor =
        case #1 (boolSyntax.strip_fun (Term.type_of constructor)) of
          [] => Drule.ISPEC constructor cpcCoreTheory.singleton_size
        | fields =>
            let
              val domain = pairSyntax.list_mk_prod fields
              val domain_size = size domain
              val tuple = Term.genvar domain
              val encode = Term.mk_abs (tuple, Term.list_mk_comb
                (constructor, pieces (List.length fields) tuple))
              val count = Term.rand (Thm.concl domain_size)
              val schema = Drule.ISPECL [encode, sized_set domain_size, count]
                pred_setTheory.HAS_SIZE_IMAGE_INJ
              val (injectivity, _) = boolSyntax.dest_conj
                (#1 (boolSyntax.dest_imp (Thm.concl schema)))
              val injective = Tactical.TAC_PROOF (([], injectivity),
                simplify (constructor_laws @ tuple_laws @ membership_laws))
            in Thm.MP schema (Thm.CONJ injective domain_size) end
      fun add (left, right) =
        let
          val goal = pred_setSyntax.mk_disjoint
            (sized_set left, sized_set right)
          val disjoint = Tactical.TAC_PROOF (([], goal),
            simplify (pred_setTheory.IN_DISJOINT ::
              constructor_laws @ tuple_laws @ membership_laws))
        in
          Drule.MATCH_MP pred_setTheory.HAS_SIZE_UNION
            (Thm.CONJ left (Thm.CONJ right disjoint))
        end
      val union =
        case List.map range constructors of
          first :: rest => List.foldl add first rest
        | [] => raise ERR "cardinality" "type has no datatype constructors"
      val variable = Term.genvar ty
      val cases = Drule.ISPEC variable (TypeBase.nchotomy_of ty)
      val cover = Tactical.TAC_PROOF
        (([], boolSyntax.mk_eq (pred_setSyntax.mk_univ ty, sized_set union)),
         Tactical.THEN
           (bossLib.SIMP_TAC boolSimps.bool_ss
              [pred_setTheory.EXTENSION, pred_setTheory.IN_UNIV],
            Tactical.THEN
              (Tactic.X_GEN_TAC variable,
               Tactical.THEN (Tactic.FULL_STRUCT_CASES_TAC cases,
                 simplify (constructor_laws @ tuple_laws @ membership_laws)))))
    in
      Conv.CONV_RULE (Conv.LAND_CONV (Conv.REWR_CONV (Thm.SYM cover))) union
    end

  (* Keep size arithmetic symbolic until the comparison with the list
     length. Reuse proofs for repeated field and component types. *)
  fun finite_type_size root =
    let
      val cache = ref (Redblackmap.mkDict Type.compare)
      fun size ancestors ty =
        case Redblackmap.peek (!cache, ty) of
          SOME theorem => theorem
        | NONE =>
            let
              val _ = if List.exists (fn seen => seen = ty) ancestors
                then raise ERR "cardinality" "recursive datatype"
                else ()
              val descend = size (ty :: ancestors)
              fun binary rule first second =
                Drule.MATCH_MP rule
                  (Thm.CONJ (descend first) (descend second))
              val theorem =
                if ty = Type.bool then cardinalityCoreTheory.HAS_SIZE_BOOL
                else if Library.finite_element_type ty then
                  let
                    val index = wordsSyntax.dest_word_type ty
                    val width = fcpLib.index_to_num index
                  in
                    Rewrite.PURE_REWRITE_RULE [fcpLib.DIMINDEX width]
                      (Drule.MATCH_MP cpcCoreTheory.univ_word_size
                        (fcpLib.FINITE width))
                  end
                else
                  case Type.dest_thy_type ty of
                    {Thy = "min", Tyop = "fun", Args = [a, b]} =>
                      binary cpcCoreTheory.univ_function_size a b
                  | {Thy = "pair", Tyop = "prod", Args = [a, b]} =>
                      binary cpcCoreTheory.univ_product_size a b
                  | _ => datatype_size descend ty
            in
              cache := Redblackmap.insert (!cache, ty, theorem);
              theorem
            end
    in size [] root end

  (* The side condition only needs a numeral below the length of the
     list. Saturate all arithmetic at that length before asking HOL to
     compute the exact comparison. Bounded squaring never multiplies two
     operands larger than the length. *)
  fun size_below limit expression =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun cap n = if Arbnum.< (n, limit) then n else limit
      fun add (left, right) = cap (Arbnum.+ (left, right))
      fun multiply (left, right) = cap (Arbnum.* (left, right))
      fun power base exponent =
        if exponent = Arbnum.zero then cap Arbnum.one
        else if base = Arbnum.zero orelse base = Arbnum.one then base
        else
          let
            fun square base exponent result =
              if exponent = Arbnum.zero orelse result = limit then result
              else
                let
                  val (next, bit) = Arbnum.divmod (exponent, Arbnum.two)
                  val result = if bit = Arbnum.zero then result
                    else multiply (base, result)
                in square (multiply (base, base)) next result end
          in square base exponent Arbnum.one end
      fun count tm = SmtPointerTable.memo seen tm (fn () =>
        if numSyntax.is_numeral tm then cap (numSyntax.dest_numeral tm)
        else if numSyntax.is_plus tm then binary add numSyntax.dest_plus tm
        else if numSyntax.is_mult tm then binary multiply numSyntax.dest_mult tm
        else binary (Lib.uncurry power) numSyntax.dest_exp tm)
      and binary operation dest tm =
        let val (left, right) = dest tm
        in operation (count left, count right) end
    in
      Arbnum.< (Arbnum.one, limit) andalso Arbnum.< (count expression, limit)
    end

  exception ImpossibleCardinality

  fun cardinality_condition premises condition =
    let
      val (finite, short) = boolSyntax.dest_conj condition
      val universe = pred_setSyntax.dest_finite finite
      val (cardinality, len) = numSyntax.dest_less short
      val counted = pred_setSyntax.dest_card cardinality
      val _ = pred_setSyntax.is_univ universe andalso
        Library.same_term universe counted orelse
        raise ERR "cardinality" "expected the size of a finite universe"
      val ty = pred_setSyntax.dest_set_type (Term.type_of universe)
      val facts = Rewrite.PURE_REWRITE_RULE [pred_setTheory.HAS_SIZE]
        (finite_type_size ty)
      val card = Thm.CONJUNCT2 facts
      val length = listLib.LENGTH_CONV len
      val limit = numSyntax.dest_numeral (boolSyntax.rhs (Thm.concl length))
      val _ = size_below limit (boolSyntax.rhs (Thm.concl card)) orelse
        raise ImpossibleCardinality
      val comparison = Thm.MK_COMB
        (Thm.AP_TERM numSyntax.less_tm card, length)
      val reduced = Conv.CONV_RULE (Conv.RAND_CONV (Conv.THENC
        (Rewrite.PURE_REWRITE_CONV
           [arithmeticTheory.EXP_0, arithmeticTheory.EXP_1,
            arithmeticTheory.MULT_0, arithmeticTheory.MULT_LEFT_1,
            arithmeticTheory.MULT_RIGHT_1, arithmeticTheory.ADD_0],
         reduceLib.REDUCE_CONV))) comparison
      val proved = SmtStepProve.prove premises
        (boolSyntax.rhs (Thm.concl reduced))
    in Thm.CONJ (Thm.CONJUNCT1 facts)
      (Thm.EQ_MP (Thm.SYM reduced) proved)
    end

  fun side_condition premises condition =
    (case attempt (fn () => cardinality_condition premises condition) of
       SOME proof => proof
     | NONE => SmtStepProve.prove premises condition)
    handle ImpossibleCardinality =>
      raise ERR "cardinality" "the list cannot exceed the universe"

  (* Match the supplied premises and any target together so that shared
     schematic variables get a consistent instantiation. The remaining
     antecedents are side conditions. *)
  fun instance premises target schema =
    let
      val supplied = List.map Thm.concl premises
      fun add_target terms = case target of
          SOME tm => terms @ [tm]
        | NONE => terms
      fun pattern body =
        let val (conditions, conclusion) = boolSyntax.strip_imp_only body
            val inputs = List.take (conditions, List.length supplied)
              handle Subscript => raise ERR "instance" "too many premises"
        in boolSyntax.list_mk_conj
             (case target of SOME _ => inputs @ [conclusion] | NONE => inputs)
        end
      val matched =
        if List.null supplied andalso not (Option.isSome target) then schema
        else Drule.INST_TY_TERM
          (Term.match_term (pattern (Thm.concl schema))
            (boolSyntax.list_mk_conj (add_target supplied))) schema
      fun discharge theorem =
        if boolSyntax.is_imp_only (Thm.concl theorem) then
          let val condition = #1 (boolSyntax.dest_imp_only (Thm.concl theorem))
          in discharge (Thm.MP theorem (side_condition premises condition))
          end
        else exact target theorem
    in discharge (Drule.LIST_MP premises matched) end

  (* Move the innermost binder first. Only the small branch templates
     reach higher-order matching and the kernel's binder conversions. *)
  fun binder_instance schema target =
    let
      val source = boolSyntax.lhs target
      fun open_block tm =
        if boolSyntax.is_forall tm then
          let
            val {variables, body, ...} = CPC_ProofParser.binder_view tm
            val (inner, leaf) = open_block body
          in (variables @ inner, leaf) end
        else ([], tm)
      val (variables, body) = open_block source
      val (guard, yes, no) = boolSyntax.dest_cond body
      val packed = CPC_ProofParser.contains_compact target
      val abstract = if packed then CPC_ProofParser.abstract_binder_data
        else CPC_ProofParser.abstract_binder_parts
      val (parts, restore) = abstract variables [guard, yes, no]
      val compact = boolSyntax.mk_cond (Lib.triple_of_list parts)
      val named = List.map (Term.genvar o Term.type_of) variables
      (* The last binder of one name owns its occurrences in the body. *)
      val renames = ListPair.foldlEq (fn (old, fresh, map) =>
        Redblackmap.insert (map, old, fresh))
        (Redblackmap.mkDict Term.var_compare) (variables, named)
      val sigma = List.map (fn (old, fresh) => {redex = old, residue = fresh})
        (Redblackmap.listItems renames)
      val template = boolSyntax.list_mk_forall (named, Term.subst sigma compact)
      val rewrite = Conv.HO_REWR_CONV schema
      fun lift [_] = rewrite
        | lift (_ :: rest) = Conv.THENC (Conv.BINDER_CONV (lift rest), rewrite)
        | lift [] = raise ERR "instance" "expected a binder block"
      val projected = lift named template
    in
      if packed then
        (CPC_ProofParser.align_projected_binders restore projected target
         handle Feedback.HOL_ERR _ =>
           let val theorem = CPC_ProofParser.restore_binder_views restore projected
           in Thm.EQ_MP (CPC_ProofParser.align_cpc_binders
             (Thm.concl theorem) target) theorem end)
      else
        let val theorem = Thm.INST restore projected
        in Thm.EQ_MP (Thm.ALPHA (Thm.concl theorem) target) theorem end
    end

  val choose_branch = Conv.FIRST_CONV
    (List.map Conv.REWR_CONV
      (Drule.CONJUNCTS (Drule.SPEC_ALL boolTheory.COND_CLAUSES)))

  fun positional_instance premises args target schema =
    let
      val (formals, theorem) = Library.specialised_law schema
      val _ = List.length args = List.length formals orelse
        raise ERR "instance" "wrong number of positional arguments"
      val supplied = Library.law_specl (formals, theorem) args
      val theorem = if boolSyntax.is_cond (Thm.concl supplied)
        then Conv.CONV_RULE choose_branch supplied
        else supplied
    in
      exact target (instance premises NONE theorem)
    end

  (* For term-only callers the operand positions are explicit in a curried
     application, or in the literal list to which ALL_DISTINCT applies. *)
  fun pairwise_cong premises [source] =
        let
          fun rewrite operand theorem =
            SmtSkeletonProve.anchor_left operand theorem
          fun paired operands =
            ListPair.mapEq (Lib.uncurry rewrite) (operands, premises)
            handle ListPair.UnequalLengths =>
              raise ERR "pairwise_cong" "one premise is required per operand"
        in
          if listSyntax.is_all_distinct source then
            let
              val list = listSyntax.dest_all_distinct source
              val (elements, _) = listSyntax.dest_list list
              fun build [] tail = Thm.REFL tail
                | build (theorem :: rest) term =
                    let
                      val (_, tail) = listSyntax.dest_cons term
                      val cons = Term.rator (Term.rator term)
                    in
                      Thm.MK_COMB (Thm.AP_TERM cons theorem,
                        build rest tail)
                    end
            in Thm.AP_TERM (Term.rator source)
                 (build (paired elements) list)
            end
          else
            let val (operator, operands) = boolSyntax.strip_comb source in
              List.foldl (fn (argument, theorem) =>
                Thm.MK_COMB (theorem, argument)) (Thm.REFL operator)
                (paired operands)
            end
        end
    | pairwise_cong _ _ =
        raise ERR "pairwise_cong" "expected an application argument"

  fun distinct_true distinct_value premises target =
    let
      val (distinct, truth) = boolSyntax.dest_eq target
      val _ = Library.same_term truth boolSyntax.T orelse
        raise ERR "distinct_true" "expected an equality to true"
      val expansion = Library.all_distinct_unfolded
        (listSyntax.dest_all_distinct distinct)
      fun prove_pairs tm =
        if boolSyntax.is_conj tm then
          let val (left, right) = boolSyntax.dest_conj tm
          in Thm.CONJ (prove_pairs left) (prove_pairs right) end
        else
          case attempt (fn () =>
              Drule.EQT_ELIM (SmtReplayCanon.ground_reduce_conv tm)) of
            SOME theorem => theorem
          | NONE =>
              (case attempt (fn () => distinct_value tm) of
                 SOME theorem => theorem
               | NONE => SmtStepProve.prove premises tm)
      val proved = Thm.EQ_MP (Thm.SYM expansion)
        (prove_pairs (boolSyntax.rhs (Thm.concl expansion)))
    in Drule.MATCH_MP cpcCoreTheory.distinct_true proved end

  fun law_left schema =
    let val (_, conclusion) = boolSyntax.strip_imp_only schema
    in boolSyntax.lhs conclusion end

  val index_laws =
    [fcpTheory.index_one, fcpTheory.index_bit0, fcpTheory.index_bit1,
     fcpTheory.finite_one, fcpTheory.finite_bit0, fcpTheory.finite_bit1]

  val width_eval = simpLib.SIMP_CONV
    (simpLib.++ (bossLib.srw_ss (), bossLib.ARITH_ss))
    (integerTheory.INT_GE :: index_laws)

  fun discharge_ground theorem =
    case Lib.total boolSyntax.dest_imp_only (Thm.concl theorem) of
      SOME (condition, _) =>
        discharge_ground (Thm.MP theorem (Drule.EQT_ELIM
          (width_eval condition)))
    | NONE => theorem

  fun word_law schema =
    discharge_ground o Drule.PART_MATCH law_left schema

  fun right theorem = boolSyntax.rhs (Thm.concl theorem)

  fun same_frontier left right =
    Portable.pointer_eq (left, right) orelse
    (Library.term_hash 4093 3 left = Library.term_hash 4093 3 right andalso
     Option.isSome (attempt (fn () =>
       SmtSkeletonProve.nodewise_equality left right)))

  (* Project the circuit at its operand positions without opening a slot. *)
  fun project_circuit replace reject =
    let
      val memo = SmtReplayCanon.new_pointer_table ()
      fun project term =
        SmtPointerTable.memo memo term (fn () =>
          case replace term of
            SOME projected => projected
          | NONE =>
              if reject term then
                raise ERR "word circuit" "unexpected product in circuit"
              else if Term.is_comb term then
                let
                  val (f, x) = Term.dest_comb term
                  val f' = project f
                  val x' = project x
                in
                  if Portable.pointer_eq (f, f') andalso
                     Portable.pointer_eq (x, x')
                  then term else Term.mk_comb (f', x')
                end
              else term)
    in project end

  fun extract_slots slots =
    let
      val memo = SmtReplayCanon.new_pointer_table ()
      fun lookup operand =
        SmtPointerTable.memo memo operand (fn () =>
          Option.map #2 (List.find (fn (tm, _) => same_frontier tm operand)
            slots))
    in
      fn term =>
        case Lib.total wordsSyntax.dest_word_extract term of
          SOME (high, low, operand, dim) =>
            Option.map (fn variable =>
              wordsSyntax.mk_word_extract (high, low, variable, dim))
              (lookup operand)
        | NONE => NONE
    end

  fun fresh term = Term.genvar (Term.type_of term)

  fun finish_equation conversion theorem target =
    let val expected = right theorem in
      if Library.same_term expected target then theorem
      else
        let
          val left = Conv.QCONV conversion expected
          val right = Conv.QCONV conversion target
          val bridge = SmtSkeletonProve.nodewise_equality
            (boolSyntax.rhs (Thm.concl left))
            (boolSyntax.rhs (Thm.concl right))
        in Thm.TRANS theorem
             (Thm.TRANS left (Thm.TRANS bridge (Thm.SYM right)))
        end
    end

  fun bv_repeat_elim source target =
    let
      val (_, operand) = wordsSyntax.dest_word_replicate source
      val memo = SmtReplayCanon.new_pointer_table ()
      fun fold term =
        SmtPointerTable.memo memo term (fn () =>
          if same_frontier operand term then
            Thm.SYM (word_law cpcCoreTheory.word_replicate_identity
              (wordsSyntax.mk_word_replicate_ty
                (numSyntax.term_of_int 1, operand,
                 wordsSyntax.dim_of operand)))
          else
            let
              val (high, low) = wordsSyntax.dest_word_concat term
              val operator = Term.rator (Term.rator term)
              val combined = Thm.MK_COMB (Thm.AP_TERM operator (fold high),
                fold low)
              val replicate =
                word_law cpcCoreTheory.word_replicate_concat (right combined)
            in Thm.TRANS combined (Conv.CONV_RULE
                 (Conv.RHS_CONV (Conv.LAND_CONV numLib.REDUCE_CONV)) replicate)
            end)
      val proof = Thm.SYM (fold target)
    in SmtSkeletonProve.exact_conclusion
         (boolSyntax.mk_eq (source, target)) proof
    end

  val word_unroll_conversion = Susp.delay (fn () =>
    computeLib.CBV_CONV (computeLib.add_thms
      (cpcCoreTheory.bit_pair_scan_compute :: index_laws)
      (computeLib.copy reduceLib.num_compset)))

  fun word_unroll tm = Susp.force word_unroll_conversion tm

  fun ubv_to_int_elim source target =
    let
      val operand = SmtWordProve.dest_unsigned_int source
      val variable = fresh operand
      val formal = Term.subst [{redex = operand, residue = variable}] source
      val projected = project_circuit (extract_slots [(operand, variable)])
        (Lib.K false) target
      val expanded = SmtWordProve.unsigned_bit_sum_conv formal
      val reduce = simpLib.SIMP_CONV
        (simpLib.++ (bossLib.srw_ss (), bossLib.ARITH_ss))
        ([cpcCoreTheory.word_bit_extract_one,
          integerTheory.INT_ADD_ASSOC] @ index_laws)
    in
      Thm.INST [{redex = variable, residue = operand}]
        (finish_equation reduce expanded projected)
    end

  fun int_word_slices source target =
    let
      val initial = word_law cpcCoreTheory.int_to_bv_slice source
      fun prove slice term =
        if wordsSyntax.is_word_concat term then
          let
            val (high, low) = wordsSyntax.dest_word_concat term
            val schema = Thm.INST_TYPE
              [{redex = Type.beta, residue = wordsSyntax.dim_of low},
               {redex = Type.gamma, residue = wordsSyntax.dim_of high}]
              cpcCoreTheory.int_to_bv_slice_concat
            val offset = Conv.RHS_CONV
              (Conv.LAND_CONV (Conv.LAND_CONV width_eval))
            val theorem = Conv.CONV_RULE offset (word_law schema slice)
            val (high_slice, low_slice) =
              wordsSyntax.dest_word_concat (right theorem)
          in
            Thm.TRANS theorem (Thm.MK_COMB
              (Thm.AP_TERM (Term.rator (Term.rator term))
                (prove high_slice high), prove low_slice low))
          end
        else
          finish_equation width_eval
            (word_law cpcCoreTheory.int_to_bv_slice_bit slice) term
    in Thm.TRANS initial (prove (right initial) target) end

  fun int_to_bv_elim source target =
    let
      val (operand, dim) = integer_wordSyntax.dest_i2w source
      val variable = fresh operand
      val formal = integer_wordSyntax.mk_i2w (variable, dim)
      val mod_total = SmtReplayCanon.smt_emod_total_tm
      val dest_mod = HolKernel.dest_binop mod_total (ERR "int-to-bv" "mod")
      fun dividend term =
        case Lib.total dest_mod term of
          SOME (value, modulus) =>
            if same_frontier operand value then
              SOME (Term.list_mk_comb (mod_total, [variable, modulus]))
            else NONE
        | NONE => NONE
      val projected = project_circuit dividend (Lib.K false) target
    in
      Thm.INST [{redex = variable, residue = operand}]
        (int_word_slices formal projected)
    end

  datatype overflow = Unsigned | Signed

  fun overflow_operands Unsigned source =
        let val (a, b) = numSyntax.dest_mult (boolSyntax.lhand source)
        in (wordsSyntax.dest_w2n a, wordsSyntax.dest_w2n b) end
    | overflow_operands Signed source =
        let val (a, b) = intSyntax.dest_mult
              (boolSyntax.lhand (#1 (boolSyntax.dest_disj source)))
        in (integer_wordSyntax.dest_w2i a, integer_wordSyntax.dest_w2i b) end

  (* The signed circuit extracts from the word XOR-ed with its sign mask. *)
  fun magnitude Unsigned _ word = word
    | magnitude Signed width word =
        let
          val top = numSyntax.mk_numeral (Arbnum.- (width, Arbnum.one))
          val bit = wordsSyntax.mk_word_extract
            (top, top, word, oneSyntax.one_ty)
          val mask = wordsSyntax.mk_sw2sw (bit, wordsSyntax.dim_of word)
        in wordsSyntax.mk_word_xor (word, mask) end

  fun mul_overflow mode source target =
    let
      val (a, b) = overflow_operands mode source
      val width = Library.word_width a
    in
      if Arbnum.compare (width, Arbnum.one) = EQUAL then
        let val schema =
          case mode of Unsigned => cpcCoreTheory.bv_umulo_one
          | Signed => cpcCoreTheory.bv_smulo_one
        in finish_equation width_eval (word_law schema source) target end
      else
        let
          val extended = fcpSyntax.mk_numeric_type (Arbnum.plus1 width)
          val schema =
            case mode of Unsigned => cpcCoreTheory.bv_umulo_bits
            | Signed => cpcCoreTheory.bv_smulo_bits
          val law = discharge_ground (Thm.INST_TYPE
            [{redex = Type.alpha, residue = wordsSyntax.dim_of a},
             {redex = Type.beta, residue = extended}] schema)
          val (x, y) = overflow_operands mode (boolSyntax.lhs (Thm.concl law))
          val (law, operands) =
            if same_frontier a b then
              (Thm.INST [{redex = y, residue = x}] law, [(a, x)])
            else (law, [(a, x), (b, y)])
          val expand_pair = Conv.LAND_CONV
            (Conv.REWR_CONV cpcCoreTheory.high_bit_pair_scan)
          val theorem = Conv.CONV_RULE
            (Conv.RHS_CONV (Conv.THENC (expand_pair, word_unroll))) law
          val high = #2 (boolSyntax.dest_disj (right law))
          val high_bit = case mode of Unsigned => high | Signed =>
            boolSyntax.lhs (boolSyntax.dest_neg high)
          val product = #2 (wordsSyntax.dest_word_bit high_bit)
          val opaque_product = fresh product
          val restore = List.map (fn (term, variable) =>
            {redex = variable, residue = term}) operands
          (* The target can share operand terms with internal masks and
             literals. Only extraction positions refer to circuit slots. *)
          val slots = (Term.subst restore product, opaque_product) ::
            List.map (fn (term, variable) =>
              (magnitude mode width term, magnitude mode width variable))
              operands
          fun abstract_product term =
            if same_frontier product term then SOME opaque_product else NONE
          val left = project_circuit abstract_product wordsSyntax.is_word_mul
            (right theorem)
          val right = project_circuit (extract_slots slots)
            wordsSyntax.is_word_mul target
          val bridge = SmtWordGraph.prove_retained_in
            (SmtWordGraph.new_context ()) (boolSyntax.mk_eq (left, right))
        in
          Thm.INST restore (Thm.TRANS theorem
            (Thm.INST [{redex = opaque_product, residue = product}] bridge))
        end
    end

  val right_unit = Conv.REWR_CONV (List.nth
    (Drule.CONJUNCTS (Drule.SPEC_ALL wordsTheory.WORD_MULT_CLAUSES), 3))

  fun bv_poly_norm_eq [premise] =
    let
      (* The CPC premise can append unit factors to each scaled difference. *)
      fun trailing_ones tm =
        case Lib.total wordsSyntax.dest_word_mul tm of
          SOME (left, _) =>
            if wordsSyntax.is_word_mul left then
              (case Lib.total right_unit tm of
                 NONE => Thm.REFL tm
               | SOME reduct =>
                   Thm.TRANS reduct (trailing_ones (right reduct)))
            else Thm.REFL tm
        | NONE => Thm.REFL tm
      val normalized = Conv.CONV_RULE (Conv.BINOP_CONV trailing_ones) premise
      val theorem = Drule.PART_MATCH (Lib.fst o boolSyntax.dest_imp)
        cpcCoreTheory.bv_poly_norm_eq (Thm.concl normalized)
    in discharge_ground (Thm.MP theorem normalized) end
    | bv_poly_norm_eq _ = raise ERR "bv_poly_norm_eq" "expected one premise"

  datatype method = Schematic of Thm.thm list | Congruence | Distinct
    | WordEquation of (Term.term -> Term.term -> Thm.thm)
    | WordPolynomialEquality
    | SequenceLaw of CPC_Proof.law
    | RegexLaw of CPC_Proof.law

  fun method PairwiseCong = Congruence
    | method DistinctTrue = Distinct
    | method BvRepeatElim = WordEquation bv_repeat_elim
    | method BvUmuloElim = WordEquation (mul_overflow Unsigned)
    | method BvSmuloElim = WordEquation (mul_overflow Signed)
    | method UbvToIntElim = WordEquation ubv_to_int_elim
    | method IntToBvElim = WordEquation int_to_bv_elim
    | method BvPolyNormEq = WordPolynomialEquality
    | method law =
        if CPC_StringLaw.handles law then SequenceLaw law
        else if CPC_RegexLaw.handles law then RegexLaw law
        else Schematic (theorems law)

  fun specialized {congruence, distinct_value, premise_sources, record_result}
      method premises args target =
    case method of
      SequenceLaw law => exact target (CPC_StringLaw.prove law
        {premise_sources = premise_sources, record_result = record_result}
        premises args)
    | RegexLaw law =>
        let
          val theorem = CPC_RegexLaw.prove law premise_sources
            premises args target
        in
          case target of
            NONE => theorem
          | SOME tm =>
              Thm.EQ_MP (CPC_ProofParser.align_cpc_binders
                (Thm.concl theorem) tm) theorem
        end
    | Congruence => exact target (congruence ())
    | Distinct =>
        (case target of
           SOME tm => exact target (distinct_true distinct_value premises tm)
         | NONE => raise ERR "instance" "expected a distinctness equation")
    | WordPolynomialEquality => exact target (bv_poly_norm_eq premises)
    | WordEquation prove =>
        (case (premises, target) of
           ([], SOME tm) =>
             let val (left, right) = boolSyntax.dest_eq tm
             in exact target (prove left right) end
         | _ => raise ERR "instance" "expected an unconditional word equation")
    | Schematic laws =>
    let
      fun apply schema =
        if boolSyntax.is_forall (Thm.concl schema) then
          positional_instance premises args target schema
        else if List.null premises andalso not (Option.isSome target) then
          raise ERR "instance" "no inputs to instantiate the law"
        else
          case (premises, target,
                Lib.total (boolSyntax.lhs o Thm.concl) schema) of
            ([], SOME tm, SOME lhs) =>
              if Lib.can (boolSyntax.dest_cond o #2 o boolSyntax.dest_forall)
                   lhs then binder_instance schema tm
              else instance premises target schema
          | _ => instance premises target schema
    in first apply laws end

  fun argument_equation Congruence _ = NONE
    | argument_equation (SequenceLaw _) _ = NONE
    | argument_equation (RegexLaw law) [tm] =
        if CPC_RegexLaw.premise_rule law then NONE else SOME tm
    | argument_equation _ [tm] =
        if boolSyntax.is_eq tm then SOME tm else NONE
    | argument_equation _ _ = NONE

  fun fallback _ NONE =
        raise ERR "prove" "no core law matches and no conclusion is available"
    | fallback premises (SOME target) =
        Profile.profile_with_exn_name "CPC(step:general)"
          (SmtStepProve.prove premises) target

  fun prove_target services method premises args target =
    case attempt (fn () => specialized services method premises args target) of
      SOME theorem => theorem
    | NONE => fallback premises target

  fun prove law {premises, args, stated} =
    let
      val method = method law
      val target = case stated of
          SOME _ => stated
        | NONE => argument_equation method args
      val services =
        {congruence = fn () => pairwise_cong premises args,
         premise_sources = fn () => [],
         record_result = ignore,
         distinct_value = SmtDatatypeProve.datatype_prove_with_admission
           (SmtDatatypeProve.default_admission ())}
    in prove_target services method premises args target end

  fun prove_lazy law
      {premises, args, stated, congruence, distinct_value, premise_sources,
       record_result} =
    let
      val services =
        {congruence = congruence, distinct_value = distinct_value,
         premise_sources = premise_sources, record_result = record_result}
      val method = method law
      val target = argument_equation method args
      fun ordinary () =
        case attempt (fn () =>
                specialized services method premises args target) of
          SOME theorem => theorem
        | NONE =>
            case stated () of
              NONE => fallback premises target
            | printed =>
                (case (method, target) of
                   (Congruence, _) => fallback premises printed
                 | (_, SOME _) => fallback premises printed
                 | _ => prove_target services method premises args printed)
    in
      case method of
        SequenceLaw law =>
          if CPC_StringLaw.records_result law then
            prove_target services method premises args (stated ())
          else ordinary ()
      | RegexLaw _ =>
          let
            val goal = case stated () of SOME tm => SOME tm | NONE => target
          in prove_target services method premises args goal end
      | _ => ordinary ()
    end
end
