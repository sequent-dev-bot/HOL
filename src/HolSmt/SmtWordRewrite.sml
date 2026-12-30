(* Copyright (c) 2026 The HOL4 contributors. *)

structure SmtWordRewrite : sig
  val word_laws : Thm.thm list
  val match_law : (Term.term -> Thm.thm option) ->
    Thm.thm -> Term.term -> Thm.thm
  val prove : Term.term -> Thm.thm
end =
struct
  open boolSyntax wordsSyntax
  infix 8 ++
  val op ++ = simpLib.++
  infix 3 |->
  val op |-> = Lib.|->

  val ERR = Feedback.mk_HOL_ERR "SmtWordRewrite"
  val word_laws = Drule.CONJUNCTS cpcRewriteTheory.word_laws
  val normalized_laws =
    [cpcRewriteTheory.lsl_concat_width, cpcRewriteTheory.neg_lsl_concat_width,
     cpcRewriteTheory.highest_lsl_concat_width,
     cpcRewriteTheory.lsr_concat_width, cpcRewriteTheory.word_low_concat,
     cpcRewriteTheory.word_div_nonzero]

  (* Index both complete equations and the sides that determine every
     variable and type of a rewrite. A complete equation can determine
     extraction widths that are absent from its left side. *)
  fun indexed pattern laws =
    List.foldl (fn (law, net) =>
      let
        val theorem = Drule.SPEC_ALL law
        val result = #2 (strip_imp (Thm.concl theorem))
      in
        case pattern (Thm.concl theorem, result) of
          SOME tm => Net.insert (tm, (tm, theorem)) net
        | NONE => net
      end) Net.empty laws
  val equations = indexed (SOME o #2) (word_laws @ normalized_laws)
  val rewrites = indexed (fn (law, result) =>
    let val source = lhs result in
      if List.all (fn x => Term.free_in x source) (Term.free_vars law) andalso
         List.all (fn ty => Lib.mem ty (Term.type_vars_in_term source))
           (Term.type_vars_in_term law)
      then SOME source else NONE
    end) word_laws

  val log2 = Term.prim_mk_const {Thy = "bit", Name = "LOG2"}
  fun log2_literal tm =
    let
      val operand = Term.rand tm
      val n = numSyntax.dest_numeral operand
      val _ = if n = Arbnum.zero then raise Conv.UNCHANGED else ()
      val k = numSyntax.mk_numeral (Arbnum.log2 n)
      val law = Drule.SPECL [operand, k] bitTheory.LOG2_UNIQUE
      val condition = #1 (dest_imp (Thm.concl law))
    in
      Thm.MP law
        (Drule.EQT_ELIM (SmtReplayCanon.ground_evaluate_conv condition))
    end
  val log2_ss =
    let val input = Term.genvar (#1 (Type.dom_rng (Term.type_of log2))) in
      simpLib.std_conv_ss
        {name = "LOG2_LITERAL", pats = [Term.mk_comb (log2, input)],
         conv = log2_literal}
    end

  val guard_ss = boolSimps.bool_ss ++ wordsLib.SIZES_ss ++
    numSimps.REDUCE_ss ++ intReduce.INT_REDUCE_ss ++ log2_ss
  val guard_defs = [HolSmtTheory.smt_int_ispow2_def,
                    HolSmtTheory.smt_int_log2_def, fcpTheory.finite_one,
                    fcpTheory.index_one]

  val guard_rules = SmtSharedSimp.rules (guard_ss ++
    simpLib.rewrites guard_defs)
  fun right th = rhs (Thm.concl th)
  fun reduce_guard tm =
    case SmtSharedSimp.normal_form guard_rules [] tm of
      SOME equation => equation
    | NONE => Thm.REFL tm

  fun guard lookup tm =
    case lookup tm of
      SOME th => th
    | NONE =>
        if is_conj tm then
          let val (a, b) = dest_conj tm in
            Thm.CONJ (guard lookup a) (guard lookup b)
          end
        else
          let
            val reduced = reduce_guard tm
            val remaining = right reduced
            val proof =
              if Term.aconv remaining T then boolTheory.TRUTH
              else case lookup remaining of
                SOME th => th
              | NONE =>
                  if SmtReplayImport.has_free_variables_dag remaining
                  then raise ERR "guard" "side condition is symbolic"
                  else Drule.EQT_ELIM
                    (SmtReplayCanon.ground_reduce_conv remaining)
          in Thm.EQ_MP (Thm.SYM reduced) proof end

  fun instantiate_law lookup pattern theorem target =
    let
      val instance = Drule.INST_TY_TERM
        (Term.match_term pattern target) theorem
      val (prems, _) = strip_imp (Thm.concl instance)
    in Drule.LIST_MP (List.map (guard lookup) prems) instance end

  (* For the optional CPC fast path, admit native matching only on the
     schema's fixed constructors and small comparisons of distinct operands.
     The first occurrence of a variable and pointer-identical repetitions
     need no inspection of the operand body. *)
  fun match_law lookup theorem target =
    let
      val pattern = #2 (strip_imp (Thm.concl theorem))
      val operands = ref []
      fun admit pattern term =
        if Term.is_var pattern then
          (case List.find (fn (variable, _) => Term.aconv variable pattern)
                  (!operands) of
             NONE =>
               if SmtSkeletonProve.small_comparison term term then
                 (operands := (pattern, term) :: !operands; true)
               else false
           | SOME (_, first) =>
               Portable.pointer_eq (first, term) orelse
               SmtSkeletonProve.small_comparison first term)
        else if Term.is_comb pattern andalso Term.is_comb term then
          let
            val (head, arg) = Term.dest_comb pattern
            val (operator, operand) = Term.dest_comb term
          in admit head operator andalso admit arg operand end
        else Term.is_const pattern andalso Term.is_const term andalso
             SmtSkeletonProve.small_comparison term term
      val _ = if admit pattern target then () else raise Conv.UNCHANGED
    in instantiate_law lookup pattern theorem target end

  fun first_match net align share lookup source =
    case Net.match source net of
      [] => NONE
    | items =>
        let
          val bridge = share source
          val tm = right bridge
          fun candidate (pattern, theorem) =
            SOME (instantiate_law lookup pattern theorem tm)
            handle Feedback.HOL_ERR _ => NONE
                 | Conv.UNCHANGED => NONE
          fun first [] = NONE
            | first (item :: rest) =
                case candidate item of NONE => first rest | success => success
        in Option.map (align bridge) (first items) end

  fun exact share lookup tm =
    let fun restore bridge theorem = Thm.EQ_MP (Thm.SYM bridge) theorem
        val matched = first_match equations restore share lookup
    in
      if not (is_eq tm) then NONE
      else case matched tm of
        NONE => Option.map Thm.SYM (matched (mk_eq (rhs tm, lhs tm)))
      | some => some
    end

  fun holsmt name = Term.prim_mk_const {Thy = "HolSmt", Name = name}
  val smt_div = holsmt "smt_bvudiv"
  val unary_heads =
    [w2n_tm, integer_wordSyntax.i2w_tm, integer_wordSyntax.w2i_tm]
  val binary_heads =
    [word_mul_tm, word_div_tm, word_mod_tm, word_rem_tm, word_quot_tm,
     word_lo_tm, word_concat_tm, word_and_tm, word_or_tm, word_xor_tm,
     word_xnor_tm, integer_wordSyntax.word_smod_tm, smt_div,
     holsmt "smt_bvsdiv", holsmt "smt_bvsmod"]

  fun power n =
    if n = Arbnum.zero then NONE
    else let val k = Arbnum.log2 n in
      if Arbnum.pow (Arbnum.two, k) = n then SOME k else NONE
    end

  fun literal_power negative literal =
    case Lib.total dest_mod_word_literal literal of
      NONE => NONE
    | SOME (n, width) =>
        case power n of
          SOME k => SOME (false, numSyntax.mk_numeral k)
        | NONE =>
            if negative andalso n <> Arbnum.zero andalso
               Arbnum.plus1 (Arbnum.log2 n) = width
            then Option.map (fn k => (true, numSyntax.mk_numeral k))
              (power (Arbnum.- (Arbnum.pow (Arbnum.two, width), n)))
            else NONE

  val mul_shift = Library.specialised_law
    (Conv.GSYM wordsTheory.WORD_MUL_LSL)
  val neg_mul_shift = Library.specialised_law
    cpcRewriteTheory.mul_neg_pow2_shift
  val shift_mul = Library.specialised_law wordsTheory.WORD_MUL_LSL
  val shift_limit = Library.specialised_law wordsTheory.LSL_LIMIT
  val smt_div_shift = Library.specialised_law
    cpcRewriteTheory.udiv_pow2_shift
  val div_shift = Library.specialised_law
    (Conv.GSYM wordsTheory.WORD_DIV_LSR)
  val mod_extract = Library.specialised_law
    cpcRewriteTheory.urem_pow2_extract

  val move_one_left = Conv.REWR_CONV cpcRewriteTheory.word_add_one_left
  val move_one_right = Conv.REWR_CONV cpcRewriteTheory.word_add_one_right
  val add_commute = Conv.REWR_CONV wordsTheory.WORD_ADD_COMM

  val successor_law = Conv.REWR_CONV
    (Conv.CONV_RULE (Conv.RAND_CONV (Rewrite.REWRITE_CONV
       [cpcRewriteTheory.uf_int2bv_bvult_equiv]))
       (Drule.SPEC_ALL cpcRewriteTheory.word_lo_add_one))
  val additive_zero = Conv.REWR_CONV
    (Conv.GSYM (Thm.CONJUNCT2 wordsTheory.WORD_ADD_0))

  (* Pull one successor out of the unsigned bound, preserving the order
     and sharing of its other summands. *)
  fun successor_bounds () =
    let
      val seen = SmtReplayCanon.new_pointer_table ()
      fun one word =
        case Lib.total dest_mod_word_literal word of
          SOME (value, _) => value = Arbnum.one
        | NONE => false
      fun pull tm = SmtPointerTable.memo seen tm (fn () =>
        if not (is_word_add tm) then NONE
        else
          let val (a, b) = dest_word_add tm in
            if one b then SOME (Thm.REFL tm)
            else if one a then SOME (add_commute tm)
            else
              case pull a of
                SOME theorem =>
                  SOME (Thm.TRANS (Thm.AP_THM
                    (Thm.AP_TERM (Term.rator (Term.rator tm)) theorem) b)
                    (move_one_left (mk_word_add (rhs (Thm.concl theorem), b))))
              | NONE =>
                  Option.map
                    (fn theorem =>
                      Thm.TRANS (Thm.AP_TERM (Term.rator tm) theorem)
                        (move_one_right
                          (mk_word_add (a, rhs (Thm.concl theorem)))))
                    (pull b)
          end)
    in
      fn tm =>
        if not (is_word_lo tm) then NONE
        else
          let
            val bound = Term.rand tm
            val moved = if one bound then SOME (additive_zero bound)
                        else pull bound
            fun rewrite theorem =
              let val equality = Thm.AP_TERM (Term.rator tm) theorem in
                Thm.TRANS equality (successor_law (right equality))
              end
          in Option.map rewrite moved end
    end

  fun evaluate_coefficient tm =
    let
      val natural = Conv.RAND_CONV (Conv.QCONV numLib.REDUCE_CONV)
      val numeric = if is_word_2comp tm then Conv.RAND_CONV natural
                    else natural
    in Conv.THENC (numeric, wordsLib.WORD_EVAL_CONV) tm end

  fun reduce_operand path theorem =
    Conv.CONV_RULE (Conv.LAND_CONV (path evaluate_coefficient)) theorem

  fun binary tm =
    if Term.is_comb tm andalso Term.is_comb (Term.rator tm) then
      let val (operator, b) = Term.dest_comb tm
          val (head, a) = Term.dest_comb operator
      in SOME (head, a, b) end
    else NONE

  fun normalize_power assumptions tm =
    (case binary tm of
        SOME (head, a, b) =>
          if Term.same_const head word_mul_tm then
            (case literal_power true a of
              NONE => NONE
            | SOME (negative, k) =>
                SOME (reduce_operand Conv.LAND_CONV
                  (Library.law_specl
                    (if negative then neg_mul_shift else mul_shift) [b, k])))
          else
            (case if Term.same_const head smt_div then
                    SOME smt_div_shift
                  else if Term.same_const head word_div_tm then
                    SOME div_shift
                  else if Term.same_const head word_mod_tm then
                    SOME mod_extract
                  else NONE of
               NONE => NONE
             | SOME law =>
                 case literal_power false b of
                   SOME (_, k) =>
                     let
                       val instance = Library.law_specl law [a, k]
                       val (prems, _) = strip_imp (Thm.concl instance)
                     in
                       SOME (reduce_operand Conv.RAND_CONV
                         (Drule.LIST_MP (List.map (guard assumptions) prems)
                           instance))
                     end
                 | NONE => NONE)
      | NONE => NONE)
    handle Feedback.HOL_ERR _ => NONE
         | Conv.UNCHANGED => NONE

  val product_units = Conv.FIRST_CONV (List.map Conv.REWR_CONV
    (List.take
       (Drule.CONJUNCTS (Drule.SPEC_ALL wordsTheory.WORD_MULT_CLAUSES), 4)))
  val factor_product =
    Conv.REWR_CONV cpcRewriteTheory.word_product_coefficients

  fun multiply (left, right) =
    let
      val head = Term.rator (Term.rator
        (mk_word_mul (lhs (Thm.concl left), lhs (Thm.concl right))))
    in Thm.MK_COMB (Thm.MK_COMB (Thm.REFL head, left), right) end

  (* Pull coefficients out as each product is rebuilt from its operands.
     The payload keeps the source product's sharing and order. *)
  fun gather_product tm =
    let
      val (left, right) = dest_word_mul tm
      fun coefficient operand =
        if is_word_literal operand then SOME (operand, NONE)
        else if is_word_mul operand then
          let val (a, b) = dest_word_mul operand in
            if is_word_literal a then SOME (a, SOME b) else NONE
          end
        else NONE
      val l = coefficient left
      val r = coefficient right
    in
      case (l, r) of
        (NONE, NONE) => NONE
      | (SOME (_, NONE), NONE) => SOME (product_units tm)
      | _ =>
          let
            val one = mk_n2w (numSyntax.term_of_int 1, dim_of tm)
            fun factored (operand, NONE) =
                  Thm.SYM (product_units (mk_word_mul (one, operand)))
              | factored (_, SOME (literal, NONE)) =
                  Thm.SYM (product_units (mk_word_mul (literal, one)))
              | factored (operand, SOME (_, SOME _)) = Thm.REFL operand
            val congruence = multiply
              (factored (left, l), factored (right, r))
            val regrouped = Conv.CONV_RULE (Conv.RAND_CONV factor_product)
              congruence
            val clean = Conv.THENC
              (Conv.LAND_CONV wordsLib.WORD_EVAL_CONV,
               Conv.THENC (Conv.RAND_CONV (Conv.TRY_CONV product_units),
                           Conv.TRY_CONV product_units))
          in SOME (Conv.CONV_RULE (Conv.RAND_CONV clean) regrouped) end
    end
    handle Feedback.HOL_ERR _ => NONE
         | Conv.UNCHANGED => NONE

  val concat_shifts = indexed (SOME o lhs o #2)
    [cpcRewriteTheory.concat_low_zero_lsl]

  fun literal_negation tm =
    if is_word_2comp tm andalso is_word_literal (dest_word_2comp tm) then
      Lib.total wordsLib.WORD_EVAL_CONV tm
    else NONE

  (* Convert shifts and their concatenation spelling to coefficients before
     collecting literals. This keeps the shift's contribution even when its
     payload has other literal factors. *)
  fun product_coefficients share lookup root =
    let
      val reduce_coefficient = Conv.CONV_RULE (Conv.RAND_CONV
        (Conv.LAND_CONV evaluate_coefficient))
      fun gather theorem =
        case gather_product (right theorem) of
          SOME further => Thm.TRANS theorem further
        | NONE => theorem
      fun shift tm =
        let
          val (x, amount) = dest_word_lsl tm
          val reduced = reduce_guard amount
          val k = right reduced
          val exponent = numSyntax.dest_numeral k
          val width = fcpLib.index_to_num (dim_of tm)
          val law =
            if Arbnum.< (exponent, width) then
              reduce_coefficient
                (Library.law_specl shift_mul [x, k])
            else
              let val limit = Library.law_specl shift_limit [x, k] in
                Thm.MP limit (guard lookup (#1 (dest_imp (Thm.concl limit))))
              end
        in Thm.TRANS (Thm.AP_TERM (Term.rator tm) reduced) law end
      fun whole visit tm =
        if Term.is_abs tm then SOME NONE
        else if is_word_concat tm then
          (case first_match concat_shifts Thm.TRANS share lookup tm of
             NONE => NONE
           | SOME theorem => SOME (SOME
               (case visit (right theorem) of
                  NONE => theorem
                | SOME reduced => Thm.TRANS theorem reduced)))
        else NONE
      fun node tm =
        if is_word_mul tm then gather_product tm
        else if is_word_lsl tm then SOME (gather (shift tm))
        else if is_word_2comp tm then
          (case literal_negation tm of
             SOME theorem => SOME theorem
           | NONE => SOME (gather (reduce_coefficient
               (Conv.REWR_CONV wordsTheory.WORD_NEG_MUL tm))))
        else NONE
        handle Feedback.HOL_ERR _ => NONE | Conv.UNCHANGED => NONE
    in SmtReplayCanon.shared_rewriter SmtReplayCanon.exact_left
         {whole = whole, node = node} root
    end

  datatype factors =
      Unit of Term.term
    | Factor of {atom : Term.term, power : Term.term,
                 tail : factors, term : Term.term}

  fun product_term (Unit one) = one
    | product_term (Factor {term, ...}) = term

  fun factor atom power tail = Factor
    {atom = atom, power = power, tail = tail,
     term = mk_word_mul (power, product_term tail)}


  val associate = Conv.REWR_CONV (Conv.GSYM wordsTheory.WORD_MULT_ASSOC)
  val commute = Conv.REWR_CONV wordsTheory.WORD_MULT_COMM
  val add_powers = Conv.THENC
    (Conv.REWR_CONV cpcRewriteTheory.word_factor_power_mul,
     Conv.RAND_CONV (Conv.RAND_CONV numLib.REDUCE_CONV))
  val power_one = Conv.REWR_CONV cpcRewriteTheory.word_factor_power_one
  val one_num = numSyntax.term_of_int 1

  (* Merge sorted products with one exponent per factor. In particular,
     multiplying two occurrences of a shared product adds exponents in
     its proof without expanding either occurrence into a factor tree. *)
  fun merge_factors order (left, right) =
    let val source = mk_word_mul (product_term left, product_term right) in
      case (left, right) of
        (Unit _, _) => (right, product_units source)
      | (_, Unit _) => (left, product_units source)
      | (Factor l, Factor r) =>
          case order (#atom l, #atom r) of
            LESS =>
              let
                val (rest, proof) = merge_factors order (#tail l, right)
              in
                (factor (#atom l) (#power l) rest,
                 Conv.CONV_RULE (Conv.RAND_CONV (Conv.RAND_CONV (Lib.K proof)))
                   (associate source))
              end
          | GREATER =>
              let val (sorted, proof) = merge_factors order (right, left) in
                (sorted, Thm.TRANS (commute source) proof)
              end
          | EQUAL =>
              let
                val power = add_powers (mk_word_mul (#power l, #power r))
                val (rest, proof) = merge_factors order (#tail l, #tail r)
              in
                (factor (#atom l) (rhs (Thm.concl power)) rest,
                 Thm.TRANS (factor_product source) (multiply (power, proof)))
              end
    end

  fun canonical_products share order root =
    let
      val products = SmtReplayCanon.new_pointer_table ()
      fun normalized visit tm = SmtPointerTable.memo products tm (fn () =>
        if is_word_mul tm then
          let
            val (a, b) = dest_word_mul tm
            val (left, lp) = normalized visit a
            val (right, rp) = normalized visit b
            val (sorted, proof) = merge_factors order (left, right)
            val equality = Thm.TRANS (multiply (lp, rp)) proof
            (* Retain the source occurrence at each node, so composing this
               proof never compares two rebuilt copies of a product DAG. *)
          in (sorted, SmtReplayCanon.exact_left tm equality) end
        else
          let
            val reduced = visit tm
            val bridge = share (case reduced of
                SOME theorem => right theorem
              | NONE => tm)
            val atom = right bridge
            val one = mk_n2w (one_num, dim_of atom)
            fun original theorem =
              case reduced of
                SOME earlier => Thm.TRANS earlier (Thm.TRANS bridge theorem)
              | NONE => Thm.TRANS bridge theorem
          in
            if Term.aconv atom one then (Unit one, original (Thm.REFL atom))
            else
              let
                val power =
                  mk_n2w (numSyntax.mk_exp (mk_w2n atom, one_num), dim_of atom)
                val entry = factor atom power (Unit one)
                val proof =
                  Thm.TRANS (product_units (product_term entry))
                    (power_one power)
              in (entry, original (Thm.SYM proof)) end
          end)
      fun whole visit tm =
        if is_word_mul tm then SOME (SOME (#2 (normalized visit tm)))
        else if Term.is_abs tm then SOME NONE else NONE
    in
      SmtReplayCanon.shared_rewriter SmtReplayCanon.exact_left
        {whole = whole, node = fn _ => NONE} root
    end

  fun width word = fcpLib.index_to_num (dim_of word)

  (* Set all widths before inserting the operands, including widths that
     appear only in the conclusion or guards. *)
  fun instantiate_widths types args (variables, theorem) =
    Library.law_specl
      (List.map (Term.inst types) variables, Thm.INST_TYPE types theorem)
      args

  val concat_assoc = Library.specialised_law wordsTheory.word_concat_assoc
  val adjacent_extracts =
    Library.specialised_law cpcRewriteTheory.concat_adjacent_extracts

  fun guarded lookup theorem =
    Thm.MP theorem (guard lookup (#1 (dest_imp (Thm.concl theorem))))

  fun concat_parts lookup tm =
    let
      val (a, bc) = dest_word_concat tm
      val (b, c) = dest_word_concat bc
      val ab = mk_word_concat (a, b)
      open Type
      val types = [alpha |-> dim_of a, beta |-> dim_of b, gamma |-> dim_of c,
                   delta |-> dim_of ab, mk_vartype "'e" |-> dim_of bc,
                   mk_vartype "'f" |-> dim_of tm]
    in Thm.SYM (guarded lookup
         (instantiate_widths types [a, b, c] concat_assoc)) end

  fun compact_pair share lookup tm =
    let val (a, b) = dest_word_concat tm in
      if is_word_literal a andalso is_word_literal b then
        wordsLib.WORD_EVAL_CONV tm
      else
        let
          val (hi, a_lo, x, _) = dest_word_extract a
          val (mid, lo, y, _) = dest_word_extract b
          val x = rhs (Thm.concl (share x))
          val y = rhs (Thm.concl (share y))
          val _ = Portable.pointer_eq (x, y) andalso
            numSyntax.dest_numeral a_lo =
              Arbnum.plus1 (numSyntax.dest_numeral mid)
            orelse raise Conv.UNCHANGED
          open Type
          val types = [beta |-> dim_of a, gamma |-> dim_of b,
                       delta |-> dim_of tm]
          val theorem =
            instantiate_widths types [x, hi, mid, lo, a_lo] adjacent_extracts
        in guarded lookup theorem end
    end

  val bitwise_distribute = List.map Library.specialised_law
    (Drule.CONJUNCTS cpcRewriteTheory.bitwise_concat)
  val bitwise_move = Drule.CONJUNCTS cpcRewriteTheory.bitwise_move_middle
  val bitwise_assoc = List.map (Conv.REWR_CONV o Conv.GSYM)
    [wordsTheory.WORD_AND_ASSOC, wordsTheory.WORD_OR_ASSOC,
     wordsTheory.WORD_XOR_ASSOC]
  val bitwise_commute = List.map Conv.REWR_CONV
    [wordsTheory.WORD_AND_COMM, wordsTheory.WORD_OR_COMM,
     wordsTheory.WORD_XOR_COMM]
  val bitwise_heads = [word_and_tm, word_or_tm, word_xor_tm]
  val bitwise = ListPair.zip
    (bitwise_heads, ListPair.zip
      (bitwise_distribute, ListPair.zip
        (List.map Conv.REWR_CONV bitwise_move,
         ListPair.zip (bitwise_assoc, bitwise_commute))))

  (* Move a selected associative operand to the final position, retaining
     the source order and grouping of the other operands. *)
  fun bitwise_pull selected head (middle, (assoc, commute)) =
    let
      val moved = SmtReplayCanon.new_pointer_table ()
      fun pull tm =
        case binary tm of
          SOME (opn, a, b) =>
            if not (Term.same_const opn head) then NONE
            else SmtPointerTable.memo moved tm (fn () =>
              if selected b then SOME (Thm.REFL tm)
              else if selected a then SOME (commute tm)
              else
                case pull a of
                  SOME theorem =>
                    let val step = Thm.AP_THM (Thm.AP_TERM
                      (Term.rator (Term.rator tm)) theorem) b
                    in SOME (Thm.TRANS step (middle (right step))) end
                | NONE =>
                    Option.map (fn theorem =>
                      let val step = Thm.AP_TERM (Term.rator tm) theorem
                      in Thm.TRANS step (assoc (right step)) end)
                      (pull b))
        | NONE => NONE
    in pull end

  fun bitwise_slices lookup =
    let
      val methods = List.map (fn (head, (law, methods)) =>
        (head, (law, bitwise_pull is_word_concat head methods))) bitwise
      fun apply tm =
        case binary tm of
          SOME (opn, _, _) =>
            (case List.find (Term.same_const opn o #1) methods of
               SOME (_, (law, pull)) =>
                 (case pull tm of
                    SOME moved =>
                      let
                        val (operand, split) = (Term.rand
                          (Term.rator (right moved)), Term.rand (right moved))
                        val (hi, lo) = dest_word_concat split
                        val k = width lo
                        fun num n = numSyntax.mk_numeral n
                        val args = [operand, hi, lo,
                                    num (Arbnum.less1 (width split)), num k,
                                    num (Arbnum.less1 k)]
                        open Type
                        val types = [alpha |-> dim_of hi, beta |-> dim_of lo,
                                     gamma |-> dim_of split]
                        val th = instantiate_widths types args law
                      in SOME (Thm.TRANS moved (guarded lookup th)) end
                  | NONE => NONE)
             | NONE => NONE)
        | NONE => NONE
    in apply end

  val [and_cancel, or_cancel, xor_same, xor_cancel] =
    List.map Conv.REWR_CONV
      (Drule.CONJUNCTS cpcRewriteTheory.word_bitwise_cancellation)
  val xor_equal = Conv.REWR_CONV
    (List.last (Drule.CONJUNCTS (Drule.SPEC_ALL wordsTheory.WORD_XOR_CLAUSES)))
  val bitwise_cancellations = [
    (word_and_tm, (Conv.REWR_CONV wordsTheory.WORD_AND_COMP, and_cancel)),
    (word_or_tm, (Conv.REWR_CONV wordsTheory.WORD_OR_COMP, or_cancel)),
    (word_xor_tm, (Conv.REWR_CONV wordsTheory.WORD_XOR_COMP, xor_cancel))]

  (* Traverse each shared operand once when looking for a cancelling pair.
     Record both whole operands and their associative factors. *)
  fun cancelling_pair id head tm =
    let
      val xor = Term.same_const head word_xor_tm
      val seen = SmtReplayCanon.new_pointer_table ()
      val factors = ref (Redblackmap.mkDict Int.compare)
      fun find word =
        let
          val negative = is_word_1comp word
          val key = id (if negative then dest_word_1comp word else word)
          val prior = Redblackmap.peek (!factors, key)
          fun below () =
            if not (SmtPointerTable.mark seen word) then NONE
            else case binary word of
              SOME (opn, a, b) =>
                if not (Term.same_const opn head) then NONE
                else (case find a of SOME pair => SOME pair | NONE => find b)
            | NONE => NONE
        in
          case prior of
            SOME (other, neg) =>
              if negative <> neg then
                SOME (if negative then (other, word, false)
                      else (word, other, false))
              else if xor then SOME (word, other, true)
              else below ()
          | NONE =>
              (factors := Redblackmap.insert (!factors, key, (word, negative));
               below ())
        end
    in
      case binary tm of
        SOME (_, a, b) =>
          (case find a of SOME pair => SOME pair | NONE => find b)
      | NONE => NONE
    end

  fun cancel_bitwise id tm =
    case binary tm of
      SOME (head, _, _) =>
        (case List.find (Term.same_const head o #1) bitwise_cancellations of
           SOME (_, (pair_law, nested_law)) =>
             (case cancelling_pair id head tm of
                SOME (first, last, same) =>
                  let
                    val (_, (_, methods)) =
                      valOf (List.find (Term.same_const head o #1) bitwise)
                    fun matches x = fn y => id x = id y
                    fun pull selected = bitwise_pull (matches selected)
                      head methods
                    fun cancel outer =
                      let
                        val (opn, left, b) = valOf (binary (right outer))
                      in
                        if matches first left then
                          Thm.TRANS outer
                            ((if same then xor_equal else pair_law)
                              (right outer))
                        else
                          let
                            val inner = valOf (pull first left)
                            val grouped = Thm.AP_THM (Thm.AP_TERM opn inner) b
                          in
                            Thm.TRANS outer (Thm.TRANS grouped
                              ((if same then xor_same else nested_law)
                                (right grouped)))
                          end
                      end
                  in Option.map cancel (pull last tm) end
              | NONE => NONE)
         | NONE => NONE)
    | NONE => NONE

  fun cancel_bitwise_equality id tm =
    if is_eq tm then
      let
        val (left, right) = dest_eq tm
        val a = cancel_bitwise id left
        val b = cancel_bitwise id right
      in
        if Option.isSome a orelse Option.isSome b then
          SOME (Thm.MK_COMB (Thm.AP_TERM (Term.rator (Term.rator tm))
            (Option.getOpt (a, Thm.REFL left)),
            Option.getOpt (b, Thm.REFL right)))
        else NONE
      end
    else NONE

  val compose_extract = Conv.REWR_CONV wordsTheory.WORD_EXTRACT_COMP_THM
  val index_reduce = simpLib.SIMP_CONV
    (boolSimps.bool_ss ++ wordsLib.SIZES_ss ++ numSimps.REDUCE_ss) []
  val ground_word = SmtReplayCanon.ground_reduce_conv

  fun slice_conv share lookup root =
    let
      val distribute = bitwise_slices lookup
      fun compact tm = Lib.total (compact_pair share lookup) tm
      fun node tm =
        if is_word_concat tm then
          let val (a, b) = dest_word_concat tm in
            case compact tm of
              SOME proof => SOME proof
            | NONE =>
                if is_word_concat b then SOME (concat_parts lookup tm)
                else if is_word_concat a then
                  let
                    val (prefix, hi) = dest_word_concat a
                    val pair = mk_word_concat (hi, b)
                  in
                    case compact pair of
                      SOME th =>
                        let
                          val associated = concat_parts lookup
                            (mk_word_concat (prefix, pair))
                          val append = Term.rator (lhs (Thm.concl associated))
                        in SOME (Thm.TRANS (Thm.SYM associated)
                          (Thm.AP_TERM append th)) end
                    | NONE => NONE
                  end
                else NONE
          end
        else if is_word_extract tm then
          let val (_, _, word, _) = dest_word_extract tm in
            if is_word_literal word then SOME (wordsLib.WORD_EVAL_CONV tm)
            else if is_word_extract word then
              SOME (Conv.CONV_RULE (Conv.RAND_CONV
                (Conv.THENC
                  (Conv.RATOR_CONV (Conv.RATOR_CONV
                    (Conv.RAND_CONV index_reduce)),
                   Conv.RATOR_CONV (Conv.RAND_CONV index_reduce))))
                (compose_extract tm))
            else NONE
          end
        else if integer_wordSyntax.is_i2w tm andalso
                not (SmtReplayImport.has_free_variables_dag tm) then
          SOME (ground_word tm)
        else distribute tm
      fun rewritten visit tm =
        case Lib.total node tm of
          SOME (SOME proof) =>
            SOME (case visit (right proof) of
                NONE => proof
              | SOME next => Thm.TRANS proof next)
        | _ => NONE
    in
      SmtReplayCanon.new_shared_rewriter_with_binders
        (fn _ => fn _ => NONE) SmtReplayCanon.exact_left
        {whole = fn visit => Option.map SOME o rewritten visit,
         node = rewritten} root
    end

  val finish_rules = SmtSharedSimp.rules (boolSimps.bool_ss ++
    wordsLib.SIZES_ss ++ numSimps.REDUCE_ss ++
    simpLib.rewrites [wordsTheory.WORD_ADD_0, wordsTheory.WORD_SUB_RZERO,
                      wordsTheory.WORD_2COMP_LSL, wordsTheory.SHIFT_ZERO,
                      wordsTheory.WORD_NOT_0, wordsTheory.WORD_LO_word_0,
                      wordsTheory.EXTRACT_ALL_BITS, wordsTheory.w2w_id])
  val word_logic_rules = SmtSharedSimp.rules (boolSimps.bool_ss ++
    wordsLib.WORD_UINT_MAX_ss ++ simpLib.rewrites
      [wordsTheory.WORD_NEG_1, wordsTheory.WORD_AND_CLAUSES,
       wordsTheory.WORD_OR_CLAUSES, wordsTheory.WORD_XOR_CLAUSES,
       wordsTheory.WORD_NOT_XOR, wordsTheory.WORD_NOT_0])

  fun relevant tm =
    Term.is_comb tm andalso
    let val operator = Term.rator tm in
      if Term.is_comb operator then
        List.exists (Term.same_const (Term.rator operator)) binary_heads
      else List.exists (Term.same_const operator) unary_heads
    end

  fun prove target =
    let
      val (variables, body) =
        if is_forall target then
          (SmtResource.admit_quantified_word_tree "word-rewrite" target;
           strip_forall target)
        else ([], target)
      val (hypotheses, conclusion) =
        if is_imp body then strip_imp body else ([], body)
      fun no_proof () = raise ERR "prove" "word rewrite did not prove the goal"
      fun equation_candidate tm = is_eq tm andalso
        (not (null (Net.match tm equations)) orelse
         not (null (Net.match (mk_eq (rhs tm, lhs tm)) equations)))
      val _ = if equation_candidate conclusion orelse
                 SmtResource.exists_dag relevant conclusion
              then () else no_proof ()
      val index = Susp.delay (fn () =>
        let val graph = SmtReplayGraph.new () in
          SmtReplayGraph.import_uncapped graph
            (SmtReplayGraph.root_scope graph)
        end)
      fun import tm = Susp.force index tm
      val share = #bridge o import
      val id = SmtReplayGraph.node_id o #node o import
      fun order (a, b) = Int.compare (id a, id b)
      (* Discharge only canonical assumptions inside the proof, then use
         their bridges to restore the requested antecedents. *)
      val premises = Susp.delay (fn () => List.map share hypotheses)
      val assumptions = Susp.delay (fn () =>
        let
          fun collect theorem seen =
            let val tm = Thm.concl theorem
                val key = id tm
            in
              if Option.isSome (Redblackmap.peek (seen, key)) then seen
              else
                let val added = Redblackmap.insert (seen, key, theorem) in
                  if is_conj tm then
                    collect (Thm.CONJUNCT2 theorem)
                      (collect (Thm.CONJUNCT1 theorem) added)
                  else added
                end
            end
        in List.foldl (fn (bridge, seen) =>
              collect (Thm.ASSUME (right bridge)) seen)
             (Redblackmap.mkDict Int.compare) (Susp.force premises) end)
      fun lookup tm =
        if null hypotheses then NONE
        else case Redblackmap.peek (Susp.force assumptions, id tm) of
          NONE => NONE
        | SOME theorem => SOME (Thm.EQ_MP (Thm.SYM (share tm)) theorem)
      fun discharge (bridge, theorem) =
        Conv.CONV_RULE (Conv.LAND_CONV (Lib.K (Thm.SYM bridge)))
          (Thm.DISCH (right bridge) theorem)
      fun finish theorem =
        List.foldr (Lib.uncurry Thm.GEN)
          (List.foldr discharge theorem (Susp.force premises)) variables
      fun by_rewriting () =
        let
          val matched = SmtReplayCanon.new_pointer_table ()
          val successor = successor_bounds ()
          val _ = SmtPointerTable.insert matched conclusion NONE
          fun equation tm =
            if is_eq tm then SmtPointerTable.memo matched tm
              (fn () => exact share lookup tm)
            else NONE
          fun rewrite tm =
            case equation tm of
              SOME theorem => SOME (Drule.EQT_INTRO theorem)
            | NONE =>
                case normalize_power lookup tm of
                  SOME theorem => SOME theorem
                | NONE =>
                    case successor tm of
                      SOME theorem => SOME theorem
                    | NONE => first_match rewrites Thm.TRANS share lookup tm
          fun canonicalize tm theorem = SmtReplayCanon.exact_left tm
            (Thm.TRANS theorem (share (right theorem)))
          fun compose (NONE, equation) = equation
            | compose (equation, NONE) = equation
            | compose (SOME first, SOME next) = SOME (Thm.TRANS first next)
          fun current NONE = conclusion
            | current (SOME th) = right th
          fun apply conversion theorem =
            compose (theorem, conversion (current theorem))
          fun opaque tm = if Term.is_abs tm then SOME NONE else NONE
          val saw_product = ref false
          fun coefficients_at tm =
            if is_word_mul tm then
              (saw_product := true; gather_product tm)
            else literal_negation tm
          val coefficients = SmtReplayCanon.new_shared_rewriter
            SmtReplayCanon.exact_left {whole = opaque, node = coefficients_at}
            conclusion
          val law_rewrite = SmtReplayCanon.new_shared_rewriter canonicalize
            {whole = fn tm =>
               if Term.is_abs tm then SOME NONE
               else Option.map (SOME o Drule.EQT_INTRO) (equation tm),
             node = rewrite}
          fun simplify NONE = NONE
            | simplify theorem =
                apply (SmtSharedSimp.normal_form finish_rules []) theorem
          fun reflexive tm =
            if Term.aconv tm T then SOME boolTheory.TRUTH
            else if is_eq tm then
              let val (a, b) = dest_eq tm in
                if Portable.pointer_eq (a, b) then SOME (Thm.REFL a)
                else
                  let val left = import a and right = import b in
                    if #node left = #node right then
                      SOME (Thm.TRANS (#bridge left) (Thm.SYM (#bridge right)))
                    else NONE
                  end
              end
            else NONE
          fun conclude NONE = reflexive conclusion
            | conclude (SOME theorem) =
                Option.map (Thm.EQ_MP (Thm.SYM theorem))
                  (reflexive (right theorem))
          val cancelled = apply (cancel_bitwise_equality id) coefficients
          val result = simplify (apply law_rewrite cancelled)
        in
          case conclude result of
            SOME theorem => theorem
          | NONE =>
              let
                val normalized =
                  if SmtResource.exists_dag is_word_concat (current result)
                  then apply (slice_conv share lookup) result
                  else result
                val sliced =
                  if Option.isSome normalized orelse
                     SmtResource.exists_dag is_word_xor (current normalized)
                  then apply (SmtSharedSimp.normal_form word_logic_rules [])
                         normalized
                  else normalized
              in
                case conclude sliced of
                  SOME theorem => theorem
                | NONE =>
                    if not (!saw_product) then no_proof ()
                    else
                      let
                        val common =
                          apply (product_coefficients share lookup) result
                      in
                        case conclude common of
                          SOME theorem => theorem
                        | NONE =>
                            let val canon =
                              apply (canonical_products share order) common
                            in
                              case conclude canon of
                                SOME theorem => theorem
                              | NONE =>
                                  let val reduced =
                                    simplify (apply law_rewrite canon)
                                  in case conclude reduced of
                                       SOME theorem => theorem
                                     | NONE => no_proof ()
                                  end
                            end
                      end
              end
        end
    in
      case exact share lookup conclusion of
        SOME theorem => finish theorem
      | NONE => finish (by_rewriting ())
    end
end
