Theory smtfloatWordAdd
Ancestors
  arithmetic bit words integer real intreal smtfloat
  smtfloatWordFma
Libs
  wordsLib intLib realLib

(* Addition keeps subnormal significands unnormalised.  A zero exponent
   denotes the same scale as exponent one. *)
Definition smtfp_word_add_exponent_def:
  smtfp_word_add_exponent (exponent : 'w word) : 'c word =
    if exponent = 0w then 1w else w2w exponent
End

Definition smtfp_word_add_significand_def:
  smtfp_word_add_significand (exponent : 'w word)
      (fraction : 't word) : 'a word =
    (w2w fraction) ||
      (if exponent = 0w then 0w
       else 1w << dimindex (:'t))
End

Theorem smtfp_word_add_exponent_exact:
  dimword (:'w) <= dimword (:'c) ==>
  w2n (smtfp_word_add_exponent (exponent : 'w word) : 'c word) =
  smtfp_circuit_exp exponent
Proof
  strip_tac >>
  Cases_on `exponent = 0w`
  >- simp [smtfp_word_add_exponent_def,
       smtfp_circuit_exp_def] >>
  `w2n (exponent : 'w word) < dimword (:'c)` by
    metis_tac [w2n_lt, arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  asm_simp_tac std_ss [smtfp_word_add_exponent_def,
    smtfp_circuit_exp_def, w2w_def, w2n_n2w,
    arithmeticTheory.LESS_MOD]
QED

Theorem smtfp_word_add_significand_exact:
  dimindex (:'t) + 1 <= dimindex (:'a) ==>
  w2n (smtfp_word_add_significand
    (exponent : 'w word) (fraction : 't word) : 'a word) =
  smtfp_circuit_sig exponent fraction
Proof
  strip_tac >>
  `w2n fraction < 2 ** dimindex (:'t)` by
    simp [GSYM dimword_def, w2n_lt] >>
  `2 ** dimindex (:'t) + w2n fraction < dimword (:'a)` by
    (`2 ** dimindex (:'t) + w2n fraction <
       2 ** (dimindex (:'t) + 1)` by
       (simp [EXP_ADD] >> decide_tac) >>
     `2 ** (dimindex (:'t) + 1) <= dimword (:'a)` by
       simp [dimword_def, EXP_BASE_LE_MONO] >>
     decide_tac) >>
  `w2n fraction < dimword (:'a)` by decide_tac >>
  Cases_on `exponent = 0w`
  >- (asm_simp_tac std_ss [smtfp_word_add_significand_def,
        smtfp_circuit_sig_def, WORD_OR_CLAUSES, w2w_def,
        w2n_n2w, LESS_MOD]) >>
  `((w2w fraction : 'a word) &&
      1w << dimindex (:'t)) = 0w` by
    (srw_tac [wordsLib.WORD_BIT_EQ_ss] [] >>
     Cases_on `i < dimindex (:'t)` >>
     asm_simp_tac arith_ss []) >>
  `((w2w fraction : 'a word) ||
      1w << dimindex (:'t)) =
    w2w fraction + 1w << dimindex (:'t)` by
    asm_simp_tac bool_ss [WORD_ADD_OR] >>
  asm_simp_tac pure_ss [smtfp_word_add_significand_def,
    smtfp_circuit_sig_def] >>
  simp_tac bool_ss [COND_CLAUSES] >>
  qpat_x_assum `(_ || _) = _`
    (fn th => once_rewrite_tac [th]) >>
  asm_simp_tac std_ss [w2w_def, WORD_MUL_LSL,
    MULT_CLAUSES, word_mul_n2w, word_add_n2w,
    w2n_n2w, LESS_MOD, Once ADD_COMM]
QED

Theorem smtfp_word_add_working_value:
  dimindex (:'t) + 1 <= dimindex (:'a) /\
  w2n (smtfp_word_add_significand
    (exponent : 'w word) (fraction : 't word) : 'a word) * 8 <
    dimword (:'a) ==>
  w2n ((smtfp_word_add_significand exponent fraction : 'a word)
    << 3) = smtfp_circuit_sig exponent fraction * 8
Proof
  rpt strip_tac >>
  `w2n (smtfp_word_add_significand exponent fraction : 'a word) =
   smtfp_circuit_sig exponent fraction` by
    (irule smtfp_word_add_significand_exact >>
     asm_rewrite_tac []) >>
  `(smtfp_word_add_significand exponent fraction : 'a word) =
   n2w (w2n (smtfp_word_add_significand
     exponent fraction : 'a word))` by
    simp [] >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  asm_simp_tac arith_ss [WORD_MUL_LSL, word_mul_n2w,
    w2n_n2w, LESS_MOD, Once MULT_COMM]
QED

Theorem smtfp_word_add_scale_eight:
  (&n : real) * (2 pow E / 2 pow (B + t)) =
  &(n * 8) * 2 pow E / 2 pow (B + t + 3)
Proof
  `B + t + 3 = (B + t) + 3` by decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD,
    realTheory.REAL_OF_NUM_MUL] >>
  `(2:real) pow (B + t) <> 0` by simp [] >>
  simp [] >>
  rewrite_tac [GSYM realTheory.REAL_OF_NUM_MUL] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_add_working_bound:
  dimindex (:'a) = dimindex (:'t) + 6 ==>
  w2n (smtfp_word_add_significand
    (exponent : 'w word) (fraction : 't word) : 'a word) * 8 <
    dimword (:'a)
Proof
  strip_tac >>
  `dimindex (:'t) + 1 <= dimindex (:'a)` by simp [] >>
  `w2n (smtfp_word_add_significand exponent fraction : 'a word) =
   smtfp_circuit_sig exponent fraction` by
    (irule smtfp_word_add_significand_exact >>
     asm_rewrite_tac []) >>
  `smtfp_circuit_sig exponent fraction <
   2 * 2 ** dimindex (:'t)` by
    MATCH_ACCEPT_TAC smtfp_circuit_sig_bound >>
  `2 * 2 ** dimindex (:'t) * 8 <= dimword (:'a)` by
    (asm_simp_tac std_ss [dimword_def, EXP_ADD] >>
     decide_tac) >>
  decide_tac
QED

Theorem smtfp_word_add_working_properties:
  dimindex (:'a) = dimindex (:'t) + 6 ==>
  let value = (smtfp_word_add_significand
    (exponent : 'w word) (fraction : 't word) : 'a word) << 3 in
  w2n value < 2 ** (dimindex (:'t) + 4) /\
  w2n value MOD 8 = 0 /\ ~word_lsb value
Proof
  strip_tac >>
  `dimindex (:'t) + 1 <= dimindex (:'a)` by simp [] >>
  `w2n (smtfp_word_add_significand exponent fraction : 'a word) *
      8 < dimword (:'a)` by
    (irule smtfp_word_add_working_bound >>
     asm_rewrite_tac []) >>
  `w2n ((smtfp_word_add_significand exponent fraction :
      'a word) << 3) =
   smtfp_circuit_sig exponent fraction * 8` by
    (irule smtfp_word_add_working_value >>
     asm_rewrite_tac []) >>
  `smtfp_circuit_sig exponent fraction <
    2 * 2 ** dimindex (:'t)` by
    MATCH_ACCEPT_TAC smtfp_circuit_sig_bound >>
  simp_tac bool_ss [LET_THM] >>
  rpt conj_tac
  >- (asm_simp_tac std_ss [EXP_ADD] >> decide_tac)
  >- (asm_simp_tac std_ss [arithmeticTheory.MOD_MULT,
        arithmeticTheory.MOD_EQ_0]) >>
  irule smtfp_fma_mod_eight_even >>
  asm_simp_tac std_ss [arithmeticTheory.MOD_MULT,
    arithmeticTheory.MOD_EQ_0]
QED

Theorem smtfp_word_add_operand_real:
  dimindex (:'a) = dimindex (:'t) + 6 ==>
  float_to_real
    (<| Sign := sign; Exponent := exponent;
        Significand := fraction |> : ('t,'w) float) =
  let work = (smtfp_word_add_significand exponent fraction :
    'a word) << 3 in
  let value = &(w2n work) *
    2 pow smtfp_circuit_exp exponent /
    2 pow (words$INT_MAX (:'w) + dimindex (:'t) + 3) in
    if sign = 0w then value else -value
Proof
  strip_tac >>
  `dimindex (:'t) + 1 <= dimindex (:'a)` by decide_tac >>
  `w2n (smtfp_word_add_significand exponent fraction :
      'a word) * 8 < dimword (:'a)` by
    (irule smtfp_word_add_working_bound >>
     asm_rewrite_tac []) >>
  `w2n ((smtfp_word_add_significand exponent fraction :
      'a word) << 3) =
    smtfp_circuit_sig exponent fraction * 8` by
    (irule smtfp_word_add_working_value >>
     asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM, smtfp_circuit_value] >>
  wordsLib.Cases_on_word_value `sign` >>
  asm_simp_tac std_ss [wordsTheory.w2n_n2w,
    wordsTheory.word_1_n2w,
    realTheory.REAL_MUL_LID,
    realTheory.REAL_MUL_LNEG] >>
  simp [] >>
  simp_tac std_ss [realTheory.REAL_POW_ADD,
    GSYM realTheory.REAL_OF_NUM_MUL,
    arithmeticTheory.ADD_ASSOC] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_add_normal_high:
  5 <= smtfp_circuit_exp (exponent : 'w word) ==>
  2 ** (dimindex (:'t) + 3) <=
    smtfp_circuit_sig exponent (fraction : 't word) * 8
Proof
  strip_tac >>
  Cases_on `exponent = 0w`
  >- fs [smtfp_circuit_exp_def] >>
  fs [smtfp_circuit_sig_def] >>
  `2 ** (dimindex (:'t) + 3) = 2 ** dimindex (:'t) * 8` by
    simp [arithmeticTheory.EXP_ADD] >>
  fs []
QED

Theorem smtfp_word_add_width_consequences:
  B = words$INT_MAX (:'w) /\
  dimindex (:'a) = t + 6 /\
  2 * B + t + 10 <= words$INT_MIN (:'c) ==>
  dimindex (:'a) <= dimword (:'c) /\
  B < words$INT_MIN (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  t + 3 < dimword (:'c) /\
  integer_word$INT_MIN (:'c) <= -(&(B + t + 4)) /\
  &(2 * B + 1) <= integer_word$INT_MAX (:'c)
Proof
  strip_tac >>
  `words$INT_MAX (:'c) = words$INT_MIN (:'c) - 1 /\
   dimword (:'c) = 2 * words$INT_MIN (:'c)` by
    simp [wordsTheory.INT_MAX_def,
      wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  `dimindex (:'a) <= dimword (:'c) /\
   B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   t + 3 < dimword (:'c) /\
   B + t + 4 <= words$INT_MIN (:'c) /\
   2 * B + 1 < words$INT_MIN (:'c)` by
    decide_tac >>
  `integer_word$INT_MIN (:'c) =
     -(&(words$INT_MIN (:'c))) /\
   integer_word$INT_MAX (:'c) =
     &(words$INT_MIN (:'c)) - 1` by
    (rewrite_tac [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def] >>
     intLib.ARITH_TAC) >>
  asm_rewrite_tac [] >>
  fs [integerTheory.INT_LE] >> intLib.ARITH_TAC
QED

Theorem smtfp_word_add_finite_exponent_range:
  2 <= dimindex (:'w) /\
  (exponent : 'w word) <> UINT_MAXw ==>
  1 <= smtfp_circuit_exp exponent /\
  smtfp_circuit_exp exponent <= 2 * words$INT_MAX (:'w)
Proof
  strip_tac >>
  qabbrev_tac `B = words$INT_MAX (:'w)` >>
  `0 < B` by
    (simp [Abbr `B`] >>
     irule smtfp_fma_bias_positive >>
     asm_rewrite_tac []) >>
  `dimword (:'w) = 2 * (B + 1)` by
    (fs [Abbr `B`, wordsTheory.INT_MAX_def,
      wordsTheory.dimword_IS_TWICE_INT_MIN] >>
     decide_tac) >>
  `w2n (UINT_MAXw : 'w word) = dimword (:'w) - 1` by
    simp [GSYM WORD_NEG_1, wordsTheory.w2n_minus1] >>
  `w2n exponent < dimword (:'w)` by
    simp [wordsTheory.w2n_lt] >>
  `w2n exponent <> dimword (:'w) - 1` by
    metis_tac [wordsTheory.w2n_11] >>
  `w2n exponent <= 2 * B` by decide_tac >>
  Cases_on `exponent = 0w` >>
  fs [smtfp_circuit_exp_def] >>
  `w2n exponent <> 0` by
    (strip_tac >> fs [wordsTheory.w2n_eq_0]) >>
  decide_tac
QED

Theorem smtfp_word_add_exponent_width:
  B = words$INT_MAX (:'w) /\
  B < words$INT_MIN (:'c) ==>
  dimword (:'w) <= dimword (:'c)
Proof
  strip_tac >>
  `0 < words$INT_MIN (:'w)` by
    simp [wordsTheory.INT_MIN_def] >>
  `B + 1 = words$INT_MIN (:'w)` by
    (fs [wordsTheory.INT_MAX_def] >>
     `0 < words$INT_MIN (:'w)` by
       simp [wordsTheory.INT_MIN_def] >>
     decide_tac) >>
  `dimword (:'w) = 2 * words$INT_MIN (:'w) /\
   dimword (:'c) = 2 * words$INT_MIN (:'c)` by
    simp [wordsTheory.dimword_IS_TWICE_INT_MIN] >>
  decide_tac
QED

Theorem smtfp_word_add_positive_word_signed:
  w2n (value : 'c word) < words$INT_MIN (:'c) ==>
  w2i value = &(w2n value)
Proof
  simp [integer_wordTheory.w2i_eq_w2n]
QED

Theorem smtfp_word_add_exponent_signed_exact:
  2 <= dimindex (:'w) /\
  (exponent : 'w word) <> UINT_MAXw /\
  dimword (:'w) <= dimword (:'c) /\
  2 * words$INT_MAX (:'w) <= words$INT_MAX (:'c) ==>
  w2i (smtfp_word_add_exponent exponent : 'c word) =
    &(smtfp_circuit_exp exponent)
Proof
  strip_tac >>
  `w2n (smtfp_word_add_exponent exponent : 'c word) =
   smtfp_circuit_exp exponent` by
    (irule smtfp_word_add_exponent_exact >>
     asm_rewrite_tac []) >>
  `smtfp_circuit_exp exponent <=
   2 * words$INT_MAX (:'w)` by
    metis_tac [smtfp_word_add_finite_exponent_range] >>
  `words$INT_MAX (:'c) < words$INT_MIN (:'c)` by
    (simp [wordsTheory.INT_MAX_def,
      wordsTheory.INT_MIN_def] >> decide_tac) >>
  `w2n (smtfp_word_add_exponent exponent : 'c word) <
   words$INT_MIN (:'c)` by decide_tac >>
  `w2i (smtfp_word_add_exponent exponent : 'c word) =
   &(w2n (smtfp_word_add_exponent exponent : 'c word))` by
    (irule smtfp_word_add_positive_word_signed >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_add_ordered_gap:
  1 <= w2n (xexp : 'c word) /\
  1 <= w2n (yexp : 'c word) /\
  w2n xexp < words$INT_MIN (:'c) /\
  w2n yexp < words$INT_MIN (:'c) ==>
  let xhigh = (yexp <=+ xexp) in
  let high = if xhigh then xexp else yexp in
  let low = if xhigh then yexp else xexp in
    1 <= w2n low /\
    w2n low <= w2n high /\
    w2n (high - low) = w2n high - w2n low
Proof
  strip_tac >>
  Cases_on `yexp <=+ xexp` >>
  fs [LET_THM, wordsTheory.WORD_LS,
    wordsTheory.word_sub_w2n] >>
  decide_tac
QED

Theorem smtfp_word_add_sticky_high:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimword (:'w) <= dimword (:'c) /\
  (high_exp : 'c word) = smtfp_word_add_exponent (ex : 'w word) /\
  (high : 'a word) =
    (smtfp_word_add_significand ex (fx : 't word) : 'a word) << 3 /\
  1 <= w2n (low_exp : 'c word) /\
  low_exp <=+ high_exp /\
  w2n (data : 'a word) MOD 8 = 0 /\
  smtfp_word_align_sticky data (high_exp - low_exp) =
    (quotient, T) ==>
  2 ** (dimindex (:'t) + 3) <= w2n high
Proof
  strip_tac >>
  `w2n (high_exp - low_exp) =
   w2n high_exp - w2n low_exp` by
    metis_tac [wordsTheory.word_sub_w2n] >>
  `w2n data MOD 2 ** w2n (high_exp - low_exp) <> 0` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `4 <= w2n (high_exp - low_exp)` by
    metis_tac [smtfp_fma_sticky_gap] >>
  `5 <= w2n high_exp` by decide_tac >>
  `w2n high_exp = smtfp_circuit_exp ex` by
    (asm_rewrite_tac [] >>
     irule smtfp_word_add_exponent_exact >>
     asm_rewrite_tac []) >>
  `w2n high = smtfp_circuit_sig ex fx * 8` by
    (asm_rewrite_tac [] >>
     irule smtfp_word_add_working_value >>
     `dimindex (:'t) + 1 <= dimindex (:'a)` by decide_tac >>
     asm_rewrite_tac [] >>
     irule smtfp_word_add_working_bound >>
     asm_rewrite_tac []) >>
  mp_tac (Q.INST [`exponent` |-> `ex : 'w word`,
    `fraction` |-> `fx : 't word`]
    smtfp_word_add_normal_high) >>
  fs []
QED

Theorem smtfp_word_add_num_capacity[local]:
  (high : num) < n /\ (low : num) < n ==>
  high + low + 1 < 2 * n
Proof
  rpt strip_tac >> decide_tac
QED

Theorem smtfp_word_add_signed_capacity:
  dimindex (:'a) = t + 6 /\
  high < 2 ** (t + 4) /\ low < 2 ** (t + 4) ==>
  high + low + 1 < words$INT_MIN (:'a)
Proof
  strip_tac >>
  `words$INT_MIN (:'a) = 2 ** (t + 5)` by
    (`dimindex (:'a) - 1 = t + 5` by decide_tac >>
     asm_simp_tac std_ss [wordsTheory.INT_MIN_def]) >>
  `2 ** (t + 5) = 2 * 2 ** (t + 4)` by
    (`t + 5 = 1 + (t + 4)` by decide_tac >>
     qpat_x_assum `t + 5 = 1 + (t + 4)`
       (fn th => once_rewrite_tac [th]) >>
     simp [arithmeticTheory.EXP_ADD]) >>
  `high + low + 1 < 2 * 2 ** (t + 4)` by
    (irule smtfp_word_add_num_capacity >>
     asm_rewrite_tac []) >>
  fs []
QED

Theorem smtfp_word_add_aligned_capacity:
  dimindex (:'a) = t + 6 /\
  w2n (high : 'a word) < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  w2n high + w2n quotient + 1 < words$INT_MIN (:'a)
Proof
  strip_tac >>
  `w2n quotient = w2n data DIV 2 ** w2n amount` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `w2n quotient <= w2n data` by
    asm_simp_tac std_ss [arithmeticTheory.DIV_LESS_EQ] >>
  irule smtfp_word_add_signed_capacity >>
  qexists_tac `t` >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_word_add_sticky_quotient_bound:
  4 <= j /\ low < 2 ** (t + 4) ==>
  low DIV 2 ** j < 2 ** t
Proof
  strip_tac >>
  `0 < 2 ** j` by simp [] >>
  asm_simp_tac bool_ss [arithmeticTheory.DIV_LT_X] >>
  irule arithmeticTheory.LESS_LESS_EQ_TRANS >>
  qexists_tac `2 ** (t + 4)` >>
  asm_rewrite_tac [] >>
  rewrite_tac [GSYM arithmeticTheory.EXP_ADD] >>
  simp [arithmeticTheory.EXP_BASE_LE_MONO]
QED

Theorem smtfp_word_add_sticky_separation:
  2 ** (t + 3) <= high /\ quotient < 2 ** t ==>
  2 ** (t + 2) <= high - quotient - 1
Proof
  strip_tac >>
  `2 ** (t + 2) = 2 ** t * 4 /\
   2 ** (t + 3) = 2 ** t * 8` by
    simp [arithmeticTheory.EXP_ADD] >>
  `0 < 2 ** t` by simp [] >>
  fs [] >> decide_tac
QED

Theorem smtfp_word_add_sticky_signed_lower:
  2 ** (t + 3) <= high /\
  low < 2 ** (t + 4) /\ 4 <= j /\
  quotient = low DIV 2 ** j /\ delta <= 1 /\
  n = (if subtract then &high - &quotient - &delta
       else &high + &quotient + &delta : int) ==>
  &(2 ** (t + 2)) <= n
Proof
  strip_tac >>
  `quotient < 2 ** t` by
    metis_tac [smtfp_word_add_sticky_quotient_bound] >>
  `2 ** (t + 2) <= high - quotient - 1` by
    metis_tac [smtfp_word_add_sticky_separation] >>
  `0 < 2 ** (t + 2)` by simp [] >>
  `2 ** (t + 2) + quotient + delta <= high` by decide_tac >>
  Cases_on `subtract` >>
  fs [integerTheory.INT_ADD, integerTheory.INT_LE] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_add_sticky_lower:
  dimindex (:'a) = t + 6 /\
  2 ** (t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient T in
    2 ** (t + 2) <= w2n odd_sum /\
    ~(odd_sum < 0w)
Proof
  strip_tac >>
  qabbrev_tac `odd_sum =
    smtfp_word_odd_addsub subtract high quotient T` >>
  `w2n quotient = w2n data DIV 2 ** w2n amount /\
   w2n data MOD 2 ** w2n amount <> 0` by
    metis_tac [smtfp_word_align_sticky_exact] >>
  `4 <= w2n amount` by
    metis_tac [smtfp_fma_sticky_gap] >>
  `w2n high + w2n quotient + 1 < words$INT_MIN (:'a)` by
    metis_tac [smtfp_word_add_aligned_capacity] >>
  qabbrev_tac `delta = if ~word_lsb quotient then 1 else 0` >>
  `delta <= 1` by
    (Cases_on `word_lsb quotient` >> simp [Abbr `delta`]) >>
  (fn g => mp_tac (Q.INST
      [`high` |-> `high : 'a word`,
       `low` |-> `quotient : 'a word`,
       `sticky` |-> `T`, `subtract` |-> `subtract`]
      smtfp_word_odd_addsub_signed) g) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then assume_tac >>
  `(&(2 ** (t + 2)) : int) <= w2i odd_sum` by
    (fs [LET_THM, Abbr `odd_sum`, Abbr `delta`] >>
     irule smtfp_word_add_sticky_signed_lower >>
     qexistsl_tac
       [`if ~word_lsb quotient then 1 else 0`,
        `w2n high`, `w2n amount`, `w2n data`,
        `w2n quotient`, `subtract`] >>
     asm_rewrite_tac [] >>
     Cases_on `word_lsb quotient` >> simp []) >>
  `0 <= w2i odd_sum` by
    (`0 < 2 ** (t + 2)` by simp [] >>
     fs [integerTheory.INT_LE] >> intLib.ARITH_TAC) >>
  `w2i odd_sum = &(w2n odd_sum)` by
    metis_tac [smtfp_word_nonnegative_w2i] >>
  simp_tac bool_ss [LET_THM] >>
  conj_tac
  >- (fs [integerTheory.INT_LE] >> decide_tac) >>
  asm_simp_tac std_ss [integer_wordTheory.WORD_LTi,
    integer_wordTheory.word_0_w2i] >>
  simp [integerTheory.INT_LT]
QED

Theorem smtfp_word_add_sticky_round_to_odd:
  dimindex (:'a) = t + 6 /\
  2 ** (t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  smtfp_round_to_odd t
    (w2n (smtfp_word_odd_addsub subtract high quotient T))
    (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount))
Proof
  strip_tac >>
  `w2n high + w2n quotient + 1 < words$INT_MIN (:'a)` by
    metis_tac [smtfp_word_add_aligned_capacity] >>
  `2 ** (t + 2) <=
     w2n (smtfp_word_odd_addsub subtract high quotient T) /\
   ~(smtfp_word_odd_addsub subtract high quotient T < 0w)` by
    (mp_tac smtfp_word_add_sticky_lower >>
     asm_simp_tac bool_ss [LET_THM]) >>
  `0 <= w2i
     (smtfp_word_odd_addsub subtract high quotient T)` by
    (fs [integer_wordTheory.WORD_LTi,
      integer_wordTheory.word_0_w2i] >> intLib.ARITH_TAC) >>
  `w2i (smtfp_word_odd_addsub subtract high quotient T) =
   &(w2n (smtfp_word_odd_addsub subtract high quotient T))` by
    metis_tac [smtfp_word_nonnegative_w2i] >>
  mp_tac (Q.INST [`sticky` |-> `T`]
    smtfp_word_odd_addsub_sticky_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  `(&(w2n (smtfp_word_odd_addsub
    subtract high quotient T)) : int) % 2 = 1` by
    metis_tac [] >>
  `ODD (w2n (smtfp_word_odd_addsub
    subtract high quotient T))` by
    (fs [integerTheory.INT_MOD,
      arithmeticTheory.ODD_EVEN,
      arithmeticTheory.EVEN_MOD2]) >>
  asm_simp_tac bool_ss [smtfloatRoundTheory.smtfp_round_to_odd_def,
    real_of_int_num] >>
  metis_tac [real_of_int_num]
QED

Theorem smtfp_word_add_sticky_positive:
  dimindex (:'a) = t + 6 /\
  2 ** (t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, T) ==>
  0 < (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount) : real)
Proof
  strip_tac >>
  qabbrev_tac `n = w2n
    (smtfp_word_odd_addsub subtract high quotient T)` >>
  `2 ** (t + 2) <= n` by
    (mp_tac smtfp_word_add_sticky_lower >>
     asm_simp_tac bool_ss [LET_THM, Abbr `n`]) >>
  `2 <= n` by
    (`2 <= 2 ** (t + 2)` by
       simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
     decide_tac) >>
  `smtfp_round_to_odd t n
    (if subtract then
       &(w2n high) - &(w2n data) / &(2 ** w2n amount)
     else &(w2n high) + &(w2n data) / &(2 ** w2n amount))` by
    (fs [Abbr `n`] >>
     irule smtfp_word_add_sticky_round_to_odd >>
     asm_rewrite_tac []) >>
  fs [smtfloatRoundTheory.smtfp_round_to_odd_def] >>
  `2 <= (&n : real)` by simp [] >>
  realLib.REAL_ASM_ARITH_TAC
QED

Theorem smtfp_word_add_aligned_round:
  dimindex (:'a) = t + 6 /\
  2 ** (t + 3) <= w2n (high : 'a word) /\
  w2n high < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky in
  let negative = (odd_sum < 0w) in
  let magnitude = if negative then -odd_sum else odd_sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    (exact = 0 <=> magnitude = 0w) /\
    (magnitude <> 0w ==>
      (exact < 0 <=> negative) /\
      0 <= (if negative then -exact else exact) /\
      smtfp_round_to_odd t (w2n magnitude)
        (if negative then -exact else exact))
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky` >>
  qabbrev_tac `negative = (odd_sum < 0w)` >>
  qabbrev_tac `magnitude = if negative then -odd_sum else odd_sum` >>
  qabbrev_tac `exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount)` >>
  `w2n high + w2n quotient + 1 < words$INT_MIN (:'a)` by
    (irule smtfp_word_add_aligned_capacity >>
     qexistsl_tac [`amount : 'c word`, `data : 'a word`,
       `sticky`, `t`] >>
     asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  Cases_on `sticky`
  >- (`2 ** (t + 2) <= w2n odd_sum /\ ~negative` by
        (mp_tac smtfp_word_add_sticky_lower >>
         asm_simp_tac bool_ss [LET_THM,
           Abbr `odd_sum`, Abbr `negative`]) >>
      `0 < exact` by
        (mp_tac smtfp_word_add_sticky_positive >>
         asm_simp_tac bool_ss [Abbr `exact`]) >>
      `smtfp_round_to_odd t (w2n odd_sum) exact` by
        (mp_tac smtfp_word_add_sticky_round_to_odd >>
         asm_simp_tac bool_ss [Abbr `odd_sum`, Abbr `exact`]) >>
      `magnitude = odd_sum` by simp [Abbr `magnitude`] >>
      `magnitude <> 0w` by
        (`0 < 2 ** (t + 2)` by simp [] >>
         strip_tac >> fs [wordsTheory.w2n_eq_0]) >>
      `odd_sum <> 0w` by metis_tac [] >>
      asm_simp_tac bool_ss [] >>
      simp [realTheory.REAL_LT_IMP_LE] >>
      realLib.REAL_ASM_ARITH_TAC) >>
  `exact = if negative then -&(w2n magnitude)
           else &(w2n magnitude)` by
    (mp_tac (Q.INST [`subtract` |-> `subtract`,
       `high` |-> `high : 'a word`,
       `data` |-> `data : 'a word`,
       `amount` |-> `amount : 'c word`,
       `quotient` |-> `quotient : 'a word`]
       smtfp_word_fma_no_sticky_magnitude) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM,
       Abbr `exact`, Abbr `negative`,
       Abbr `odd_sum`, Abbr `magnitude`]) >>
  Cases_on `negative` >>
  asm_simp_tac bool_ss [smtfloatRoundTheory.smtfp_round_to_odd_def,
    wordsTheory.w2n_eq_0, realTheory.REAL_OF_NUM_EQ] >>
  simp [realTheory.REAL_OF_NUM_LT,
    realTheory.REAL_OF_NUM_LE] >>
  realLib.REAL_ARITH_TAC
QED

Theorem smtfp_word_add_aligned_any:
  dimindex (:'a) = t + 6 /\
  w2n (high : 'a word) < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high /\
  (sticky ==> 2 ** (t + 3) <= w2n high) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient, sticky) ==>
  let odd_sum =
    smtfp_word_odd_addsub subtract high quotient sticky in
  let negative = (odd_sum < 0w) in
  let magnitude = if negative then -odd_sum else odd_sum in
  let exact = if subtract then
      &(w2n high) - &(w2n data) / &(2 ** w2n amount)
    else &(w2n high) + &(w2n data) / &(2 ** w2n amount) in
    (exact = 0 <=> magnitude = 0w) /\
    (magnitude <> 0w ==>
      (exact < 0 <=> negative) /\
      0 <= (if negative then -exact else exact) /\
      smtfp_round_to_odd t (w2n magnitude)
        (if negative then -exact else exact))
Proof
  strip_tac >>
  Cases_on `sticky`
  >- (irule smtfp_word_add_aligned_round >>
      fs [] >> asm_rewrite_tac []) >>
  `w2n high + w2n quotient + 1 < words$INT_MIN (:'a)` by
    (irule smtfp_word_add_aligned_capacity >>
     qexistsl_tac [`amount : 'c word`, `data : 'a word`,
       `F`, `t`] >>
     asm_rewrite_tac []) >>
  simp_tac bool_ss [LET_THM] >>
  mp_tac (Q.INST [`high` |-> `high : 'a word`,
    `data` |-> `data : 'a word`,
    `amount` |-> `amount : 'c word`,
    `quotient` |-> `quotient : 'a word`,
    `subtract` |-> `subtract`, `t` |-> `t`]
    smtfp_word_fma_aligned_no_sticky) >>
  asm_simp_tac bool_ss [LET_THM]
QED

Theorem smtfp_word_add_aligned_real_nonzero:
  dimindex (:'a) = t + 6 /\
  w2n (high_word : 'a word) < 2 ** (t + 4) /\
  w2n (data : 'a word) < 2 ** (t + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==> 2 ** (t + 3) <= w2n high_word) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient : 'a word, sticky) /\
  a_low + b_high + w2n (amount : 'c word) =
    a_high + b_low /\
  (exact : real) =
    (if (high_sign : word1) = 0w then
       &(w2n high_word) * 2 pow a_high / 2 pow (b_high + k)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (b_high + k))) +
    (if (low_sign : word1) = 0w then
       &(w2n data) * 2 pow a_low / 2 pow (b_low + k)
     else -(&(w2n data) * 2 pow a_low /
       2 pow (b_low + k))) /\
  (odd_sum : 'a word) = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky /\
  negative = (odd_sum < 0w) /\
  (mag_word : 'a word) =
    (if negative then -odd_sum else odd_sum) /\
  (aligned : real) =
    (if high_sign = low_sign then
       &(w2n high_word) + &(w2n data) / 2 pow w2n amount
     else &(w2n high_word) - &(w2n data) / 2 pow w2n amount) /\
  (r : real) = (if negative then -aligned else aligned) /\
  (sign : word1) =
    high_sign ?? (if negative then 1w else 0w) ==>
  (exact = 0 <=> mag_word = 0w) /\
  (mag_word <> 0w ==>
    0 < r /\
    smtfp_round_to_odd t (w2n mag_word) r /\
    exact = (if sign = 0w then
      r * 2 pow a_high / 2 pow (b_high + k)
    else -(r * 2 pow a_high / 2 pow (b_high + k))))
Proof
  strip_tac >>
  (fn g => mp_tac (Q.INST [`high` |-> `high_word : 'a word`,
    `data` |-> `data : 'a word`,
    `amount` |-> `amount : 'c word`,
    `quotient` |-> `quotient : 'a word`,
    `subtract` |-> `(high_sign : word1) <> low_sign`,
    `t` |-> `t`] smtfp_word_add_aligned_any) g) >>
  impl_tac >- (rpt conj_tac >>
    (first_assum ACCEPT_TAC ORELSE metis_tac [])) >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  `exact = if (sign : word1) = 0w then
      r * 2 pow a_high / 2 pow (b_high + k)
    else -(r * 2 pow a_high / 2 pow (b_high + k))` by
    ((fn g => mp_tac (Q.INST
       [`high` |-> `w2n (high_word : 'a word)`,
        `low` |-> `w2n (data : 'a word)`,
        `j` |-> `w2n (amount : 'c word)`,
        `a_high` |-> `a_high`, `a_low` |-> `a_low`,
        `b_high` |-> `b_high`, `b_low` |-> `b_low`,
        `k` |-> `k`,
        `high_sign` |-> `high_sign : word1`,
        `low_sign` |-> `low_sign : word1`,
        `negative` |-> `negative`]
       smtfp_fma_signed_aligned_scale) g) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >>
     qpat_x_assum `exact = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `aligned = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `r = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     qpat_x_assum `sign = _` (fn th =>
       once_rewrite_tac [GSYM th]) >>
     disch_then ACCEPT_TAC) >>
  `0 < (2 : real) pow a_high / 2 pow (b_high + k)` by
    simp [realTheory.REAL_LT_DIV] >>
  `exact = 0 <=> r = 0` by
    (Cases_on `(sign : word1) = 0w` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0,
       realTheory.real_div, realTheory.REAL_ENTIRE,
       realTheory.REAL_INV_EQ_0] >>
     simp []) >>
  `r = 0 <=> aligned = 0` by
    (Cases_on `negative` >>
     asm_simp_tac bool_ss [realTheory.REAL_NEG_EQ0]) >>
  `(if high_sign <> low_sign then
      &(w2n high_word) - &(w2n data) /
        &(2 ** w2n amount)
    else &(w2n high_word) + &(w2n data) /
        &(2 ** w2n amount)) = aligned` by
    (Cases_on `(high_sign : word1) = low_sign` >>
     asm_simp_tac bool_ss [realTheory.REAL_OF_NUM_POW]) >>
  conj_tac >- metis_tac [] >>
  strip_tac >>
  `0 <= r` by metis_tac [] >>
  `r <> 0` by metis_tac [] >>
  `0 < r` by
    metis_tac [realTheory.REAL_LE_LT] >>
  metis_tac []
QED

Theorem smtfp_word_add_fit_exact:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <= w2n (normalised : 'a word) ==>
  smtfp_round_to_odd (dimindex (:'t))
    (w2n (smtfp_word_fit normalised : 's word))
    (&(w2n normalised) * 2 pow dimindex (:'s) /
       2 pow dimindex (:'a))
Proof
  strip_tac >>
  irule smtfloatWordMulTheory.smtfp_word_fit_round_to_odd >>
  strip_tac >>
  `dimindex (:'t) + 2 +
     (dimindex (:'a) - dimindex (:'s)) <= dimindex (:'a) - 1` by
    decide_tac >>
  `2 ** (dimindex (:'t) + 2 +
      (dimindex (:'a) - dimindex (:'s))) <=
   2 ** (dimindex (:'a) - 1)` by
    simp [arithmeticTheory.EXP_BASE_LE_MONO] >>
  decide_tac
QED

Theorem smtfp_word_add_fit_scale:
  a = t + 6 /\ s = t + 5 ==>
  (&n : real) * 2 pow s / 2 pow a = &n / 2
Proof
  strip_tac >>
  `a = s + 1` by decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2:real) pow s <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_add_normalise_fit_odd:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'a) <= dimword (:'c) /\
  (magnitude : 'a word) <> 0w ==>
  let lz = smtfp_word_leading_zeros magnitude : 'c word in
  let normalised = smtfp_word_lsl_bv magnitude lz in
  let sig = smtfp_word_fit normalised : 's word in
    smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
      (&(w2n magnitude) * 2 pow w2n lz / 2)
Proof
  strip_tac >>
  qabbrev_tac `lz = smtfp_word_leading_zeros magnitude : 'c word` >>
  qabbrev_tac `normalised = smtfp_word_lsl_bv magnitude lz` >>
  `w2n normalised = w2n magnitude * 2 ** w2n lz /\
   2 ** (dimindex (:'a) - 1) <= w2n normalised` by
    (mp_tac (Q.INST [`magnitude` |-> `magnitude : 'a word`]
       smtfp_word_fma_normalise_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >>
     strip_tac >>
     fs [Abbr `lz`, Abbr `normalised`]) >>
  mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
    smtfp_word_add_fit_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  `(&(w2n normalised) : real) * 2 pow dimindex (:'s) /
   2 pow dimindex (:'a) =
   &(w2n magnitude) * 2 pow w2n lz / 2` by
    (mp_tac (Q.INST [`a` |-> `dimindex (:'a)`,
       `s` |-> `dimindex (:'s)`,
       `t` |-> `dimindex (:'t)`,
       `n` |-> `w2n (normalised : 'a word)`]
       smtfp_word_add_fit_scale) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac std_ss [realTheory.REAL_OF_NUM_MUL,
       realTheory.REAL_OF_NUM_POW]) >>
  asm_simp_tac bool_ss [LET_THM, Abbr `lz`, Abbr `normalised`]
QED

Theorem smtfp_word_add_two_stage_scale:
  (&n : real) * 2 pow (a + t + 2) /
    2 pow (b + t + 3 + lz + t + 1) =
  &n * 2 pow (a + 1) / 2 pow (b + lz + t + 3)
Proof
  `a + t + 2 = (a + 1) + (t + 1) /\
   b + t + 3 + lz + t + 1 =
     (b + lz + t + 3) + (t + 1)` by
    decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2:real) pow (t + 1) <> 0 /\
   2 pow (b + lz + t + 3) <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_add_fit_rto_scale:
  (&m : real) * 2 pow lz / 2 =
  &m * 2 pow (lz + t + 1) / 2 pow (t + 2)
Proof
  `lz + t + 1 = lz + (t + 1) /\
   t + 2 = (t + 1) + 1` by decide_tac >>
  asm_rewrite_tac [realTheory.REAL_POW_ADD] >>
  `(2:real) pow (t + 1) <> 0` by simp [] >>
  RealField.REAL_FIELD_TAC
QED

Theorem smtfp_word_add_two_stage_scale_normal:
  (&n : real) * 2 pow (a + (t + 2)) /
    2 pow (b + (lz + (2 * t + 4))) =
  &n * 2 pow (a + 1) / 2 pow (b + (lz + (t + 3)))
Proof
  `a + (t + 2) = a + t + 2 /\
   b + (lz + (2 * t + 4)) = b + t + 3 + lz + t + 1 /\
   b + (lz + (t + 3)) = b + lz + t + 3` by
    decide_tac >>
  asm_rewrite_tac [smtfp_word_add_two_stage_scale]
QED

Theorem smtfp_word_add_fitted_high:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <=
    w2n (normalised : 'a word) ==>
  2 ** (dimindex (:'s) - 1) <=
    w2n (smtfp_word_fit normalised : 's word)
Proof
  strip_tac >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `dimindex (:'a) = t + 6 /\
   dimindex (:'s) = t + 5` by
    simp [Abbr `t`] >>
  `dimindex (:'a) - 1 = t + 5 /\
   dimindex (:'s) - 1 = t + 4` by
    decide_tac >>
  `2 ** (t + 5) <= w2n normalised` by
    fs [] >>
  `smtfp_round_to_odd t
    (w2n (smtfp_word_fit normalised : 's word))
    (&(w2n normalised) * 2 pow dimindex (:'s) /
       2 pow dimindex (:'a))` by
    (qunabbrev_tac `t` >>
     irule smtfp_word_add_fit_exact >>
     asm_rewrite_tac []) >>
  `&(w2n normalised) * 2 pow dimindex (:'s) /
      2 pow dimindex (:'a) =
   &(w2n normalised) / 2` by
    (irule smtfp_word_add_fit_scale >>
     qexists_tac `dimindex (:'t)` >>
     fs [Abbr `t`]) >>
  `(2 : real) pow (t + 4) <= &(w2n normalised) / 2` by
    (`(0 : real) < 2` by simp [] >>
     asm_simp_tac bool_ss [realTheory.REAL_LE_RDIV_EQ] >>
     `2 pow (t + 4) * 2 pow 1 =
      &(2 ** (t + 5)) : real` by
       (rewrite_tac [GSYM realTheory.REAL_POW_ADD,
          GSYM realTheory.REAL_OF_NUM_POW] >>
        AP_TERM_TAC >> decide_tac) >>
     `((2 : real) pow 1) = 2` by simp [] >>
     fs [realTheory.REAL_OF_NUM_LE] >>
     fs [arithmeticTheory.ZERO_LT_EXP]) >>
  `2 ** (t + 4) <=
    w2n (smtfp_word_fit normalised : 's word)` by
    (qunabbrev_tac `t` >>
     irule smtfp_fma_round_to_odd_high >>
     qexists_tac `&(w2n normalised) / 2` >>
     asm_rewrite_tac [] >> metis_tac []) >>
  asm_rewrite_tac [] >> decide_tac
QED

Theorem smtfp_word_add_fitted_lz_zero:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  2 ** (dimindex (:'a) - 1) <=
    w2n (normalised : 'a word) ==>
  (smtfp_word_fit normalised : 's word) <> 0w /\
  dimindex (:'s) - 1 -
    LOG2 (w2n (smtfp_word_fit normalised : 's word)) = 0
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  qabbrev_tac `n = w2n
    (smtfp_word_fit normalised : 's word)` >>
  qabbrev_tac `t = dimindex (:'t)` >>
  `dimindex (:'s) = t + 5` by
    simp [Abbr `t`] >>
  `dimindex (:'s) - 1 = t + 4` by decide_tac >>
  `2 ** (dimindex (:'s) - 1) <=
    w2n (smtfp_word_fit normalised : 's word)` by
    (qunabbrev_tac `t` >>
     irule smtfp_word_add_fitted_high >>
     asm_rewrite_tac []) >>
  `2 ** (t + 4) <= n` by
    (qpat_x_assum `dimindex (:'s) - 1 = t + 4`
       (fn th => once_rewrite_tac [GSYM th]) >>
     simp_tac bool_ss [Abbr `n`] >>
     qpat_x_assum `2 ** (dimindex (:'s) - 1) <= _`
       ACCEPT_TAC) >>
  `n < dimword (:'s)` by
    simp [Abbr `n`, wordsTheory.w2n_lt] >>
  `dimword (:'s) = 2 ** (t + 5)` by
    asm_simp_tac std_ss [wordsTheory.dimword_def] >>
  `n < 2 ** (t + 5)` by metis_tac [] >>
  `LOG2 n = t + 4` by
    (irule bitTheory.LOG2_UNIQUE >>
     `SUC (t + 4) = t + 5` by decide_tac >>
     qpat_x_assum `SUC (t + 4) = t + 5`
       (fn th => once_rewrite_tac [th]) >>
     asm_rewrite_tac []) >>
  `0 < 2 ** (t + 4)` by simp [] >>
  `0 < n` by decide_tac >>
  `smtfp_word_fit normalised <> 0w : 's word` by
    (strip_tac >> fs [Abbr `n`]) >>
  conj_tac
  >- (qpat_x_assum `smtfp_word_fit normalised <> 0w : 's word`
        ACCEPT_TAC) >>
  qunabbrev_tac `n` >>
  qpat_x_assum `dimindex (:'s) - 1 = t + 4`
    (fn th => once_rewrite_tac [th]) >>
  qpat_x_assum
    `LOG2 (w2n (smtfp_word_fit normalised : 's word)) = t + 4`
    (fn th => once_rewrite_tac [th]) >>
  simp []
QED

Theorem smtfp_word_add_i2w_sub[local]:
  (i2w i : 'a word) - i2w j = i2w (i - j)
Proof
  rewrite_tac [wordsTheory.word_sub_def,
    wordsTheory.WORD_NEG_MUL,
    integer_wordTheory.MULT_MINUS_ONE,
    integer_wordTheory.word_i2w_add,
    integerTheory.int_sub]
QED

Theorem smtfp_word_add_unbias_exact:
  1 <= e /\ e <= 2 * B /\
  B < words$INT_MIN (:'c) /\
  2 * B <= words$INT_MAX (:'c) /\
  w2n (high_exp : 'c word) = e ==>
  w2i (high_exp - n2w B) = &e - &B
Proof
  strip_tac >>
  `high_exp = i2w (&e) : 'c word` by
    (simp [integer_wordTheory.i2w_pos] >>
     metis_tac [wordsTheory.n2w_w2n]) >>
  `n2w B = i2w (&B) : 'c word` by
    simp [integer_wordTheory.i2w_pos] >>
  asm_rewrite_tac [smtfp_word_add_i2w_sub] >>
  irule integer_wordTheory.w2i_i2w >>
  fs [integer_wordTheory.INT_MIN_def,
    integer_wordTheory.INT_MAX_def,
    wordsTheory.INT_MAX_def,
    integerTheory.INT_LE] >>
  intLib.ARITH_TAC
QED

Theorem smtfp_word_add_magnitude_lz:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'a) <= dimword (:'c) /\
  (magnitude : 'a word) <> 0w ==>
  w2n (smtfp_word_leading_zeros magnitude : 'c word) <=
    dimindex (:'t) + 5
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`magnitude` |-> `magnitude : 'a word`]
    smtfp_word_fma_normalise_exact) >>
  impl_tac >- asm_rewrite_tac [] >>
  simp_tac bool_ss [LET_THM] >>
  strip_tac >>
  decide_tac
QED

Theorem smtfp_word_add_exponent_adjust_exact:
  w2i (high_exp : 'c word) = &a - &b /\
  w2n (lz : 'c word) = k /\
  integer_word$INT_MIN (:'c) <= &(a + 1) - &(b + k) /\
  &(a + 1) - &(b + k) <= integer_word$INT_MAX (:'c) ==>
  w2i (high_exp + 1w - lz) = &(a + 1) - &(b + k)
Proof
  strip_tac >>
  `high_exp = i2w (&a - &b) : 'c word` by
    metis_tac [integer_wordTheory.i2w_w2i] >>
  `lz = i2w (&k) : 'c word` by
    metis_tac [integer_wordTheory.i2w_pos,
      wordsTheory.n2w_w2n] >>
  `1w = i2w (1 : int) : 'c word` by
    simp [integer_wordTheory.i2w_pos] >>
  asm_rewrite_tac [integer_wordTheory.word_i2w_add,
    smtfp_word_add_i2w_sub] >>
  `(&a - &b) + 1 - &k : int =
   &(a + 1) - &(b + k)` by
    (rewrite_tac [GSYM integerTheory.INT_ADD] >>
     intLib.ARITH_TAC) >>
  asm_rewrite_tac [] >>
  irule integer_wordTheory.w2i_i2w >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_add_round_capacity:
  B = words$INT_MAX (:'w) /\ t = dimindex (:'t) /\
  2 * B + t + 10 <= words$INT_MIN (:'c) /\
  1 <= e /\ e <= 2 * B /\ k <= t + 5 /\
  w2n (high_exp : 'c word) = e /\
  w2n (lz : 'c word) = k /\
  (exp_in : 'c word) = high_exp - n2w B + 1w - lz ==>
  w2i exp_in = &(e + 1) - &(B + k) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0
Proof
  strip_tac >>
  `B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   t + 3 < dimword (:'c)` by
    (fs [wordsTheory.INT_MAX_def,
      wordsTheory.dimword_IS_TWICE_INT_MIN] >>
     decide_tac) >>
  `w2i (high_exp - n2w B) = &e - &B` by
    (irule smtfp_word_add_unbias_exact >>
     asm_rewrite_tac []) >>
  `integer_word$INT_MIN (:'c) <= &(e + 1) - &(B + k) /\
   &(e + 1) - &(B + k) <=
     integer_word$INT_MAX (:'c)` by
    (fs [integer_wordTheory.INT_MIN_def,
       integer_wordTheory.INT_MAX_def,
       wordsTheory.INT_MAX_def,
       integerTheory.INT_LE] >>
     intLib.ARITH_TAC) >>
  `w2i exp_in = &(e + 1) - &(B + k)` by
    (mp_tac (Q.INST
      [`high_exp` |-> `(high_exp : 'c word) - n2w B`,
       `lz` |-> `lz : 'c word`,
       `a` |-> `e`, `b` |-> `B`, `k` |-> `k`]
      smtfp_word_add_exponent_adjust_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  conj_tac >- asm_rewrite_tac [] >>
  asm_rewrite_tac
    [smtfloatWordRoundTheory.smtfp_word_round_capacity_def] >>
  fs [integer_wordTheory.INT_MIN_def,
    integerTheory.INT_LE] >> intLib.ARITH_TAC
QED

Theorem smtfp_word_add_two_stage_fitted:
  2 <= dimindex (:'w) /\ 0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) magnitude r /\
  smtfp_round_to_odd (dimindex (:'t)) significand
    (&magnitude * 2 pow lz / 2) ==>
  (smt_float_round mode (sign = (1w : word1))
    (if sign = 0w then
       r * 2 pow a / 2 pow (b + dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + dimindex (:'t) + 3))) : ('t,'w) float) =
  smt_float_round mode (sign = 1w)
    (if sign = 0w then
       &significand * 2 pow (a + 1) /
         2 pow (b + lz + dimindex (:'t) + 3)
     else -(&significand * 2 pow (a + 1) /
         2 pow (b + lz + dimindex (:'t) + 3)))
Proof
  strip_tac >>
  `smtfp_round_to_odd (dimindex (:'t)) significand
    (&magnitude * 2 pow (lz + dimindex (:'t) + 1) /
      2 pow (dimindex (:'t) + 2))` by
    (asm_simp_tac bool_ss [GSYM smtfp_word_add_fit_rto_scale]) >>
  mp_tac (Q.INST
    [`r` |-> `r : real`, `a` |-> `a`,
     `b` |-> `b + dimindex (:'t) + 3`,
     `k` |-> `lz + dimindex (:'t) + 1`,
     `magnitude` |-> `magnitude`,
     `significand` |-> `significand`,
     `mode` |-> `mode`, `sign` |-> `sign : word1`]
    (SPEC_ALL smtfp_fma_two_stage_round)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => once_rewrite_tac [th]) >>
  Cases_on `sign = (0w : word1)` >>
  simp [smtfp_word_add_two_stage_scale_normal]
QED

Theorem smtfp_word_add_fitted_round:
  2 <= dimindex (:'w) /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  (sig : 's word) <> 0w /\
  2 ** (dimindex (:'t) + 4) <= w2n sig /\
  dimindex (:'s) - 1 - LOG2 (w2n sig) = 0 /\
  smtfp_word_round_capacity (:'t # 'w)
    (exp_in : 'c word) 0 /\
  w2i exp_in = &(a + 1) - &(b + lz) /\
  0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) magnitude r /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
    (&magnitude * 2 pow lz / 2) ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
    (if sign = 0w then
       r * 2 pow a / 2 pow (b + dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + dimindex (:'t) + 3))))) : ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  mp_tac (Q.INST
    [`r` |-> `r : real`, `a` |-> `a`, `b` |-> `b`,
     `lz` |-> `lz`, `magnitude` |-> `magnitude`,
     `significand` |-> `w2n (sig : 's word)`,
     `mode` |-> `mode`, `sign` |-> `sign : word1`]
    (SPEC_ALL smtfp_word_add_two_stage_fitted)) >>
  impl_tac >- asm_rewrite_tac [] >>
  disch_then (fn th => rewrite_tac [th]) >>
  qpat_x_assum `w2i exp_in = _` (fn th =>
    assume_tac th >>
    ASM_CASES_TAC
      (mk_comb
        (mk_comb (``$<= : int -> int -> bool``, lhs (concl th)),
         ``&B : int``)))
  >- ((fn g => MATCH_MP_TAC (Q.INST
        [`a` |-> `a + 1`, `b` |-> `b + lz`]
        smtfloatWordRoundTheory.smtfp_word_round_exact) g) >>
      asm_rewrite_tac [] >>
      fs [] >> intLib.ARITH_TAC) >>
  `&B < w2i exp_in` by intLib.ARITH_TAC >>
  `w2i (n2w B : 'c word) = &B` by
    (irule integer_wordTheory.w2i_n2w_pos >>
     decide_tac) >>
  `(n2w B : 'c word) < exp_in` by
    (asm_simp_tac bool_ss [integer_wordTheory.WORD_LTi,
       integer_wordTheory.w2i_n2w_pos] >>
     fs [] >> intLib.ARITH_TAC) >>
  `b + lz + B + 1 <= a + 1` by
    (fs [integerTheory.INT_ADD,
      integerTheory.INT_MUL] >> intLib.ARITH_TAC) >>
  `2 pow (B + 1) <=
    &(w2n sig) * 2 pow (a + 1) /
      2 pow (b + lz + dimindex (:'t) + 3)` by
    (irule smtfp_fma_fitted_overflow_bound >>
     asm_rewrite_tac []) >>
  `smtfp_word_round mode sign sig exp_in shape =
    smtfp_circuit_overflow mode
      (ARB : ('t,'w) smtfp) sign` by
    (irule smtfloatWordRoundTheory.smtfp_word_round_overflow >>
     qpat_x_assum `B = words$INT_MAX (:'w)`
       (fn th => once_rewrite_tac [GSYM th]) >>
     asm_rewrite_tac []) >>
  `smt_float_round mode (sign = 1w)
      (if sign = 0w then
         &(w2n sig) * 2 pow (a + 1) /
           2 pow (b + lz + dimindex (:'t) + 3)
       else -(&(w2n sig) * 2 pow (a + 1) /
           2 pow (b + lz + dimindex (:'t) + 3))) =
    smtfp_rep (smtfp_circuit_overflow mode
      (ARB : ('t,'w) smtfp) sign) : ('t,'w) float` by
    (irule smtfloatRoundTheory.smtfp_round_overflow >>
     qpat_x_assum `B = words$INT_MAX (:'w)`
       (fn th => once_rewrite_tac [GSYM th]) >>
     asm_rewrite_tac []) >>
  asm_rewrite_tac [] >>
  simp [smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_rep_canonical]
QED

Theorem smtfp_word_add_round_magnitude_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  dimindex (:'a) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  (mag_word : 'a word) <> 0w /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp + 1w - lz /\
  w2i high_exp = &a - &b /\ k = w2n lz /\
  integer_word$INT_MIN (:'c) <= &(a + 1) - &(b + k) /\
  &(a + 1) - &(b + k) <= integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0 /\
  0 <= r /\
  smtfp_round_to_odd (dimindex (:'t)) (w2n mag_word) r ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w)
    (if sign = 0w then
       r * 2 pow a / 2 pow (b + dimindex (:'t) + 3)
     else -(r * 2 pow a /
       2 pow (b + dimindex (:'t) + 3))))) : ('t,'w) smtfp)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `2 ** (dimindex (:'a) - 1) <= w2n normalised` by
    (mp_tac (Q.INST [`magnitude` |-> `mag_word : 'a word`]
      smtfp_word_fma_normalise_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac bool_ss [LET_THM] >> metis_tac []) >>
  `sig <> 0w /\
   dimindex (:'s) - 1 - LOG2 (w2n sig) = 0` by
    (mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
      smtfp_word_add_fitted_lz_zero) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  `2 ** (dimindex (:'s) - 1) <= w2n sig` by
    (mp_tac (Q.INST [`normalised` |-> `normalised : 'a word`]
      smtfp_word_add_fitted_high) >>
     impl_tac >- asm_rewrite_tac [] >>
     metis_tac []) >>
  `dimindex (:'s) - 1 = dimindex (:'t) + 4` by decide_tac >>
  `2 ** (dimindex (:'t) + 4) <= w2n sig` by
    fs [] >>
  `w2i exp_in = &(a + 1) - &(b + k)` by
    (mp_tac (Q.INST [`high_exp` |-> `high_exp : 'c word`,
      `lz` |-> `lz : 'c word`, `a` |-> `a`, `b` |-> `b`,
      `k` |-> `k`] smtfp_word_add_exponent_adjust_exact) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  `smtfp_round_to_odd (dimindex (:'t)) (w2n sig)
     (&(w2n mag_word) * 2 pow k / 2)` by
    (mp_tac (Q.INST [`magnitude` |-> `mag_word : 'a word`]
      smtfp_word_add_normalise_fit_odd) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM]) >>
  (fn g => MATCH_MP_TAC (Q.INST
    [`magnitude : num` |-> `w2n (mag_word : 'a word)`,
     `lz : num` |-> `k`]
    smtfp_word_add_fitted_round) g) >>
  asm_rewrite_tac []
QED

Definition smtfp_word_add_fields_def:
  smtfp_word_add_fields mode subtract
      (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('a # 's # 'd # 'c) itself) :
      word1 # 'w word # 't word =
    let ysign = if subtract then ~sy else sy in
    let xzero = (ex = 0w /\ fx = 0w) in
    let yzero = (ey = 0w /\ fy = 0w) in
    let zero_sign =
      if xzero /\ yzero /\ sx = ysign then sx
      else if mode = RTN then 1w else 0w in
    if smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy then
      (0w, UINT_MAXw, 1w)
    else if ex = UINT_MAXw /\ ey = UINT_MAXw then
      if sx = ysign then (sx, UINT_MAXw, 0w)
      else (0w, UINT_MAXw, 1w)
    else if ex = UINT_MAXw then (sx, UINT_MAXw, 0w)
    else if ey = UINT_MAXw then (ysign, UINT_MAXw, 0w)
    else if xzero /\ yzero then (zero_sign, 0w, 0w)
    else
      let xexp = (smtfp_word_add_exponent ex : 'c word) in
      let yexp = (smtfp_word_add_exponent ey : 'c word) in
      let xsig = (smtfp_word_add_significand ex fx : 'a word) << 3 in
      let ysig = (smtfp_word_add_significand ey fy : 'a word) << 3 in
      let xhigh = (yexp <=+ xexp) in
      let high_exp = if xhigh then xexp else yexp in
      let low_exp = if xhigh then yexp else xexp in
      let high = if xhigh then xsig else ysig in
      let low = if xhigh then ysig else xsig in
      let high_sign = if xhigh then sx else ysign in
      let low_sign = if xhigh then ysign else sx in
      let (quotient, sticky) =
        smtfp_word_align_sticky low (high_exp - low_exp) in
      let odd_sum = smtfp_word_odd_addsub
        (high_sign <> low_sign) high quotient sticky in
      let negative = (odd_sum < 0w) in
      let magnitude = if negative then -odd_sum else odd_sum in
      if magnitude = 0w then (zero_sign, 0w, 0w)
      else
        let sign = high_sign ?? (if negative then 1w else 0w) in
        let lz = smtfp_word_leading_zeros magnitude : 'c word in
        let normalised = smtfp_word_lsl_bv magnitude lz in
        let significand = smtfp_word_fit normalised : 's word in
        let exponent = high_exp - n2w (INT_MAX (:'w)) + 1w - lz in
        let (encoded, fraction) =
          smtfp_word_round_fields mode sign significand exponent
            (ARB : 'd word) in
        (sign, encoded, fraction)
End

Definition smtfp_word_add_def:
  smtfp_word_add mode subtract
      (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('a # 's # 'd # 'c) itself) : ('t,'w) smtfp =
    let (sign, exponent, fraction) =
      smtfp_word_add_fields mode subtract
        sx ex fx sy ey fy widths in
    smtfp_bits sign exponent fraction
End

Theorem smtfp_word_add_nan:
  smtfp_nan_pattern (ex : 'w word) (fx : 't word) \/
  smtfp_nan_pattern (ey : 'w word) (fy : 't word) ==>
  smtfp_word_add mode subtract sx ex fx sy ey fy
    (widths : ('a # 's # 'd # 'c) itself) =
  (smtfp_nan : ('t,'w) smtfp)
Proof
  simp [smtfp_word_add_def, smtfp_word_add_fields_def,
    smtfloatTheory.smtfp_bits_nan, LET_THM]
QED

Theorem smtfp_word_add_ordered_nonzero_exact:
  2 <= dimindex (:'w) /\ 0 < dimindex (:'t) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  dimindex (:'a) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\ B < words$INT_MIN (:'c) /\
  w2n (high_word : 'a word) < 2 ** (dimindex (:'t) + 4) /\
  w2n (data : 'a word) < 2 ** (dimindex (:'t) + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==> 2 ** (dimindex (:'t) + 3) <= w2n high_word) /\
  smtfp_word_align_sticky data (amount : 'c word) =
    (quotient : 'a word, sticky) /\
  a_low + w2n amount = a_high /\
  (exact : real) =
    (if (high_sign : word1) = 0w then
       &(w2n high_word) * 2 pow a_high /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n high_word) * 2 pow a_high /
       2 pow (B + dimindex (:'t) + 3))) +
    (if (low_sign : word1) = 0w then
       &(w2n data) * 2 pow a_low /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n data) * 2 pow a_low /
       2 pow (B + dimindex (:'t) + 3))) /\
  (odd_sum : 'a word) = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky /\
  negative = (odd_sum < 0w) /\
  (mag_word : 'a word) =
    (if negative then -odd_sum else odd_sum) /\
  mag_word <> 0w /\
  (aligned : real) =
    (if high_sign = low_sign then
       &(w2n high_word) + &(w2n data) / 2 pow w2n amount
     else &(w2n high_word) - &(w2n data) / 2 pow w2n amount) /\
  (r : real) = (if negative then -aligned else aligned) /\
  (sign : word1) =
    high_sign ?? (if negative then 1w else 0w) /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) = high_exp - n2w B + 1w - lz /\
  w2n high_exp = a_high /\ 1 <= a_high /\ a_high <= 2 * B /\
  2 * B <= words$INT_MAX (:'c) /\
  integer_word$INT_MIN (:'c) <=
    &(a_high + 1) - &(B + w2n lz) /\
  &(a_high + 1) - &(B + w2n lz) <=
    integer_word$INT_MAX (:'c) /\
  smtfp_word_round_capacity (:'t # 'w) exp_in 0 ==>
  smtfp_word_round mode sign sig exp_in (shape : 'd word) =
  (SmtFp (canon (smt_float_round mode (sign = 1w) exact)) :
    ('t,'w) smtfp)
Proof
  strip_tac >>
  `0 < r /\
   smtfp_round_to_odd (dimindex (:'t)) (w2n mag_word) r /\
   exact = (if sign = 0w then
     r * 2 pow a_high / 2 pow (B + dimindex (:'t) + 3)
   else -(r * 2 pow a_high /
     2 pow (B + dimindex (:'t) + 3)))` by
    ((fn g => mp_tac (Q.INST
      [`t` |-> `dimindex (:'t)`,
       `b_high` |-> `0`, `b_low` |-> `0`,
       `k` |-> `B + dimindex (:'t) + 3`]
      smtfp_word_add_aligned_real_nonzero) g) >>
     impl_tac >-
       (simp_tac std_ss [arithmeticTheory.ADD_CLAUSES] >>
        rpt conj_tac >>
        (fn (asl, gl) =>
          case List.find (fn a => aconv a gl) asl of
            SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE => NO_TAC (asl, gl))) >>
     disch_then (fn th => assume_tac th) >>
     fs []) >>
  `w2i (high_exp - n2w B) = &a_high - &B` by
    (irule smtfp_word_add_unbias_exact >>
     asm_rewrite_tac []) >>
  `0 <= r` by realLib.REAL_ASM_ARITH_TAC >>
  qpat_x_assum
    `exact = if sign = 0w then _ else _`
    (fn th => once_rewrite_tac [th]) >>
  (fn g => MATCH_MP_TAC (Q.INST
    [`a` |-> `a_high`, `b` |-> `B`,
     `k` |-> `w2n (lz : 'c word)`,
     `high_exp` |-> `high_exp - n2w B`]
    smtfp_word_add_round_magnitude_exact) g) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_add_finite_selected:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  B = words$INT_MAX (:'w) /\
  2 * B + dimindex (:'t) + 10 <= words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (xexp : 'c word) = smtfp_word_add_exponent ex /\
  (yexp : 'c word) = smtfp_word_add_exponent ey /\
  (xsig : 'a word) =
    (smtfp_word_add_significand ex (fx : 't word) : 'a word)
      << 3 /\
  (ysig : 'a word) =
    (smtfp_word_add_significand ey (fy : 't word) : 'a word)
      << 3 /\
  xhigh = (yexp <=+ xexp) /\
  high_exp = (if xhigh then xexp else yexp) /\
  low_exp = (if xhigh then yexp else xexp) /\
  high_word = (if xhigh then xsig else ysig) /\
  data = (if xhigh then ysig else xsig) /\
  smtfp_word_align_sticky data (high_exp - low_exp) =
    (quotient, sticky) ==>
  1 <= w2n low_exp /\ w2n high_exp <= 2 * B /\
  w2n low_exp <= w2n high_exp /\
  w2n (high_exp - low_exp) =
    w2n high_exp - w2n low_exp /\
  w2n (high_word : 'a word) <
    2 ** (dimindex (:'t) + 4) /\
  w2n (data : 'a word) <
    2 ** (dimindex (:'t) + 4) /\
  w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
  (sticky ==>
    2 ** (dimindex (:'t) + 3) <= w2n high_word)
Proof
  strip_tac >>
  `0 < B /\ B < words$INT_MIN (:'c) /\
   2 * B < words$INT_MIN (:'c)` by
    (conj_tac >-
       (asm_rewrite_tac [] >>
        irule smtfp_fma_bias_positive >>
        asm_rewrite_tac []) >>
     decide_tac) >>
  `dimword (:'w) <= dimword (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`]
       smtfp_word_add_exponent_width) >>
     asm_rewrite_tac []) >>
  `1 <= w2n xexp /\ w2n xexp <= 2 * B /\
   1 <= w2n yexp /\ w2n yexp <= 2 * B` by
    (mp_tac (Q.INST [`exponent` |-> `ex : 'w word`]
       smtfp_word_add_finite_exponent_range) >>
     mp_tac (Q.INST [`exponent` |-> `ey : 'w word`]
       smtfp_word_add_finite_exponent_range) >>
     fs [smtfp_word_add_exponent_exact]) >>
  `w2n xsig < 2 ** (dimindex (:'t) + 4) /\
   w2n xsig MOD 8 = 0 /\ ~word_lsb xsig /\
   w2n ysig < 2 ** (dimindex (:'t) + 4) /\
   w2n ysig MOD 8 = 0 /\ ~word_lsb ysig` by
    (mp_tac (Q.INST [`exponent` |-> `ex : 'w word`,
       `fraction` |-> `fx : 't word`]
       smtfp_word_add_working_properties) >>
     mp_tac (Q.INST [`exponent` |-> `ey : 'w word`,
       `fraction` |-> `fy : 't word`]
       smtfp_word_add_working_properties) >>
     fs [LET_THM]) >>
  `w2n xexp < words$INT_MIN (:'c) /\
   w2n yexp < words$INT_MIN (:'c)` by decide_tac >>
  `w2n (high_exp - low_exp) =
    w2n high_exp - w2n low_exp /\
   1 <= w2n low_exp /\
   w2n low_exp <= w2n high_exp` by
    (mp_tac (Q.INST [`xexp` |-> `xexp : 'c word`,
       `yexp` |-> `yexp : 'c word`]
       smtfp_word_add_ordered_gap) >>
     impl_tac >-
       (rpt conj_tac >> asm_rewrite_tac []) >>
     fs [LET_THM]) >>
  `sticky ==>
   2 ** (dimindex (:'t) + 3) <= w2n high_word` by
    (strip_tac >> Cases_on `xhigh` >> simp_tac bool_ss []
     >- (`smtfp_word_align_sticky ysig (xexp - yexp) =
            (quotient,T)` by
           (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
            qpat_x_assum `data = ysig` (fn d =>
            qpat_x_assum `high_exp = xexp` (fn h =>
            qpat_x_assum `low_exp = yexp` (fn l =>
            qpat_x_assum
              `smtfp_word_align_sticky data _ = _` (fn a =>
            qpat_x_assum `sticky` (fn s =>
              ACCEPT_TAC (SIMP_RULE bool_ss [d,h,l,s] a))))))) >>
         `yexp <=+ xexp` by fs [] >>
         mp_tac (Q.INST
           [`ex` |-> `ex : 'w word`,
            `fx` |-> `fx : 't word`,
            `high_exp` |-> `xexp : 'c word`,
            `low_exp` |-> `yexp : 'c word`,
            `high` |-> `xsig : 'a word`,
            `data` |-> `ysig : 'a word`,
            `quotient` |-> `quotient : 'a word`]
           smtfp_word_add_sticky_high) >>
         impl_tac >-
           (rpt conj_tac >>
            (fn (asl, gl) =>
              case List.find (fn a => aconv a gl) asl of
                SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE => NO_TAC (asl, gl))) >>
         disch_then (fn th =>
           qpat_x_assum `high_word = _` (fn h =>
             once_rewrite_tac [SIMP_RULE bool_ss [] h] >>
             ACCEPT_TAC th))) >>
     `smtfp_word_align_sticky xsig (yexp - xexp) =
       (quotient,T)` by
       (RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
        qpat_x_assum `data = xsig` (fn d =>
        qpat_x_assum `high_exp = yexp` (fn h =>
        qpat_x_assum `low_exp = xexp` (fn l =>
        qpat_x_assum
          `smtfp_word_align_sticky data _ = _` (fn a =>
        qpat_x_assum `sticky` (fn s =>
          ACCEPT_TAC (SIMP_RULE bool_ss [d,h,l,s] a))))))) >>
     `xexp <=+ yexp` by
       (RULE_ASSUM_TAC
          (SIMP_RULE bool_ss [wordsTheory.WORD_LS]) >>
        simp_tac bool_ss [wordsTheory.WORD_LS] >>
        decide_tac) >>
     mp_tac (Q.INST
       [`ex` |-> `ey : 'w word`,
        `fx` |-> `fy : 't word`,
        `high_exp` |-> `yexp : 'c word`,
        `low_exp` |-> `xexp : 'c word`,
        `high` |-> `ysig : 'a word`,
        `data` |-> `xsig : 'a word`,
        `quotient` |-> `quotient : 'a word`]
       smtfp_word_add_sticky_high) >>
     impl_tac >-
       (rpt conj_tac >>
        (fn (asl, gl) =>
          case List.find (fn a => aconv a gl) asl of
            SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE => NO_TAC (asl, gl))) >>
     disch_then (fn th =>
       qpat_x_assum `high_word = _` (fn h =>
         once_rewrite_tac [SIMP_RULE bool_ss [] h] >>
         ACCEPT_TAC th))) >>
  Cases_on `xhigh` >> simp_tac bool_ss [] >>
  RULE_ASSUM_TAC (SIMP_RULE bool_ss []) >>
  rpt conj_tac >>
  metis_tac []
QED

Theorem smtfp_word_add_finite_real:
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimword (:'w) <= dimword (:'c) /\
  B = words$INT_MAX (:'w) /\
  (xexp : 'c word) = smtfp_word_add_exponent (ex : 'w word) /\
  (yexp : 'c word) = smtfp_word_add_exponent (ey : 'w word) /\
  (xsig : 'a word) =
    (smtfp_word_add_significand ex (fx : 't word) : 'a word)
      << 3 /\
  (ysig : 'a word) =
    (smtfp_word_add_significand ey (fy : 't word) : 'a word)
      << 3 /\
  (ysign : word1) = (if subtract then ~sy else sy) /\
  (exact : real) =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) +
    (if subtract then
       -float_to_real
         (<|Sign := sy; Exponent := ey; Significand := fy|> :
           ('t,'w) float)
     else float_to_real
         (<|Sign := sy; Exponent := ey; Significand := fy|> :
           ('t,'w) float)) ==>
  exact =
    (if sx = 0w then
       &(w2n xsig) * 2 pow w2n xexp /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n xsig) * 2 pow w2n xexp /
       2 pow (B + dimindex (:'t) + 3))) +
    (if ysign = 0w then
       &(w2n ysig) * 2 pow w2n yexp /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n ysig) * 2 pow w2n yexp /
       2 pow (B + dimindex (:'t) + 3)))
Proof
  strip_tac >>
  `w2n xexp = smtfp_circuit_exp ex /\
   w2n yexp = smtfp_circuit_exp ey` by
    (conj_tac >>
     asm_rewrite_tac [] >>
     irule smtfp_word_add_exponent_exact >>
     asm_rewrite_tac []) >>
  `float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) =
   if sx = 0w then
     &(w2n xsig) * 2 pow w2n xexp /
       2 pow (B + dimindex (:'t) + 3)
   else -(&(w2n xsig) * 2 pow w2n xexp /
     2 pow (B + dimindex (:'t) + 3))` by
    (mp_tac (Q.INST [`sign` |-> `sx : word1`,
       `exponent` |-> `ex : 'w word`,
       `fraction` |-> `fx : 't word`]
       smtfp_word_add_operand_real) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM]) >>
  `float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float) =
   if sy = 0w then
     &(w2n ysig) * 2 pow w2n yexp /
       2 pow (B + dimindex (:'t) + 3)
   else -(&(w2n ysig) * 2 pow w2n yexp /
     2 pow (B + dimindex (:'t) + 3))` by
    (mp_tac (Q.INST [`sign` |-> `sy : word1`,
       `exponent` |-> `ey : 'w word`,
       `fraction` |-> `fy : 't word`]
       smtfp_word_add_operand_real) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac bool_ss [LET_THM]) >>
  qpat_x_assum `exact = _` (fn th => once_rewrite_tac [th]) >>
  qpat_x_assum
    `float_to_real <|Sign := sx; Exponent := ex;
      Significand := fx|> = _`
    (fn th => once_rewrite_tac [th]) >>
  qpat_x_assum
    `float_to_real <|Sign := sy; Exponent := ey;
      Significand := fy|> = _`
    (fn th => once_rewrite_tac [th]) >>
  wordsLib.Cases_on_word_value `sy` >>
  Cases_on `subtract` >>
  simp [wordsTheory.WORD_NOT_0, wordsTheory.WORD_NOT_T,
    realTheory.REAL_NEG_NEG]
QED

Theorem smtfp_word_add_selected_real:
  xhigh = ((yexp : 'c word) <=+ xexp) /\
  (high_exp : 'c word) = (if xhigh then xexp else yexp) /\
  (low_exp : 'c word) = (if xhigh then yexp else xexp) /\
  (high_word : 'a word) =
    (if xhigh then xsig else ysig) /\
  (data : 'a word) = (if xhigh then ysig else xsig) /\
  (high_sign : word1) = (if xhigh then sx else ysign) /\
  (low_sign : word1) = (if xhigh then ysign else sx) /\
  (exact : real) =
    (if sx = 0w then
       &(w2n xsig) * 2 pow w2n xexp / 2 pow scale
     else -(&(w2n xsig) * 2 pow w2n xexp / 2 pow scale)) +
    (if ysign = 0w then
       &(w2n ysig) * 2 pow w2n yexp / 2 pow scale
     else -(&(w2n ysig) * 2 pow w2n yexp / 2 pow scale)) ==>
  exact =
    (if high_sign = 0w then
       &(w2n high_word) * 2 pow w2n high_exp / 2 pow scale
     else -(&(w2n high_word) * 2 pow w2n high_exp /
       2 pow scale)) +
    (if low_sign = 0w then
       &(w2n data) * 2 pow w2n low_exp / 2 pow scale
     else -(&(w2n data) * 2 pow w2n low_exp /
       2 pow scale))
Proof
  strip_tac >>
  Cases_on `xhigh` >>
  asm_simp_tac bool_ss [realTheory.REAL_ADD_COMM]
QED

Theorem smtfp_word_add_finite_core:
  2 <= dimindex (:'w) /\ 0 < dimindex (:'t) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  B = words$INT_MAX (:'w) /\
  2 * B + dimindex (:'t) + 10 <= words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  (xexp : 'c word) = smtfp_word_add_exponent ex /\
  (yexp : 'c word) = smtfp_word_add_exponent ey /\
  (xsig : 'a word) =
    (smtfp_word_add_significand ex (fx : 't word) : 'a word)
      << 3 /\
  (ysig : 'a word) =
    (smtfp_word_add_significand ey (fy : 't word) : 'a word)
      << 3 /\
  (ysign : word1) = (if subtract then ~sy else sy) /\
  xhigh = (yexp <=+ xexp) /\
  high_exp = (if xhigh then xexp else yexp) /\
  low_exp = (if xhigh then yexp else xexp) /\
  high_word = (if xhigh then xsig else ysig) /\
  data = (if xhigh then ysig else xsig) /\
  (high_sign : word1) = (if xhigh then sx else ysign) /\
  (low_sign : word1) = (if xhigh then ysign else sx) /\
  smtfp_word_align_sticky data (high_exp - low_exp) =
    (quotient,sticky) /\
  (odd_sum : 'a word) = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky /\
  negative = (odd_sum < 0w) /\
  (mag_word : 'a word) =
    (if negative then -odd_sum else odd_sum) /\
  (aligned : real) =
    (if high_sign = low_sign then
       &(w2n high_word) + &(w2n data) /
         2 pow w2n (high_exp - low_exp)
     else &(w2n high_word) - &(w2n data) /
       2 pow w2n (high_exp - low_exp)) /\
  (r : real) = (if negative then -aligned else aligned) /\
  (sign : word1) =
    high_sign ?? (if negative then 1w else 0w) /\
  (lz : 'c word) = smtfp_word_leading_zeros mag_word /\
  (normalised : 'a word) = smtfp_word_lsl_bv mag_word lz /\
  (sig : 's word) = smtfp_word_fit normalised /\
  (exp_in : 'c word) =
    high_exp - n2w B + 1w - lz /\
  (exact : real) =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) +
    (if subtract then
       -float_to_real
         (<|Sign := sy; Exponent := ey; Significand := fy|> :
           ('t,'w) float)
     else float_to_real
         (<|Sign := sy; Exponent := ey; Significand := fy|> :
           ('t,'w) float)) ==>
  (exact = 0 <=> mag_word = 0w) /\
  (mag_word <> 0w ==>
    smtfp_word_round mode sign sig exp_in (shape : 'd word) =
    (SmtFp (canon
      (smt_float_round mode (sign = 1w) exact)) :
      ('t,'w) smtfp))
Proof
  strip_tac >>
  `0 < B /\ B < words$INT_MIN (:'c) /\
   2 * B <= words$INT_MAX (:'c) /\
   dimindex (:'a) <= dimword (:'c)` by
    (conj_tac >-
       (asm_rewrite_tac [] >>
        irule smtfp_fma_bias_positive >>
        asm_rewrite_tac []) >>
     fs [wordsTheory.INT_MAX_def,
       wordsTheory.dimword_IS_TWICE_INT_MIN] >>
     decide_tac) >>
  `dimword (:'w) <= dimword (:'c)` by
    (mp_tac (Q.INST [`B` |-> `B`]
       smtfp_word_add_exponent_width) >>
     asm_rewrite_tac []) >>
  `1 <= w2n low_exp /\
   w2n low_exp <= w2n high_exp /\
   w2n high_exp <= 2 * B /\
   w2n (high_exp - low_exp) =
     w2n high_exp - w2n low_exp /\
   w2n high_word < 2 ** (dimindex (:'t) + 4) /\
   w2n data < 2 ** (dimindex (:'t) + 4) /\
   w2n data MOD 8 = 0 /\ ~word_lsb high_word /\
   (sticky ==>
     2 ** (dimindex (:'t) + 3) <= w2n high_word)` by
    (mp_tac (Q.INST [`B` |-> `B`]
       smtfp_word_add_finite_selected) >>
     impl_tac >- asm_rewrite_tac [] >>
     disch_then STRIP_ASSUME_TAC >>
     rpt conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => NO_TAC (asl, gl))) >>
  `exact =
    (if high_sign = 0w then
       &(w2n high_word) * 2 pow w2n high_exp /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n high_word) * 2 pow w2n high_exp /
       2 pow (B + dimindex (:'t) + 3))) +
    (if low_sign = 0w then
       &(w2n data) * 2 pow w2n low_exp /
         2 pow (B + dimindex (:'t) + 3)
     else -(&(w2n data) * 2 pow w2n low_exp /
       2 pow (B + dimindex (:'t) + 3)))` by
    (mp_tac (Q.INST [`B` |-> `B`]
       smtfp_word_add_finite_real) >>
     impl_tac >- asm_rewrite_tac [] >>
     disch_tac >>
     mp_tac (Q.INST
       [`xexp` |-> `xexp : 'c word`,
        `yexp` |-> `yexp : 'c word`,
        `xsig` |-> `xsig : 'a word`,
        `ysig` |-> `ysig : 'a word`,
        `xhigh` |-> `xhigh`,
        `high_exp` |-> `high_exp : 'c word`,
        `low_exp` |-> `low_exp : 'c word`,
        `high_word` |-> `high_word : 'a word`,
        `data` |-> `data : 'a word`,
        `high_sign` |-> `high_sign : word1`,
        `low_sign` |-> `low_sign : word1`,
        `ysign` |-> `ysign : word1`,
        `sx` |-> `sx : word1`,
        `scale` |-> `B + dimindex (:'t) + 3`]
       smtfp_word_add_selected_real) >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_rewrite_tac []) >>
  `w2n low_exp + w2n (high_exp - low_exp) =
   w2n high_exp` by
    (qpat_x_assum
       `w2n (high_exp - low_exp) = _`
       (fn th => once_rewrite_tac [th]) >>
     once_rewrite_tac [arithmeticTheory.ADD_COMM] >>
     irule arithmeticTheory.SUB_ADD >>
     qpat_x_assum
       `w2n low_exp <= w2n high_exp` ACCEPT_TAC) >>
  `exact = 0 <=> mag_word = 0w` by
    (mp_tac (Q.INST
       [`t` |-> `dimindex (:'t)`,
        `a_high` |-> `w2n (high_exp : 'c word)`,
        `a_low` |-> `w2n (low_exp : 'c word)`,
        `b_high` |-> `0`, `b_low` |-> `0`,
        `k` |-> `B + dimindex (:'t) + 3`,
        `amount` |-> `high_exp - low_exp : 'c word`]
       smtfp_word_add_aligned_real_nonzero) >>
     impl_tac >-
       (rpt conj_tac >>
        (fn (asl, gl) =>
          case List.find (fn a => aconv a gl) asl of
            SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE =>
              (simp_tac std_ss [arithmeticTheory.ADD_CLAUSES] >>
               (fn (asl', gl') =>
                 case List.find (fn a => aconv a gl') asl' of
                   SOME a => ACCEPT_TAC (ASSUME a) (asl', gl')
                 | NONE => NO_TAC (asl', gl')))
              (asl, gl))) >>
     disch_then (fn th => ACCEPT_TAC (CONJUNCT1 th))) >>
  conj_tac >- asm_rewrite_tac [] >>
  strip_tac >>
  `w2n lz <= dimindex (:'t) + 5` by
    (mp_tac (Q.INST
       [`magnitude` |-> `mag_word : 'a word`]
       smtfp_word_add_magnitude_lz) >>
     impl_tac >- asm_rewrite_tac [] >>
     disch_then (fn th =>
       qpat_x_assum
         `lz = smtfp_word_leading_zeros mag_word`
         (fn h => once_rewrite_tac [h] >>
           ACCEPT_TAC th))) >>
  `1 <= w2n high_exp` by
    metis_tac [arithmeticTheory.LESS_EQ_TRANS] >>
  `w2i exp_in = &(w2n high_exp + 1) -
     &(B + w2n lz) /\
   smtfp_word_round_capacity (:'t # 'w) exp_in 0` by
    (mp_tac (Q.INST
       [`B` |-> `B`, `t` |-> `dimindex (:'t)`,
        `e` |-> `w2n (high_exp : 'c word)`,
        `k` |-> `w2n (lz : 'c word)`]
       smtfp_word_add_round_capacity) >>
     impl_tac >-
       (rpt conj_tac >>
        (fn (asl, gl) =>
          case List.find (fn a => aconv a gl) asl of
            SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
          | NONE => REFL_TAC (asl, gl))) >>
     disch_then (fn th =>
       (ASSUME_TAC (CONJUNCT1 th) THEN
        ASSUME_TAC (CONJUNCT2 th))) >>
     conj_tac >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => NO_TAC (asl, gl))) >>
  `integer_word$INT_MIN (:'c) <=
      &(w2n high_exp + 1) - &(B + w2n lz) /\
   &(w2n high_exp + 1) - &(B + w2n lz) <=
      integer_word$INT_MAX (:'c)` by
    (conj_tac >>
     qpat_x_assum `w2i exp_in = _`
       (fn th => once_rewrite_tac [GSYM th]) >>
     (MATCH_ACCEPT_TAC integer_wordTheory.w2i_ge ORELSE
      MATCH_ACCEPT_TAC integer_wordTheory.w2i_le)) >>
  mp_tac (Q.INST
    [`a_high` |-> `w2n (high_exp : 'c word)`,
     `a_low` |-> `w2n (low_exp : 'c word)`,
     `B` |-> `B`,
     `amount` |-> `high_exp - low_exp : 'c word`]
    smtfp_word_add_ordered_nonzero_exact) >>
  impl_tac >-
    (asm_simp_tac std_ss [arithmeticTheory.ADD_ASSOC] >>
     decide_tac) >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_add_zero_sign_bits:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw ==>
  smtfp_addsub_zero_sign subtract mode
    (smtfp_bits sx ex (fx : 't word))
    (smtfp_bits sy ey (fy : 't word)) =
  (let ysign = if subtract then ~sy else sy in
   let xzero = (ex = 0w /\ fx = 0w) in
   let yzero = (ey = 0w /\ fy = 0w) in
     if xzero /\ yzero /\ sx = ysign then sx
     else if mode = RTN then 1w else 0w)
Proof
  simp [smtfloatTheory.smtfp_addsub_zero_sign_def,
    smtfloatTheory.smtfp_rep_bits, smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_nan_pattern_def, LET_THM] >>
  metis_tac []
QED

Theorem smtfp_word_add_rep_bits_raw:
  ~smtfp_nan_pattern (e : 'w word) (m : 't word) ==>
  smtfp_rep (smtfp_bits s e m : ('t,'w) smtfp) =
  <|Sign := s; Exponent := e; Significand := m|>
Proof
  simp [smtfloatTheory.smtfp_rep_bits,
    smtfloatTheory.canon_def]
QED

Theorem smtfp_word_add_round_sign_irrelevant:
  2 <= dimindex (:'w) /\
  (exact : real) =
    float_to_real (smtfp_rep (x : ('t,'w) smtfp)) +
      (if subtract then
         -float_to_real (smtfp_rep (y : ('t,'w) smtfp))
       else float_to_real (smtfp_rep y)) /\
  exact <> 0 ==>
  (smt_float_round mode to_neg exact : ('t,'w) float) =
  smt_float_round mode other_neg exact
Proof
  strip_tac >>
  `float_to_real (smtfp_rep x) +
      (if subtract then -float_to_real (smtfp_rep y)
       else float_to_real (smtfp_rep y)) <> 0` by
    metis_tac [] >>
  `smtfp_addsub_magnitude subtract x y <> 0` by
    (asm_simp_tac std_ss
      [GSYM smtfloatTheory.smtfp_addsub_exact_zero]) >>
  `0 < smtfp_addsub_magnitude subtract x y /\
   0 < smtfp_addsub_scale subtract x y` by
    simp [] >>
  `exact =
    (if smtfp_addsub_result_sign subtract x y = 0w then
       &smtfp_addsub_magnitude subtract x y
     else -&smtfp_addsub_magnitude subtract x y) *
    (2 pow smtfp_addsub_scale subtract x y /
      2 pow (words$INT_MAX (:'w) + dimindex (:'t)))` by
    metis_tac [smtfloatTheory.smtfp_addsub_exact_value] >>
  `!flag.
   (smt_float_round mode flag exact : ('t,'w) float) =
   smtfp_rep (smtfp_circuit_encode mode x
     (smtfp_addsub_result_sign subtract x y)
     (smtfp_addsub_scale subtract x y)
     (smtfp_addsub_magnitude subtract x y))` by
    (gen_tac >>
     qpat_x_assum `exact = _`
       (fn th => once_rewrite_tac [th]) >>
     irule smtfloatTheory.smtfp_circuit_encode_correct >>
     asm_rewrite_tac []) >>
  metis_tac []
QED

Theorem smtfp_word_add_native_finite:
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  exact =
    float_to_real (smtfp_rep
      (smtfp_bits sx ex (fx : 't word))) +
    (if subtract then
       -float_to_real (smtfp_rep
         (smtfp_bits sy ey (fy : 't word)))
     else float_to_real (smtfp_rep
       (smtfp_bits sy ey fy))) /\
  zero_sign = smtfp_addsub_zero_sign subtract mode
    (smtfp_bits sx ex fx) (smtfp_bits sy ey fy) ==>
  (if subtract then
     smtfp_sub mode (smtfp_bits sx ex fx)
       (smtfp_bits sy ey fy)
   else smtfp_add mode (smtfp_bits sx ex fx)
       (smtfp_bits sy ey fy)) =
  SmtFp (canon
    (smt_float_round mode (zero_sign = 1w) exact))
Proof
  strip_tac >>
  `(smtfp_rep (smtfp_bits sx ex fx)).Exponent = ex /\
   (smtfp_rep (smtfp_bits sy ey fy)).Exponent = ey` by
    simp [smtfloatTheory.smtfp_rep_bits,
      smtfloatTheory.canon_def,
      smtfloatTheory.smtfp_nan_pattern_def] >>
  Cases_on `subtract` >>
  fs [smtfloatTheory.smtfp_add_def,
    smtfloatTheory.smtfp_sub_def,
    smtfloatTheory.smt_float_add_finite_round,
    smtfloatTheory.smt_float_sub_finite_round,
    smtfloatTheory.smtfp_addsub_zero_toneg,
    realTheory.real_sub]
QED

Theorem smtfp_word_add_dispatch:
  (\(s,e,f). smtfp_bits s e f)
    (if both_zero then (first_sign,0w,0w)
     else if (mag_word : 'a word) = 0w then
       (zero_sign,0w,0w)
     else
       (\(e,f). (sign,e,f))
         (smtfp_word_round_fields mode sign
           (sig : 's word) (exp_in : 'c word)
           (shape : 'd word))) =
  if both_zero then smtfp_bits first_sign 0w 0w
  else if mag_word = 0w then smtfp_bits zero_sign 0w 0w
  else smtfp_word_round mode sign sig exp_in shape
Proof
  Cases_on `both_zero` >> Cases_on `mag_word = 0w` >>
  simp [smtfloatWordRoundTheory.smtfp_word_round_def,
    pairTheory.pair_case_thm] >>
  PairedLambda.GEN_BETA_TAC >>
  REFL_TAC
QED

Theorem smtfp_word_add_word1_select:
  (if (z : word1) = 1w then 1w else 0w) = z
Proof
  wordsLib.Cases_on_word_value `z` >> simp []
QED

Theorem smtfp_word_add_finite_path:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + dimindex (:'t) + 10 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w) ==>
  let B = words$INT_MAX (:'w) in
  let ysign = if subtract then ~sy else sy in
  let zero_sign =
    if ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w /\
       sx = ysign then sx
    else if mode = RTN then 1w else 0w in
  let xexp = (smtfp_word_add_exponent ex : 'c word) in
  let yexp = (smtfp_word_add_exponent ey : 'c word) in
  let xsig = (smtfp_word_add_significand ex
    (fx : 't word) : 'a word) << 3 in
  let ysig = (smtfp_word_add_significand ey
    (fy : 't word) : 'a word) << 3 in
  let xhigh = (yexp <=+ xexp) in
  let high_exp = if xhigh then xexp else yexp in
  let low_exp = if xhigh then yexp else xexp in
  let high_word = if xhigh then xsig else ysig in
  let data = if xhigh then ysig else xsig in
  let high_sign = if xhigh then sx else ysign in
  let low_sign = if xhigh then ysign else sx in
  let (quotient,sticky) =
    smtfp_word_align_sticky data (high_exp - low_exp) in
  let odd_sum = smtfp_word_odd_addsub
    (high_sign <> low_sign) high_word quotient sticky in
  let negative = (odd_sum < 0w) in
  let mag_word = if negative then -odd_sum else odd_sum in
  let aligned =
    if high_sign = low_sign then
      &(w2n high_word) + &(w2n data) /
        2 pow w2n (high_exp - low_exp)
    else &(w2n high_word) - &(w2n data) /
      2 pow w2n (high_exp - low_exp) in
  let r = if negative then -aligned else aligned in
  let sign = high_sign ?? (if negative then 1w else 0w) in
  let lz = (smtfp_word_leading_zeros mag_word : 'c word) in
  let normalised = smtfp_word_lsl_bv mag_word lz in
  let sig = (smtfp_word_fit normalised : 's word) in
  let exp_in = high_exp - n2w B + 1w - lz in
  let exact =
    float_to_real
      (<|Sign := sx; Exponent := ex; Significand := fx|> :
        ('t,'w) float) +
    (if subtract then
       -float_to_real
         (<|Sign := sy; Exponent := ey; Significand := fy|> :
           ('t,'w) float)
     else float_to_real
       (<|Sign := sy; Exponent := ey; Significand := fy|> :
         ('t,'w) float)) in
  (exact = 0 <=> mag_word = 0w) /\
  (mag_word <> 0w ==>
    smtfp_word_round mode sign sig exp_in (ARB : 'd word) =
    (SmtFp (canon
      (smt_float_round mode (sign = 1w) exact)) :
      ('t,'w) smtfp)) /\
  smtfp_word_add mode subtract sx ex fx sy ey fy
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if mag_word = 0w then smtfp_bits zero_sign 0w 0w
     else smtfp_word_round mode sign sig exp_in
       (ARB : 'd word)) /\
  smtfp_word_add mode subtract sx ex fx sy ey fy
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy))
Proof
  strip_tac >>
  REPEAT (pairLib.LET_INTRO_TAC >> DISCH_TAC) >>
  qmatch_assum_rename_tac `bias = words$INT_MAX (:'w)` >>
  mp_tac (Q.INST
    [`B` |-> `bias`, `shape` |-> `ARB : 'd word`]
    smtfp_word_add_finite_core) >>
  impl_tac >-
    (rpt conj_tac >>
     (simp [] ORELSE
      asm_rewrite_tac [])) >>
  strip_tac >>
  `smtfp_word_add mode subtract sx ex fx sy ey fy
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if mag_word = 0w then smtfp_bits zero_sign 0w 0w
     else smtfp_word_round mode sign sig exp_in
       (ARB : 'd word))` by (
  qpat_x_assum
    `mag_word <> 0w ==> smtfp_word_round mode sign sig exp_in
      (ARB : 'd word) = _`
    (K ALL_TAC) >>
  simp_tac std_ss [smtfp_word_add_def,
    smtfp_word_add_fields_def,
    smtfloatTheory.smtfp_nan_pattern_def, LET_THM,
    pairTheory.pair_case_thm] >>
  qpat_x_assum `xexp = _` (fn xe =>
  qpat_x_assum `yexp = _` (fn ye =>
  qpat_x_assum `xsig = _` (fn xs =>
  qpat_x_assum `ysig = _` (fn ys =>
  qpat_x_assum `xhigh = _` (fn xh =>
  qpat_x_assum `ysign = _` (fn ysg =>
  qpat_x_assum `high_exp = _` (fn he =>
  qpat_x_assum `low_exp = _` (fn le =>
  qpat_x_assum `data = _` (fn d =>
    REWRITE_TAC (map GSYM
      [xe,ye,xs,ys,xh,ysg,he,le,d])))))))))) >>
  Cases_on
    `smtfp_word_align_sticky (data : 'a word)
      (high_exp - low_exp : 'c word)` >>
  fs [pairTheory.PAIR_EQ] >>
  `~(((ex = 0w /\ fx = 0w) /\ ey = 0w) /\ fy = 0w)` by
    metis_tac [] >>
  asm_simp_tac std_ss [LET_THM, pairTheory.PAIR,
    pairTheory.pair_case_thm, smtfp_word_add_dispatch,
    boolTheory.CONJ_ASSOC]) >>
  conj_tac >- asm_rewrite_tac [] >>
  conj_tac >- asm_rewrite_tac [] >>
  conj_tac >- asm_rewrite_tac [] >>
  `exact =
    float_to_real (smtfp_rep (smtfp_bits sx ex fx)) +
    (if subtract then
       -float_to_real (smtfp_rep (smtfp_bits sy ey fy))
     else float_to_real (smtfp_rep (smtfp_bits sy ey fy)))` by
    asm_simp_tac std_ss [smtfp_word_add_rep_bits_raw,
      smtfloatTheory.smtfp_nan_pattern_def] >>
  `zero_sign = smtfp_addsub_zero_sign subtract mode
    (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)` by
    (mp_tac smtfp_word_add_zero_sign_bits >>
     impl_tac >- asm_rewrite_tac [] >>
     asm_simp_tac std_ss [LET_THM,
       boolTheory.CONJ_ASSOC]) >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)
    else smtfp_add mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)) =
    SmtFp (canon
      (smt_float_round mode (zero_sign = 1w) exact))` by
    (irule smtfp_word_add_native_finite >>
     asm_rewrite_tac []) >>
  Cases_on `mag_word = 0w`
  >- (`exact = 0` by metis_tac [] >>
      asm_rewrite_tac
        [smtfloatTheory.smtfp_SmtFp_round_zero,
         smtfp_word_add_word1_select])
  >- (`exact <> 0` by metis_tac [] >>
      `smt_float_round mode (sign = 1w) exact =
       (smt_float_round mode (zero_sign = 1w) exact :
          ('t,'w) float)` by
        (mp_tac (Q.INST
           [`x` |-> `smtfp_bits sx ex (fx : 't word)`,
            `y` |-> `smtfp_bits sy ey (fy : 't word)`,
            `to_neg` |-> `(sign : word1) = 1w`,
            `other_neg` |-> `(zero_sign : word1) = 1w`]
           smtfp_word_add_round_sign_irrelevant) >>
         impl_tac >-
           asm_rewrite_tac [] >>
         DISCH_TAC >>
         (fn (asl, gl) =>
           case List.find (fn a => aconv a gl) asl of
             SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
           | NONE => NO_TAC (asl, gl))) >>
      metis_tac [])
QED

Theorem smtfp_word_add_finite_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + dimindex (:'t) + 10 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w) ==>
  smtfp_word_add mode subtract sx ex (fx : 't word)
    sy ey (fy : 't word)
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy))
Proof
  strip_tac >>
  mp_tac (CONV_RULE
    (RAND_CONV (DEPTH_CONV PairedLambda.GEN_LET_CONV))
    smtfp_word_add_finite_path) >>
  impl_tac >- asm_rewrite_tac [] >>
  DISCH_THEN (fn th =>
    ACCEPT_TAC (CONJUNCT2 (CONJUNCT2 (CONJUNCT2 th))))
QED

Theorem smtfp_word_add_both_zero_exact:
  smtfp_word_add mode subtract sx (0w : 'w word)
    (0w : 't word) sy 0w 0w
      (ARB : ('a # 's # 'd # 'c) itself) =
  (if subtract then
     smtfp_sub mode (smtfp_bits sx 0w 0w)
       (smtfp_bits sy 0w 0w)
   else smtfp_add mode (smtfp_bits sx 0w 0w)
       (smtfp_bits sy 0w 0w))
Proof
  qabbrev_tac `zero_sign =
    if sx = (if subtract then ~sy else sy) then sx
    else if mode = RTN then 1w else 0w` >>
  `smtfp_word_add mode subtract sx (0w : 'w word)
      (0w : 't word) sy 0w 0w
      (ARB : ('a # 's # 'd # 'c) itself) =
   smtfp_bits zero_sign 0w 0w` by
    simp [smtfp_word_add_def, smtfp_word_add_fields_def,
      smtfloatTheory.smtfp_nan_pattern_def, LET_THM,
      Abbr `zero_sign`] >>
  `zero_sign = smtfp_addsub_zero_sign subtract mode
    (smtfp_bits sx (0w : 'w word) (0w : 't word))
    (smtfp_bits sy 0w 0w)` by
    (mp_tac (Q.INST [`ex` |-> `0w : 'w word`,
       `ey` |-> `0w : 'w word`,
       `fx` |-> `0w : 't word`,
       `fy` |-> `0w : 't word`]
       smtfp_word_add_zero_sign_bits) >>
     simp [smtfloatTheory.smtfp_nan_pattern_def,
       Abbr `zero_sign`, LET_THM]) >>
  `float_to_real (smtfp_rep
      (smtfp_bits sx (0w : 'w word) (0w : 't word))) = 0 /\
   float_to_real (smtfp_rep
      (smtfp_bits sy (0w : 'w word) (0w : 't word))) = 0` by
    simp [smtfp_word_add_rep_bits_raw,
      smtfloatTheory.smtfp_nan_pattern_def,
      smtfloatTheory.float_to_real_bits_zero] >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx (0w : 'w word)
        (0w : 't word)) (smtfp_bits sy 0w 0w)
    else smtfp_add mode (smtfp_bits sx 0w 0w)
      (smtfp_bits sy 0w 0w)) =
   SmtFp (canon
     (smt_float_round mode (zero_sign = 1w) 0))` by
    (irule smtfp_word_add_native_finite >>
     asm_rewrite_tac [] >>
     Cases_on `subtract` >> simp []) >>
  asm_rewrite_tac
    [smtfloatTheory.smtfp_SmtFp_round_zero,
     smtfp_word_add_word1_select]
QED

Theorem smtfp_word_add_nonfinite_exact:
  2 <= dimindex (:'w) /\
  ((ex : 'w word) = UINT_MAXw \/ ey = UINT_MAXw) ==>
  smtfp_word_add mode subtract sx ex (fx : 't word)
    sy ey (fy : 't word)
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy))
Proof
  strip_tac >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)
    else smtfp_add mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)) =
   SND (smtfp_addsub_circuit subtract mode
     (smtfp_bits sx ex fx) (smtfp_bits sy ey fy))` by
    (irule smtfloatTheory.smtfp_addsub_circuit_correspondence >>
     asm_rewrite_tac []) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  Cases_on `(ex : 'w word) = UINT_MAXw` >>
  Cases_on `(ey : 'w word) = UINT_MAXw` >>
  Cases_on `(fx : 't word) = 0w` >>
  Cases_on `(fy : 't word) = 0w` >>
  Cases_on `(sx : word1) =
    (if subtract then ~sy else sy)` >>
  fs [smtfp_word_add_def, smtfp_word_add_fields_def,
    smtfloatTheory.smtfp_addsub_circuit_def,
    smtfloatTheory.smtfp_circuit_infinity_def,
    smtfloatTheory.smtfp_rep_bits,
    smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_nan_pattern_def,
    smtfloatTheory.float_canon_qnan_def,
    binary_ieeeTheory.float_value_def, LET_THM,
    pairTheory.pair_case_thm,
    smtfloatTheory.smtfp_bits_nan,
    wordsTheory.UINT_MAX_def] >>
  PairedLambda.GEN_BETA_TAC >>
  simp [smtfloatTheory.smtfp_bits_nan]
QED

Theorem smtfp_word_add_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + dimindex (:'t) + 10 <=
    words$INT_MIN (:'c) ==>
  smtfp_word_add mode subtract sx (ex : 'w word)
    (fx : 't word) sy (ey : 'w word) (fy : 't word)
      (ARB : ('a # 's # 'd # 'c) itself) =
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy))
Proof
  strip_tac >>
  Cases_on `(ex : 'w word) = UINT_MAXw \/ ey = UINT_MAXw`
  >- (irule smtfp_word_add_nonfinite_exact >>
      asm_rewrite_tac []) >>
  Cases_on `ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w`
  >- (fs [] >> MATCH_ACCEPT_TAC smtfp_word_add_both_zero_exact) >>
  irule smtfp_word_add_finite_exact >>
  fs []
QED

Theorem smtfp_word_add_canon_is_zero:
  float_is_zero (canon (x : ('t,'w) float)) <=>
  float_is_zero x
Proof
  Cases_on `(x : ('t,'w) float).Exponent = UINT_MAXw` >>
  Cases_on `x.Significand = 0w` >>
  simp [smtfloatTheory.canon_def,
    smtfloatTheory.float_canon_qnan_def,
    binary_ieeeTheory.float_is_zero,
    binary_ieeeTheory.float_is_nan_def,
    binary_ieeeTheory.float_value_def,
    wordsTheory.UINT_MAX_def]
QED

Theorem smtfp_word_add_round_is_zero:
  smtfp_is_zero
    (SmtFp (canon
      (smt_float_round mode flag r : ('t,'w) float))) <=>
  float_is_zero (smt_round mode r : ('t,'w) float)
Proof
  Cases_on `float_is_zero
    (smt_round mode r : ('t,'w) float)` >>
  Cases_on `flag` >>
  simp [smtfloatTheory.smtfp_is_zero_def,
    smtfloatTheory.smtfp_rep_def,
    smtfloatTheory.smt_float_round_def,
    smtfp_word_add_canon_is_zero,
    binary_ieeeTheory.zero_properties]
QED

Theorem smtfp_word_add_nonzero_sum_round_nonzero:
  2 <= dimindex (:'w) /\
  (exact : real) =
    float_to_real (smtfp_rep (x : ('t,'w) smtfp)) +
    (if subtract then
       -float_to_real (smtfp_rep (y : ('t,'w) smtfp))
     else float_to_real (smtfp_rep y)) /\
  exact <> 0 ==>
  ~float_is_zero (smt_round mode exact : ('t,'w) float)
Proof
  strip_tac >>
  `smt_float_round mode T exact =
   (smt_float_round mode F exact : ('t,'w) float)` by
    (mp_tac (Q.INST [`to_neg` |-> `T`, `other_neg` |-> `F`]
       smtfp_word_add_round_sign_irrelevant) >>
     impl_tac >- asm_rewrite_tac [] >>
     DISCH_TAC >>
     (fn (asl, gl) =>
       case List.find (fn a => aconv a gl) asl of
         SOME a => ACCEPT_TAC (ASSUME a) (asl, gl)
       | NONE => NO_TAC (asl, gl))) >>
  Cases_on `float_is_zero
    (smt_round mode exact : ('t,'w) float)` >>
  fs [smtfloatTheory.smt_float_round_def,
    binary_ieeeTheory.zero_properties]
QED

Theorem smtfp_word_add_native_finite_is_zero:
  2 <= dimindex (:'w) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  exact =
    float_to_real (smtfp_rep
      (smtfp_bits sx ex (fx : 't word))) +
    (if subtract then
       -float_to_real (smtfp_rep
         (smtfp_bits sy ey (fy : 't word)))
     else float_to_real (smtfp_rep
       (smtfp_bits sy ey fy))) ==>
  (smtfp_is_zero
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy)) <=> exact = 0)
Proof
  strip_tac >>
  qabbrev_tac `zero_sign = smtfp_addsub_zero_sign subtract mode
    (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)` >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)
    else smtfp_add mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)) =
    SmtFp (canon
      (smt_float_round mode (zero_sign = 1w) exact))` by
    (irule smtfp_word_add_native_finite >>
     asm_simp_tac bool_ss [markerTheory.Abbrev_def]) >>
  Cases_on `exact = 0`
  >- (asm_rewrite_tac
        [smtfloatTheory.smtfp_SmtFp_round_zero,
         smtfloatTheory.smtfp_is_zero_bits]) >>
  `~float_is_zero (smt_round mode exact : ('t,'w) float)` by
    (mp_tac (Q.INST
       [`x` |-> `smtfp_bits sx ex (fx : 't word)`,
        `y` |-> `smtfp_bits sy ey (fy : 't word)`]
       smtfp_word_add_nonzero_sum_round_nonzero) >>
     impl_tac >- asm_rewrite_tac [] >>
     simp_tac std_ss []) >>
  qpat_x_assum
    `(if subtract then smtfp_sub mode _ _
      else smtfp_add mode _ _) = _`
    (fn th => once_rewrite_tac [th]) >>
  simp_tac std_ss [smtfp_word_add_round_is_zero] >>
  asm_rewrite_tac []
QED

Definition smtfp_word_add_magnitude_def:
  smtfp_word_add_magnitude subtract
      (sx : word1) (ex : 'w word) (fx : 't word)
      (sy : word1) (ey : 'w word) (fy : 't word)
      (widths : ('a # 'c) itself) : 'a word =
    let ysign = if subtract then ~sy else sy in
    let xexp = (smtfp_word_add_exponent ex : 'c word) in
    let yexp = (smtfp_word_add_exponent ey : 'c word) in
    let xsig = (smtfp_word_add_significand ex fx : 'a word) << 3 in
    let ysig = (smtfp_word_add_significand ey fy : 'a word) << 3 in
    let xhigh = (yexp <=+ xexp) in
    let high_exp = if xhigh then xexp else yexp in
    let low_exp = if xhigh then yexp else xexp in
    let high_word = if xhigh then xsig else ysig in
    let data = if xhigh then ysig else xsig in
    let high_sign = if xhigh then sx else ysign in
    let low_sign = if xhigh then ysign else sx in
    let (quotient,sticky) =
      smtfp_word_align_sticky data (high_exp - low_exp) in
    let odd_sum = smtfp_word_odd_addsub
      (high_sign <> low_sign) high_word quotient sticky in
    let negative = (odd_sum < 0w) in
      if negative then -odd_sum else odd_sum
End

Theorem smtfp_word_add_finite_magnitude_exact:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + dimindex (:'t) + 10 <=
    words$INT_MIN (:'c) /\
  (ex : 'w word) <> UINT_MAXw /\
  (ey : 'w word) <> UINT_MAXw /\
  ~(ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w) ==>
  (smtfp_word_add_magnitude subtract sx ex (fx : 't word)
    sy ey (fy : 't word) (ARB : ('a # 'c) itself) = 0w <=>
   float_to_real
     (<|Sign := sx; Exponent := ex; Significand := fx|> :
       ('t,'w) float) +
   (if subtract then
      -float_to_real
        (<|Sign := sy; Exponent := ey; Significand := fy|> :
          ('t,'w) float)
    else float_to_real
      (<|Sign := sy; Exponent := ey; Significand := fy|> :
        ('t,'w) float)) = 0)
Proof
  strip_tac >>
  mp_tac (CONV_RULE
    (RAND_CONV (DEPTH_CONV PairedLambda.GEN_LET_CONV))
    smtfp_word_add_finite_path) >>
  impl_tac >- asm_rewrite_tac [] >>
  DISCH_THEN (fn th =>
    simp_tac std_ss [smtfp_word_add_magnitude_def,
      LET_THM] >>
    PairedLambda.GEN_BETA_TAC >>
    once_rewrite_tac [GSYM (CONJUNCT1 th)] >>
    REFL_TAC)
QED

Theorem smtfp_word_add_nonfinite_not_zero:
  2 <= dimindex (:'w) /\
  ((ex : 'w word) = UINT_MAXw \/ ey = UINT_MAXw) ==>
  ~smtfp_is_zero
    (if subtract then
       smtfp_sub mode (smtfp_bits sx ex (fx : 't word))
         (smtfp_bits sy ey (fy : 't word))
     else smtfp_add mode (smtfp_bits sx ex fx)
         (smtfp_bits sy ey fy))
Proof
  strip_tac >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)
    else smtfp_add mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)) =
   SND (smtfp_addsub_circuit subtract mode
     (smtfp_bits sx ex fx) (smtfp_bits sy ey fy))` by
    (irule smtfloatTheory.smtfp_addsub_circuit_correspondence >>
     asm_rewrite_tac []) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  Cases_on `(ex : 'w word) = UINT_MAXw` >>
  Cases_on `(ey : 'w word) = UINT_MAXw` >>
  Cases_on `(fx : 't word) = 0w` >>
  Cases_on `(fy : 't word) = 0w` >>
  Cases_on `(sx : word1) =
    (if subtract then ~sy else sy)` >>
  fs [smtfloatTheory.smtfp_addsub_circuit_def,
    smtfloatTheory.smtfp_circuit_infinity_def,
    smtfloatTheory.smtfp_rep_bits,
    smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_nan_pattern_def,
    smtfloatTheory.float_canon_qnan_def,
    binary_ieeeTheory.float_value_def, LET_THM,
    pairTheory.pair_case_thm,
    smtfloatTheory.smtfp_bits_nan,
    smtfloatTheory.smtfp_is_zero_bits,
    wordsTheory.UINT_MAX_def] >>
  PairedLambda.GEN_BETA_TAC >>
  simp [smtfloatTheory.smtfp_bits_nan,
    smtfloatTheory.smtfp_is_zero_bits,
    smtfloatTheory.smtfp_is_zero_def,
    smtfloatTheory.smtfp_nan_def,
    smtfloatTheory.smtfp_rep_def,
    smtfloatTheory.canon_def,
    smtfloatTheory.smtfp_canonical_def,
    smtfloatTheory.float_canon_qnan_def,
    binary_ieeeTheory.float_is_zero,
    binary_ieeeTheory.float_value_def]
QED

Theorem smtfp_addsub_is_zero_word_add:
  2 <= dimindex (:'w) /\
  dimindex (:'a) = dimindex (:'t) + 6 /\
  dimindex (:'s) = dimindex (:'t) + 5 /\
  dimindex (:'d) = 2 * dimindex (:'s) /\
  2 * words$INT_MAX (:'w) + dimindex (:'t) + 10 <=
    words$INT_MIN (:'c) ==>
  (smtfp_is_zero
    (if subtract then
       smtfp_sub mode
         (smtfp_bits sx (ex : 'w word) (fx : 't word))
         (smtfp_bits sy (ey : 'w word) (fy : 't word))
     else smtfp_add mode
         (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)) <=>
   ex <> UINT_MAXw /\ ey <> UINT_MAXw /\
   smtfp_word_add_magnitude subtract sx ex fx sy ey fy
     (ARB : ('a # 'c) itself) = 0w)
Proof
  strip_tac >>
  Cases_on `(ex : 'w word) = UINT_MAXw \/ ey = UINT_MAXw`
  >- (`~smtfp_is_zero
        (if subtract then
           smtfp_sub mode (smtfp_bits sx ex fx)
             (smtfp_bits sy ey fy)
         else smtfp_add mode (smtfp_bits sx ex fx)
             (smtfp_bits sy ey fy))` by
        (irule smtfp_word_add_nonfinite_not_zero >>
         asm_rewrite_tac []) >>
      fs []) >>
  `ex <> UINT_MAXw /\ ey <> UINT_MAXw` by fs [] >>
  Cases_on `ex = 0w /\ fx = 0w /\ ey = 0w /\ fy = 0w`
  >- (fs [GSYM smtfp_word_add_both_zero_exact,
        smtfp_word_add_def,
        smtfp_word_add_fields_def,
        smtfp_word_add_magnitude_def,
        smtfp_word_add_significand_def,
        smtfp_word_align_sticky_zero_data,
        smtfp_word_odd_addsub_zero_low,
        smtfloatTheory.smtfp_is_zero_bits,
        smtfloatTheory.smtfp_nan_pattern_def,
        LET_THM]) >>
  `smtfp_rep (smtfp_bits sx ex fx : ('t,'w) smtfp) =
   <|Sign := sx; Exponent := ex; Significand := fx|>` by
    (irule smtfp_word_add_rep_bits_raw >>
     fs [smtfloatTheory.smtfp_nan_pattern_def]) >>
  `smtfp_rep (smtfp_bits sy ey fy : ('t,'w) smtfp) =
   <|Sign := sy; Exponent := ey; Significand := fy|>` by
    (irule smtfp_word_add_rep_bits_raw >>
     fs [smtfloatTheory.smtfp_nan_pattern_def]) >>
  mp_tac (Q.INST
    [`exact` |->
      `float_to_real
         (<|Sign := sx; Exponent := ex; Significand := fx|> :
           ('t,'w) float) +
       (if subtract then
          -float_to_real
            (<|Sign := sy; Exponent := ey; Significand := fy|> :
              ('t,'w) float)
        else float_to_real
          (<|Sign := sy; Exponent := ey; Significand := fy|> :
            ('t,'w) float))`]
    smtfp_word_add_native_finite_is_zero) >>
  impl_tac >- asm_rewrite_tac [] >>
  DISCH_TAC >>
  mp_tac smtfp_word_add_finite_magnitude_exact >>
  impl_tac >- asm_rewrite_tac [] >>
  DISCH_TAC >>
  asm_rewrite_tac []
QED

Theorem smtfp_word_add_nan_is_nan[local]:
  smtfp_is_nan (smtfp_nan : ('t,'w) smtfp)
Proof
  simp [smtfp_nan_def, smtfp_is_nan_def, canon_def,
    smtfp_canonical_def]
QED

Theorem smtfp_word_add_n2w_not_max[local]:
  n < dimword (:'w) - 1 ==>
  (n2w n : 'w word) <> UINT_MAXw
Proof
  strip_tac >>
  `0 < dimword (:'w)` by simp [dimword_def] >>
  `n < dimword (:'w)` by Omega.OMEGA_TAC >>
  `dimword (:'w) - 1 < dimword (:'w)` by Omega.OMEGA_TAC >>
  simp [word_T_def, UINT_MAX_def, n2w_11, LESS_MOD] >>
  Omega.OMEGA_TAC
QED

Theorem smtfp_word_add_n2w_not_max_le[local]:
  2 < dimword (:'w) /\ n <= dimword (:'w) - 2 ==>
  (n2w n : 'w word) <> UINT_MAXw
Proof
  strip_tac >> irule smtfp_word_add_n2w_not_max >>
  Omega.OMEGA_TAC
QED

Theorem smtfp_word_add_infinity_not_nan[local]:
  ~smtfp_is_nan
    (smtfp_circuit_infinity (format : ('t,'w) smtfp) sign)
Proof
  simp [smtfp_circuit_infinity_def, smtfp_is_nan_bits,
    smtfp_nan_pattern_def]
QED

Theorem smtfp_word_add_top_not_nan[local]:
  2 <= dimindex (:'w) ==>
  ~smtfp_is_nan
    (smtfp_circuit_top (format : ('t,'w) smtfp) sign)
Proof
  strip_tac >>
  `2 < dimword (:'w)` by
    (simp [dimword_def] >>
     `2 ** 2 <= (2 : num) ** dimindex (:'w)` by
       (irule TWOEXP_MONO2 >> asm_rewrite_tac []) >>
     numLib.ARITH_TAC) >>
  `(n2w (dimword (:'w) - 2) : 'w word) <> UINT_MAXw` by
    (irule smtfp_word_add_n2w_not_max >>
     Omega.OMEGA_TAC) >>
  simp [smtfp_circuit_top_def, smtfp_is_nan_bits,
    smtfp_nan_pattern_def]
QED

Theorem smtfp_word_add_overflow_not_nan[local]:
  2 <= dimindex (:'w) ==>
  ~smtfp_is_nan
    (smtfp_circuit_overflow mode
      (format : ('t,'w) smtfp) sign)
Proof
  strip_tac >> Cases_on `mode` >>
  simp_tac (srw_ss()) [smtfp_circuit_overflow_def] >>
  rpt IF_CASES_TAC >>
  asm_simp_tac std_ss [smtfp_word_add_infinity_not_nan,
    smtfp_word_add_top_not_nan]
QED

Theorem smtfp_word_add_pack_not_nan[local]:
  2 <= dimindex (:'w) /\ exponent <= dimword (:'w) - 2 ==>
  ~smtfp_is_nan
    (smtfp_circuit_pack mode (format : ('t,'w) smtfp) sign
      (dimword (:'w) - 2) fraction_width exponent rounded)
Proof
  strip_tac >>
  `2 < dimword (:'w)` by
    (simp [dimword_def] >>
     `2 ** 2 <= (2 : num) ** dimindex (:'w)` by
       (irule TWOEXP_MONO2 >> asm_rewrite_tac []) >>
     numLib.ARITH_TAC) >>
  `dimword (:'w) - 2 <> 0` by Omega.OMEGA_TAC >>
  `!n. n <= dimword (:'w) - 2 ==>
      (n2w n : 'w word) <> UINT_MAXw` by
    simp [smtfp_word_add_n2w_not_max_le] >>
  asm_simp_tac pure_ss [smtfp_circuit_pack_def, LET_THM] >>
  rpt IF_CASES_TAC >>
  asm_simp_tac std_ss [smtfp_word_add_overflow_not_nan,
    smtfp_is_nan_bits, smtfp_nan_pattern_def] >>
  first_x_assum irule >> Omega.OMEGA_TAC
QED

Theorem smtfp_word_add_encode_not_nan[local]:
  2 <= dimindex (:'w) ==>
  ~smtfp_is_nan
    (smtfp_circuit_encode mode (format : ('t,'w) smtfp)
      sign scale magnitude)
Proof
  strip_tac >>
  simp_tac pure_ss [smtfp_circuit_encode_def] >>
  IF_CASES_TAC
  >- simp [smtfp_is_nan_bits, smtfp_nan_pattern_def] >>
  simp_tac pure_ss [LET_THM] >>
  irule smtfp_word_add_pack_not_nan >>
  asm_simp_tac std_ss [smtfp_circuit_encoded_exponent_def] >>
  `2 <= dimword (:'w)` by
    (simp [dimword_def] >>
     irule LESS_EQ_TRANS >> qexists_tac `(2 : num) ** 2` >>
     simp [EXP_BASE_LE_MONO]) >>
  Omega.OMEGA_TAC
QED

Theorem smtfp_word_add_nan_selector_guard[local]:
  smtfp_is_nan x <=>
  (smtfp_rep x).Exponent = UINT_MAXw /\
  (smtfp_rep x).Significand <> 0w
Proof
  rewrite_tac [smtfp_is_nan_def] >>
  Cases_on `smtfp_rep x` >>
  Cases_on `c0 = UINT_MAXw` >> Cases_on `c1 = 0w` >>
  asm_simp_tac std_ss [binary_ieeeTheory.float_is_nan_def,
    binary_ieeeTheory.float_value_def,
    binary_ieeeTheory.float_accessors] >>
  simp []
QED

Theorem smtfp_word_add_raw_nan_guard[local]:
  smtfp_nan_pattern e f <=>
  (smtfp_rep
    (smtfp_bits s e f : ('t,'w) smtfp)).Exponent = UINT_MAXw /\
  (smtfp_rep
    (smtfp_bits s e f : ('t,'w) smtfp)).Significand <> 0w
Proof
  once_rewrite_tac [GSYM smtfp_word_add_nan_selector_guard] >>
  MATCH_ACCEPT_TAC (GSYM smtfp_is_nan_bits)
QED

Theorem smtfp_addsub_is_nan_word_add:
  2 <= dimindex (:'w) ==>
  (smtfp_is_nan
    (if subtract then
       smtfp_sub mode
         (smtfp_bits sx (ex : 'w word) (fx : 't word))
         (smtfp_bits sy ey fy)
     else smtfp_add mode
         (smtfp_bits sx ex fx) (smtfp_bits sy ey fy)) <=>
   smtfp_nan_pattern ex fx \/ smtfp_nan_pattern ey fy \/
   ex = UINT_MAXw /\ fx = 0w /\
   ey = UINT_MAXw /\ fy = 0w /\
   sx <> (if subtract then ~sy else sy))
Proof
  strip_tac >>
  `(if subtract then
      smtfp_sub mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)
    else smtfp_add mode (smtfp_bits sx ex fx)
        (smtfp_bits sy ey fy)) =
   SND (smtfp_addsub_circuit subtract mode
     (smtfp_bits sx ex fx) (smtfp_bits sy ey fy))` by
    (irule smtfloatTheory.smtfp_addsub_circuit_correspondence >>
     asm_rewrite_tac []) >>
  pop_assum (fn th => once_rewrite_tac [th]) >>
  Cases_on `smtfp_nan_pattern ex fx`
  >- (asm_simp_tac std_ss
        [smtfloatTheory.smtfp_addsub_circuit_def,
         GSYM smtfp_word_add_raw_nan_guard,
         smtfp_word_add_nan_is_nan, LET_THM]) >>
  Cases_on `smtfp_nan_pattern ey fy`
  >- (asm_simp_tac std_ss
        [smtfloatTheory.smtfp_addsub_circuit_def,
         GSYM smtfp_word_add_raw_nan_guard,
         smtfp_word_add_nan_is_nan, LET_THM]) >>
  `smtfp_rep (smtfp_bits sx ex fx : ('t,'w) smtfp) =
   <|Sign := sx; Exponent := ex; Significand := fx|>` by
    (irule smtfp_word_add_rep_bits_raw >>
     asm_rewrite_tac []) >>
  `smtfp_rep (smtfp_bits sy ey fy : ('t,'w) smtfp) =
   <|Sign := sy; Exponent := ey; Significand := fy|>` by
    (irule smtfp_word_add_rep_bits_raw >>
     asm_rewrite_tac []) >>
  Cases_on `ex = UINT_MAXw` >> Cases_on `ey = UINT_MAXw`
  >- (`fx = 0w /\ fy = 0w` by
        fs [smtfloatTheory.smtfp_nan_pattern_def] >>
      Cases_on `sx = if subtract then ~sy else sy` >>
      fs [smtfloatTheory.smtfp_addsub_circuit_def,
        smtfp_word_add_infinity_not_nan,
        smtfp_word_add_nan_is_nan, LET_THM])
  >- (`fx = 0w` by
        fs [smtfloatTheory.smtfp_nan_pattern_def] >>
      fs [smtfloatTheory.smtfp_addsub_circuit_def,
        smtfp_word_add_infinity_not_nan,
        smtfp_word_add_nan_is_nan, LET_THM])
  >- (`fy = 0w` by
        fs [smtfloatTheory.smtfp_nan_pattern_def] >>
      fs [smtfloatTheory.smtfp_addsub_circuit_def,
        smtfp_word_add_infinity_not_nan,
        smtfp_word_add_nan_is_nan, LET_THM]) >>
  `~smtfp_is_nan
    (smtfp_bits sx ex fx : ('t,'w) smtfp)` by
    metis_tac [smtfp_is_nan_bits] >>
  asm_simp_tac pure_ss
    [smtfloatTheory.smtfp_addsub_circuit_def,
     LET_THM, boolTheory.COND_CLAUSES,
     boolTheory.OR_CLAUSES, boolTheory.AND_CLAUSES,
     binary_ieeeTheory.float_accfupds,
     combinTheory.K_THM] >>
  pairarg_tac >>
  simp_tac (srw_ss()) [] >>
  Cases_on `ey = 0w /\ fy = 0w /\ magnitude <> 0` >>
  asm_simp_tac std_ss [smtfp_word_add_encode_not_nan,
    pairTheory.pair_case_thm]
QED

val _ = export_theory ();
