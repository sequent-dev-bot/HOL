(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcRewrite
Ancestors
  HolSmt integer_word words bit integer arithmetic fcp
Libs
  intLib wordsLib

val _ = intLib.deprecate_int ();

Theorem extract_sign[local]:
  !x:'a word h.
    h = dimindex (:'a) - 1 ==>
    (((h >< h) x : word1) = if word_msb x then 1w else 0w)
Proof
  SRW_TAC [fcpLib.FCP_ss, ARITH_ss]
    [CART_EQ, word_msb_def, word_extract_def, word_bits_def, w2w, word_0,
     word_index, DIMINDEX_GT_0]
QED

Theorem bv_sdiv_eliminate:
  !x y:'a word. !h. h = dimindex (:'a) - 1 ==>
    smt_bvsdiv x y =
      let sx = (((h >< h) x : word1) = 1w);
          sy = (((h >< h) y : word1) = 1w);
          q = smt_bvudiv (if sx then -x else x) (if sy then -y else y)
      in if xor sx sy then -q else q
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss
    [smt_bvsdiv_smtlib, extract_sign, LET_THM, xor_def, word_1_n2w] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >> simp []
QED

Theorem bv_srem_eliminate:
  !x y:'a word. !h. h = dimindex (:'a) - 1 ==>
    word_rem x y =
      let sx = (((h >< h) x : word1) = 1w);
          sy = (((h >< h) y : word1) = 1w);
          r = word_mod (if sx then -x else x) (if sy then -y else y)
      in if sx then -r else r
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss [word_rem_smtlib, extract_sign, LET_THM, word_1_n2w] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >> simp []
QED

Theorem bv_smod_eliminate:
  !x y:'a word. !h. h = dimindex (:'a) - 1 ==>
    smt_bvsmod x y =
      let sx = (h >< h) x : word1;
          sy = (h >< h) y : word1;
          r = word_mod (if sx = 0w then x else -x)
                       (if sy = 0w then y else -y)
      in if r = 0w then r
         else if sx = 0w /\ sy = 0w then r
         else if sx = 1w /\ sy = 0w then -r + y
         else if sx = 0w /\ sy = 1w then r + y
         else -r
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss
    [smt_bvsmod_smtlib, extract_sign, LET_THM, word_1_n2w] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >> simp []
QED

Theorem bv_udiv_zero:
  !x:'a word. smt_bvudiv x 0w = ~0w
Proof
  simp [smt_bvudiv_def, WORD_NOT_0]
QED

Theorem bv_udiv_one:
  !x:'a word. smt_bvudiv x 1w = x
Proof
  simp [smt_bvudiv_def, word_div_1]
QED

Theorem bv_urem_one = WORD_MOD_1

Theorem bv_urem_self:
  !x:'a word. word_mod x x = 0w
Proof
  rw [word_mod_def] >> fs [w2n_eq_0, MOD_EQ_0]
QED

Theorem bv_ugt_urem:
  !x y:'a word. (word_mod y x >+ x) <=> x = 0w /\ y >+ 0w
Proof
  rpt gen_tac >> Cases_on `x = 0w` >> simp [word_mod_def] >>
  `w2n x <> 0` by simp [w2n_eq_0] >>
  `w2n y MOD w2n x < w2n x` by simp [MOD_LESS] >>
  `w2n y MOD w2n x < dimword (:'a)` by
    metis_tac [w2n_lt, LESS_TRANS] >>
  simp [WORD_HI, word_mod_def, w2n_n2w, LESS_MOD] >> decide_tac
QED

Theorem uf_bv2nat_int2bv:
  !x:'a word. i2w (&w2n x) = x
Proof
  simp []
QED

Theorem concat_zero_high[local]:
  !x:'a word.
    dimindex (:'a) <= dimindex (:'b + 'a) ==>
    (((0w:'b word) @@ x) :'c word) = w2w x
Proof
  rpt strip_tac >>
  `dimindex (:'a) - 1 <= dimindex (:'b + 'a) - 1` by decide_tac >>
  simp [word_concat_def, word_join_0, w2w_w2w, WORD_BITS_EXTRACT,
        EXTRACT_ALL_BITS]
QED

Theorem uf_bv2nat_int2bv_extend:
  !x:'a word.
    dimindex (:'c) = dimindex (:'b) + dimindex (:'a) /\
    FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) ==>
    (i2w (&w2n x) :'c word) = (0w:'b word) @@ x
Proof
  simp [concat_zero_high, index_sum]
QED

Theorem uf_bv2nat_int2bv_extract:
  !x:'a word h.
    dimindex (:'b) < dimindex (:'a) /\ h = dimindex (:'b) - 1 ==>
    (i2w (&w2n x) :'b word) = (h >< 0) x
Proof
  rw [] >>
  SRW_TAC [fcpLib.FCP_ss, ARITH_ss]
    [CART_EQ, word_extract_def, word_bits_def, w2w, DIMINDEX_GT_0]
QED

Theorem uf_int2bv_bv2nat:
  !n d:int. d = 2 ** dimindex (:'a) ==>
    &(w2n (i2w n :'a word)) = smt_emod_total n d
Proof
  simp [w2n_i2w, dimword_def, INT_EXP, smt_emod_total_eq_emod,
        INT_MOD_EMOD]
QED

Theorem uf_bv2nat_geq_elim:
  !x:'a word. !n d:int. d = 2 ** dimindex (:'a) ==>
    (&w2n x >= n <=>
      if n >= d then F
      else if n < 0 then T else x >=+ i2w n)
Proof
  rpt gen_tac >> disch_then SUBST1_TAC >>
  rewrite_tac [INT_EXP, GSYM dimword_def, INT_GE, WORD_HS, GREATER_EQ] >>
  `(&w2n x :int) < &dimword (:'a)` by simp [w2n_lt] >>
  Cases_on `&(dimword (:'a)) <= n` >> asm_rewrite_tac []
  >- intLib.ARITH_TAC >>
  Cases_on `n < 0` >> asm_rewrite_tac []
  >- intLib.ARITH_TAC >>
  `&(Num n) = n` by intLib.ARITH_TAC >>
  `Num n < dimword (:'a)` by intLib.ARITH_TAC >>
  asm_simp_tac bool_ss [i2w_def, w2n_n2w, LESS_MOD] >> intLib.ARITH_TAC
QED

Theorem uf_int2bv_bvult_equiv:
  !x y:'a word. (x <+ y) <=> (&w2n x :int) < &w2n y
Proof
  simp [WORD_LO]
QED

Theorem uf_int2bv_bvule_equiv:
  !x y:'a word. (x <=+ y) <=> (&w2n x :int) <= &w2n y
Proof
  simp [WORD_LS]
QED

Theorem uf_sbv_to_int_elim:
  !x:'a word. !h n.
    h = dimindex (:'a) - 1 /\ n = 2 ** dimindex (:'a) ==>
    w2i x = if ((h >< h) x : word1) = 0w then &w2n x else &w2n x - n
Proof
  rpt strip_tac >>
  `word_msb x <=> ~(w2n x < words$INT_MIN (:'a))` by
    (Cases_on `x` >> simp [word_msb_n2w_numeric, w2n_n2w, NOT_LESS]) >>
  `(1w:word1) <> 0w` by EVAL_TAC >>
  Cases_on `w2n x < words$INT_MIN (:'a)` >>
  asm_simp_tac bool_ss [extract_sign, w2i_eq_w2n, INT_EXP, GSYM dimword_def]
QED

Theorem concat_as_word:
  !x:'a word. !y:'b word.
    FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
    dimindex (:'c) = dimindex (:'a) + dimindex (:'b) ==>
    ((x @@ y) :'c word) = n2w (w2n x * 2 ** dimindex (:'b) + w2n y)
Proof
  rpt strip_tac >>
  `dimindex (:'a + 'b) = dimindex (:'c)` by simp [index_sum] >>
  `dimword (:'a + 'b) = dimword (:'c)` by simp [dimword_def] >>
  `w2n (w2w y : ('a + 'b) word) < 2 ** dimindex (:'b)` by
    metis_tac [w2w_lt, dimword_def] >>
  `(w2w x << dimindex (:'b)) && (w2w y : ('a + 'b) word) = 0w` by
    metis_tac [word_and_lsl_eq_0, WORD_AND_COMM] >>
  `word_join x y = w2w x << dimindex (:'b) + w2w y` by
    (rewrite_tac [word_join_def, LET_THM] >> metis_tac [WORD_ADD_OR]) >>
  asm_rewrite_tac [word_concat_def] >>
  simp [WORD_MUL_LSL, w2w_def, word_mul_n2w, word_add_n2w,
        w2w_n2w, MOD_MOD, AC MULT_COMM MULT_ASSOC]
QED

Theorem lsl_concat[local]:
  !x:'a word h.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 ==>
    x << dimindex (:'c) = ((h >< 0) x :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >>
  simp [word_concat_def, word_join_def, LET_THM, w2w_0, WORD_OR_CLAUSES] >>
  SRW_TAC [fcpLib.FCP_ss, ARITH_ss]
    [CART_EQ, word_lsl_def, word_extract_def, word_bits_def, w2w, index_sum,
     DIMINDEX_GT_0]
QED

Theorem lsr_concat[local]:
  !x:'a word h.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'a) - 1 ==>
    x >>> dimindex (:'b) = (0w:'b word) @@ ((h >< dimindex (:'b)) x :'c word)
Proof
  rpt strip_tac >>
  simp [concat_zero_high, index_sum, word_lsr_n2w, WORD_BITS_EXTRACT] >>
  SRW_TAC [fcpLib.FCP_ss, ARITH_ss]
    [CART_EQ, word_extract_def, word_bits_def, w2w, DIMINDEX_GT_0] >>
  Cases_on `i < dimindex (:'c)` >>
  SRW_TAC [fcpLib.FCP_ss, ARITH_ss] [w2w]
QED

Theorem udiv_pow2_shift:
  !x:'a word k.
    k < dimindex (:'a) ==>
    smt_bvudiv x (n2w (2 ** k)) = x >>> k
Proof
  rpt strip_tac >>
  `2 ** k < dimword (:'a)` by simp [dimword_def, TWOEXP_MONO] >>
  simp [smt_bvudiv_def, n2w_11, LESS_MOD, GSYM WORD_DIV_LSR]
QED

Theorem urem_pow2_extract:
  !x:'a word k.
    0 < k /\ k < dimindex (:'a) ==>
    word_mod x (n2w (2 ** k)) = ((k - 1) >< 0) x
Proof
  rpt strip_tac >>
  `k = SUC (k - 1) /\ k - 1 < dimindex (:'a) - 1` by decide_tac >>
  simp [GSYM WORD_BITS_EXTRACT] >>
  metis_tac [WORD_MOD_POW2]
QED

Theorem urem_concat[local]:
  !x:'a word h.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'c) - 1 ==>
    (h >< 0) x = (0w:'b word) @@ ((h >< 0) x :'c word)
Proof
  rpt strip_tac >>
  `dimindex (:'c) - 1 <= dimindex (:'a) - 1` by decide_tac >>
  simp [concat_zero_high, index_sum, WORD_w2w_EXTRACT,
        WORD_EXTRACT_COMP_THM, MIN_DEF]
QED

Theorem ispow2_value[local]:
  !n:int. !k:num. smt_int_ispow2 n /\ smt_int_log2 n = &k ==> n = 2 ** k
Proof
  rw [smt_int_ispow2_def, smt_int_log2_def] >>
  fs [] >> intLib.ARITH_TAC
QED

Theorem bv_udiv_pow2_not_one:
  !x:'a word v k h.
    smt_int_ispow2 (&v) /\ 1 < v /\ smt_int_log2 (&v) = &k /\
    h = dimindex (:'a) - 1 /\
    dimindex (:'b) = k /\ dimindex (:'a) = k + dimindex (:'c) /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) ==>
    smt_bvudiv x (n2w v) = (0w:'b word) @@ ((h >< k) x :'c word)
Proof
  rpt strip_tac >>
  `v = 2 ** k` by metis_tac [ispow2_value, INT_EXP, INT_INJ] >>
  `k < dimindex (:'a)` by simp [] >>
  metis_tac [udiv_pow2_shift, lsr_concat]
QED

Theorem bv_urem_pow2_not_one:
  !x:'a word v h.
    smt_int_ispow2 (&v) /\ 1 < v /\
    smt_int_log2 (&v) = &dimindex (:'c) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'c) - 1 /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) ==>
    word_mod x (n2w v) = (0w:'b word) @@ ((h >< 0) x :'c word)
Proof
  rpt strip_tac >>
  `v = 2 ** dimindex (:'c)` by metis_tac [ispow2_value, INT_EXP, INT_INJ] >>
  `0 < dimindex (:'c) /\ dimindex (:'c) < dimindex (:'a)` by simp [] >>
  metis_tac [urem_pow2_extract, urem_concat]
QED

Theorem bv_mult_pow2_1:
  !p x s:'a word. !n h.
    smt_int_ispow2 (&n) /\ smt_int_log2 (&n) = &dimindex (:'c) /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 ==>
    p * x * n2w n * s = ((h >< 0) (p * x * s) :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >>
  `n = 2 ** dimindex (:'c)` by (drule_all ispow2_value >> simp [INT_EXP]) >>
  `p * x * n2w n * s = n2w (2 ** dimindex (:'c)) * (p * x * s)` by
    (asm_rewrite_tac [] >>
     CONV_TAC (AC_CONV (WORD_MULT_ASSOC, WORD_MULT_COMM))) >>
  asm_rewrite_tac [] >>
  CONV_TAC (LAND_CONV (REWR_CONV (GSYM WORD_MUL_LSL))) >>
  irule lsl_concat >> simp []
QED

Theorem mult_negative_pow2[local]:
  !x:'a word n. !k:num.
    &(dimword (:'a)) - &n = ((2 ** k) :int) ==>
    x * n2w n = (-x) << k
Proof
  rpt strip_tac >>
  `n + 2 ** k = dimword (:'a)` by
    (qpat_x_assum `_ - _ = _` mp_tac >> simp [INT_EXP] >> intLib.ARITH_TAC) >>
  `n2w n + (n2w (2 ** k) :'a word) = 0w` by
    simp [word_add_n2w, n2w_11, MOD_EQ_0] >>
  `(n2w n :'a word) = -n2w (2 ** k)` by
    metis_tac [WORD_ADD_LINV, WORD_EQ_ADD_RCANCEL] >>
  asm_rewrite_tac [WORD_MUL_LSL, GSYM WORD_NEG_LMUL, GSYM WORD_NEG_RMUL] >>
  simp [WORD_MULT_COMM]
QED

Theorem bv_mult_pow2_2:
  !p x s:'a word. !n h.
    smt_int_ispow2 (&(dimword (:'a)) - &n) /\
    smt_int_log2 (&(dimword (:'a)) - &n) = &dimindex (:'c) /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 ==>
    p * x * n2w n * s = ((h >< 0) (-(p * x * s)) :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >>
  `p * x * n2w n * s = (p * x * s) * n2w n` by
    CONV_TAC (AC_CONV (WORD_MULT_ASSOC, WORD_MULT_COMM)) >>
  `&(dimword (:'a)) - &n = ((2 ** dimindex (:'c)) :int)` by
    (irule ispow2_value >> simp []) >>
  `(p * x * s) * n2w n = (-(p * x * s)) << dimindex (:'c)` by
    metis_tac [mult_negative_pow2] >>
  asm_rewrite_tac [] >> irule lsl_concat >> simp []
QED

Theorem bv_mult_pow2_2b:
  !x:'a word. !n h.
    smt_int_ispow2 (&(dimword (:'a)) - &n) /\
    smt_int_log2 (&(dimword (:'a)) - &n) = &dimindex (:'c) /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 ==>
    x * n2w n = ((h >< 0) (-x) :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >>
  `&(dimword (:'a)) - &n = ((2 ** dimindex (:'c)) :int)` by
    (irule ispow2_value >> simp []) >>
  `x * n2w n = (-x) << dimindex (:'c)` by metis_tac [mult_negative_pow2] >>
  asm_rewrite_tac [] >> irule lsl_concat >> simp []
QED

Theorem extract_small[local]:
  !x:'a word h l. w2n x < 2 ** l ==> ((h >< l) x = 0w :'b word)
Proof
  Cases >> rw [word_extract_n2w, BITS_THM2] >>
  `!h. n MOD 2 ** SUC h < 2 ** l` by
    (gen_tac >> `n MOD 2 ** SUC h <= n` by simp [MOD_LESS_EQ] >>
     decide_tac) >>
  simp [LESS_DIV_EQ_ZERO]
QED

Theorem prefix_bound[local]:
  !x:'a word n.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'a set) /\
    dimindex (:'c) = dimindex (:'b) + dimindex (:'a) ==>
    w2n (((n2w n :'b word) @@ x) :'c word) <
      2 ** (dimindex (:'a) + if n = 0 then 0 else SUC (LOG2 n))
Proof
  rpt strip_tac >>
  qabbrev_tac `k = if n = 0 then 0 else SUC (LOG2 n)` >>
  qabbrev_tac `prefix = w2n (n2w n :'b word)` >>
  `n < 2 ** k` by (rw [Abbr `k`, LT_TWOEXP] >> simp []) >>
  `prefix <= n` by simp [Abbr `prefix`, w2n_n2w, MOD_LESS_EQ] >>
  `prefix + 1 <= 2 ** k` by decide_tac >>
  `w2n x < 2 ** dimindex (:'a)` by simp [GSYM dimword_def, w2n_lt] >>
  `prefix * 2 ** dimindex (:'a) + w2n x <
      (prefix + 1) * 2 ** dimindex (:'a)` by
    (simp [RIGHT_ADD_DISTRIB] >> decide_tac) >>
  `(prefix + 1) * 2 ** dimindex (:'a) <= 2 ** k * 2 ** dimindex (:'a)` by
    simp [LE_MULT_RCANCEL] >>
  `w2n (((n2w n :'b word) @@ x) :'c word) <=
    prefix * 2 ** dimindex (:'a) + w2n x` by
    simp [Abbr `prefix`, concat_as_word, w2n_n2w, MOD_LESS_EQ] >>
  simp [EXP_ADD, Once MULT_COMM] >> decide_tac
QED

Theorem bv_extract_mult_leading_bit:
  !x:'a word. !y:'b word. !n m h l.
    FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
    FINITE (UNIV:'c set) /\ FINITE (UNIV:'d set) /\
    dimindex (:'e) = dimindex (:'c) + dimindex (:'a) /\
    dimindex (:'e) = dimindex (:'d) + dimindex (:'b) /\
    64 < dimindex (:'e) /\
    (dimindex (:'a) + (if n = 0 then 0 else SUC (LOG2 n))) +
    (dimindex (:'b) + (if m = 0 then 0 else SUC (LOG2 m))) <= l /\
    dimindex (:'f) = SUC h - l ==>
    ((h >< l) ((((n2w n :'c word) @@ x) :'e word) *
              (((n2w m :'d word) @@ y) :'e word)) :'f word) = 0w
Proof
  rpt strip_tac >>
  irule extract_small >>
  qabbrev_tac `kx = dimindex (:'a) + if n = 0 then 0 else SUC (LOG2 n)` >>
  qabbrev_tac `ky = dimindex (:'b) + if m = 0 then 0 else SUC (LOG2 m)` >>
  qabbrev_tac `u = ((n2w n :'c word) @@ x) :'e word` >>
  qabbrev_tac `v = ((n2w m :'d word) @@ y) :'e word` >>
  `w2n u < 2 ** kx` by simp [Abbr `u`, Abbr `kx`, prefix_bound] >>
  `w2n v < 2 ** ky` by simp [Abbr `v`, Abbr `ky`, prefix_bound] >>
  `w2n (u * v) <= w2n u * w2n v` by
    simp [word_mul_def, w2n_n2w, MOD_LESS_EQ] >>
  `w2n u * w2n v <= w2n u * 2 ** ky` by simp [LE_MULT_LCANCEL] >>
  `w2n u * 2 ** ky < 2 ** kx * 2 ** ky` by simp [LT_MULT_RCANCEL] >>
  `2 ** kx * 2 ** ky <= 2 ** l` by simp [GSYM EXP_ADD, TWOEXP_MONO2] >>
  decide_tac
QED

Theorem signed_range[local]:
  !x:'a word.
    -&(2 ** (dimindex (:'a) - 1)) <= w2i x /\
    w2i x < &(2 ** (dimindex (:'a) - 1))
Proof
  gen_tac >>
  assume_tac (Q.SPEC `x:'a word` w2i_ge) >>
  assume_tac (Q.SPEC `x:'a word` w2i_le) >>
  fs [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
      wordsTheory.INT_MIN_def] >>
  intLib.ARITH_TAC
QED

Theorem extend_signed[local]:
  !x:'a word.
    dimindex (:'a) <= dimindex (:'b) ==>
    (sw2sw x :'b word) = i2w (w2i x)
Proof
  metis_tac [sw2sw_i2w, i2w_w2i, w2i_le, w2i_ge]
QED

Theorem signed_abs_bound[local]:
  !x:'a word. ABS (w2i x) < &(2 ** dimindex (:'a))
Proof
  gen_tac >>
  assume_tac (Q.SPEC `x:'a word` signed_range) >>
  `2 ** (dimindex (:'a) - 1) < 2 ** dimindex (:'a)` by
    simp [DIMINDEX_GT_0] >>
  simp [INT_ABS_LT] >> intLib.ARITH_TAC
QED

Theorem w2i_extended_product[local]:
  !x:int. !a:'b word. !k:num.
    ABS x < &(2 ** k) /\ k + dimindex (:'b) <= dimindex (:'c) ==>
    w2i ((i2w x :'c word) * sw2sw a) = x * w2i a
Proof
  rpt strip_tac >>
  `dimindex (:'b) <= dimindex (:'c)` by decide_tac >>
  simp [extend_signed, word_i2w_mul] >>
  irule w2i_i2w >>
  simp [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
        wordsTheory.INT_MIN_def] >>
  `ABS (x * w2i a) < &(2 ** (dimindex (:'c) - 1))` suffices_by
    (simp [INT_ABS_LT] >> intLib.ARITH_TAC) >>
  assume_tac (Q.ISPEC `a:'b word` signed_range) >>
  `ABS (w2i a) <= &(2 ** (dimindex (:'b) - 1))` by
    (simp [INT_ABS_LE] >> intLib.ARITH_TAC) >>
  `0 < dimindex (:'b)` by simp [] >>
  `k + (dimindex (:'b) - 1) <= dimindex (:'c) - 1` by decide_tac >>
  `(2 ** k * 2 ** (dimindex (:'b) - 1)) <= 2 ** (dimindex (:'c) - 1)` by
    simp [GSYM EXP_ADD, TWOEXP_MONO2] >>
  Cases_on `w2i a = 0` >> simp [GSYM INT_ABS_MUL] >>
  `ABS x * ABS (w2i a) < &(2 ** k) * ABS (w2i a)` by
    (once_rewrite_tac [INT_MUL_COMM] >> simp [INT_LT_MONO]) >>
  `&(2 ** k) * ABS (w2i a) <= &(2 ** k) * &(2 ** (dimindex (:'b) - 1))` by
    simp [INT_LE_MONO] >>
  fs [INT_MUL] >> intLib.ARITH_TAC
QED

Theorem int_product_lt[local]:
  !x y a:int.
    (y * a < x * a) <=> y <> x /\ a <> 0 /\ ((y < x) <=> (0 < a))
Proof
  rpt gen_tac >>
  `(y * a < x * a) <=> 0 < (x - y) * a` by
    rewrite_tac [INT_SUB_RDISTRIB, INT_SUB_LT] >>
  asm_rewrite_tac [INT_MUL_SIGN_CASES, INT_SUB_LT, INT_LT_SUB_LADD,
                   INT_ADD_LID] >>
  intLib.ARITH_TAC
QED

(* Each extension leaves enough signed bits for the products. *)
Theorem bv_mult_slt_mult_1:
  !x y:'a word. !a:'b word.
    dimindex (:'b) <= dimindex (:'c) - dimindex (:'a) ==>
    (((sw2sw y :'c word) * sw2sw a < sw2sw x * sw2sw a) <=>
     y - x <> 0w /\ a <> 0w /\ ((y < x) <=> (a > 0w)))
Proof
  rpt strip_tac >>
  `0 < dimindex (:'b)` by simp [] >>
  `dimindex (:'a) <= dimindex (:'c) /\
    dimindex (:'a) + dimindex (:'b) <= dimindex (:'c)` by decide_tac >>
  `!u:'a word. w2i ((sw2sw u :'c word) * sw2sw a) = w2i u * w2i a` by
    (gen_tac >>
     `(sw2sw u :'c word) = i2w (w2i u)` by simp [extend_signed] >>
     asm_rewrite_tac [] >> irule w2i_extended_product >>
     qexists_tac `dimindex (:'a)` >> simp [signed_abs_bound]) >>
  simp [WORD_LTi, WORD_GTi, int_gt, int_product_lt, WORD_EQ_SUB_ZERO,
        word_0_w2i, w2i_eq_0]
QED

Theorem bv_mult_slt_mult_2:
  !x y:'a word. !a:'b word.
    dimindex (:'b) <= dimindex (:'c) - dimindex (:'a) ==>
    (((w2w y :'c word) * sw2sw a < w2w x * sw2sw a) <=>
     y - x <> 0w /\ a <> 0w /\ ((y <+ x) <=> (a > 0w)))
Proof
  rpt strip_tac >>
  `0 < dimindex (:'b)` by simp [] >>
  `dimindex (:'a) + dimindex (:'b) <= dimindex (:'c)` by decide_tac >>
  `!u:'a word. w2i ((w2w u :'c word) * sw2sw a) = &w2n u * w2i a` by
    (gen_tac >> rewrite_tac [GSYM i2w_w2n_w2w] >>
     irule w2i_extended_product >>
     qexists_tac `dimindex (:'a)` >> simp [GSYM dimword_def, w2n_lt]) >>
  simp [WORD_LTi, WORD_LO, WORD_GTi, int_gt, int_product_lt,
        WORD_EQ_SUB_ZERO, word_0_w2i, w2i_eq_0, w2n_11]
QED

Theorem lsl_concat_width:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 /\ k = dimindex (:'c) ==>
    x << k = ((h >< 0) x :'b word) @@ (0w:'c word)
Proof
  metis_tac [lsl_concat]
QED

Theorem concat_low_zero_lsl = GSYM lsl_concat

Theorem neg_lsl_concat_width:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 /\ k = dimindex (:'c) ==>
    -(x << k) = ((h >< 0) (-x) :'b word) @@ (0w:'c word)
Proof
  simp [GSYM WORD_2COMP_LSL, lsl_concat_width]
QED

Theorem highest_lsl_concat_width:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 /\ k = dimindex (:'c) /\
    SUC k = dimindex (:'a) ==>
    x << k = ((h >< 0) (-x) :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >>
  `k = dimindex (:'a) - 1` by decide_tac >>
  qpat_x_assum `k = dimindex (:'a) - 1` SUBST_ALL_TAC >>
  `-(x << (dimindex (:'a) - 1)) = x << (dimindex (:'a) - 1)` by
    rewrite_tac [WORD_MUL_LSL, WORD_NEG_LMUL, GSYM wordsTheory.INT_MIN_def,
                 GSYM word_L_def, WORD_NEG_L] >>
  metis_tac [neg_lsl_concat_width]
QED

Theorem lsr_concat_width:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'a) - 1 /\ k = dimindex (:'b) ==>
    x >>> k = (0w:'b word) @@ ((h >< k) x :'c word)
Proof
  metis_tac [lsr_concat]
QED

Theorem word_low_concat = urem_concat

Theorem word_product_coefficients:
  !a b x y:'a word. (a * x) * (b * y) = (a * b) * (x * y)
Proof
  rpt gen_tac >> CONV_TAC (AC_CONV (WORD_MULT_ASSOC, WORD_MULT_COMM))
QED

Theorem word_factor_power_one:
  !x:'a word. (n2w (w2n x ** 1) :'a word) = x
Proof
  simp []
QED

Theorem word_factor_power_mul:
  !x:'a word m n.
    (n2w (w2n x ** m) :'a word) * n2w (w2n x ** n) =
    n2w (w2n x ** (m + n))
Proof
  simp [word_mul_n2w, EXP_ADD]
QED

Theorem mul_neg_pow2_shift:
  !x:'a word k. -n2w (2 ** k) * x = -(x << k)
Proof
  rewrite_tac [WORD_MUL_LSL, WORD_NEG_LMUL]
QED

Theorem word_div_nonzero:
  !x y:'a word. y <> 0w ==> word_div x y = smt_bvudiv x y
Proof
  simp [word_div_smt_bvudiv]
QED

Theorem word_quot_nonzero:
  !x y:'a word. y <> 0w ==> word_quot x y = smt_bvsdiv x y
Proof
  simp [word_quot_smt_bvsdiv]
QED

Theorem word_smod_nonzero:
  !x y:'a word. y <> 0w ==> word_smod x y = smt_bvsmod x y
Proof
  simp [smt_bvsmod_def]
QED

Theorem word_div_pow2_not_one:
  !x:'a word v k h.
    smt_int_ispow2 (&v) /\ 1 < v /\ smt_int_log2 (&v) = &k /\
    h = dimindex (:'a) - 1 /\
    dimindex (:'b) = k /\ dimindex (:'a) = k + dimindex (:'c) /\
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) ==>
    word_div x (n2w v) = (0w:'b word) @@ ((h >< k) x :'c word)
Proof
  rpt strip_tac >>
  `v = 2 ** k` by metis_tac [ispow2_value, INT_EXP, INT_INJ] >>
  `2 ** k < dimword (:'a)` by simp [dimword_def] >>
  `(n2w v :'a word) <> 0w` by simp [n2w_11, LESS_MOD] >>
  metis_tac [word_div_nonzero, bv_udiv_pow2_not_one]
QED

Theorem word_quot_eliminate:
  !x y:'a word h. y <> 0w /\ h = dimindex (:'a) - 1 ==>
    word_quot x y =
      let sx = (((h >< h) x : word1) = 1w);
          sy = (((h >< h) y : word1) = 1w);
          q = word_div (if sx then -x else x) (if sy then -y else y)
      in if xor sx sy then -q else q
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss
    [word_quot_nonzero, smt_bvsdiv_smtlib, extract_sign, LET_THM] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >>
  simp [word_div_nonzero, WORD_NEG_EQ_0, xor_def]
QED

Theorem word_smod_eliminate:
  !x y:'a word. !h. y <> 0w /\ h = dimindex (:'a) - 1 ==>
    word_smod x y =
      let sx = (h >< h) x : word1;
          sy = (h >< h) y : word1;
          r = word_mod (if sx = 0w then x else -x)
                       (if sy = 0w then y else -y)
      in if r = 0w then r
         else if sx = 0w /\ sy = 0w then r
         else if sx = 1w /\ sy = 0w then -r + y
         else if sx = 0w /\ sy = 1w then r + y
         else -r
Proof
  rpt strip_tac >>
  asm_simp_tac bool_ss
    [word_smod_nonzero, smt_bvsmod_smtlib, extract_sign, LET_THM] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >> simp []
QED

Theorem word_lo_add_one:
  !x y:'a word. x <+ y + 1w <=> y <> ~0w /\ ~(y <+ x)
Proof
  rpt gen_tac >> Cases_on `y = UINT_MAXw`
  >- (`y + (1w:'a word) = 0w` by metis_tac [WORD_NEG_1, WORD_ADD_LINV] >>
      asm_simp_tac std_ss [WORD_NOT_0, WORD_LO_word_0]) >>
  `w2n (y + 1w) = w2n y + 1` by
    asm_simp_tac bool_ss [w2n_plus1] >>
  asm_simp_tac bool_ss [WORD_NOT_0, WORD_LO] >> decide_tac
QED

Theorem word_add_one_left:
  !x y:'a word. (x + 1w) + y = (x + y) + 1w
Proof
  rpt gen_tac >> CONV_TAC (AC_CONV (WORD_ADD_ASSOC, WORD_ADD_COMM))
QED

Theorem word_add_one_right:
  !x y:'a word. x + (y + 1w) = (x + y) + 1w
Proof
  simp [WORD_ADD_ASSOC]
QED

Theorem bitwise_move_middle:
  (!a b c:'a word. (a && b) && c = (a && c) && b) /\
  (!a b c:'a word. (a || b) || c = (a || c) || b) /\
  (!a b c:'a word. (a ?? b) ?? c = (a ?? c) ?? b)
Proof
  rpt conj_tac >> rpt gen_tac >| [
    CONV_TAC (AC_CONV (GSYM WORD_AND_ASSOC, WORD_AND_COMM)),
    CONV_TAC (AC_CONV (GSYM WORD_OR_ASSOC, WORD_OR_COMM)),
    CONV_TAC (AC_CONV (GSYM WORD_XOR_ASSOC, WORD_XOR_COMM))]
QED

Theorem bitwise_concat:
  (!x:'c word. !y:'a word. !z:'b word. !h k l.
     FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
     dimindex (:'c) = dimindex (:'a) + dimindex (:'b) /\
     h = dimindex (:'c) - 1 /\ k = dimindex (:'b) /\ l = k - 1 ==>
     x && (y @@ z) =
       ((((h >< k) x :'a word) && y) @@ (((l >< 0) x :'b word) && z))) /\
  (!x:'c word. !y:'a word. !z:'b word. !h k l.
     FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
     dimindex (:'c) = dimindex (:'a) + dimindex (:'b) /\
     h = dimindex (:'c) - 1 /\ k = dimindex (:'b) /\ l = k - 1 ==>
     x || (y @@ z) =
       ((((h >< k) x :'a word) || y) @@ (((l >< 0) x :'b word) || z))) /\
  (!x:'c word. !y:'a word. !z:'b word. !h k l.
     FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
     dimindex (:'c) = dimindex (:'a) + dimindex (:'b) /\
     h = dimindex (:'c) - 1 /\ k = dimindex (:'b) /\ l = k - 1 ==>
     x ?? (y @@ z) =
       ((((h >< k) x :'a word) ?? y) @@ (((l >< 0) x :'b word) ?? z)))
Proof
  rpt conj_tac >> rpt strip_tac >>
  `dimindex (:'a + 'b) = dimindex (:'c)` by simp [index_sum] >>
  simp [CART_EQ] >> rpt strip_tac >>
  Cases_on `i < dimindex (:'b)` >>
  fs [word_and_def, word_or_def, word_xor_def, FCP_BETA, word_concat_def,
      w2w, word_join_index, word_extract_def, word_bits_def] >>
  fs [DECIDE ``0 < (w:num) ==> (j <= w - 1 <=> j < w)``, DIMINDEX_GT_0] >>
  fs [DECIDE ``b <= i:num ==> i - b + b = i``, NOT_LESS] >>
  fs [DECIDE ``((b:num) <= i /\ i < a + b) ==> i - b < a``,
      NOT_LESS] >> metis_tac []
QED

Theorem concat_adjacent_extracts:
  !w:'a word h m l k.
    h - m = dimindex (:'b) /\ m + 1 - l = dimindex (:'c) /\
    h + 1 - l = dimindex (:'d) /\
    ~(dimindex (:'b + 'c) = 1) /\ k = m + 1 ==>
    ((((h >< k) w :'b word) @@ ((m >< l) w :'c word)) :'d word) =
    (h >< l) w
Proof
  rpt strip_tac >> asm_rewrite_tac [] >> irule CONCAT_EXTRACT >> simp []
QED

Theorem unsigned_add_carry[local]:
  !x y d:num. x < d /\ y < d ==> ((x + y) MOD d < x <=> d <= x + y)
Proof
  rpt strip_tac >> Cases_on `x + y < d` >> simp [LESS_MOD] >>
  `(x + y) MOD d = x + y - d` by
    (irule MOD_UNIQUE >> qexists_tac `1` >> simp [] >> decide_tac) >>
  decide_tac
QED

Theorem unsigned_sub_borrow[local]:
  !x y d:num. x < d /\ y < d ==>
    (d <= (x + (2 * d - y)) MOD (2 * d) <=> x < y)
Proof
  rpt strip_tac >> Cases_on `x < y`
  >- (`x + (2 * d - y) < 2 * d` by decide_tac >>
      simp [LESS_MOD] >> decide_tac) >>
  `(x + (2 * d - y)) MOD (2 * d) = x - y` by
    (irule MOD_UNIQUE >> qexists_tac `1` >> simp [] >> decide_tac) >>
  decide_tac
QED

Theorem extract_msb_one[local]:
  !x:'a word h. h = dimindex (:'a) - 1 ==>
    (((h >< h) x : word1) = 1w <=> word_msb x)
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [extract_sign] >>
  Cases_on `word_msb x` >> simp []
QED

Theorem word_uadd_carry:
  !x y:'a word. !h.
    h = dimindex (:'a) /\ dimindex (:'b) = dimindex (:'a) + 1 ==>
    (x + y <+ x <=>
     ((h >< h) ((w2w x :'b word) + w2w y) :word1) = 1w)
Proof
  rpt strip_tac >>
  `words$INT_MIN (:'b) = dimword (:'a)` by
    simp [INT_MIN_def, dimword_def] >>
  `dimword (:'b) = 2 * dimword (:'a)` by
    metis_tac [dimword_IS_TWICE_INT_MIN] >>
  `h = dimindex (:'b) - 1` by decide_tac >>
  `w2n x + w2n y < 2 * dimword (:'a)` by
    (mp_tac (Q.SPEC `x` w2n_lt) >> mp_tac (Q.SPEC `y` w2n_lt) >>
     decide_tac) >>
  `w2n (x + y) = (w2n x + w2n y) MOD dimword (:'a)` by
    simp [word_add_def] >>
  asm_simp_tac bool_ss
    [extract_msb_one, w2w_def, word_add_n2w, w2n_n2w,
     word_msb_n2w_numeric, WORD_LO, LESS_MOD, unsigned_add_carry, w2n_lt]
QED

Theorem word_uadd_carry_unsigned_order =
  REWRITE_RULE [uf_int2bv_bvult_equiv] word_uadd_carry

Theorem word_usub_borrow:
  !x y:'a word. !h.
    h = dimindex (:'a) /\ dimindex (:'b) = dimindex (:'a) + 1 ==>
    (x <+ y <=> ((h >< h) ((w2w x :'b word) - w2w y) :word1) = 1w)
Proof
  rpt strip_tac >>
  `words$INT_MIN (:'b) = dimword (:'a)` by
    simp [INT_MIN_def, dimword_def] >>
  `dimword (:'b) = 2 * dimword (:'a)` by
    metis_tac [dimword_IS_TWICE_INT_MIN] >>
  `h = dimindex (:'b) - 1` by decide_tac >>
  `w2n y < 2 * dimword (:'a)` by
    (mp_tac (Q.SPEC `y` w2n_lt) >> decide_tac) >>
  asm_simp_tac bool_ss
    [extract_msb_one, w2w_def, word_sub_def, word_2comp_n2w, word_add_n2w,
     word_msb_n2w_numeric, WORD_LO, LESS_MOD, unsigned_sub_borrow, w2n_lt]
QED

Theorem word_signed_sub_overflow:
  !x y:'a word. !h.
    h = dimindex (:'a) - 1 ==>
    (word_msb x <> word_msb y /\ word_msb (x - y) <> word_msb x <=>
     ((((h >< h) x :word1) = 1w /\ ((h >< h) y :word1) = 0w) /\
       ((h >< h) (x - y) :word1) = 0w) \/
     ((((h >< h) x :word1) = 0w /\ ((h >< h) y :word1) = 1w) /\
       ((h >< h) (x - y) :word1) = 1w))
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [extract_sign] >>
  Cases_on `word_msb x` >> Cases_on `word_msb y` >>
  Cases_on `word_msb (x - y)` >> simp []
QED

Theorem concat_zero_w2w = concat_zero_high

Theorem mod_above_multiple[local]:
  !x d k:num. k * d <= x /\ x < k * d + d ==> x MOD d = x - k * d
Proof
  rpt strip_tac >> irule MOD_UNIQUE >> qexists_tac `k` >> decide_tac
QED

(* A sign extension preserves the lower half of the source range and
   moves the upper half to the top of the wider range. Values between
   those two intervals compare using the source sign alone. *)
Theorem unsigned_sign_ranges[local]:
  !x c d k h:num.
    x < d /\ d = 2 * h /\ 0 < h /\ c < k * d + d ==>
    let y = if x < h then x else k * d + x in
    ((c <= h \/ k * d + h <= c) ==> (y < c <=> x < c MOD d)) /\
    ((h < c /\ c <= k * d + h) ==> (y < c <=> x < h)) /\
    ((c < h \/ k * d + h <= c) ==> (c < y <=> c MOD d < x)) /\
    ((h <= c /\ c < k * d + h) ==> (c < y <=> h <= x))
Proof
  rpt gen_tac >> strip_tac >> REWRITE_TAC [LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  qabbrev_tac `offset = k * d` >>
  rpt conj_tac >> strip_tac >>
  TRY (`c MOD d = c` by (irule LESS_MOD >> decide_tac)) >>
  TRY (`c MOD d = c - offset` by
    (qunabbrev_tac `offset` >> irule mod_above_multiple >> decide_tac)) >>
  Cases_on `x < h` >> asm_rewrite_tac [] >> decide_tac
QED

Theorem low_word_extract[local]:
  !x:'b word h. dimindex (:'a) <= dimindex (:'b) /\
                h = dimindex (:'a) - 1 ==>
    (((h >< 0) x :'a word) = w2w x)
Proof
  rpt strip_tac >> Cases_on `dimindex (:'a) < dimindex (:'b)`
  >- metis_tac [uf_bv2nat_int2bv_extract, i2w_w2n_w2w] >>
  `dimindex (:'a) = dimindex (:'b)` by decide_tac >>
  simp [EXTRACT_ALL_BITS]
QED

Theorem w2n_sign_extend[local]:
  !x:'a word. dimindex (:'a) <= dimindex (:'b) ==>
    w2n (sw2sw x :'b word) =
    if w2n x < words$INT_MIN (:'a) then w2n x
    else dimword (:'b) - dimword (:'a) + w2n x
Proof
  rpt strip_tac >>
  `word_msb x <=> ~(w2n x < words$INT_MIN (:'a))` by
    (Cases_on `x` >> simp [word_msb_n2w_numeric]) >>
  `dimword (:'a) <= dimword (:'b)` by simp [dimindex_dimword_le_iso] >>
  assume_tac (Q.SPEC `x` w2n_lt) >>
  `dimword (:'b) - dimword (:'a) + w2n x < dimword (:'b)` by decide_tac >>
  `w2n x < dimword (:'b)` by decide_tac >>
  asm_simp_tac bool_ss
    [sw2sw_def, w2n_n2w, SIGN_EXTEND_def, LET_THM, GSYM dimword_def,
     GSYM word_msb_n2w, n2w_w2n, LESS_MOD] >>
  Cases_on `w2n x < words$INT_MIN (:'a)` >> simp []
QED

Theorem sign_extend_unsigned_ranges[local]:
  !x:'a word c h.
    dimindex (:'a) <= dimindex (:'b) /\ h = dimindex (:'a) - 1 /\
    c < dimword (:'b) ==>
    let s = sw2sw x :'b word;
        y = n2w c :'b word;
        low = (h >< 0) y :'a word;
        mid = words$INT_MIN (:'a);
        high = dimword (:'b) - dimword (:'a) + mid;
        sign = (h >< h) x :word1
    in
      ((c <= mid \/ high <= c) ==> (s <+ y <=> x <+ low)) /\
      ((mid < c /\ c <= high) ==> (s <+ y <=> sign = 0w)) /\
      ((c < mid \/ high <= c) ==> (y <+ s <=> low <+ x)) /\
      ((mid <= c /\ c < high) ==> (y <+ s <=> sign = 1w))
Proof
  rpt strip_tac >>
  `dimword (:'b) =
    2 ** (dimindex (:'b) - dimindex (:'a)) * dimword (:'a)` by
    (rewrite_tac [dimword_def, GSYM EXP_ADD] >> AP_TERM_TAC >> decide_tac) >>
  `?k. dimword (:'b) = k * dimword (:'a) + dimword (:'a)` by
    (qabbrev_tac `n = 2 ** (dimindex (:'b) - dimindex (:'a))` >>
     qexists_tac `n - 1` >>
     `0 < n` by simp [Abbr `n`, ZERO_LT_TWOEXP] >>
     `n - 1 + 1 = n` by decide_tac >>
     `(n - 1) * dimword (:'a) + dimword (:'a) =
       (n - 1 + 1) * dimword (:'a)` by simp [RIGHT_ADD_DISTRIB] >>
     asm_rewrite_tac []) >>
  `word_msb x <=> ~(w2n x < words$INT_MIN (:'a))` by
    (Cases_on `x` >> simp [word_msb_n2w_numeric]) >>
  `dimword (:'a) = 2 * words$INT_MIN (:'a)` by
    ACCEPT_TAC dimword_IS_TWICE_INT_MIN >>
  `0 < words$INT_MIN (:'a)` by simp [INT_MIN_def] >>
  `w2n x < dimword (:'a)` by simp [w2n_lt] >>
  Q.SPECL_THEN [`w2n x`, `c`, `dimword (:'a)`, `k`,
               `words$INT_MIN (:'a)`] mp_tac unsigned_sign_ranges >>
  REWRITE_TAC [LET_THM] >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
  asm_simp_tac bool_ss
    [low_word_extract, w2w_def, w2n_n2w, LESS_MOD, WORD_LO,
     w2n_sign_extend, extract_sign, ADD_SUB, NOT_LESS] >>
  Cases_on `w2n x < words$INT_MIN (:'a)` >> fs []
QED

Theorem sign_extend_compare_laws =
  let
    val theorem = SPEC_ALL
      (CONV_RULE (DEPTH_CONV BETA_CONV)
        (REWRITE_RULE [LET_THM] sign_extend_unsigned_ranges))
    val condition = fst (dest_imp (concl theorem))
  in
    LIST_CONJ (map (GEN_ALL o REWRITE_RULE [AND_IMP_INTRO] o DISCH condition)
      (CONJUNCTS (UNDISCH theorem)))
  end

Theorem word_all_ones_literal:
  !n. n = dimword (:'a) - 1 ==> (~(0w:'a word) = n2w n)
Proof
  simp [WORD_NOT_0, word_T_def, UINT_MAX_def]
QED

Theorem word_zero_bv_shifts:
  !x:'a word.
    (0w <<~ x = 0w) /\ (0w >>>~ x = 0w) /\ (0w >>~ x = 0w)
Proof
  simp [word_lsl_bv_def, word_lsr_bv_def, word_asr_bv_def, ZERO_SHIFT]
QED

Theorem word_bitwise_cancellation:
  (!p x:'a word. (p && x) && ~x = 0w) /\
  (!p x:'a word. (p || x) || ~x = UINT_MAXw) /\
  (!p x:'a word. (p ?? x) ?? x = p) /\
  (!p x:'a word. (p ?? x) ?? ~x = ~p)
Proof
  rpt conj_tac >> rpt gen_tac >| [
    CONV_TAC (LAND_CONV (REWR_CONV WORD_AND_ASSOC)) >>
    REWRITE_TAC [WORD_AND_COMP, WORD_AND_CLAUSES],
    CONV_TAC (LAND_CONV (REWR_CONV WORD_OR_ASSOC)) >>
    REWRITE_TAC [WORD_OR_COMP, WORD_OR_CLAUSES],
    CONV_TAC (LAND_CONV (REWR_CONV WORD_XOR_ASSOC)) >>
    REWRITE_TAC [WORD_XOR_CLAUSES],
    CONV_TAC (LAND_CONV (REWR_CONV WORD_XOR_ASSOC)) >>
    REWRITE_TAC [WORD_XOR_COMP, WORD_XOR_CLAUSES]
  ]
QED

Theorem word_concat_signed_min:
  dimindex (:'a) = dimindex (:'b) + 1 /\ FINITE (UNIV:'b set) ==>
  (((1w:word1) @@ (0w:'b word)) :'a word) = INT_MINw
Proof
  strip_tac >>
  simp [concat_as_word, finite_one, index_one, word_L_def, INT_MIN_def,
        ADD_COMM]
QED

Theorem word_replicate_sign[local]:
  !x:'a word h n.
    h = dimindex (:'a) - 1 /\ n = dimindex (:'a) ==>
    (word_replicate n ((h >< h) x :word1) :'a word) =
    if word_msb x then UINT_MAXw else 0w
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [extract_sign] >>
  `(1w:word1) ' 0 = T` by EVAL_TAC >>
  Cases_on `word_msb x` >>
  fs [word_replicate_def, CART_EQ, FCP_BETA, index_one, word_0,
      word_T, WORD_NEG_1_T]
QED

Theorem word_asr_bv_limit:
  !x amt:'a word h n.
    dimindex (:'a) <= w2n amt /\ h = dimindex (:'a) - 1 /\
    n = dimindex (:'a) ==>
    x >>~ amt = word_replicate n ((h >< h) x :word1)
Proof
  simp [word_asr_bv_def, ASR_LIMIT, word_replicate_sign]
QED

Theorem word_lo_all_ones:
  !x:'a word n. n = dimword (:'a) - 1 ==>
    (x <+ n2w n <=> x <> n2w n)
Proof
  rpt strip_tac >>
  `(n2w n :'a word) = -1w` by simp [WORD_NEG_1, word_T_def, UINT_MAX_def] >>
  simp [WORD_LO_word_T]
QED

Theorem word_extract_complement:
  !x:'a word h l.
    h < dimindex (:'a) /\ dimindex (:'b) = h + 1 - l ==>
    (((h >< l) (~x) :'b word) = ~((h >< l) x))
Proof
  rpt strip_tac >> simp [CART_EQ] >> rpt strip_tac >>
  `i + l <= h /\ i + l < dimindex (:'a)` by decide_tac >>
  fs [word_extract_def, word_bits_def, word_1comp_def, FCP_BETA, w2w] >>
  fs [DECIDE ``0 < (d:num) ==> (j <= d - 1 <=> j < d)``, DIMINDEX_GT_0]
QED

Theorem word_extract_concat_high:
  !x:'a word. !y:'b word. !h l k m.
    FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
    dimindex (:'c) = dimindex (:'a) + dimindex (:'b) /\
    dimindex (:'b) <= l /\ h < dimindex (:'c) /\
    dimindex (:'d) = h + 1 - l /\
    k = h - dimindex (:'b) /\ m = l - dimindex (:'b) ==>
    (((h >< l) ((x @@ y) :'c word)) :'d word) = (k >< m) x
Proof
  rpt strip_tac >>
  `dimindex (:'a + 'b) = dimindex (:'c)` by simp [index_sum] >>
  simp [CART_EQ] >> rpt strip_tac >>
  `i + l <= h /\ i + l < dimindex (:'c) /\
    dimindex (:'b) <= i + l /\ i + m < dimindex (:'a) /\ i + m <= k /\
    i + l - dimindex (:'b) = i + m` by decide_tac >>
  fs [word_extract_def, word_bits_def, word_concat_def, FCP_BETA, w2w,
      word_join_index, NOT_LESS,
      DECIDE ``0 < (d:num) ==> (j <= d - 1 <=> j < d)``, DIMINDEX_GT_0]
QED

Theorem word_extract_whole:
  !h x:'a word. dimindex (:'a) - 1 <= h ==> ((h >< 0) x = x)
Proof
  simp [EXTRACT_ALL_BITS]
QED

Theorem word_extract_concat_low:
  !x:'a word. !y:'b word. !h l.
    FINITE (UNIV:'a set) /\ FINITE (UNIV:'b set) /\
    dimindex (:'c) = dimindex (:'a) + dimindex (:'b) /\
    h < dimindex (:'b) /\ dimindex (:'d) = h + 1 - l ==>
    (((h >< l) ((x @@ y) :'c word)) :'d word) = (h >< l) y
Proof
  rpt strip_tac >>
  `dimindex (:'a + 'b) = dimindex (:'c)` by simp [index_sum] >>
  simp [CART_EQ] >> rpt strip_tac >>
  `i + l <= h /\ i + l < dimindex (:'c) /\
    i + l < dimindex (:'b)` by decide_tac >>
  fs [word_extract_def, word_bits_def, word_concat_def, FCP_BETA, w2w,
      word_join_index,
      DECIDE ``0 < (d:num) ==> (j <= d - 1 <=> j < d)``, DIMINDEX_GT_0]
QED

Theorem word_lsl_bv_concat:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'b) - 1 /\ k = dimindex (:'c) /\
    k < dimword (:'a) ==>
    word_lsl_bv x (n2w k) = ((h >< 0) x :'b word) @@ (0w:'c word)
Proof
  rpt strip_tac >> simp [word_lsl_bv_def, w2n_n2w, LESS_MOD] >>
  irule lsl_concat_width >> simp []
QED

Theorem word_lsr_bv_concat:
  !x:'a word h k.
    FINITE (UNIV:'b set) /\ FINITE (UNIV:'c set) /\
    dimindex (:'a) = dimindex (:'b) + dimindex (:'c) /\
    h = dimindex (:'a) - 1 /\ k = dimindex (:'b) /\
    k < dimword (:'a) ==>
    word_lsr_bv x (n2w k) = (0w:'b word) @@ ((h >< k) x :'c word)
Proof
  rpt strip_tac >> simp [word_lsr_bv_def, w2n_n2w, LESS_MOD] >>
  irule lsr_concat_width >> simp []
QED

Theorem xor_false_right:
  !p. xor p F = p
Proof
  simp [xor_def]
QED

Theorem xor_true_right:
  !p. xor p T = ~p
Proof
  simp [xor_def]
QED

Theorem xor_symmetric:
  !p q. xor p q = xor q p
Proof
  Cases >> Cases >> simp [xor_def]
QED

Theorem int_not_geq:
  !x y:int. (~(x >= y) = (y >= x + 1))
Proof
  intLib.ARITH_TAC
QED

Theorem int_geq_difference:
  !x y:int. (x >= y) = (x - y >= 0)
Proof
  intLib.ARITH_TAC
QED

Theorem int_max_cond_right:
  !x y:int. (if x >= y then x else y) >= y
Proof
  rpt gen_tac >> COND_CASES_TAC >> intLib.ARITH_TAC
QED

Theorem word_laws =
  LIST_CONJ (map (CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE [LET_THM])
   [bv_mult_slt_mult_1, bv_mult_slt_mult_2,
    bv_mult_pow2_1, bv_mult_pow2_2, bv_mult_pow2_2b,
    bv_extract_mult_leading_bit,
    bv_sdiv_eliminate, bv_smod_eliminate, bv_srem_eliminate,
    bv_udiv_pow2_not_one, bv_udiv_zero, bv_udiv_one,
    bv_urem_pow2_not_one, bv_urem_one, bv_urem_self, bv_ugt_urem,
    uf_bv2nat_int2bv, uf_bv2nat_int2bv_extend, uf_bv2nat_int2bv_extract,
    uf_int2bv_bv2nat, uf_bv2nat_geq_elim, uf_int2bv_bvult_equiv,
    uf_int2bv_bvule_equiv, uf_sbv_to_int_elim,
    word_div_pow2_not_one, word_div_1, word_quot_eliminate,
    word_smod_eliminate, word_lo_add_one] @ CONJUNCTS bitwise_concat @
   [concat_adjacent_extracts, word_concat_assoc, WORD_EXTRACT_COMP_THM,
    word_uadd_carry, word_uadd_carry_unsigned_order,
    word_usub_borrow, word_signed_sub_overflow, concat_zero_w2w,
    word_all_ones_literal, word_concat_signed_min,
    word_asr_bv_limit, word_lo_all_ones, word_extract_complement,
    word_extract_concat_high, WORD_XNOR_NOT_XOR] @
   CONJUNCTS word_bitwise_cancellation @
   CONJUNCTS (SPEC_ALL WORD_XOR_CLAUSES) @ CONJUNCTS (SPEC_ALL WORD_NOT_XOR) @
   CONJUNCTS sign_extend_compare_laws @
   CONJUNCTS (SPEC_ALL word_zero_bv_shifts))
