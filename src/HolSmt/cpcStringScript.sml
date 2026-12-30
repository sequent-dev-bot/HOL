(* Copyright (c) 2026 The HOL4 contributors. *)

Theory cpcString
Ancestors
  cpcCore HolSmt smtstring
Libs
  intLib

open listTheory rich_listTheory integerTheory arithmeticTheory

Definition cpc_seq_deq_diff_def:
  cpc_seq_deq_diff (s : 'a list) t =
    &(LEAST i. LENGTH s <= i \/ LENGTH t <= i \/ EL i s <> EL i t) : int
End

Definition cpc_str_deq_diff_def:
  cpc_str_deq_diff s t =
    cpc_seq_deq_diff (smtstr_rep s) (smtstr_rep t)
End

Definition cpc_seq_witness_length_def:
  cpc_seq_witness_length (n : int) (id : int) : 'a list =
    REPLICATE (Num n) ARB
End

Definition cpc_str_witness_length_def:
  cpc_str_witness_length (n : int) (id : int) =
    SmtStr (REPLICATE (Num n) 0)
End

Theorem seq_witness_length:
  !n id. 0 <= n ==> (&(LENGTH (cpc_seq_witness_length n id)) : int) = n
Proof
  simp [cpc_seq_witness_length_def, INT_OF_NUM]
QED

Theorem str_witness_length:
  !n id. 0 <= n ==> smtstr_len (cpc_str_witness_length n id) = n
Proof
  simp [cpc_str_witness_length_def, smtstr_len_def, smtstr_rep_def,
        EVERY_REPLICATE, INT_OF_NUM]
QED

Theorem seq_length_non_empty:
  (s : 'a list) <> [] ==> (&(LENGTH s) : int) <> 0
Proof
  simp []
QED

Theorem str_length_non_empty:
  s <> SmtStr [] ==> smtstr_len s <> 0
Proof
  metis_tac [smtstr_len_def, seq_length_non_empty, smtstr_rep_eq_nil]
QED

Theorem seq_unit_inj:
  [a] = [b] ==> a = b
Proof
  simp []
QED

Theorem list_code_inj[local]:
  let code = \s. case s of [c] => (&c : int) | _ => -1 in
    code t = -1 \/ code t <> code s \/ t = s
Proof
  simp [] >>
  Cases_on `t` >> simp [] >>
  Cases_on `t'` >> simp [] >>
  Cases_on `s` >> simp [] >>
  Cases_on `t` >> simp []
QED

Theorem str_code_inj:
  !t s. smtstr_to_code t = -1 \/
     smtstr_to_code t <> smtstr_to_code s \/ t = s
Proof
  rpt gen_tac >>
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_to_code_def, Excl "smtstr_rep_11"] >>
  metis_tac [SIMP_RULE (srw_ss()) [] list_code_inj]
QED

Theorem seq_deq_diff_index[local]:
  (s : 'a list) <> t /\ LENGTH s = LENGTH t ==>
    Num (cpc_seq_deq_diff s t) < LENGTH s /\
    EL (Num (cpc_seq_deq_diff s t)) s <>
    EL (Num (cpc_seq_deq_diff s t)) t
Proof
  strip_tac >>
  `?i. i < LENGTH s /\ EL i s <> EL i t`
    by metis_tac [LIST_EQ_REWRITE] >>
  mp_tac (BETA_RULE (Q.SPEC `i` (Q.INST
    [`P` |-> `\j. LENGTH (s : 'a list) <= j \/ LENGTH t <= j \/
                         EL j s <> EL j t`] WhileTheory.FULL_LEAST_INTRO))) >>
  simp [cpc_seq_deq_diff_def] >> strip_tac >>
  metis_tac [LESS_LESS_EQ_TRANS, NOT_LESS_EQUAL]
QED

Theorem seq_deq_diff_nonneg[local]:
  0 <= cpc_seq_deq_diff s t
Proof
  simp [cpc_seq_deq_diff_def]
QED

Theorem seq_ext:
  (s : 'a list) <> t ==>
    let k = cpc_seq_deq_diff s t in
      (&(LENGTH s) : int) <> &(LENGTH t) \/
      (smt_seq_nth s k <> smt_seq_nth t k /\
       0 <= k /\ k < &(LENGTH s))
Proof
  Cases_on `LENGTH (s : 'a list) = LENGTH t` >> simp [] >>
  strip_tac >>
  drule_all seq_deq_diff_index >> strip_tac >>
  `cpc_seq_deq_diff s t < &(LENGTH s)` by
    (qpat_x_assum `Num _ < _` mp_tac >>
     simp [cpc_seq_deq_diff_def]) >>
  gs [smt_seq_nth_def, seq_deq_diff_nonneg]
QED

Theorem str_ext:
  s <> t ==>
    let k = cpc_str_deq_diff s t in
      smtstr_len s <> smtstr_len t \/
      (smtstr_substr s k 1 <> smtstr_substr t k 1 /\
       0 <= k /\ k < smtstr_len s)
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [cpc_str_deq_diff_def, smtstr_len_def, Excl "smtstr_rep_11"] >>
  Cases_on `LENGTH (smtstr_rep s) = LENGTH (smtstr_rep t)` >>
  simp [Excl "smtstr_rep_11"] >>
  strip_tac >>
  drule_all seq_deq_diff_index >> strip_tac >>
  qabbrev_tac `k = cpc_seq_deq_diff (smtstr_rep s) (smtstr_rep t)` >>
  `0 <= k` by simp [Abbr `k`, seq_deq_diff_nonneg] >>
  `k < &(LENGTH (smtstr_rep s))` by
    (qpat_x_assum `Num _ < _` mp_tac >>
     simp [Abbr `k`, cpc_seq_deq_diff_def]) >>
  `smtstr_rep (smtstr_substr s k 1) = [EL (Num k) (smtstr_rep s)]`
    by simp [smtstr_rep_substr_positive] >>
  `smtstr_rep (smtstr_substr t k 1) = [EL (Num k) (smtstr_rep t)]`
    by gs [smtstr_rep_substr_positive] >>
  gs [Excl "smtstr_rep_11"]
QED

Theorem rep_extract[local]:
  smtstr_rep (smtstr_substr s i n) = smt_seq_extract (smtstr_rep s) i n
Proof
  simp [smtstr_rep_substr, smt_seq_extract_def]
QED

Theorem seq_extract_cut[local]:
  !n (s : 'a list). 0 <= n /\ n <= (&(LENGTH s) : int) ==>
    smt_seq_extract s 0 n = TAKE (Num n) s /\
    smt_seq_extract s n (&(LENGTH s) - n) = DROP (Num n) s
Proof
  rpt strip_tac >>
  `&(Num n) = n` by simp [INT_OF_NUM] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
  simp [smt_seq_extract_def, INT_SUB] >>
  rw [] >>
  gs [DROP_EQ_NIL, TAKE_LENGTH_TOO_LONG, LENGTH_DROP] >>
  intLib.ARITH_TAC
QED

Theorem seq_decompose:
  0 <= n /\ (&(LENGTH (s : 'a list)) : int) >= n ==>
    let p = smt_seq_extract s 0 n in
    let q = smt_seq_extract s n (&(LENGTH s) - n) in
      s = p ++ q /\ (&(LENGTH p) : int) = n
Proof
  simp [int_ge] >> strip_tac >>
  drule_all seq_extract_cut >>
  `&(Num n) = n` by simp [INT_OF_NUM] >>
  `Num n <= LENGTH s` by intLib.ARITH_TAC >>
  simp []
QED

Theorem seq_decompose_rev:
  0 <= n /\ (&(LENGTH (s : 'a list)) : int) >= n ==>
    let m = &(LENGTH s) - n in
    let p = smt_seq_extract s 0 m in
    let q = smt_seq_extract s m n in
      s = p ++ q /\ (&(LENGTH q) : int) = n
Proof
  simp [int_ge] >> strip_tac >>
  qabbrev_tac `m = &(LENGTH s) - n` >>
  `0 <= m /\ m <= &(LENGTH s) /\ &(LENGTH s) - m = n`
    by (simp [Abbr `m`] >> intLib.ARITH_TAC) >>
  drule_all seq_extract_cut >> simp [] >> strip_tac >>
  `&(Num n) = n /\ &(Num m) = m` by simp [INT_OF_NUM] >>
  `LENGTH s - Num m = Num n` by intLib.ARITH_TAC >>
  simp [LENGTH_DROP]
QED

Theorem str_decompose:
  0 <= n /\ smtstr_len s >= n ==>
    let p = smtstr_substr s 0 n in
    let q = smtstr_substr s n (smtstr_len s - n) in
      s = smtstr_concat p q /\ smtstr_len p = n
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract] >>
  metis_tac [SIMP_RULE bool_ss [LET_THM] seq_decompose]
QED

Theorem str_decompose_rev:
  0 <= n /\ smtstr_len s >= n ==>
    let m = smtstr_len s - n in
    let p = smtstr_substr s 0 m in
    let q = smtstr_substr s m n in
      s = smtstr_concat p q /\ smtstr_len q = n
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract] >>
  metis_tac [SIMP_RULE bool_ss [LET_THM] seq_decompose_rev]
QED

Theorem seq_prefix_cut[local]:
  (t : 'a list) ++ tx = s ++ sx /\ LENGTH s <= LENGTH t ==>
    t = s ++ DROP (LENGTH s) t
Proof
  strip_tac >>
  `TAKE (LENGTH s) (t ++ tx) = TAKE (LENGTH s) t`
    by simp [listTheory.TAKE_APPEND1] >>
  `TAKE (LENGTH s) (s ++ sx) = s` by simp [TAKE_LENGTH_APPEND] >>
  metis_tac [TAKE_DROP]
QED

Theorem seq_suffix_cut[local]:
  tx ++ (t : 'a list) = sx ++ s /\ LENGTH s <= LENGTH t ==>
    t = TAKE (LENGTH t - LENGTH s) t ++ s
Proof
  strip_tac >>
  `REVERSE t ++ REVERSE tx = REVERSE s ++ REVERSE sx`
    by metis_tac [REVERSE_APPEND] >>
  `REVERSE t = REVERSE s ++ DROP (LENGTH s) (REVERSE t)`
    by metis_tac [seq_prefix_cut, LENGTH_REVERSE] >>
  pop_assum (mp_tac o AP_TERM ``REVERSE : 'a list -> 'a list``) >>
  simp [REVERSE_APPEND, DROP_REVERSE, BUTLASTN_TAKE_UNCOND] >>
  metis_tac [REVERSE_APPEND, REVERSE_REVERSE]
QED

Theorem seq_front_remainder[local]:
  LENGTH (s : 'a list) <= LENGTH (t : 'a list) ==>
    smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s)) =
    DROP (LENGTH s) t
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`&(LENGTH (s : 'a list))`,
                    `t : 'a list`] seq_extract_cut) >>
  simp [] >> metis_tac []
QED

Theorem seq_back_remainder[local]:
  LENGTH (s : 'a list) <= LENGTH (t : 'a list) ==>
    smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s)) =
    TAKE (LENGTH t - LENGTH s) t
Proof
  strip_tac >>
  `(&(LENGTH t) : int) - &(LENGTH s) = &(LENGTH t - LENGTH s)`
    by simp [INT_SUB] >>
  simp [] >>
  mp_tac (Q.SPECL [`&(LENGTH (t : 'a list) - LENGTH (s : 'a list))`,
                    `t : 'a list`] seq_extract_cut) >>
  simp [SUB_LESS_EQ]
QED

Theorem seq_prefix_remainder[local]:
  (t : 'a list) ++ tx = s ++ sx /\ LENGTH s < LENGTH t ==>
    let k = smt_seq_extract t (&(LENGTH s))
              (&(LENGTH t) - &(LENGTH s)) in
      t = s ++ k /\ k <> [] /\ (0 : int) < &(LENGTH k)
Proof
  simp [] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >>
  simp [seq_front_remainder, DROP_EQ_NIL] >>
  metis_tac [seq_prefix_cut]
QED

Theorem seq_suffix_remainder[local]:
  tx ++ (t : 'a list) = sx ++ s /\ LENGTH s < LENGTH t ==>
    let k = smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s)) in
      t = k ++ s /\ k <> [] /\ (0 : int) < &(LENGTH k)
Proof
  simp [] >> strip_tac >>
  `LENGTH s <= LENGTH t /\ 0 < LENGTH t - LENGTH s /\
   LENGTH t - LENGTH s <= LENGTH t` by decide_tac >>
  `LENGTH (TAKE (LENGTH t - LENGTH s) t) = LENGTH t - LENGTH s`
    by simp [] >>
  `0 < LENGTH (TAKE (LENGTH t - LENGTH s) t)` by simp [] >>
  `TAKE (LENGTH t - LENGTH s) t <> []` by
    metis_tac [LENGTH_EQ_0, NOT_ZERO] >>
  simp [seq_back_remainder] >>
  metis_tac [seq_suffix_cut]
QED

Theorem seq_cprop:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) >= &(LENGTH s) ==>
    t = s ++ (smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - (&(LENGTH s))))
Proof
  simp [int_ge] >> metis_tac [seq_prefix_cut, seq_front_remainder]
QED

Theorem seq_cprop_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) >= &(LENGTH s) ==>
    t = (smt_seq_extract t 0 (&(LENGTH t) - (&(LENGTH s)))) ++ s
Proof
  simp [int_ge] >> metis_tac [seq_suffix_cut, seq_back_remainder]
QED

Theorem singleton_length_bound[local]:
  0 <= (x : int) /\ x <> 0 /\ y = 1 ==> x >= y
Proof
  simp [int_ge] >> intLib.ARITH_TAC
QED

Theorem seq_csplit:
  (t : 'a list) ++ tx = s ++ sx /\
  (&(LENGTH t) : int) <> 0 /\ (&(LENGTH s) : int) = 1 ==>
    t = s ++ (smt_seq_extract t 1 (&(LENGTH t) - 1))
Proof
  metis_tac [INT_POS, singleton_length_bound, seq_cprop]
QED

Theorem seq_csplit_rev:
  tx ++ (t : 'a list) = sx ++ s /\
  (&(LENGTH t) : int) <> 0 /\ (&(LENGTH s) : int) = 1 ==>
    t = (smt_seq_extract t 0 (&(LENGTH t) - 1)) ++ s
Proof
  metis_tac [INT_POS, singleton_length_bound, seq_cprop_rev]
QED

Theorem str_csplit:
  smtstr_concat t tx = smtstr_concat s sx /\
  smtstr_len t <> 0 /\ smtstr_len s = 1 ==>
    t = smtstr_concat s (smtstr_substr t 1 (smtstr_len t - 1))
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_csplit]
QED

Theorem str_csplit_rev:
  smtstr_concat tx t = smtstr_concat sx s /\
  smtstr_len t <> 0 /\ smtstr_len s = 1 ==>
    t = smtstr_concat (smtstr_substr t 0 (smtstr_len t - 1)) s
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_csplit_rev]
QED

Theorem seq_split:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) <> &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s (&(LENGTH t)) (&(LENGTH s) - &(LENGTH t)) in
      (t = s ++ k \/ s = t ++ k) /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  Cases_on `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` >> simp []
  >- (`LENGTH (s : 'a list) < LENGTH (t : 'a list)` by decide_tac >>
      metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder])
  >> `LENGTH (t : 'a list) < LENGTH (s : 'a list)` by decide_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder]
QED

Theorem seq_split_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) <> &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s 0 (&(LENGTH s) - &(LENGTH t)) in
      (t = k ++ s \/ s = k ++ t) /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  Cases_on `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` >> simp []
  >- (`LENGTH (s : 'a list) < LENGTH (t : 'a list)` by decide_tac >>
      metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder])
  >> `LENGTH (t : 'a list) < LENGTH (s : 'a list)` by decide_tac >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder]
QED

Theorem rep_cond[local]:
  smtstr_rep (if b then s else t) =
    if b then smtstr_rep s else smtstr_rep t
Proof
  Cases_on `b` >> simp []
QED

Theorem str_split:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) <> smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s)
          else smtstr_substr s (smtstr_len t) (smtstr_len s - smtstr_len t) in
      (t = smtstr_concat s k \/ s = smtstr_concat t k) /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_split]
QED

Theorem str_split_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) <> smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t 0 (smtstr_len t - smtstr_len s)
          else smtstr_substr s 0 (smtstr_len s - smtstr_len t) in
      (t = smtstr_concat k s \/ s = smtstr_concat k t) /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_split_rev]
QED

Theorem seq_lprop:
  (t : 'a list) ++ tx = s ++ sx /\ (&(LENGTH t) : int) > &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t (&(LENGTH s)) (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s (&(LENGTH t)) (&(LENGTH s) - &(LENGTH t)) in
      t = s ++ k /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >> simp [] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_prefix_remainder]
QED

Theorem seq_lprop_rev:
  tx ++ (t : 'a list) = sx ++ s /\ (&(LENGTH t) : int) > &(LENGTH s) ==>
    let k = if (&(LENGTH t) : int) >= &(LENGTH s) then
            smt_seq_extract t 0 (&(LENGTH t) - &(LENGTH s))
          else smt_seq_extract s 0 (&(LENGTH s) - &(LENGTH t)) in
      t = k ++ s /\ k <> [] /\ (&(LENGTH k) : int) > 0
Proof
  simp [int_ge, int_gt] >> strip_tac >>
  `LENGTH (s : 'a list) <= LENGTH (t : 'a list)` by decide_tac >> simp [] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_suffix_remainder]
QED

Theorem str_lprop:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) > smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s)
          else smtstr_substr s (smtstr_len t) (smtstr_len s - smtstr_len t) in
      t = smtstr_concat s k /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_lprop]
QED

Theorem str_lprop_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) > smtstr_len s ==>
    let k = if smtstr_len t >= smtstr_len s then
            smtstr_substr t 0 (smtstr_len t - smtstr_len s)
          else smtstr_substr s 0 (smtstr_len s - smtstr_len t) in
      t = smtstr_concat k s /\
      k <> SmtStr [] /\ smtstr_len k > 0
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_cond, rep_extract, smtstr_rep_def, int_gt] >>
  metis_tac [SIMP_RULE (srw_ss()) [int_gt] seq_lprop_rev]
QED

Theorem str_cprop:
  smtstr_concat t tx = smtstr_concat s sx /\ (smtstr_len t) >= smtstr_len s ==>
    t = smtstr_concat s
      (smtstr_substr t (smtstr_len s) (smtstr_len t - smtstr_len s))
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_cprop]
QED

Theorem str_cprop_rev:
  smtstr_concat tx t = smtstr_concat sx s /\ (smtstr_len t) >= smtstr_len s ==>
    t = smtstr_concat (smtstr_substr t 0 (smtstr_len t - (smtstr_len s))) s
Proof
  ONCE_REWRITE_TAC [GSYM smtstr_rep_11] >>
  simp [smtstr_len_def, Excl "smtstr_rep_11", smtstr_rep_concat,
        rep_extract, smtstr_rep_def] >>
  metis_tac [SIMP_RULE (srw_ss()) [] seq_cprop_rev]
QED

Definition cpc_re_length_def:
  (cpc_re_length reglan_none = NONE) /\
  (cpc_re_length reglan_all = NONE) /\
  (cpc_re_length reglan_allchar = SOME 1) /\
  (cpc_re_length (reglan_to_re s) = SOME (LENGTH (smtstr_rep s))) /\
  (cpc_re_length (reglan_range lo hi) = SOME 1) /\
  (cpc_re_length (reglan_concat r s) =
    case (cpc_re_length r, cpc_re_length s) of
      (SOME m, SOME n) => SOME (m + n)
    | _ => NONE) /\
  (cpc_re_length (reglan_union r s) =
    if r = reglan_none then cpc_re_length s
    else if s = reglan_none then cpc_re_length r
    else if cpc_re_length r = cpc_re_length s then cpc_re_length r
    else NONE) /\
  (cpc_re_length (reglan_inter r s) =
    case (cpc_re_length r, cpc_re_length s) of
      (SOME m, SOME n) => if m = n then SOME m else NONE
    | (SOME m, NONE) => SOME m
    | (NONE, SOME n) => SOME n
    | _ => NONE) /\
  (cpc_re_length (reglan_diff r s) = cpc_re_length r) /\
  (cpc_re_length (reglan_comp r) = NONE) /\
  (cpc_re_length (reglan_star r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_plus r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_opt r) =
    if cpc_re_length r = SOME 0 then SOME 0 else NONE) /\
  (cpc_re_length (reglan_power r n) =
    if n = 0 then SOME 0 else OPTION_MAP ($* n) (cpc_re_length r)) /\
  (cpc_re_length (reglan_loop r lo hi) =
    if lo <> hi then NONE
    else if hi = 0 then SOME 0
    else OPTION_MAP ($* hi) (cpc_re_length r))
End

Theorem length_flat_fixed[local]:
  !ws. EVERY (\w. LENGTH w = n) ws ==>
       LENGTH (FLAT ws) = LENGTH ws * n
Proof
  Induct >> simp [MULT, MULT_SUC, ADD_COMM]
QED

Theorem repeat_fixed_length[local]:
  (!w. p w ==> LENGTH w = n) /\ reglan_repeat p k u ==>
  LENGTH u = k * n
Proof
  rw [reglan_repeat_def] >>
  irule length_flat_fixed >>
  fs [EVERY_MEM]
QED

Theorem star_zero_length[local]:
  (!w. p w ==> LENGTH w = 0) /\ reglan_kstar p u ==> LENGTH u = 0
Proof
  rw [reglan_kstar_def] >>
  Cases_on `ss` >> fs [] >>
  metis_tac [LENGTH_EQ_0]
QED

Theorem cpc_re_length_sound:
  !r n u. cpc_re_length r = SOME n /\ re_lang r u ==> LENGTH u = n
Proof
  Induct >>
  simp [cpc_re_length_def, re_lang_def, reglan_dot_def,
        reglan_loop_lang_bounds] >>
  rpt strip_tac >>
  TRY (BasicProvers.every_case_tac >> gvs [re_lang_def]) >>
  TRY (imp_res_tac star_zero_length >> gvs [LENGTH_EQ_0]) >>
  TRY (gvs [reglan_repeat_zero]) >>
  TRY (imp_res_tac repeat_fixed_length >> simp []) >>
  `j = n` by decide_tac >> fs []
QED

Theorem cpc_re_length_membership:
  cpc_re_length r = SOME n ==>
  smt_in_re s r ==> smtstr_len s = &n
Proof
  simp [smt_in_re_rep, smtstr_len_def] >>
  metis_tac [cpc_re_length_sound]
QED

Theorem cpc_re_inter:
  smt_in_re s r ==> smt_in_re s t ==> smt_in_re s (reglan_inter r t)
Proof
  simp [smt_in_re_rep, re_lang_def]
QED

Theorem cpc_re_concat:
  smt_in_re x r ==> smt_in_re y t ==>
  smt_in_re (smtstr_concat x y) (reglan_concat r t)
Proof
  simp [smt_in_re_concat] >>
  metis_tac []
QED

Theorem cpc_re_concat_empty:
  smt_in_re (SmtStr []) (reglan_to_re (SmtStr []))
Proof
  simp [smt_in_re_to_re]
QED

Theorem smtstr_len_substr_input_bound[local]:
  smtstr_len (smtstr_substr s i n) <= smtstr_len s
Proof
  rw [smtstr_len_substr, smtstr_len_def, MIN_DEF] >>
  simp []
QED

Theorem cpc_re_unfold_neg_concat:
  ~smt_in_re s (reglan_concat r t) ==>
  !i. i < 0 \/ smtstr_len s < i \/
      ~smt_in_re (smtstr_substr s 0 i) r \/
      ~smt_in_re (smtstr_substr s i (smtstr_len s - i)) t
Proof
  strip_tac >> gen_tac >> CCONTR_TAC >>
  fs [] >>
  `0 <= i /\ smtstr_len s >= i` by (fs [int_ge] >> intLib.ARITH_TAC) >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem cpc_re_star_empty[local]:
  smt_in_re (SmtStr []) (reglan_star r)
Proof
  simp [smt_in_re_rep, re_lang_def, smtstr_rep_def, reglan_kstar_def] >>
  qexists_tac `[]` >> simp []
QED

Theorem cpc_re_star_cons[local]:
  smt_in_re a r /\ smt_in_re b (reglan_star r) ==>
  smt_in_re (smtstr_concat a b) (reglan_star r)
Proof
  simp [smt_in_re_rep, re_lang_def, smtstr_rep_concat, reglan_kstar_relaxed] >>
  rw [] >> qexists_tac `smtstr_rep a :: ss` >> simp []
QED

Theorem cpc_re_unfold_neg_star:
  ~smt_in_re s (reglan_star r) ==>
  s <> SmtStr [] /\
  !i. i <= 0 \/ smtstr_len s < i \/
      ~smt_in_re (smtstr_substr s 0 i) r \/
      ~smt_in_re (smtstr_substr s i (smtstr_len s - i)) (reglan_star r)
Proof
  strip_tac >> conj_tac
  >- metis_tac [cpc_re_star_empty] >>
  gen_tac >> CCONTR_TAC >> fs [] >>
  `0 <= i /\ smtstr_len s >= i` by (fs [int_ge] >> intLib.ARITH_TAC) >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_star_cons]
QED

Theorem cpc_re_unfold_neg_fixed:
  cpc_re_length r = SOME n ==>
  ~smt_in_re s (reglan_concat r t) ==>
  ~smt_in_re (smtstr_substr s 0 (&n)) r \/
  ~smt_in_re (smtstr_substr s (&n) (smtstr_len s - &n)) t
Proof
  strip_tac >> strip_tac >>
  CCONTR_TAC >> fs [] >>
  `smtstr_len (smtstr_substr s 0 (&n)) = &n` by
    metis_tac [cpc_re_length_membership] >>
  `&n <= smtstr_len s` by
    metis_tac [smtstr_len_substr_input_bound] >>
  `0 <= (&n : int) /\ smtstr_len s >= &n` by simp [int_ge] >>
  drule_all str_decompose >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem cpc_re_unfold_neg_fixed_rev:
  cpc_re_length r = SOME n ==>
  ~smt_in_re s (reglan_concat t r) ==>
  ~smt_in_re (smtstr_substr s (smtstr_len s - &n) (&n)) r \/
  ~smt_in_re (smtstr_substr s 0 (smtstr_len s - &n)) t
Proof
  strip_tac >> strip_tac >>
  CCONTR_TAC >> fs [] >>
  `smtstr_len (smtstr_substr s (smtstr_len s - &n) (&n)) = &n` by
    metis_tac [cpc_re_length_membership] >>
  `&n <= smtstr_len s` by
    metis_tac [smtstr_len_substr_input_bound] >>
  `0 <= (&n : int) /\ smtstr_len s >= &n` by simp [int_ge] >>
  drule_all str_decompose_rev >> simp [] >>
  metis_tac [cpc_re_concat]
QED

Theorem kstar_as_repeat[local]:
  reglan_kstar p u <=> ?k. reglan_repeat p k u
Proof
  simp [reglan_kstar_relaxed, reglan_repeat_def] >>
  metis_tac []
QED

Theorem star_singletons[local]:
  (!w. p w <=> ?c. q c /\ w = [c]) ==>
  (reglan_kstar p u <=> EVERY q u)
Proof
  strip_tac >>
  `p = (\w. ?c. q c /\ w = [c])` by simp [FUN_EQ_THM] >>
  simp [kstar_as_repeat, reglan_repeat_singletons]
QED

Theorem cpc_re_star_chars[local]:
  cpc_re_length r = SOME 1 ==>
  !u. re_lang (reglan_star r) u <=> EVERY (\c. re_lang r [c]) u
Proof
  strip_tac >> gen_tac >>
  PURE_REWRITE_TAC [re_lang_def] >>
  irule star_singletons >>
  simp [] >> metis_tac [cpc_re_length_sound, LENGTH_EQ_1]
QED

Theorem cpc_re_concat_star_char:
  cpc_re_length r = SOME 1 ==>
  (smt_in_re (smtstr_concat a b) (reglan_star r) <=>
   smt_in_re a (reglan_star r) /\ smt_in_re b (reglan_star r))
Proof
  simp [smt_in_re_rep, smtstr_rep_concat, cpc_re_star_chars]
QED

Definition cpc_sigma_size_def:
  cpc_sigma_size reglan_allchar = SOME (T, 1 : num) /\
  cpc_sigma_size (reglan_star r) =
    (if r = reglan_allchar then SOME (F, 0) else NONE) /\
  cpc_sigma_size (reglan_concat r s) =
    (case (cpc_sigma_size r, cpc_sigma_size s) of
       (SOME (a, m), SOME (b, n)) => SOME (a /\ b, m + n)
     | _ => NONE) /\
  cpc_sigma_size _ = NONE
End

Definition cpc_sigma_word_def:
  cpc_sigma_word exact n (u : num list) <=>
    (if exact then LENGTH u = n else n <= LENGTH u) /\
    EVERY (\c. c <= 196607) u
End

Theorem cpc_sigma_concat[local]:
  reglan_dot (cpc_sigma_word a m) (cpc_sigma_word b n) u <=>
  cpc_sigma_word (a /\ b) (m + n) u
Proof
  simp [reglan_dot_def, cpc_sigma_word_def] >> eq_tac
  >- (strip_tac >> Cases_on `a` >> Cases_on `b` >> fs []) >>
  strip_tac >>
  qabbrev_tac `k = if b then LENGTH u - n else m` >>
  `m <= k /\ k <= LENGTH u` by
    (Cases_on `a` >> Cases_on `b` >> fs [Abbr `k`]) >>
  qexistsl [`TAKE k u`, `DROP k u`] >>
  simp [EVERY_TAKE, EVERY_DROP, LENGTH_DROP, TAKE_DROP] >>
  Cases_on `a` >> Cases_on `b` >> fs [Abbr `k`]
QED

Theorem sigma_allchar[local]:
  cpc_sigma_word T 1 = re_lang reglan_allchar
Proof
  PURE_REWRITE_TAC [FUN_EQ_THM, re_lang_def, cpc_sigma_word_def] >>
  gen_tac >> simp [LENGTH_EQ_1] >> rw [EQ_IMP_THM] >> fs []
QED

Theorem sigma_concat_language[local]:
  re_lang r = cpc_sigma_word a m /\ re_lang s = cpc_sigma_word b n ==>
  re_lang (reglan_concat r s) = cpc_sigma_word (a /\ b) (m + n)
Proof
  strip_tac >>
  PURE_REWRITE_TAC [FUN_EQ_THM, re_lang_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  asm_rewrite_tac [cpc_sigma_concat]
QED

Theorem cpc_sigma_size_sound[local]:
  !r exact n. cpc_sigma_size r = SOME (exact, n) ==>
  re_lang r = cpc_sigma_word exact n
Proof
  Induct >> simp [cpc_sigma_size_def] >> rpt strip_tac
  >- ACCEPT_TAC sigma_allchar
  >- (Cases_on `cpc_sigma_size r` >> fs [] >>
      rename1 `cpc_sigma_size r = SOME first` >> PairCases_on `first` >>
      Cases_on `cpc_sigma_size r'` >> fs [] >>
      rename1 `cpc_sigma_size r' = SOME second` >> PairCases_on `second` >>
      gvs [] >> irule sigma_concat_language >> simp []) >>
  simp [FUN_EQ_THM, re_lang_def, cpc_sigma_word_def, reglan_kstar_allchar]
QED

Theorem cpc_re_sigma:
  cpc_sigma_size r = SOME (exact, n) ==>
  (smt_in_re s r <=>
   if exact then smtstr_len s = &n else smtstr_len s >= &n)
Proof
  strip_tac >> drule cpc_sigma_size_sound >> strip_tac >>
  Cases_on `exact` >>
  simp [smt_in_re_rep, smtstr_len_def, cpc_sigma_word_def, int_ge]
QED

Theorem repeat_sigma[local]:
  !k. reglan_repeat (cpc_sigma_word T n) k = cpc_sigma_word T (k * n)
Proof
  Induct
  >- (simp [FUN_EQ_THM, reglan_repeat_zero, cpc_sigma_word_def,
            LENGTH_EQ_0] >> rw [EQ_IMP_THM] >> fs []) >>
  PURE_REWRITE_TAC [FUN_EQ_THM, reglan_repeat_suc] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  asm_rewrite_tac [cpc_sigma_concat, MULT, AND_CLAUSES] >>
  metis_tac [ADD_COMM]
QED

Theorem cpc_re_sigma_star:
  cpc_sigma_size r = SOME (T, n) ==> n <> 0 ==>
  (smt_in_re s (reglan_star r) <=>
   emod (smtstr_len s) (&n) = 0)
Proof
  strip_tac >> drule cpc_sigma_size_sound >> strip_tac >> strip_tac >>
  `0 < n` by simp [] >>
  asm_rewrite_tac [smt_in_re_rep, re_lang_def, ETA_AX,
                   kstar_as_repeat, repeat_sigma] >>
  simp [smtstr_len_def, cpc_sigma_word_def, EMOD_DEF,
        INT_MOD, MOD_EQ_0_DIVISOR]
QED

Theorem cpc_re_eq_elim:
  reglan_equiv r t <=> !s. smt_in_re s r <=> smt_in_re s t
Proof
  eq_tac >- metis_tac [smt_in_re_equiv] >>
  strip_tac >> simp [reglan_equiv_def] >> gen_tac >>
  Cases_on `EVERY (\c. c <= 196607) u`
  >- (first_x_assum (qspec_then `SmtStr u` mp_tac) >>
      simp [smt_in_re_rep, smtstr_rep_def]) >>
  metis_tac [re_lang_wf]
QED

Theorem cpc_re_inter_inclusion:
  (!u. re_lang r u ==> re_lang t u) ==>
  reglan_equiv (reglan_inter r (reglan_comp t)) reglan_none
Proof
  simp [reglan_equiv_def, re_lang_def] >> metis_tac []
QED

Theorem cpc_re_union_inclusion:
  (!u. re_lang t u ==> re_lang r u) ==>
  reglan_equiv (reglan_union r (reglan_comp t)) (reglan_star reglan_allchar)
Proof
  simp [reglan_equiv_def, re_lang_def, reglan_kstar_allchar] >>
  metis_tac [re_lang_wf]
QED
