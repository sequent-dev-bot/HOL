Theory cpcStringRewrite
Ancestors
  smtstring HolSmt
Libs
  intLib

Theorem shortest_re_aux_equiv[local]:
  reglan_equiv r q ==>
  !fuel s n. smtstr_shortest_re_aux r s n fuel =
             smtstr_shortest_re_aux q s n fuel
Proof
  strip_tac >>
  `!x. smt_in_re x r = smt_in_re x q` by metis_tac [smt_in_re_equiv_eq] >>
  Induct >> simp [smtstr_shortest_re_aux_def]
QED

Theorem shortest_re_equiv[local]:
  reglan_equiv r q ==>
  smtstr_shortest_re allow_empty r s = smtstr_shortest_re allow_empty q s
Proof
  strip_tac >> Cases_on `allow_empty` >> Cases_on `s` >>
  simp [smtstr_shortest_re_def] >> metis_tac [shortest_re_aux_equiv]
QED

Theorem find_re_aux_equiv[local]:
  reglan_equiv r q ==>
  !s n. smtstr_find_re_aux allow_empty r n s =
         smtstr_find_re_aux allow_empty q n s
Proof
  strip_tac >>
  `!s. smtstr_shortest_re allow_empty r s =
       smtstr_shortest_re allow_empty q s` by metis_tac [shortest_re_equiv] >>
  Induct >> simp [smtstr_find_re_aux_def]
QED

Theorem find_re_equiv[local]:
  reglan_equiv r q ==>
  smtstr_find_re allow_empty r s = smtstr_find_re allow_empty q s
Proof
  simp [smtstr_find_re_def] >> metis_tac [find_re_aux_equiv]
QED

Theorem replace_re_all_aux_equiv[local]:
  reglan_equiv r q ==>
  !fuel s u. smtstr_replace_re_all_aux fuel s r u =
             smtstr_replace_re_all_aux fuel s q u
Proof
  strip_tac >>
  `!s. smtstr_find_re F r s = smtstr_find_re F q s` by
    metis_tac [find_re_equiv] >>
  Induct >> simp [smtstr_replace_re_all_aux_def] >>
  rpt gen_tac >> CASE_TAC >> simp [] >> pairarg_tac >> simp []
QED

Theorem indexof_re_cong:
  s = t /\ reglan_equiv r q /\ n = m ==>
  smtstr_indexof_re s r n = smtstr_indexof_re t q m
Proof
  rw [smtstr_indexof_re_def] >>
  imp_res_tac find_re_equiv >> simp []
QED

Theorem replace_re_cong:
  s = t /\ reglan_equiv r q /\ u = v ==>
  smtstr_replace_re s r u = smtstr_replace_re t q v
Proof
  rw [smtstr_replace_re_def, smtstr_replace_re_raw_def] >>
  imp_res_tac find_re_equiv >> simp []
QED

Theorem replace_re_all_cong:
  s = t /\ reglan_equiv r q /\ u = v ==>
  smtstr_replace_re_all s r u = smtstr_replace_re_all t q v
Proof
  rw [smtstr_replace_re_all_def] >>
  metis_tac [replace_re_all_aux_equiv]
QED

Theorem str_indexof_re_none:
  smtstr_indexof_re s reglan_none n = -1
Proof
  simp [smtstr_indexof_re_none]
QED

Theorem str_indexof_re_emp_re:
  (smt_in_re (SmtStr []) r = T) /\
  ((smtstr_len s >= n) = T) /\ ((n >= -1) = T) ==>
  smtstr_indexof_re s r n = n
Proof
  simp [integerTheory.int_ge, smtstr_indexof_re_nullable]
QED

Theorem str_to_lower_concat:
  smtstr_to_lower (smtstr_concat (smtstr_concat s t) u) =
  smtstr_concat (smtstr_to_lower s) (smtstr_to_lower (smtstr_concat t u))
Proof
  REWRITE_TAC [smtstr_concat_assoc] >>
  CONV_TAC (LHS_CONV (REWR_CONV smtstr_to_lower_concat)) >> REFL_TAC
QED

Theorem str_to_upper_concat:
  smtstr_to_upper (smtstr_concat (smtstr_concat s t) u) =
  smtstr_concat (smtstr_to_upper s) (smtstr_to_upper (smtstr_concat t u))
Proof
  REWRITE_TAC [smtstr_concat_assoc] >>
  CONV_TAC (LHS_CONV (REWR_CONV smtstr_to_upper_concat)) >> REFL_TAC
QED

Theorem str_to_lower_upper:
  smtstr_to_lower (smtstr_to_upper s) = smtstr_to_lower s
Proof
  simp [smtstr_to_lower_upper]
QED

Theorem str_to_upper_lower:
  smtstr_to_upper (smtstr_to_lower s) = smtstr_to_upper s
Proof
  simp [smtstr_to_upper_lower]
QED

Theorem str_to_lower_len:
  smtstr_len (smtstr_to_lower s) = smtstr_len s
Proof
  simp [smtstr_len_to_lower]
QED

Theorem str_to_upper_len:
  smtstr_len (smtstr_to_upper s) = smtstr_len s
Proof
  simp [smtstr_len_to_upper]
QED

Theorem str_to_lower_from_int:
  smtstr_to_lower (smtstr_from_int n) = smtstr_from_int n
Proof
  simp [smtstr_to_lower_from_int]
QED

Theorem str_to_upper_from_int:
  smtstr_to_upper (smtstr_from_int n) = smtstr_from_int n
Proof
  simp [smtstr_to_upper_from_int]
QED

Theorem str_substr_combine1 =
  CONJ smt_seq_extract_combine_right smtstr_substr_combine_right

Theorem str_substr_combine2 =
  CONJ smt_seq_extract_combine_left smtstr_substr_combine_left

Theorem str_substr_combine3 =
  CONJ smt_seq_extract_combine_inner_bound smtstr_substr_combine_inner_bound

Theorem str_substr_combine4 =
  CONJ smt_seq_extract_combine_actual_bound smtstr_substr_combine_actual_bound

Theorem str_prefixof_elim =
  CONJ smt_seq_prefix_extract smtstr_prefixof_substr

Theorem str_suffixof_elim =
  CONJ smt_seq_suffix_extract smtstr_suffixof_substr

Theorem str_at_elim = CONJ smt_seq_at_extract smtstr_at_def

Theorem seq_len_rev:
  ((&LENGTH (REVERSE (x : 'a list)) : int) = &LENGTH x) /\
  smtstr_len (smtstr_rev s) = smtstr_len s
Proof
  simp [smtstr_len_rev]
QED

Theorem seq_rev_rev:
  REVERSE (REVERSE (x : 'a list)) = x /\ smtstr_rev (smtstr_rev s) = s
Proof
  simp [smtstr_rev_rev]
QED

Theorem seq_rev_concat:
  (REVERSE (x ++ y ++ z : 'a list) = REVERSE z ++ REVERSE (x ++ y)) /\
  smtstr_rev (smtstr_concat (smtstr_concat a b) c) =
    smtstr_concat (smtstr_rev c) (smtstr_rev (smtstr_concat a b))
Proof
  simp [listTheory.REVERSE_APPEND, listTheory.APPEND_ASSOC,
        smtstr_rev_concat]
QED

Theorem seq_len_unit:
  (&LENGTH [x : 'a] : int) = 1
Proof
  simp []
QED

Theorem seq_nth_unit = smt_seq_nth_unit

Theorem seq_rev_unit:
  REVERSE [x : 'a] = [x]
Proof
  simp []
QED

Theorem str_replace_self =
  CONJ smt_seq_replace_self
    smtstr_replace_self

Theorem str_replace_id =
  CONJ smt_seq_replace_id
    smtstr_replace_id

Theorem str_replace_no_contains =
  CONJ smt_seq_replace_absent
    smtstr_replace_absent

Theorem str_replace_prefix =
  CONJ smt_seq_replace_prefix
    smtstr_replace_prefix

Theorem str_replace_all_no_contains =
  CONJ smt_seq_replace_all_absent
    smtstr_replace_all_absent

Theorem str_replace_all_empty:
  (LENGTH (t : 'a list) = 0 ==> smt_seq_replace_all s t u = s) /\
  (smtstr_len y = 0 ==> smtstr_replace_all x y z = x)
Proof
  simp [smt_seq_replace_all_empty, smtstr_replace_all_empty]
QED

Theorem str_replace_all_id =
  CONJ smt_seq_replace_all_id
    smtstr_replace_all_id

Theorem str_replace_all_self:
  (LENGTH (s : 'a list) <> 0 ==> smt_seq_replace_all s s u = u) /\
  (smtstr_len x <> 0 ==> smtstr_replace_all x x y = y)
Proof
  simp [smt_seq_replace_all_self, smtstr_replace_all_self]
QED

Theorem str_replace_re_none = smtstr_replace_re_none

Theorem str_replace_re_all_none = smtstr_replace_re_all_none

Theorem str_replace_dual_ctn =
  CONJ smt_seq_replace_preserves_contains
    smtstr_replace_preserves_contains

Theorem str_replace_dual_ctn_false =
  CONJ smt_seq_replace_avoids_outer
    smtstr_replace_avoids_outer

Theorem str_replace_self_ctn_simp =
  CONJ smt_seq_replace_pattern_self_contains
    smtstr_replace_pattern_self_contains

Theorem str_replace_emp_ctn_src =
  CONJ smt_seq_replace_empty_source_contains
    smtstr_replace_empty_source_contains

Theorem str_contains_repl_char =
  CONJ smt_seq_replace_contains_len_one
    smtstr_replace_contains_len_one

Theorem str_contains_repl_self_tgt_char =
  CONJ smt_seq_replace_self_contains_len_one
    smtstr_replace_self_contains_len_one

Theorem str_contains_repl_self =
  CONJ smt_seq_replace_self_contains
    smtstr_replace_self_contains

Theorem str_contains_repl_tgt =
  CONJ smt_seq_replace_contains_replacement
    smtstr_replace_contains_replacement

Theorem str_repl_repl_len_id =
  CONJ smt_seq_replace_self_target
    smtstr_replace_self_target

Theorem str_repl_repl_src_tgt_no_ctn =
  CONJ smt_seq_replace_nested_source_target_absent
    smtstr_replace_nested_source_target_absent

Theorem str_repl_repl_tgt_self =
  CONJ smt_seq_replace_nested_target_self
    smtstr_replace_nested_target_self

Theorem str_repl_repl_tgt_no_ctn =
  CONJ smt_seq_replace_nested_target_absent
    smtstr_replace_nested_target_absent

Theorem str_repl_repl_src_self =
  CONJ smt_seq_replace_nested_source_self
    smtstr_replace_nested_source_self

Theorem str_repl_repl_src_inv_no_ctn1 =
  CONJ smt_seq_replace_nested_source_inverse_absent1
    smtstr_replace_nested_source_inverse_absent1

Theorem str_repl_repl_src_inv_no_ctn2 =
  CONJ smt_seq_replace_nested_source_inverse_absent2
    smtstr_replace_nested_source_inverse_absent2

Theorem str_repl_repl_src_inv_no_ctn3 =
  CONJ smt_seq_replace_nested_source_inverse_absent3
    smtstr_replace_nested_source_inverse_absent3

Theorem str_repl_repl_dual_self =
  CONJ smt_seq_replace_nested_dual_self
    smtstr_replace_nested_dual_self

Theorem str_repl_repl_dual_ite1 =
  CONJ smt_seq_replace_nested_dual_ite1
    smtstr_replace_nested_dual_ite1

Theorem str_repl_repl_dual_ite2 =
  CONJ smt_seq_replace_nested_dual_ite2
    smtstr_replace_nested_dual_ite2

Theorem str_repl_repl_lookahead_id_simp =
  CONJ smt_seq_replace_nested_lookahead_id_simp
    smtstr_replace_nested_lookahead_id_simp

Theorem str_substr_replace =
  CONJ smt_seq_extract_replace_len_one smtstr_substr_replace_len_one

Theorem str_replace_find_base:
  (0 <= smt_seq_indexof (s : 'a list) p 0 /\
    a = smt_seq_extract s 0 (smt_seq_indexof s p 0) /\
    b = smt_seq_extract s (smt_seq_indexof s p 0 + &LENGTH p) (&LENGTH s)
    ==> smt_seq_replace s p r = a ++ r ++ b) /\
  (0 <= smtstr_indexof x y 0 /\
    u = smtstr_substr x 0 (smtstr_indexof x y 0) /\
    v = smtstr_substr x (smtstr_indexof x y 0 + smtstr_len y) (smtstr_len x)
    ==> smtstr_replace x y w = smtstr_concat u (smtstr_concat w v))
Proof
  metis_tac [smt_seq_replace_find, listTheory.APPEND_ASSOC,
             smtstr_replace_find]
QED

Theorem str_replace_find_pre:
  (smt_seq_replace ((a ++ (p : 'a list)) ++ b) p r =
    smt_seq_replace (a ++ p) p r ++ b) /\
  (smtstr_replace (smtstr_concat (smtstr_concat c x) d) x y =
    smtstr_concat (smtstr_replace (smtstr_concat c x) x y) d)
Proof
  simp [smt_seq_replace_known_match_suffix] >>
  irule smtstr_replace_concat_after_match >>
  metis_tac [smtstr_contains_concat, smtstr_contains_refl]
QED

Theorem str_replace_one_pre:
  (LENGTH (p : 'a list) = 1 ==>
    smt_seq_replace ((a ++ x ++ b) ++ x) p r =
    smt_seq_replace (a ++ x ++ b) p r ++ x) /\
  (smtstr_len y = 1 ==>
    smtstr_replace
      (smtstr_concat (smtstr_concat c (smtstr_concat z d)) z) y w =
    smtstr_concat (smtstr_replace (smtstr_concat c (smtstr_concat z d)) y w) z)
Proof
  simp [smt_seq_replace_repeated_segment_suffix] >>
  metis_tac [smtstr_replace_concat_contained_suffix,
             smtstr_contains_concat, smtstr_contains_refl]
QED

Theorem str_eq_repl_self_emp =
  CONJ smt_seq_replace_self_empty_eq
    smtstr_replace_self_empty_eq

Theorem str_eq_repl_self_src =
  CONJ smt_seq_replace_self_source_eq
    smtstr_replace_self_source_eq

Theorem str_eq_repl_no_change =
  CONJ smt_seq_replace_no_change_eq
    smtstr_replace_no_change_eq

Theorem str_eq_repl_tgt_eq_len =
  CONJ smt_seq_replace_target_equal_length_eq
    smtstr_replace_target_equal_length_eq

Theorem str_eq_repl_len_one_emp_prefix =
  CONJ smt_seq_replace_empty_result_len_one
    smtstr_replace_empty_result_len_one

Theorem str_eq_repl_emp_tgt_nemp =
  CONJ smt_seq_replace_empty_result_nonempty
    smtstr_replace_empty_result_nonempty

Theorem str_eq_repl_nemp_src_emp =
  CONJ smt_seq_replace_empty_source_nonempty
    smtstr_replace_empty_source_nonempty

Theorem str_indexof_self =
  CONJ smt_seq_indexof_self
    smtstr_indexof_self

Theorem str_indexof_no_contains =
  CONJ smt_seq_indexof_no_contains
    smtstr_indexof_no_contains

Theorem str_indexof_oob:
  ((&LENGTH (s : 'a list) : int) < n ==> smt_seq_indexof s t n = -1) /\
  (smtstr_len x < m ==> smtstr_indexof x y m = -1)
Proof
  simp [smtstr_indexof_oob] >>
  rw [smt_seq_indexof_def] >> intLib.ARITH_TAC
QED

Theorem str_indexof_oob2:
  (n < 0 ==> smt_seq_indexof (s : 'a list) t n = -1) /\
  (m < 0 ==> smtstr_indexof x y m = -1)
Proof
  simp [smtstr_indexof_negative_start, smt_seq_indexof_def]
QED

Theorem str_indexof_find_emp:
  (LENGTH (p : 'a list) = 0 /\ 0 <= i /\ i <= &LENGTH s ==>
    smt_seq_indexof s p i = i) /\
  (smtstr_len x = 0 /\ 0 <= j /\ j <= smtstr_len y ==>
    smtstr_indexof y x j = j)
Proof
  metis_tac [listTheory.LENGTH_EQ_0, smt_seq_indexof_empty,
             smtstr_indexof_empty]
QED

Theorem str_indexof_contains_pre =
  CONJ smt_seq_indexof_concat_contains2 smtstr_indexof_concat_contains

Theorem str_indexof_contains_concat_pre =
  CONJ smt_seq_indexof_known_occurrence_suffix
    smtstr_indexof_concat_occurrence_right

Theorem str_indexof_eq_irr =
  CONJ smt_seq_indexof_suffix_equal
    smtstr_indexof_suffix_equal

Theorem str_is_digit_elim = smtstr_is_digit_elim

Theorem str_leq_empty = smtstr_le_empty_left

Theorem str_leq_empty_eq = smtstr_le_empty_right

Theorem str_lt_elim = smtstr_lt_elim

Theorem str_from_int_no_ctn_nondigit = smtstr_from_int_no_nondigit_substring

Theorem re_all_elim = reglan_equiv_all

Theorem re_opt_elim = reglan_equiv_opt

Theorem re_diff_elim = reglan_equiv_diff

Theorem re_plus_elim = reglan_equiv_plus

Theorem re_repeat_elim = reglan_equiv_power_loop

Theorem re_union_const_elim = reglan_equiv_union_const

Theorem re_star_none = reglan_equiv_star_none

Theorem re_star_emp = reglan_equiv_star_epsilon

Theorem re_star_star = reglan_equiv_star_star

Theorem re_range_refl = reglan_equiv_range_refl

Theorem re_range_emp = reglan_equiv_range_empty

Theorem re_range_non_singleton_1 = reglan_equiv_range_non_singleton_left

Theorem re_range_non_singleton_2 = reglan_equiv_range_non_singleton_right

Theorem re_loop_neg = reglan_equiv_loop_empty

Theorem re_in_empty = smt_in_re_none

Theorem re_in_sigma = smt_in_re_allchar_len

Theorem re_in_sigma_star = smt_in_re_star_allchar

Theorem re_in_cstring = smt_in_re_to_re

Theorem re_in_comp = smt_in_re_comp

Theorem str_in_re_range_elim = smt_in_re_range_elim

Theorem str_len_concat_rec:
  ((&LENGTH (s ++ t ++ u : 'a list) : int) =
    &LENGTH s + &LENGTH (t ++ u)) /\
  smtstr_len (smtstr_concat (smtstr_concat x y) z) =
    smtstr_len x + smtstr_len (smtstr_concat y z)
Proof
  simp [smtstr_len_concat_rec, listTheory.LENGTH_APPEND,
        integerTheory.INT_ADD]
QED

Theorem str_len_eq_zero_base:
  ((&LENGTH (s : 'a list) : int) = 0 <=> s = []) /\
  (smtstr_len x = 0 <=> x = SmtStr [])
Proof
  simp [smtstr_len_eq_zero]
QED

Theorem str_len_eq_zero_concat_rec:
  ((&LENGTH (s ++ t ++ u : 'a list) : int) = 0 <=>
    s = [] /\ (&LENGTH (t ++ u) : int) = 0) /\
  (smtstr_len (smtstr_concat (smtstr_concat x y) z) = 0 <=>
    x = SmtStr [] /\ smtstr_len (smtstr_concat y z) = 0)
Proof
  simp [smtstr_len_def, smtstr_rep_concat, smtstr_rep_eq_nil,
        listTheory.APPEND_eq_NIL] >>
  metis_tac []
QED

Theorem str_contains_refl:
  IS_SUBLIST (s : 'a list) s /\ smtstr_contains x x
Proof
  simp [smtstr_contains_refl, rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`[]`, `[]`] >> simp []
QED

Triviality list_contains_concat_find:
  IS_SUBLIST (s : 'a list) t ==> IS_SUBLIST (a ++ s ++ b) t
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`a ++ l`, `l' ++ b`] >> simp [listTheory.APPEND_ASSOC]
QED

Theorem str_contains_concat_find:
  (IS_SUBLIST (s : 'a list) t ==>
    IS_SUBLIST (a ++ s ++ b) t) /\
  (smtstr_contains x y ==>
    smtstr_contains (smtstr_concat a' (smtstr_concat x b')) y)
Proof
  simp [smtstr_contains_def, smtstr_rep_concat, list_contains_concat_find]
QED

Triviality list_contains_concat_find_contra:
  ~IS_SUBLIST (t : 'a list) s ==> ~IS_SUBLIST t (a ++ s ++ b)
Proof
  simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  metis_tac [listTheory.APPEND_ASSOC]
QED

Theorem str_contains_concat_find_contra:
  (~IS_SUBLIST (t : 'a list) s ==>
    ~IS_SUBLIST t (a ++ s ++ b)) /\
  (~smtstr_contains y x ==>
    ~smtstr_contains y (smtstr_concat a' (smtstr_concat x b')))
Proof
  simp [smtstr_contains_def, smtstr_rep_concat,
        list_contains_concat_find_contra]
QED

Triviality list_contains_nil:
  IS_SUBLIST (s : 'a list) []
Proof
  simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`[]`, `s`] >> simp []
QED

Theorem str_contains_emp:
  ((&LENGTH (t : 'a list) : int) = 0 ==> IS_SUBLIST s t) /\
  (smtstr_len y = 0 ==> smtstr_contains x y)
Proof
  simp [smtstr_contains_def, smtstr_len_eq_zero, smtstr_rep_def,
        list_contains_nil]
QED

Theorem str_eq_ctn_false:
  (~IS_SUBLIST (t : 'a list) s ==> a ++ s ++ b <> t) /\
  (~smtstr_contains y x ==>
    smtstr_concat a' (smtstr_concat x b') <> y)
Proof
  metis_tac [str_contains_concat_find, str_contains_refl]
QED

Theorem str_eq_ctn_full_false1:
  (~IS_SUBLIST (t : 'a list) s ==> s <> t) /\
  (~smtstr_contains y x ==> x <> y)
Proof
  metis_tac [str_contains_refl]
QED

Theorem str_eq_ctn_full_false2:
  (~IS_SUBLIST (s : 'a list) t ==> s <> t) /\
  (~smtstr_contains x y ==> x <> y)
Proof
  metis_tac [str_contains_refl]
QED

Theorem str_eq_len_false:
  smtstr_len x <> smtstr_len y ==> x <> y
Proof
  metis_tac []
QED

Theorem str_concat_unify =
  CONJ (CONJUNCT1 listTheory.APPEND_11) smtstr_concat_left_cancel

Theorem str_concat_unify_rev =
  CONJ (CONJUNCT2 listTheory.APPEND_11) smtstr_concat_right_cancel

Theorem str_concat_unify_base:
  ((s : 'a list) = s ++ t <=> [] = t) /\
  (x = smtstr_concat x y <=> SmtStr [] = y)
Proof
  metis_tac [str_concat_unify, listTheory.APPEND_NIL, smtstr_concat_nil_right]
QED

Theorem str_concat_unify_base_rev:
  ((s : 'a list) = t ++ s <=> [] = t) /\
  (x = smtstr_concat y x <=> SmtStr [] = y)
Proof
  metis_tac [str_concat_unify_rev, listTheory.APPEND, smtstr_concat_nil_left]
QED

Theorem str_concat_clash:
  ((s : 'a list) <> t /\ LENGTH s = LENGTH t ==> s ++ a <> t ++ b) /\
  (x <> y /\ smtstr_len x = smtstr_len y ==>
    smtstr_concat x a' <> smtstr_concat y b')
Proof
  metis_tac [CONJUNCT1 listTheory.APPEND_11_LENGTH,
             smtstr_concat_equal_prefix_lengths]
QED

Theorem str_concat_clash_rev:
  ((s : 'a list) <> t /\ LENGTH s = LENGTH t ==> a ++ s <> b ++ t) /\
  (x <> y /\ smtstr_len x = smtstr_len y ==>
    smtstr_concat a' x <> smtstr_concat b' y)
Proof
  metis_tac [CONJUNCT2 listTheory.APPEND_11_LENGTH,
             smtstr_concat_equal_suffix_lengths]
QED

Theorem str_concat_clash2:
  ((s : 'a list) <> t /\ LENGTH s = LENGTH t ==> s <> t ++ b) /\
  (x <> y /\ smtstr_len x = smtstr_len y ==> x <> smtstr_concat y b')
Proof
  metis_tac [str_concat_clash, listTheory.APPEND_NIL, smtstr_concat_nil_right]
QED

Theorem str_concat_clash2_rev:
  ((s : 'a list) <> t /\ LENGTH s = LENGTH t ==> s <> b ++ t) /\
  (x <> y /\ smtstr_len x = smtstr_len y ==> x <> smtstr_concat b' y)
Proof
  metis_tac [str_concat_clash_rev, listTheory.APPEND, smtstr_concat_nil_left]
QED

Theorem str_substr_empty_str:
  ((&LENGTH (s : 'a list) : int) = 0 ==> smt_seq_extract s i n = s) /\
  (smtstr_len x = 0 ==> smtstr_substr x i n = x)
Proof
  simp [smt_seq_extract_def, smtstr_len_eq_zero, smtstr_substr_def]
QED

Theorem str_substr_empty_range:
  (n <= 0 ==> smt_seq_extract (s : 'a list) i n = []) /\
  (n <= 0 ==> smtstr_substr x i n = SmtStr [])
Proof
  simp [smt_seq_extract_def, smtstr_substr_def]
QED

Theorem str_substr_empty_start =
  CONJ (REWRITE_RULE [GSYM smt_seq_extract_def]
    smt_seq_extract_body_empty_start) smtstr_substr_empty_start

Theorem str_substr_empty_start_neg =
  CONJ (REWRITE_RULE [GSYM smt_seq_extract_def]
    smt_seq_extract_body_empty_start_neg) smtstr_substr_empty_start_neg

Theorem str_substr_substr_start_geq_len =
  CONJ (REWRITE_RULE [GSYM smt_seq_extract_def]
    smt_seq_extract_body_nested_empty_start) smtstr_substr_nested_empty

Theorem str_substr_eq_empty:
  (i = 0 /\ i < m /\ (&LENGTH (t : 'a list) : int) = 0 ==>
    (smt_seq_extract s i m = t <=> s = t)) /\
  (i = 0 /\ i < m /\ smtstr_len y = 0 ==>
    (smtstr_substr x i m = y <=> x = y))
Proof
  conj_tac >> strip_tac >>
  qpat_x_assum `i = 0` SUBST_ALL_TAC
  >- (irule smt_seq_extract_zero_empty_iff >> fs [])
  >- (irule smtstr_substr_zero_empty_iff >> fs [])
QED

Theorem str_substr_z_eq_empty_leq =
  CONJ (REWRITE_RULE [GSYM smt_seq_extract_def]
    smt_seq_extract_body_zero_eq_empty) smtstr_substr_zero_eq_empty

Theorem str_substr_eq_empty_leq_len =
  CONJ (REWRITE_RULE [GSYM smt_seq_extract_def]
    smt_seq_extract_body_eq_empty_length) smtstr_substr_eq_empty

Theorem str_substr_full =
  CONJ smt_seq_extract_full smtstr_substr_full_bound

Theorem str_substr_full_eq:
  ((&LENGTH (s : 'a list) : int) = n ==> smt_seq_extract s 0 n = s) /\
  (smtstr_len x = n ==> smtstr_substr x 0 n = x)
Proof
  conj_tac
  >- (strip_tac >> irule smt_seq_extract_full >> simp [])
  >- metis_tac [smtstr_substr_full]
QED

Theorem str_substr_ctn =
  CONJ smt_seq_extract_sublist smtstr_contains_substr

Theorem str_substr_ctn_contra =
  CONJ smt_seq_extract_contains_contra smtstr_substr_contains_contra

Theorem str_substr_char_start_eq_len =
  CONJ smt_seq_extract_short_self_count smtstr_substr_short_self_count

Theorem str_substr_concat1 =
  CONJ smt_seq_extract_concat_left_bound2 smtstr_substr_concat_left_bound

Theorem str_substr_concat2 =
  CONJ smt_seq_extract_drop_prefix smtstr_substr_drop_prefix

Theorem str_substr_len_include =
  CONJ smt_seq_extract_concat_left_bound2 smtstr_substr_concat_left_bound

Theorem str_substr_len_include_pre =
  CONJ smt_seq_extract_concat_prefix_bound smtstr_substr_concat_prefix_bound

Theorem str_substr_len_norm =
  CONJ smt_seq_extract_count_normalize smtstr_substr_count_normalize

Theorem re_concat_star_subsume1 =
  reglan_equiv_star_subsume_right_context

Theorem re_concat_star_subsume2 =
  reglan_equiv_star_subsume_left_context

Theorem re_concat_star_swap:
  reglan_equiv
    (reglan_concat p (reglan_concat (reglan_star r) (reglan_concat r q)))
    (reglan_concat p (reglan_concat r (reglan_concat (reglan_star r) q)))
Proof
  simp [reglan_equiv_def, re_lang_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp [reglan_star_swap_suffix_fun]
QED

Theorem re_concat_star_repeat:
  reglan_equiv
    (reglan_concat p
      (reglan_concat (reglan_star r) (reglan_concat (reglan_star r) q)))
    (reglan_concat p (reglan_concat (reglan_star r) q))
Proof
  simp [reglan_equiv_def, re_lang_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp [reglan_star_repeat_suffix_fun]
QED

Theorem re_concat_merge:
  reglan_equiv
    (reglan_concat p
      (reglan_concat (reglan_to_re s) (reglan_concat (reglan_to_re t) q)))
    (reglan_concat p (reglan_concat (reglan_to_re (smtstr_concat s t)) q))
Proof
  simp [reglan_equiv_def, re_lang_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp [reglan_concat_literals_suffix_rep_fun]
QED

Theorem re_union_all:
  reglan_equiv (reglan_union p (reglan_union (reglan_star reglan_allchar) q))
    (reglan_star reglan_allchar)
Proof
  simp [reglan_equiv_def, re_lang_def, reglan_kstar_allchar] >>
  metis_tac [re_lang_wf]
QED

Theorem re_inter_all:
  reglan_equiv (reglan_inter p (reglan_inter (reglan_star reglan_allchar) q))
    (reglan_inter p q)
Proof
  simp [reglan_equiv_def, re_lang_def, reglan_kstar_allchar] >>
  metis_tac [re_lang_wf]
QED

Theorem re_inter_cstring:
  smt_in_re s (reglan_inter (reglan_to_re s) (reglan_inter p q)) ==>
  reglan_equiv (reglan_inter (reglan_to_re s) (reglan_inter p q))
    (reglan_to_re s)
Proof
  metis_tac [reglan_equiv_inter_cstring_step, reglan_equiv_refl]
QED

Theorem re_inter_cstring_neg:
  ~smt_in_re s (reglan_inter (reglan_to_re s) (reglan_inter p q)) ==>
  reglan_equiv (reglan_inter (reglan_to_re s) (reglan_inter p q)) reglan_none
Proof
  simp [reglan_equiv_def, smt_in_re_rep, re_lang_def] >>
  metis_tac []
QED

Theorem str_in_re_contains = smt_in_re_allchar_contains

Theorem str_in_re_union_elim:
  smt_in_re s (reglan_union (reglan_union p q) r) <=>
    smt_in_re s p \/ smt_in_re s (reglan_union q r)
Proof
  simp [smt_in_re_rep, re_lang_def] >> metis_tac []
QED

Theorem str_in_re_inter_elim:
  smt_in_re s (reglan_inter (reglan_inter p q) r) <=>
    smt_in_re s p /\ smt_in_re s (reglan_inter q r)
Proof
  simp [smt_in_re_rep, re_lang_def] >> metis_tac []
QED

Theorem str_in_re_from_int_dig_range:
  smt_in_re (smtstr_from_int n)
    (reglan_star (reglan_range (SmtStr [48]) (SmtStr [57])))
Proof
  simp [smt_in_re_star_digit, smtstr_from_int_digits]
QED

Theorem str_in_re_from_int_nemp_dig_range:
  0 <= n ==>
  smt_in_re (smtstr_from_int n)
    (reglan_concat
       (reglan_range (SmtStr [48]) (SmtStr [57]))
       (reglan_star (reglan_range (SmtStr [48]) (SmtStr [57]))))
Proof
  simp [smt_in_re_plus_digit, smtstr_from_int_digits, smtstr_from_int_nonempty]
QED

Theorem re_star_union_char:
  reglan_equiv (reglan_star (reglan_union (reglan_union p reglan_allchar) q))
    (reglan_star reglan_allchar)
Proof
  simp [reglan_equiv_def, re_lang_def, reglan_kstar_allchar] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt strip_tac >>
  MATCH_MP_TAC reglan_kstar_allchar_sandwich >>
  conj_tac
  >- (rpt strip_tac >> fs [] >> metis_tac [re_lang_wf])
  >- simp []
QED

Theorem re_star_union_drop_emp:
  reglan_equiv
    (reglan_star (reglan_union (reglan_union p (reglan_to_re (SmtStr []))) q))
    (reglan_star (reglan_union p q))
Proof
  simp [reglan_equiv_def, re_lang_def, smtstr_rep_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  rpt strip_tac >>
  MATCH_MP_TAC reglan_kstar_epsilon_invariant >>
  metis_tac []
QED

Theorem str_leq_concat_base_1 = smtstr_le_equal_length_left_tail

Theorem str_leq_concat_base_2 = smtstr_le_equal_length_right_tail

Theorem str_leq_concat_true:
  smtstr_len a = smtstr_len b /\ a <> b /\ smtstr_le a b ==>
  smtstr_le (smtstr_concat p (smtstr_concat a u))
            (smtstr_concat p (smtstr_concat b v))
Proof
  metis_tac [smtstr_le_equal_length_tail, smtstr_le_common_prefix]
QED

Theorem str_leq_concat_false:
  smtstr_len a = smtstr_len b /\ ~smtstr_le a b ==>
  ~smtstr_le (smtstr_concat p (smtstr_concat a u))
             (smtstr_concat p (smtstr_concat b v))
Proof
  metis_tac [smtstr_le_equal_length_tail, smtstr_le_common_prefix,
             smtstr_le_refl]
QED

Theorem str_to_int_concat_neg_one:
  smtstr_to_int s = -1 /\ smtstr_len s <> 0 ==>
  smtstr_to_int (smtstr_concat a (smtstr_concat s b)) = -1
Proof
  metis_tac [smtstr_to_int_concat_nondigit, smtstr_len_eq_zero]
QED

Theorem str_replace_empty:
  (LENGTH (p : 'a list) = 0 ==> smt_seq_replace s p r = r ++ s) /\
  (smtstr_len x = 0 ==> smtstr_replace y x z = smtstr_concat z y)
Proof
  simp [smt_seq_replace_empty, smtstr_len_eq_zero, smtstr_replace_empty]
QED

Theorem str_update_in_first_concat:
  (0 <= i /\ i + &LENGTH (u : 'a list) < &LENGTH s /\
    a = smt_seq_extract s 0 i /\
    b = smt_seq_extract s (i + &LENGTH u) (&LENGTH s) ==>
    smt_seq_update (s ++ t) i u = a ++ u ++ b ++ t) /\
  (0 <= j /\ j + smtstr_len v < smtstr_len x /\
    c = smtstr_substr x 0 j /\
    d = smtstr_substr x (j + smtstr_len v) (smtstr_len x) ==>
    smtstr_update (smtstr_concat x y) j v =
      smtstr_concat c (smtstr_concat v (smtstr_concat d y)))
Proof
  simp [smtstr_concat_assoc, smt_seq_update_concat_first] >>
  metis_tac [smtstr_update_concat_first, smtstr_concat_assoc,
             listTheory.APPEND_ASSOC, smt_seq_update_concat_first]
QED

Triviality list_contains_leq_len_eq:
  LENGTH (x : 'a list) <= LENGTH y ==>
  (IS_SUBLIST x y <=> x = y)
Proof
  simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  strip_tac >> eq_tac
  >- (strip_tac >> fs [] >>
      `LENGTH l = 0 /\ LENGTH l' = 0` by decide_tac >> fs []) >>
  strip_tac >> qexistsl [`[]`, `[]`] >> simp []
QED

Theorem str_contains_leq_len_eq =
  CONJ list_contains_leq_len_eq smtstr_contains_length_equal

Triviality list_contains_char:
  LENGTH (x : 'a list) = 1 ==> (IS_SUBLIST x y <=> [] = y \/ x = y)
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  eq_tac
  >- (strip_tac >> fs [] >>
      Cases_on `y = []` >> simp [] >>
      `LENGTH y <> 0` by simp [] >>
      `LENGTH l = 0 /\ LENGTH l' = 0` by decide_tac >> fs []) >>
  strip_tac >- (qexistsl [`[]`, `x`] >> simp []) >>
  qexistsl [`[]`, `[]`] >> simp []
QED

Theorem str_contains_char:
  (LENGTH (x : 'a list) = 1 ==> (IS_SUBLIST x y <=> [] = y \/ x = y)) /\
  (smtstr_len s = 1 ==>
    (smtstr_contains s t <=> SmtStr [] = t \/ s = t))
Proof
  simp [list_contains_char, smtstr_contains_def, smtstr_len_def,
        smtstr_rep_11, GSYM smtstr_rep_eq_nil] >>
  metis_tac [list_contains_char, smtstr_rep_eq_nil, smtstr_rep_11]
QED

Theorem str_contains_split_char:
  (LENGTH (w : 'a list) = 1 ==>
    (IS_SUBLIST (x ++ y) w <=> IS_SUBLIST x w \/ IS_SUBLIST y w)) /\
  (smtstr_len v = 1 ==>
    (smtstr_contains (smtstr_concat a b) v <=>
      smtstr_contains a v \/ smtstr_contains b v))
Proof
  rw [smtstr_contains_concat_len_one, listTheory.LENGTH_EQ_1] >>
  PURE_REWRITE_TAC [GSYM smt_list_mem, listTheory.MEM_APPEND] >>
  REFL_TAC
QED

Triviality list_prefix_eq:
  LENGTH (y : 'a list) <= LENGTH x ==> (isPREFIX x y <=> x = y)
Proof
  strip_tac >> eq_tac
  >- (strip_tac >>
      `LENGTH x <= LENGTH y` by metis_tac [rich_listTheory.IS_PREFIX_LENGTH] >>
      `LENGTH y = LENGTH x` by decide_tac >>
      metis_tac [rich_listTheory.IS_PREFIX_LENGTH_ANTI]) >>
  simp [listTheory.isPREFIX_REFL]
QED

Theorem str_prefixof_eq:
  (LENGTH (y : 'a list) <= LENGTH x ==> (isPREFIX x y <=> x = y)) /\
  (smtstr_len t <= smtstr_len s ==> (smtstr_prefixof s t <=> s = t))
Proof
  PURE_REWRITE_TAC [smtstr_prefixof_def, GSYM smtstr_rep_11, smtstr_len_def,
                    integerTheory.INT_OF_NUM_LE] >>
  metis_tac [list_prefix_eq]
QED

Theorem str_suffixof_eq:
  (LENGTH (y : 'a list) <= LENGTH x ==> (IS_SUFFIX y x <=> x = y)) /\
  (smtstr_len t <= smtstr_len s ==> (smtstr_suffixof s t <=> s = t))
Proof
  simp [smtstr_suffixof_length_bound, rich_listTheory.IS_SUFFIX_APPEND] >>
  strip_tac >> eq_tac
  >- (strip_tac >> fs [] >> `LENGTH l = 0` by decide_tac >> fs []) >>
  strip_tac >> qexists `[]` >> simp []
QED

Triviality list_prefix_singleton:
  isPREFIX (s :'a list) [c] <=> [] = s \/ [c] = s
Proof
  Cases_on `s` >> simp [listTheory.isPREFIX] >>
  Cases_on `t` >> simp [listTheory.isPREFIX] >> metis_tac []
QED

Theorem str_prefixof_one:
  (LENGTH (y : 'a list) = 1 ==> (isPREFIX x y <=> IS_SUBLIST y x)) /\
  (smtstr_len t = 1 ==> (smtstr_prefixof s t <=> smtstr_contains t s))
Proof
  simp [smtstr_prefixof_def, smtstr_contains_def, smtstr_len_def] >>
  conj_tac >> strip_tac >>
  fs [list_contains_char, listTheory.LENGTH_EQ_1, list_prefix_singleton] >>
  metis_tac [smtstr_rep_11]
QED

Theorem str_suffixof_one:
  (LENGTH (y : 'a list) = 1 ==> (IS_SUFFIX y x <=> IS_SUBLIST y x)) /\
  (smtstr_len t = 1 ==> (smtstr_suffixof s t <=> smtstr_contains t s))
Proof
  simp [smtstr_suffixof_length_one, rich_listTheory.IS_SUFFIX_APPEND,
        list_contains_char] >>
  strip_tac >> eq_tac
  >- (strip_tac >> fs [] >>
      Cases_on `x = []` >> simp [] >>
      `LENGTH x <> 0` by simp [] >>
      `LENGTH l = 0` by decide_tac >> fs []) >>
  strip_tac >- (qexists `y` >> simp []) >>
  qexists `[]` >> simp []
QED

Theorem str_replace_find_first_concat:
  (0 <= smt_seq_indexof (s : 'a list) p 0 /\
    a = smt_seq_extract s 0 (smt_seq_indexof s p 0) /\
    b = smt_seq_extract s (smt_seq_indexof s p 0 + &LENGTH p) (&LENGTH s)
    ==> smt_seq_replace (s ++ t) p r = a ++ r ++ b ++ t) /\
  (0 <= smtstr_indexof x y 0 /\
    u = smtstr_substr x 0 (smtstr_indexof x y 0) /\
    v = smtstr_substr x (smtstr_indexof x y 0 + smtstr_len y) (smtstr_len x)
    ==> smtstr_replace (smtstr_concat x z) y w =
          smtstr_concat u (smtstr_concat w (smtstr_concat v z)))
Proof
  metis_tac [smt_seq_replace_find_append, listTheory.APPEND_ASSOC,
             smtstr_concat_assoc, smtstr_replace_find,
             smtstr_indexof_zero_nonnegative,
             smtstr_replace_concat_after_match]
QED

Triviality list_extract_length_in_range:
  0 <= i /\ 0 <= n /\ i + n <= &(LENGTH (s : 'a list)) ==>
    (&LENGTH (smt_seq_extract s i n) : int) = n
Proof
  strip_tac >>
  Cases_on `n = 0` >- simp [smt_seq_extract_def] >>
  `Num i < LENGTH s /\ Num n <= LENGTH s - Num i /\
    ~(i < 0) /\ ~(n <= 0)` by intLib.ARITH_TAC >>
  simp [smt_seq_extract_def, listTheory.LENGTH_TAKE_EQ]
QED

Theorem str_len_substr_in_range:
  (0 <= i /\ 0 <= n /\ i + n <= &(LENGTH (s : 'a list)) ==>
    (&LENGTH (smt_seq_extract s i n) : int) = n) /\
  (0 <= j /\ 0 <= m /\ j + m <= smtstr_len t ==>
    smtstr_len (smtstr_substr t j m) = m)
Proof
  PURE_REWRITE_TAC [smtstr_len_def, smtstr_rep_substr,
                    GSYM smt_seq_extract_def] >>
  metis_tac [list_extract_length_in_range]
QED

Triviality list_update_length:
  LENGTH (smt_seq_update (s : 'a list) i t) = LENGTH s
Proof
  Cases_on `i < 0` >> simp [smt_seq_update_def] >>
  Cases_on `LENGTH s <= Num i` >>
  simp [listTheory.LENGTH_TAKE_EQ] >>
  Cases_on `LENGTH t <= LENGTH s - Num i` >>
  simp [] >> decide_tac
QED

Triviality rep_update:
  smtstr_rep (smtstr_update s i t) =
    smt_seq_update (smtstr_rep s) i (smtstr_rep t)
Proof
  rw [smtstr_update_def, smt_seq_update_def] >>
  simp [smtstr_rep_def, rich_listTheory.EVERY_TAKE,
        rich_listTheory.EVERY_DROP]
QED

Theorem str_len_update_inv:
  LENGTH (smt_seq_update (s : 'a list) i t) = LENGTH s /\
  smtstr_len (smtstr_update x j y) = smtstr_len x
Proof
  simp [list_update_length, smtstr_len_def, rep_update]
QED

Theorem str_len_replace_inv:
  (LENGTH (t : 'a list) = LENGTH r ==>
    LENGTH (smt_seq_replace s t r) = LENGTH s) /\
  (smtstr_len y = smtstr_len z ==>
    smtstr_len (smtstr_replace x y z) = smtstr_len x)
Proof
  simp [smtstr_replace_equal_length, smt_seq_replace_equal_length]
QED

Triviality replace_all_same_length:
  !fuel (s :'a list) t r.
    LENGTH t = LENGTH r ==>
    LENGTH (smt_seq_replace_all_aux fuel s t r) = LENGTH s
Proof
  Induct >> simp [smt_seq_replace_all_aux_def] >>
  Cases >> simp [smt_seq_replace_all_aux_def] >>
  rpt strip_tac >>
  rw [smt_seq_replace_all_aux_def] >>
  imp_res_tac rich_listTheory.IS_PREFIX_LENGTH >>
  fs [] >> decide_tac
QED

Theorem str_len_replace_all_inv:
  (LENGTH (t : 'a list) = LENGTH r ==>
    LENGTH (smt_seq_replace_all s t r) = LENGTH s) /\
  (smtstr_len y = smtstr_len z ==>
    smtstr_len (smtstr_replace_all x y z) = smtstr_len x)
Proof
  rw [smt_seq_replace_all_def, smtstr_len_def, smtstr_rep_replace_all] >>
  simp [replace_all_same_length]
QED

Theorem string_laws = LIST_CONJ
  [str_indexof_re_none, str_indexof_re_emp_re, str_to_lower_concat,
   str_to_upper_concat, str_to_lower_upper, str_to_upper_lower,
   str_to_lower_len, str_to_upper_len, str_to_lower_from_int,
   str_to_upper_from_int, str_substr_combine1, str_substr_combine2,
   str_substr_combine3, str_substr_combine4, str_prefixof_elim,
   str_suffixof_elim, str_at_elim, seq_len_rev, seq_rev_rev, seq_rev_concat,
   seq_len_unit, seq_nth_unit, seq_rev_unit, str_replace_self, str_replace_id,
   str_replace_no_contains, str_replace_prefix, str_replace_all_no_contains,
   str_replace_all_empty, str_replace_all_id, str_replace_all_self,
   str_replace_re_none, str_replace_re_all_none, str_replace_dual_ctn,
   str_replace_dual_ctn_false, str_replace_self_ctn_simp,
   str_replace_emp_ctn_src, str_contains_repl_char,
   str_contains_repl_self_tgt_char, str_contains_repl_self,
   str_contains_repl_tgt, str_repl_repl_len_id, str_repl_repl_src_tgt_no_ctn,
   str_repl_repl_tgt_self, str_repl_repl_tgt_no_ctn, str_repl_repl_src_self,
   str_repl_repl_src_inv_no_ctn1, str_repl_repl_src_inv_no_ctn2,
   str_repl_repl_src_inv_no_ctn3, str_repl_repl_dual_self,
   str_repl_repl_dual_ite1, str_repl_repl_dual_ite2,
   str_repl_repl_lookahead_id_simp, str_substr_replace, str_replace_find_base,
   str_replace_find_pre, str_replace_one_pre, str_eq_repl_self_emp,
   str_eq_repl_self_src, str_eq_repl_no_change, str_eq_repl_tgt_eq_len,
   str_eq_repl_len_one_emp_prefix, str_eq_repl_emp_tgt_nemp,
   str_eq_repl_nemp_src_emp, str_indexof_self, str_indexof_no_contains,
   str_indexof_oob, str_indexof_oob2, str_indexof_find_emp,
   str_indexof_contains_pre, str_indexof_contains_concat_pre,
   str_indexof_eq_irr, str_is_digit_elim, str_leq_empty, str_leq_empty_eq,
   str_lt_elim, str_from_int_no_ctn_nondigit, re_all_elim, re_opt_elim,
   re_diff_elim, re_plus_elim, re_repeat_elim, re_union_const_elim,
   re_star_none, re_star_emp, re_star_star, re_range_refl, re_range_emp,
   re_range_non_singleton_1, re_range_non_singleton_2, re_loop_neg,
   re_in_empty, re_in_sigma, re_in_sigma_star, re_in_cstring, re_in_comp,
   str_in_re_range_elim, str_len_concat_rec, str_len_eq_zero_base,
   str_len_eq_zero_concat_rec, str_contains_refl, str_contains_concat_find,
   str_contains_concat_find_contra, str_contains_emp, str_eq_ctn_false,
   str_eq_ctn_full_false1, str_eq_ctn_full_false2, str_eq_len_false,
   str_concat_unify, str_concat_unify_rev, str_concat_unify_base,
   str_concat_unify_base_rev, str_concat_clash, str_concat_clash_rev,
   str_concat_clash2, str_concat_clash2_rev, str_substr_empty_str,
   str_substr_empty_range, str_substr_empty_start, str_substr_empty_start_neg,
   str_substr_substr_start_geq_len, str_substr_eq_empty,
   str_substr_z_eq_empty_leq, str_substr_eq_empty_leq_len, str_substr_full,
   str_substr_full_eq, str_substr_ctn, str_substr_ctn_contra,
   str_substr_char_start_eq_len, str_substr_concat1, str_substr_concat2,
   str_substr_len_include, str_substr_len_include_pre, str_substr_len_norm,
   re_concat_star_subsume1, re_concat_star_subsume2, re_concat_star_swap,
   re_concat_star_repeat, re_concat_merge, re_union_all, re_inter_all,
   re_inter_cstring, re_inter_cstring_neg, str_in_re_contains,
   str_in_re_union_elim, str_in_re_inter_elim, str_in_re_from_int_dig_range,
   str_in_re_from_int_nemp_dig_range, re_star_union_char,
   re_star_union_drop_emp, str_leq_concat_base_1, str_leq_concat_base_2,
   str_leq_concat_true, str_leq_concat_false, str_to_int_concat_neg_one,
   str_replace_empty, str_update_in_first_concat, str_contains_leq_len_eq,
   str_contains_char, str_contains_split_char, str_prefixof_eq,
   str_suffixof_eq, str_prefixof_one, str_suffixof_one,
   str_replace_find_first_concat, str_len_substr_in_range, str_len_update_inv,
   str_len_replace_inv, str_len_replace_all_inv]
