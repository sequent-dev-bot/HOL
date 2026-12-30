(* Copyright (c) 2009-2010 Tjark Weber. All rights reserved. *)

(* Various theorems for HolSmtLib *)
Theory HolSmt
Ancestors[qualified]
  bool realax real intreal real_of_rat
  integer combin words integer_word rich_list
  blast divides option sum pair list string bitstring bag int_arith

  val op >> = Tactical.>>

  val T = tautLib.TAUT_PROVE
  val P = bossLib.PROVE []
  val S = simpLib.SIMP_PROVE (simpLib.++ (simpLib.++ (simpLib.++
    (bossLib.list_ss, boolSimps.COND_elim_ss), wordsLib.WORD_ss),
    wordsLib.WORD_BIT_EQ_ss)) [boolTheory.EQ_SYM_EQ]
  val A = intLib.ARITH_PROVE
  val R = RealArith.REAL_ARITH
  val W = wordsLib.WORD_DECIDE
  val B = blastLib.BBLAST_PROVE
  val M = bossLib.METIS_PROVE
  val I = simpLib.SIMP_PROVE (simpLib.++ (simpLib.++
    (bossLib.arith_ss, intSimps.INT_RWTS_ss), intSimps.INT_ARITH_ss))

  (* simplify 't' using 'thms', then prove the simplified term using
     'TAUT_PROVE' *)
  fun U thms t =
  let
    val t_eq_t' = simpLib.SIMP_CONV (simpLib.++ (simpLib.++ (simpLib.++
      (bossLib.std_ss, boolSimps.COND_elim_ss), wordsLib.WORD_ss),
      wordsLib.WORD_BIT_EQ_ss)) thms t
    val t' = tautLib.TAUT_PROVE (boolSyntax.rhs (Thm.concl t_eq_t'))
  in
    Thm.EQ_MP (Thm.SYM t_eq_t') t'
  end

  val s = Theory.save_thm

  val _ = ParseExtras.temp_loose_equality()

(* Canonical polarity for conditionals.  This theorem is intentionally
   polymorphic: checked replay uses it below quantified formulas in every
   supported theory. *)
Theorem COND_NEG:
  (if ~p then x else y) = if p then y else x
Proof
  Cases_on `p` >> simp []
QED

Theorem cond_then_lookahead:
  !p x y z. (if p then (if p then x else y) else z) = (if p then x else z)
Proof
  Cases >> simp []
QED

Theorem cond_then_neg_lookahead:
  !p x y z. (if p then (if ~p then x else y) else z) = (if p then y else z)
Proof
  Cases >> simp []
QED

Theorem cond_else_neg_lookahead:
  !p x y z. (if p then x else (if ~p then y else z)) = (if p then x else y)
Proof
  Cases >> simp []
QED

Theorem cond_then_lookahead_self:
  !p x. (if p then p else x) = (if p then T else x)
Proof
  Cases >> simp []
QED

Theorem cond_else_lookahead_self:
  !p x. (if p then x else p) = (if p then x else F)
Proof
  Cases >> simp []
QED

Theorem cond_then_lookahead_not_self:
  !p x. (if p then ~p else x) = (if p then F else x)
Proof
  Cases >> simp []
QED

Theorem cond_else_lookahead_not_self:
  !p x. (if p then x else ~p) = (if p then x else T)
Proof
  Cases >> simp []
QED

Theorem LISTED_WORD_INDEX:
  !i bits. (LENGTH bits = dimindex(:'a)) /\ i < dimindex(:'a) ==>
    ((v2w bits : 'a word) ' i = EL (LENGTH bits - 1 - i) bits)
Proof
  rpt strip_tac >>
  `(v2w bits : 'a word) ' i = word_bit i (v2w bits : 'a word)`
    by (irule wordsTheory.word_bit >> first_assum ACCEPT_TAC) >>
  `i < LENGTH bits` by asm_rewrite_tac [] >>
  asm_simp_tac std_ss [bitstringTheory.bit_v2w, bitstringTheory.testbit_el]
QED

  (* constants used by Z3 *)

  (* real division -- in SMT-LIB, division by zero is not defined,
     unlike in HOL4 *)
  val smt_rdiv_exists = P ``?f. !x y. (y <> 0r) ==> (f x y = x / y)``
  val smt_rdiv_def = bossLib.new_specification ("smt_rdiv", ["smt_rdiv"],
    smt_rdiv_exists)

  val _ = s ("real_div_smt_rdiv", M [realaxTheory.real_div,
    realTheory.REAL_INV_0, realTheory.REAL_MUL_RZERO, smt_rdiv_def]
    ``!x y. x / y = if y = 0 then 0 else smt_rdiv x y``)

Theorem smt_rdiv_zero:
  !y. y <> 0r ==> (smt_rdiv 0r y = 0r)
Proof
  simp [smt_rdiv_def, realTheory.REAL_DIV_LZERO]
QED

(* The solver-side division interface agrees with HOL division exactly away
   from zero.  Export this directional form for proof replayers, which must
   never unfold the unconstrained zero-divisor branch. *)
Theorem smt_rdiv_eq_div:
  !x y. y <> 0r ==> (smt_rdiv x y = x / y)
Proof
  simp [smt_rdiv_def]
QED

Theorem smt_rdiv_refl:
    !x. x <> 0r ==> (smt_rdiv x x = 1r)
Proof
    simp [smt_rdiv_def, realTheory.REAL_DIV_REFL]
QED

Theorem smt_rdiv_one:
    !x. smt_rdiv x 1r = x
Proof
    simp [smt_rdiv_def, realaxTheory.real_div,
          realTheory.REAL_INV_1, realTheory.REAL_MUL_RID]
QED

Theorem smt_rdiv_neg_refl:
    !x. x <> 0r ==> (smt_rdiv x (-x) = -1r)
Proof
    simp [smt_rdiv_def, realTheory.REAL_DIV_REFL,
          realTheory.REAL_DIV_RNEG]
QED

Theorem smt_rdiv_neg_one:
  !x. smt_rdiv x (-1r) = -x
Proof
  simp [smt_rdiv_def, realTheory.REAL_DIV_RNEG,
        realaxTheory.real_div, realTheory.REAL_INV_1]
QED

(* Sign normalization for totalized SMT division.  These are guarded exactly
   where the specification agrees with HOL division, so they are useful
   replay lemmas without assigning a meaning to division by zero. *)
Theorem smt_rdiv_lneg:
  !x y. y <> 0r ==> (smt_rdiv (-x) y = -smt_rdiv x y)
Proof
  simp [smt_rdiv_def, realTheory.REAL_DIV_LNEG]
QED

Theorem smt_rdiv_rneg:
  !x y. y <> 0r ==> (smt_rdiv x (-y) = -smt_rdiv x y)
Proof
  simp [smt_rdiv_def, realTheory.REAL_DIV_RNEG]
QED

(* Z3 represents inverse by this explicit totalization.  This boundary
   lemma identifies that macro with HOL's total inverse, including at zero. *)
Theorem smt_rinv_def:
  !x. (if x = 0r then 0r else 1r / x) = realinv x
Proof
  rw [GSYM realTheory.REAL_INV_1OVER] >>
  Cases_on `x = 0r` >> simp [realTheory.REAL_INV_0]
QED

(* SMT sequence access is specified only for in-range indices.  This
   polymorphic choice is deliberately introduced by specification, rather
   than defining an out-of-range value: the latter is solver-underspecified.
   It is the list counterpart of smtstringz3Theory.seq_nth_i. *)
Theorem smt_seq_nth_exists[local]:
  ?f : 'a list -> int -> 'a.
    !s i. (0 <= i /\ Num i < LENGTH s) ==>
      (f s i = EL (Num i) s)
Proof
  qexists `\s i.
    if 0 <= i /\ Num i < LENGTH s then EL (Num i) s else @x. T` >>
  simp []
QED

val smt_seq_nth_spec =
  new_specification
    ("smt_seq_nth_spec", ["smt_seq_nth"], smt_seq_nth_exists);

Theorem smt_seq_nth_def = smt_seq_nth_spec

Theorem smt_list_mem:
  MEM x l <=> IS_SUBLIST l [x]
Proof
  simp [rich_listTheory.IS_SUBLIST_APPEND, listTheory.MEM_SPLIT]
QED

Definition smt_seq_empty_head_def:
  smt_seq_empty_head = HD ([] : 'a list)
End

Theorem smt_list_el_outside[local]:
  !n (l : 'a list). LENGTH l <= n ==> (EL n l = HD [])
Proof
  Induct >> Cases_on `l` >> simp [listTheory.EL_def] >>
  strip_tac >> first_x_assum irule >> decide_tac
QED

Theorem smt_list_el:
  EL n l =
    if n < LENGTH l then smt_seq_nth l (&n) else smt_seq_empty_head
Proof
  rw [smt_seq_empty_head_def]
  >- (mp_tac (Q.SPECL [`l`, `&n`] smt_seq_nth_def) >> simp []) >>
  irule smt_list_el_outside >> decide_tac
QED

Theorem smt_list_hd:
  HD l =
    if 0 < LENGTH l then smt_seq_nth l 0 else smt_seq_empty_head
Proof
  mp_tac (Q.INST [`n` |-> `0`] smt_list_el) >> simp [listTheory.EL_def]
QED

(* Generic list counterparts of the shared SMT sequence operations whose
   semantics are not a single stock list constant. *)
Definition smt_seq_extract_def:
  smt_seq_extract (s : 'a list) (i : int) (n : int) =
    if i < 0 \/ n <= 0 \/ LENGTH s <= Num i then []
    else TAKE (Num n) (DROP (Num i) s)
End

Theorem smt_seq_extract_empty_start[local]:
  &(LENGTH (s : 'a list)) <= i ==> (smt_seq_extract s i n = [])
Proof
  rw [smt_seq_extract_def] >>
  `LENGTH s <= Num i` by intLib.ARITH_TAC >>
  simp []
QED

(* CPC's Seq dictionary exposes the defining conditional directly.  These
   body-form corollaries let replay consume the same checked bounds without
   depending on the surface spelling retained by a parser occurrence. *)
Theorem smt_seq_extract_body_empty_start:
  &(LENGTH (s : 'a list)) <= i ==>
  ((if i < 0 \/ n <= 0 \/ LENGTH s <= Num i then []
    else TAKE (Num n) (DROP (Num i) s)) = [])
Proof
  rw [] >>
  `LENGTH s <= Num i` by intLib.ARITH_TAC >>
  simp []
QED

Theorem smt_seq_extract_body_empty_start_neg:
  i < 0 ==>
  ((if i < 0 \/ n <= 0 \/ LENGTH (s : 'a list) <= Num i then []
    else TAKE (Num n) (DROP (Num i) s)) = [])
Proof
  simp []
QED

Theorem smt_seq_extract_nested_empty_start[local]:
  m1 <= n2 ==>
  (smt_seq_extract (smt_seq_extract (s : 'a list) n1 m1) n2 m2 = [])
Proof
  rw [smt_seq_extract_def] >>
  `Num m1 <= Num n2` by intLib.ARITH_TAC >>
  simp [listTheory.LENGTH_TAKE_EQ]
QED

Theorem smt_seq_extract_body_nested_empty_start:
  m1 <= n2 ==>
  ((if
      n2 < 0 \/ m2 <= 0 \/
      LENGTH
        (if n1 < 0 \/ m1 <= 0 \/ LENGTH (s : 'a list) <= Num n1 then
           []
         else TAKE (Num m1) (DROP (Num n1) s)) <= Num n2
    then []
    else
      TAKE (Num m2)
        (DROP (Num n2)
          (if n1 < 0 \/ m1 <= 0 \/ LENGTH s <= Num n1 then []
           else TAKE (Num m1) (DROP (Num n1) s)))) = [])
Proof
  simp [GSYM smt_seq_extract_def,
        smt_seq_extract_nested_empty_start]
QED

Theorem smt_seq_extract_zero_eq_empty[local]:
  (LENGTH (s : 'a list) <> 0) /\ (LENGTH r = 0) ==>
  ((smt_seq_extract s 0 m = r) <=> m <= 0)
Proof
  Cases_on `s` >- simp [] >>
  rw [smt_seq_extract_def] >>
  Cases_on `Num m` >-
    (simp [] >> intLib.ARITH_TAC) >>
  simp [] >>
  intLib.ARITH_TAC
QED

Theorem smt_seq_extract_zero_empty_iff:
  (0 < m) /\ (LENGTH (r : 'a list) = 0) ==>
  ((smt_seq_extract s 0 m = r) <=> (s = r))
Proof
  strip_tac >>
  Cases_on `LENGTH s = 0`
  >- fs [listTheory.LENGTH_EQ_0, smt_seq_extract_def] >>
  `(smt_seq_extract s 0 m = r) <=> (m <= 0)` by
    metis_tac [smt_seq_extract_zero_eq_empty] >>
  `s <> r` by metis_tac [] >>
  fs [integerTheory.INT_NOT_LE]
QED

Theorem smt_seq_extract_body_zero_eq_empty:
  (LENGTH (s : 'a list) <> 0) /\ (LENGTH r = 0) ==>
  (((if (0 : int) < 0 \/ m <= 0 \/ LENGTH s <= Num 0 then []
     else TAKE (Num m) (DROP (Num 0) s)) = r) <=> m <= 0)
Proof
  simp [GSYM smt_seq_extract_def, smt_seq_extract_zero_eq_empty]
QED

Theorem smt_seq_extract_eq_empty_length[local]:
  0 <= n /\ 0 < m /\ (LENGTH emp = 0) ==>
  ((smt_seq_extract (s : 'a list) n m = emp) <=> &(LENGTH s) <= n)
Proof
  rw [smt_seq_extract_def] >>
  Cases_on `DROP (Num n) s` >>
  fs [listTheory.DROP_EQ_NIL] >>
  Cases_on `Num m` >>
  fs [] >>
  intLib.ARITH_TAC
QED

Theorem smt_seq_extract_body_eq_empty_length:
  0 <= n /\ 0 < m /\ (LENGTH emp = 0) ==>
  (((if n < 0 \/ m <= 0 \/ LENGTH (s : 'a list) <= Num n then []
     else TAKE (Num m) (DROP (Num n) s)) = emp) <=> &(LENGTH s) <= n)
Proof
  simp [GSYM smt_seq_extract_def, smt_seq_extract_eq_empty_length]
QED

Theorem smt_seq_extract_positive[local]:
  0 <= i /\ 0 < n ==>
  (smt_seq_extract (s : 'a list) i n =
   TAKE (Num n) (DROP (Num i) s))
Proof
  strip_tac >>
  `~(i < 0) /\ ~(n <= 0)` by intLib.ARITH_TAC >>
  rw [smt_seq_extract_def] >>
  Cases_on `LENGTH s <= Num i` >>
  simp [listTheory.DROP_EQ_NIL]
QED

Theorem smt_seq_extract_nonpositive[local]:
  n <= 0 ==> (smt_seq_extract (s : 'a list) i n = [])
Proof
  simp [smt_seq_extract_def]
QED

Theorem TAKE_DROP_TAKE_RIGHT_BOUND_SEQ[local]:
  m1 - n2 <= m2 ==>
  (TAKE m2 (DROP n2 (TAKE m1 (DROP n1 xs))) =
   TAKE (m1 - n2) (DROP (n1 + n2) xs))
Proof
  strip_tac >>
  simp [listTheory.DROP_TAKE, rich_listTheory.DROP_DROP_T,
        listTheory.TAKE_TAKE_MIN, arithmeticTheory.MIN_DEF]
QED

Theorem TAKE_DROP_TAKE_LEFT_BOUND_SEQ[local]:
  m2 <= m1 - n2 ==>
  (TAKE m2 (DROP n2 (TAKE m1 (DROP n1 xs))) =
   TAKE m2 (DROP (n1 + n2) xs))
Proof
  strip_tac >>
  Cases_on `m2 < m1 - n2`
  >- simp [listTheory.DROP_TAKE, rich_listTheory.DROP_DROP_T,
           listTheory.TAKE_TAKE_MIN, arithmeticTheory.MIN_DEF] >>
  `m2 = m1 - n2` by decide_tac >>
  simp [listTheory.DROP_TAKE, rich_listTheory.DROP_DROP_T,
        listTheory.TAKE_TAKE_MIN]
QED

Theorem TAKE_DROP_TAKE_ACTUAL_BOUND_SEQ[local]:
  LENGTH (TAKE m1 (DROP n1 xs)) <= n2 + m2 ==>
  (TAKE m2 (DROP n2 (TAKE m1 (DROP n1 xs))) =
   TAKE (m1 - n2) (DROP (n1 + n2) xs))
Proof
  strip_tac >>
  Cases_on `m2 < m1 - n2`
  >- (`n2 + m2 < m1` by decide_tac >>
      `LENGTH (DROP n1 xs) < m1` by
        fs [listTheory.LENGTH_TAKE_EQ] >>
      `LENGTH (DROP n1 xs) <= m1` by decide_tac >>
      `TAKE m1 (DROP n1 xs) = DROP n1 xs` by
        simp [listTheory.TAKE_LENGTH_TOO_LONG] >>
      `LENGTH (DROP n1 xs) <= n2 + m2` by metis_tac [] >>
      `LENGTH (DROP (n1 + n2) xs) <= m2` by
        fs [listTheory.LENGTH_DROP] >>
      `TAKE m2 (DROP (n1 + n2) xs) = DROP (n1 + n2) xs` by
        simp [listTheory.TAKE_LENGTH_TOO_LONG] >>
      `LENGTH (DROP (n1 + n2) xs) <= m1 - n2` by decide_tac >>
      `TAKE (m1 - n2) (DROP (n1 + n2) xs) =
       DROP (n1 + n2) xs` by
        simp [listTheory.TAKE_LENGTH_TOO_LONG] >>
      simp [rich_listTheory.DROP_DROP_T]) >>
  `m1 - n2 <= m2` by decide_tac >>
  simp [listTheory.DROP_TAKE, rich_listTheory.DROP_DROP_T,
        listTheory.TAKE_TAKE_MIN, arithmeticTheory.MIN_DEF]
QED

Theorem smt_seq_extract_combine_right:
  0 <= n1 /\ 0 <= n2 /\ 0 <= m2 - (m1 - n2) ==>
  (smt_seq_extract (smt_seq_extract (s : 'a list) n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) (m1 - n2))
Proof
  strip_tac >>
  Cases_on `m1 - n2 <= 0`
  >- (`m1 <= n2` by intLib.ARITH_TAC >>
      metis_tac [smt_seq_extract_nested_empty_start,
                 smt_seq_extract_nonpositive]) >>
  `0 < m1 - n2 /\ 0 < m1 /\ 0 < m2 /\ 0 <= n1 + n2` by
    intLib.ARITH_TAC >>
  `Num (n1 + n2) = Num n1 + Num n2` by intLib.ARITH_TAC >>
  `Num (m1 - n2) = Num m1 - Num n2` by intLib.ARITH_TAC >>
  `Num m1 - Num n2 <= Num m2` by intLib.ARITH_TAC >>
  simp [smt_seq_extract_positive] >>
  metis_tac [TAKE_DROP_TAKE_RIGHT_BOUND_SEQ]
QED

Theorem smt_seq_extract_combine_left:
  0 <= n1 /\ 0 <= n2 /\ 0 <= (m1 - n2) - m2 ==>
  (smt_seq_extract (smt_seq_extract (s : 'a list) n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) m2)
Proof
  strip_tac >>
  Cases_on `m2 <= 0`
  >- metis_tac [smt_seq_extract_nonpositive] >>
  `0 < m2 /\ 0 < m1 - n2 /\ 0 < m1 /\ 0 <= n1 + n2` by
    intLib.ARITH_TAC >>
  `Num (n1 + n2) = Num n1 + Num n2` by intLib.ARITH_TAC >>
  `Num (m1 - n2) = Num m1 - Num n2` by intLib.ARITH_TAC >>
  `Num m2 <= Num m1 - Num n2` by intLib.ARITH_TAC >>
  simp [smt_seq_extract_positive] >>
  metis_tac [TAKE_DROP_TAKE_LEFT_BOUND_SEQ]
QED

Theorem smt_seq_extract_count_bound[local]:
  LENGTH (smt_seq_extract (s : 'a list) i n) <= Num n
Proof
  rw [smt_seq_extract_def, listTheory.LENGTH_TAKE_EQ] >>
  simp [arithmeticTheory.MIN_DEF]
QED

Theorem smt_seq_extract_positive_count[local]:
  0 <= (n2 : int) /\ 0 < m2 /\
  n2 + m2 <= &(LENGTH (smt_seq_extract (s : 'a list) n1 m1)) ==>
  0 < m1
Proof
  strip_tac >>
  Cases_on `m1 <= 0`
  >- (`smt_seq_extract s n1 m1 = []` by
        simp [smt_seq_extract_def] >>
      `n2 + m2 <= 0` by fs [] >>
      `0 < n2 + m2` by
        (match_mp_tac integerTheory.INT_LET_ADD >>
         asm_rewrite_tac []) >>
      qpat_x_assum `n2 + m2 <= 0`
        (assume_tac o
         REWRITE_RULE [GSYM integerTheory.INT_NOT_LT]) >>
      fs []) >>
  intLib.ARITH_TAC
QED

Theorem smt_seq_extract_combine_inner_bound:
  0 <= n1 /\ 0 <= n2 /\
  n2 + m2 <= &(LENGTH (smt_seq_extract (s : 'a list) n1 m1)) ==>
  (smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) m2)
Proof
  strip_tac >>
  Cases_on `m2 <= 0`
  >- simp [smt_seq_extract_def] >>
  `0 < m2` by intLib.ARITH_TAC >>
  `0 < m1` by metis_tac [smt_seq_extract_positive_count] >>
  `&(Num m1) = m1` by intLib.ARITH_TAC >>
  `LENGTH (smt_seq_extract s n1 m1) <= Num m1` by
    metis_tac [smt_seq_extract_count_bound] >>
  `0 <= (m1 - n2) - m2` by intLib.ARITH_TAC >>
  metis_tac [smt_seq_extract_combine_left]
QED

Theorem smt_seq_extract_combine_actual_nonpositive[local]:
  0 <= n1 /\ 0 <= n2 /\ 0 < m1 /\ m2 <= 0 /\
  &(LENGTH (smt_seq_extract (s : 'a list) n1 m1)) <= n2 + m2 ==>
  (smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) (m1 - n2))
Proof
  strip_tac >>
  `smt_seq_extract s n1 m1 = TAKE (Num m1) (DROP (Num n1) s)` by
    metis_tac [smt_seq_extract_positive] >>
  `&(Num n1) = n1` by intLib.ARITH_TAC >>
  `&(Num n2) = n2` by intLib.ARITH_TAC >>
  `LENGTH (smt_seq_extract s n1 m1) <= Num n2` by
    intLib.ARITH_TAC >>
  `LENGTH (TAKE (Num m1) (DROP (Num n1) s)) =
   LENGTH (smt_seq_extract s n1 m1)` by
    asm_rewrite_tac [] >>
  `LENGTH (TAKE (Num m1) (DROP (Num n1) s)) <= Num n2 + 0` by
    decide_tac >>
  `TAKE 0 (DROP (Num n2) (TAKE (Num m1) (DROP (Num n1) s))) =
   TAKE (Num m1 - Num n2)
     (DROP (Num n1 + Num n2) s)` by
    (match_mp_tac TAKE_DROP_TAKE_ACTUAL_BOUND_SEQ >>
     asm_rewrite_tac []) >>
  Cases_on `m1 - n2 <= 0`
  >- (`smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 = []` by
        simp [smt_seq_extract_def] >>
      `smt_seq_extract s (n1 + n2) (m1 - n2) = []` by
        simp [smt_seq_extract_def] >>
      metis_tac []) >>
  `0 < m1 - n2 /\ 0 <= n1 + n2` by intLib.ARITH_TAC >>
  `Num (m1 - n2) = Num m1 - Num n2` by intLib.ARITH_TAC >>
  `Num (n1 + n2) = Num n1 + Num n2` by intLib.ARITH_TAC >>
  `TAKE (Num (m1 - n2)) (DROP (Num (n1 + n2)) s) = []` by
    metis_tac [listTheory.TAKE_0] >>
  `smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 = []` by
    metis_tac [smt_seq_extract_nonpositive] >>
  `smt_seq_extract s (n1 + n2) (m1 - n2) = []` by
    metis_tac [smt_seq_extract_positive] >>
  metis_tac []
QED

Theorem smt_seq_extract_combine_actual_positive[local]:
  0 <= n1 /\ 0 <= n2 /\ 0 < m1 /\ 0 < m2 /\
  &(LENGTH (smt_seq_extract (s : 'a list) n1 m1)) <= n2 + m2 ==>
  (smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) (m1 - n2))
Proof
  strip_tac >>
  `smt_seq_extract s n1 m1 = TAKE (Num m1) (DROP (Num n1) s)` by
    metis_tac [smt_seq_extract_positive] >>
  `&(Num n1) = n1` by intLib.ARITH_TAC >>
  `&(Num n2) = n2` by intLib.ARITH_TAC >>
  `&(Num m2) = m2` by intLib.ARITH_TAC >>
  `LENGTH (smt_seq_extract s n1 m1) <= Num n2 + Num m2` by
    intLib.ARITH_TAC >>
  `LENGTH (TAKE (Num m1) (DROP (Num n1) s)) =
   LENGTH (smt_seq_extract s n1 m1)` by
    asm_rewrite_tac [] >>
  `LENGTH (TAKE (Num m1) (DROP (Num n1) s)) <=
   Num n2 + Num m2` by decide_tac >>
  `TAKE (Num m2)
     (DROP (Num n2) (TAKE (Num m1) (DROP (Num n1) s))) =
   TAKE (Num m1 - Num n2)
     (DROP (Num n1 + Num n2) s)` by
    (match_mp_tac TAKE_DROP_TAKE_ACTUAL_BOUND_SEQ >>
     asm_rewrite_tac []) >>
  `smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 =
   TAKE (Num m2)
     (DROP (Num n2) (TAKE (Num m1) (DROP (Num n1) s)))` by
    simp [smt_seq_extract_positive] >>
  Cases_on `m1 - n2 <= 0`
  >- (`Num m1 <= Num n2` by intLib.ARITH_TAC >>
      `Num m1 - Num n2 = 0` by decide_tac >>
      `smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 = []` by
        metis_tac [listTheory.TAKE_0] >>
      `smt_seq_extract s (n1 + n2) (m1 - n2) = []` by
        simp [smt_seq_extract_def] >>
      metis_tac []) >>
  `0 < m1 - n2 /\ 0 <= n1 + n2` by intLib.ARITH_TAC >>
  `Num (m1 - n2) = Num m1 - Num n2` by intLib.ARITH_TAC >>
  `Num (n1 + n2) = Num n1 + Num n2` by intLib.ARITH_TAC >>
  `smt_seq_extract s (n1 + n2) (m1 - n2) =
   TAKE (Num (m1 - n2)) (DROP (Num (n1 + n2)) s)` by
    metis_tac [smt_seq_extract_positive] >>
  metis_tac []
QED

Theorem smt_seq_extract_combine_actual_bound:
  0 <= n1 /\ 0 <= n2 /\
  &(LENGTH (smt_seq_extract (s : 'a list) n1 m1)) <= n2 + m2 ==>
  (smt_seq_extract (smt_seq_extract s n1 m1) n2 m2 =
   smt_seq_extract s (n1 + n2) (m1 - n2))
Proof
  strip_tac >>
  Cases_on `m1 <= 0`
  >- (`~(n1 < 0) /\ ~(n2 < 0) /\ ~(n1 + n2 < 0) /\
       m1 - n2 <= 0` by intLib.ARITH_TAC >>
      simp [smt_seq_extract_def]) >>
  `0 < m1` by intLib.ARITH_TAC >>
  Cases_on `m2 <= 0`
  >- metis_tac [smt_seq_extract_combine_actual_nonpositive] >>
  `0 < m2` by intLib.ARITH_TAC >>
  metis_tac [smt_seq_extract_combine_actual_positive]
QED

Theorem smt_seq_extract_drop_concat_prefix[local]:
  &(LENGTH (s1 : 'a list)) <= n ==>
  (smt_seq_extract ((s1 ++ s2) ++ s3) n m =
   smt_seq_extract (s2 ++ s3) (n - &(LENGTH s1)) m)
Proof
  strip_tac >>
  `0 <= n` by intLib.ARITH_TAC >>
  `0 <= n - &(LENGTH s1)` by intLib.ARITH_TAC >>
  `&(Num n) = n` by intLib.ARITH_TAC >>
  `&(Num (n - &(LENGTH s1))) = n - &(LENGTH s1)` by
    intLib.ARITH_TAC >>
  `Num n = LENGTH s1 + Num (n - &(LENGTH s1))` by
    intLib.ARITH_TAC >>
  Cases_on `m <= 0`
  >- metis_tac [smt_seq_extract_nonpositive] >>
  `0 < m` by intLib.ARITH_TAC >>
  `smt_seq_extract ((s1 ++ s2) ++ s3) n m =
   TAKE (Num m) (DROP (Num n) ((s1 ++ s2) ++ s3))` by
    metis_tac [smt_seq_extract_positive] >>
  `smt_seq_extract (s2 ++ s3) (n - &(LENGTH s1)) m =
   TAKE (Num m)
     (DROP (Num (n - &(LENGTH s1))) (s2 ++ s3))` by
    metis_tac [smt_seq_extract_positive] >>
  `DROP (Num n) ((s1 ++ s2) ++ s3) =
   DROP (Num (n - &(LENGTH s1))) (s2 ++ s3)` by
    simp [listTheory.DROP_APPEND] >>
  metis_tac []
QED

Theorem smt_seq_extract_drop_prefix:
  &(LENGTH (prefix : 'a list)) <= n ==>
  (smt_seq_extract (prefix ++ tail) n m =
   smt_seq_extract tail (n - &(LENGTH prefix)) m)
Proof
  metis_tac [smt_seq_extract_drop_concat_prefix,
             listTheory.APPEND_NIL]
QED

Theorem smt_seq_extract_full:
  &(LENGTH (s : 'a list)) <= n ==> (smt_seq_extract s 0 n = s)
Proof
  Cases_on `n` >> Cases_on `s` >>
  simp [smt_seq_extract_def, integerTheory.INT_OF_NUM_LE,
        integerTheory.INT_NOT_LE, listTheory.TAKE_LENGTH_TOO_LONG]
QED

Theorem smt_seq_extract_body_full_eq:
  (&(LENGTH (s : 'a list)) = n) ==>
  ((if (0 : int) < 0 \/ n <= 0 \/ LENGTH s <= Num 0 then []
    else TAKE (Num n) (DROP (Num 0) s)) = s)
Proof
  PURE_REWRITE_TAC [GSYM smt_seq_extract_def] >>
  strip_tac >>
  irule smt_seq_extract_full >>
  simp []
QED

Definition smt_seq_at_def:
  smt_seq_at (s : 'a list) (i : int) =
    if i < 0 \/ LENGTH s <= Num i then [] else [EL (Num i) s]
End

Theorem smt_seq_at_extract:
  smt_seq_at (s : 'a list) i = smt_seq_extract s i 1
Proof
  rw [smt_seq_at_def, smt_seq_extract_def, listTheory.TAKE1_DROP]
QED

Definition smt_seq_indexof_aux_def:
  (smt_seq_indexof_aux (t : 'a list) n [] =
     if t = [] then SOME n else NONE) /\
  (smt_seq_indexof_aux t n (h::s) =
     if IS_PREFIX (h::s) t then SOME n
     else smt_seq_indexof_aux t (SUC n) s)
End

Definition smt_seq_indexof_def:
  smt_seq_indexof (s : 'a list) t (i : int) : int =
    if i < 0 \/ LENGTH s < Num i then -1
    else
      case smt_seq_indexof_aux t (Num i) (DROP (Num i) s) of
        NONE => -1
      | SOME n => &n
End

Theorem smt_seq_indexof_aux_self[local]:
  smt_seq_indexof_aux (s : 'a list) 0 s = SOME 0
Proof
  Cases_on `s` >>
  simp [smt_seq_indexof_aux_def, rich_listTheory.IS_PREFIX]
QED

Theorem smt_seq_indexof_aux_empty[local]:
  !s n. smt_seq_indexof_aux ([] : 'a list) n s = SOME n
Proof
  Cases >>
  simp [smt_seq_indexof_aux_def, rich_listTheory.IS_PREFIX_NIL]
QED

Theorem smt_seq_indexof_aux_prefix[local]:
  !t rest n. smt_seq_indexof_aux (t : 'a list) n (t ++ rest) = SOME n
Proof
  Cases >>
  simp [smt_seq_indexof_aux_def, smt_seq_indexof_aux_empty,
        rich_listTheory.IS_PREFIX_APPEND]
QED

Theorem smt_seq_indexof_aux_none[local]:
  !s t n.
    (smt_seq_indexof_aux (t : 'a list) n s = NONE) <=>
    ~IS_SUBLIST s t
Proof
  Induct
  >- simp [smt_seq_indexof_aux_def,
           rich_listTheory.IS_SUBLIST_APPEND] >>
  Cases_on `t` >>
  simp [smt_seq_indexof_aux_def, rich_listTheory.IS_SUBLIST] >>
  metis_tac []
QED

Theorem smt_seq_indexof_oob[local]:
  &(LENGTH (s : 'a list)) < n ==> (smt_seq_indexof s t n = -1)
Proof
  rw [smt_seq_indexof_def] >>
  intLib.ARITH_TAC
QED

Theorem smt_seq_indexof_negative_start[local]:
  n < 0 ==> (smt_seq_indexof (s : 'a list) t n = -1)
Proof
  simp [smt_seq_indexof_def]
QED

Theorem smt_seq_indexof_empty:
  ((e : 'a list) = []) /\ 0 <= n /\ n <= &(LENGTH s) ==>
  (smt_seq_indexof s e n = n)
Proof
  rw [smt_seq_indexof_def, smt_seq_indexof_aux_empty] >>
  intLib.ARITH_TAC
QED

Theorem smt_seq_drop_no_self_sublist[local]:
  0 < n /\ n <= LENGTH (s : 'a list) ==>
  ~IS_SUBLIST (DROP n s) s
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  CCONTR_TAC >>
  fs [] >>
  qpat_x_assum `DROP n s = _` (mp_tac o AP_TERM ``LENGTH``) >>
  simp []
QED

Theorem smt_seq_indexof_self_zero[local]:
  smt_seq_indexof (s : 'a list) s 0 = smt_seq_indexof [] [] 0
Proof
  rw [smt_seq_indexof_def] >>
  simp [smt_seq_indexof_aux_self, smt_seq_indexof_aux_empty]
QED

Theorem smt_seq_indexof_self_positive[local]:
  smt_seq_indexof (s : 'a list) s (&(SUC n)) =
  smt_seq_indexof [] [] (&(SUC n))
Proof
  simp [smt_seq_indexof_def] >>
  Cases_on `LENGTH s < SUC n` >> simp [] >>
  `smt_seq_indexof_aux s (SUC n) (DROP (SUC n) s) = NONE` by
    (rw [smt_seq_indexof_aux_none] >>
     irule smt_seq_drop_no_self_sublist >> simp []) >>
  simp []
QED

Theorem smt_seq_indexof_self:
  smt_seq_indexof (s : 'a list) s n = smt_seq_indexof [] [] n
Proof
  Cases_on `n`
  >- (Cases_on `n'` >> fs [] >>
      ACCEPT_TAC smt_seq_indexof_self_positive)
  >- simp [smt_seq_indexof_negative_start]
  >- ACCEPT_TAC smt_seq_indexof_self_zero
QED

Theorem smt_seq_extract_suffix_inclusive[local]:
  0 <= n /\ n <= &(LENGTH (s : 'a list)) ==>
  (smt_seq_extract s n (&(LENGTH s)) = DROP (Num n) s)
Proof
  strip_tac >>
  `Num n <= LENGTH s` by intLib.ARITH_TAC >>
  Cases_on `Num n = LENGTH s`
  >- simp [smt_seq_extract_def] >>
  `Num n < LENGTH s` by decide_tac >>
  `~(n < 0)` by intLib.ARITH_TAC >>
  `s <> []` by (Cases_on `s` >> fs []) >>
  simp [smt_seq_extract_def, listTheory.TAKE_LENGTH_TOO_LONG]
QED

Theorem smt_seq_indexof_no_contains:
  ~IS_SUBLIST (smt_seq_extract (s : 'a list) n (&(LENGTH s))) t ==>
  (smt_seq_indexof s t n = -1)
Proof
  strip_tac >>
  Cases_on `n < 0`
  >- simp [smt_seq_indexof_negative_start] >>
  Cases_on `&(LENGTH s) < n`
  >- simp [smt_seq_indexof_oob] >>
  `0 <= n /\ n <= &(LENGTH s)` by intLib.ARITH_TAC >>
  `~IS_SUBLIST (DROP (Num n) s) t` by
    metis_tac [smt_seq_extract_suffix_inclusive] >>
  `smt_seq_indexof_aux t (Num n) (DROP (Num n) s) = NONE` by
    simp [smt_seq_indexof_aux_none] >>
  `~(LENGTH s < Num n)` by intLib.ARITH_TAC >>
  simp [smt_seq_indexof_def]
QED

Theorem smt_seq_contains_extract_bounds[local]:
  0 < LENGTH (t : 'a list) /\
  IS_SUBLIST (smt_seq_extract s n (&(LENGTH s))) t ==>
  0 <= n /\ n < &(LENGTH s)
Proof
  strip_tac >>
  `t <> []` by (Cases_on `t` >> fs []) >>
  Cases_on `n < 0`
  >- fs [smt_seq_extract_def, rich_listTheory.IS_SUBLIST_APPEND] >>
  Cases_on `&(LENGTH s) <= n`
  >- (`LENGTH s <= Num n` by intLib.ARITH_TAC >>
      fs [smt_seq_extract_def, rich_listTheory.IS_SUBLIST_APPEND]) >>
  intLib.ARITH_TAC
QED

Definition smt_seq_replace_raw_def:
  smt_seq_replace_raw (s : 'a list) t u =
    case smt_seq_indexof_aux t 0 s of
      NONE => s
    | SOME n => TAKE n s ++ u ++ DROP (n + LENGTH t) s
End

Definition smt_seq_replace_def:
  smt_seq_replace (s : 'a list) t u = smt_seq_replace_raw s t u
End

Theorem smt_seq_replace_self:
  smt_seq_replace (t : 'a list) t s = s
Proof
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smt_seq_indexof_aux_self]
QED

Theorem smt_seq_indexof_aux_split[local]:
  !s t n k.
    (smt_seq_indexof_aux (t : 'a list) n s = SOME k) ==>
    ?pre post. (s = pre ++ t ++ post) /\ (LENGTH pre + n = k)
Proof
  Induct
  >- (simp [smt_seq_indexof_aux_def] >> metis_tac []) >>
  rw [smt_seq_indexof_aux_def] >>
  Cases_on `IS_PREFIX (h::s) t`
  >- (fs [rich_listTheory.IS_PREFIX_APPEND] >>
      qexistsl [`[]`, `l`] >> simp []) >>
  fs [] >>
  first_x_assum drule >>
  strip_tac >>
  qexistsl [`h::pre`, `post`] >>
  simp []
QED

Theorem smt_seq_indexof_aux_pattern_length[local]:
  (smt_seq_indexof_aux (t : 'a list) n s = SOME k) ==>
  LENGTH t <= LENGTH s
Proof
  strip_tac >>
  drule smt_seq_indexof_aux_split >>
  strip_tac >>
  fs []
QED

Theorem smt_seq_is_prefix_append_short[local]:
  IS_PREFIX ((s : 'a list) ++ u) t /\ LENGTH t <= LENGTH s ==>
  IS_PREFIX s t
Proof
  metis_tac [rich_listTheory.IS_PREFIX_IMP_TAKE,
             rich_listTheory.IS_PREFIX_EQ_TAKE',
             listTheory.TAKE_APPEND1]
QED

Theorem smt_seq_is_prefix_append_right[local]:
  IS_PREFIX (s : 'a list) t ==> IS_PREFIX (s ++ u) t
Proof
  rw [rich_listTheory.IS_PREFIX_APPEND] >>
  qexists `l ++ u` >>
  simp [listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_indexof_aux_append_some[local]:
  !s t n k u.
    (smt_seq_indexof_aux (t : 'a list) n s = SOME k) ==>
    (smt_seq_indexof_aux t n (s ++ u) = SOME k)
Proof
  rpt gen_tac >>
  qid_spec_tac `n` >>
  Induct_on `s` >>
  rw [smt_seq_indexof_aux_def]
  >- simp [smt_seq_indexof_aux_empty]
  >- (`IS_PREFIX ((h::s) ++ u) t` by
        metis_tac [smt_seq_is_prefix_append_right] >>
      fs [])
  >- (`LENGTH t <= LENGTH s` by
        metis_tac [smt_seq_indexof_aux_pattern_length] >>
      mp_tac (Q.INST
        [`s` |-> `h::s`, `u` |-> `u`, `t` |-> `t`]
        smt_seq_is_prefix_append_short) >>
      simp [])
QED

Theorem smt_seq_indexof_concat_preserve[local]:
  0 <= n /\ n <= &(LENGTH (s : 'a list)) /\
  IS_SUBLIST (smt_seq_extract s n (&(LENGTH s))) t ==>
  (smt_seq_indexof (s ++ u) t n = smt_seq_indexof s t n)
Proof
  strip_tac >>
  `smt_seq_extract s n (&(LENGTH s)) = DROP (Num n) s` by
    metis_tac [smt_seq_extract_suffix_inclusive] >>
  `IS_SUBLIST (DROP (Num n) s) t` by metis_tac [] >>
  `?k. smt_seq_indexof_aux t (Num n) (DROP (Num n) s) = SOME k` by
    (Cases_on `smt_seq_indexof_aux t (Num n) (DROP (Num n) s)` >>
     fs [smt_seq_indexof_aux_none]) >>
  `Num n <= LENGTH s` by intLib.ARITH_TAC >>
  `DROP (Num n) (s ++ u) = DROP (Num n) s ++ u` by
    simp [listTheory.DROP_APPEND1] >>
  `smt_seq_indexof_aux t (Num n) (DROP (Num n) (s ++ u)) = SOME k` by
    metis_tac [smt_seq_indexof_aux_append_some] >>
  `~(n < 0)` by intLib.ARITH_TAC >>
  `~(LENGTH s < Num n) /\ ~(LENGTH (s ++ u) < Num n)` by
    (simp [] >> decide_tac) >>
  simp [smt_seq_indexof_def]
QED

Theorem smt_seq_indexof_concat_contains[local]:
  0 < LENGTH (t : 'a list) /\
  IS_SUBLIST (smt_seq_extract s n (&(LENGTH s))) t ==>
  (smt_seq_indexof (s ++ u) t n = smt_seq_indexof s t n)
Proof
  strip_tac >>
  `0 <= n /\ n < &(LENGTH s)` by
    metis_tac [smt_seq_contains_extract_bounds] >>
  `smt_seq_extract s n (&(LENGTH s)) = DROP (Num n) s` by
    (irule smt_seq_extract_suffix_inclusive >> intLib.ARITH_TAC) >>
  `IS_SUBLIST (DROP (Num n) s) t` by metis_tac [] >>
  `?k. smt_seq_indexof_aux t (Num n) (DROP (Num n) s) = SOME k` by
    (Cases_on `smt_seq_indexof_aux t (Num n) (DROP (Num n) s)` >>
     fs [smt_seq_indexof_aux_none]) >>
  `Num n <= LENGTH s` by intLib.ARITH_TAC >>
  `DROP (Num n) (s ++ u) = DROP (Num n) s ++ u` by
    simp [listTheory.DROP_APPEND1] >>
  `smt_seq_indexof_aux t (Num n) (DROP (Num n) (s ++ u)) = SOME k` by
    metis_tac [smt_seq_indexof_aux_append_some] >>
  `~(n < 0)` by intLib.ARITH_TAC >>
  `~(LENGTH s < Num n) /\ ~(LENGTH (s ++ u) < Num n)` by
    (simp [] >> decide_tac) >>
  simp [smt_seq_indexof_def]
QED

Theorem smt_seq_indexof_concat_contains2:
  0 < LENGTH (t : 'a list) /\
  IS_SUBLIST (smt_seq_extract s n (&(LENGTH s))) t ==>
  (smt_seq_indexof ((s ++ u) ++ v) t n = smt_seq_indexof s t n)
Proof
  metis_tac [smt_seq_indexof_concat_contains, listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_indexof_concat_occurrence[local]:
  smt_seq_indexof (((pre : 'a list) ++ t) ++ u) t 0 =
  smt_seq_indexof (pre ++ t) t 0
Proof
  irule smt_seq_indexof_concat_preserve >>
  conj_tac
  >-
   (`smt_seq_extract (pre ++ t) 0 (&(LENGTH (pre ++ t))) = pre ++ t` by
      (irule smt_seq_extract_full >> simp []) >>
    asm_rewrite_tac [] >>
    rw [rich_listTheory.IS_SUBLIST_APPEND] >>
    qexistsl [`pre`, `[]`] >>
    simp []) >>
  simp []
QED

Theorem smt_seq_indexof_known_occurrence_suffix:
  smt_seq_indexof (((pre : 'a list) ++ t) ++ suffix) t 0 =
  smt_seq_indexof (pre ++ t) t 0
Proof
  simp [smt_seq_indexof_concat_occurrence]
QED

Theorem smt_seq_indexof_suffix_equal:
  n <= &(LENGTH (s : 'a list)) /\ n <= &(LENGTH r) /\
  (smt_seq_extract s n (&(LENGTH s)) =
    smt_seq_extract r n (&(LENGTH r))) ==>
  (smt_seq_indexof s t n = smt_seq_indexof r t n)
Proof
  strip_tac >>
  Cases_on `n < 0`
  >- simp [smt_seq_indexof_negative_start] >>
  `0 <= n` by intLib.ARITH_TAC >>
  `smt_seq_extract s n (&(LENGTH s)) = DROP (Num n) s` by
    metis_tac [smt_seq_extract_suffix_inclusive] >>
  `smt_seq_extract r n (&(LENGTH r)) = DROP (Num n) r` by
    metis_tac [smt_seq_extract_suffix_inclusive] >>
  `DROP (Num n) s = DROP (Num n) r` by metis_tac [] >>
  `~(n < 0)` by intLib.ARITH_TAC >>
  `~(LENGTH s < Num n) /\ ~(LENGTH r < Num n)` by
    (simp [] >> intLib.ARITH_TAC) >>
  simp [smt_seq_indexof_def]
QED

Theorem smt_seq_contains_trans[local]:
  IS_SUBLIST (s : 'a list) t /\ IS_SUBLIST t u ==>
  IS_SUBLIST s u
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  metis_tac [listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_extract_sublist:
  IS_SUBLIST (s : 'a list) (smt_seq_extract s i n)
Proof
  rw [smt_seq_extract_def, rich_listTheory.IS_SUBLIST_APPEND]
  >- (qexistsl [`[]`, `s`] >> simp [])
  >- (qexistsl [`[]`, `s`] >> simp [])
  >- (qexistsl [`[]`, `s`] >> simp []) >>
  qexistsl [`TAKE (Num i) s`, `DROP (Num n) (DROP (Num i) s)`] >>
  metis_tac [listTheory.TAKE_DROP, listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_extract_contains_contra:
  ~IS_SUBLIST (t : 'a list) s ==>
  ~IS_SUBLIST (smt_seq_extract t n m) s
Proof
  metis_tac [smt_seq_extract_sublist, smt_seq_contains_trans]
QED

Theorem smt_seq_extract_short_self_count:
  LENGTH (x : 'a list) <= 1 ==>
  (smt_seq_extract x n n = [])
Proof
  strip_tac >>
  Cases_on `n <= 0`
  >- simp [smt_seq_extract_def] >>
  `1 <= n` by intLib.ARITH_TAC >>
  `&(LENGTH x) <= n` by (simp [] >> intLib.ARITH_TAC) >>
  metis_tac [smt_seq_extract_empty_start]
QED

Theorem smt_seq_extract_concat_left_bound[local]:
  n + m <= &(LENGTH (s1 : 'a list)) ==>
  (smt_seq_extract (s1 ++ s2) n m = smt_seq_extract s1 n m)
Proof
  strip_tac >>
  Cases_on `n < 0 \/ m <= 0`
  >- fs [smt_seq_extract_def] >>
  `0 <= n /\ 0 < m` by intLib.ARITH_TAC >>
  `Num n + Num m <= LENGTH s1 /\ Num n <= LENGTH s1` by
    (simp [] >> intLib.ARITH_TAC) >>
  `Num n < LENGTH s1` by intLib.ARITH_TAC >>
  `Num m <= LENGTH (DROP (Num n) s1)` by
    simp [listTheory.LENGTH_DROP] >>
  simp [smt_seq_extract_def, listTheory.DROP_APPEND1,
        listTheory.TAKE_APPEND1]
QED

Theorem TAKE_NUM_INT_APPEND[local]:
  &(LENGTH (s1 : 'a list)) <= n ==>
  (TAKE (Num n) (s1 ++ tail) =
   s1 ++ TAKE (Num (n - &(LENGTH s1))) tail)
Proof
  strip_tac >>
  `0 <= n /\ 0 <= n - &(LENGTH s1)` by intLib.ARITH_TAC >>
  `LENGTH s1 <= Num n` by intLib.ARITH_TAC >>
  `Num n - LENGTH s1 = Num (n - &(LENGTH s1))` by
    intLib.ARITH_TAC >>
  simp [rich_listTheory.TAKE_APPEND,
        listTheory.TAKE_LENGTH_TOO_LONG]
QED

Theorem INT_EQ_ZERO_FROM_BOUNDS[local]:
  0 <= (x : int) /\ x <= 0 ==> (x = 0)
Proof
  intLib.ARITH_TAC
QED

Theorem INT_ZERO_LET_TRANS[local]:
  !x y : int. 0 <= x /\ x < y ==> 0 < y
Proof
  intLib.ARITH_TAC
QED

Theorem INT_ZERO_LTE_TRANS[local]:
  !x y : int. 0 < x /\ x <= y ==> 0 < y
Proof
  intLib.ARITH_TAC
QED

Theorem smt_seq_extract_concat_left_bound2:
  n + m <= &(LENGTH (s1 : 'a list)) ==>
  (smt_seq_extract ((s1 ++ s2) ++ s3) n m = smt_seq_extract s1 n m)
Proof
  metis_tac [smt_seq_extract_concat_left_bound,
             listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_extract_body_concat_left_bound2:
  n + m <= &(LENGTH (s1 : 'a list)) ==>
  ((if n < 0 \/ m <= 0 \/ LENGTH ((s1 ++ s2) ++ s3) <= Num n
    then [] else TAKE (Num m) (DROP (Num n) ((s1 ++ s2) ++ s3))) =
   (if n < 0 \/ m <= 0 \/ LENGTH s1 <= Num n
    then [] else TAKE (Num m) (DROP (Num n) s1)))
Proof
  simp [GSYM smt_seq_extract_def,
        smt_seq_extract_concat_left_bound2]
QED

Theorem smt_seq_extract_concat_prefix_bound:
  &(LENGTH (s1 : 'a list)) <= n ==>
  (smt_seq_extract (s1 ++ tail) 0 n =
   s1 ++ smt_seq_extract tail 0 (n - &(LENGTH s1)))
Proof
  strip_tac >>
  Cases_on `s1`
  >- simp [smt_seq_extract_def] >>
  `0 < n` by
    (irule integerTheory.INT_LTE_TRANS >>
     qexists_tac `&(LENGTH (h::t))` >> simp []) >>
  `~(n <= 0)` by fs [integerTheory.INT_NOT_LE] >>
  `0 <= n - &(LENGTH (h::t))` by intLib.ARITH_TAC >>
  drule TAKE_NUM_INT_APPEND >>
  disch_then (qspec_then `tail` assume_tac) >>
  Cases_on `tail`
  >- fs [smt_seq_extract_def] >>
  Cases_on `n - &(LENGTH (h::t)) <= 0`
  >- (`n - &(LENGTH (h::t)) = 0` by
        metis_tac [INT_EQ_ZERO_FROM_BOUNDS] >>
      fs [smt_seq_extract_def]) >>
  fs [smt_seq_extract_def]
QED

Theorem smt_seq_extract_count_normalize:
  &(LENGTH (s : 'a list)) <= m ==>
  (smt_seq_extract s n m = smt_seq_extract s n (&(LENGTH s)))
Proof
  strip_tac >>
  Cases_on `n < 0`
  >- simp [smt_seq_extract_def] >>
  `0 <= n` by intLib.ARITH_TAC >>
  Cases_on `&(LENGTH s) <= n`
  >- simp [smt_seq_extract_empty_start] >>
  `n < &(LENGTH s)` by fs [integerTheory.INT_NOT_LE] >>
  `(0 : int) < &(LENGTH s)` by
    ACCEPT_TAC
      (MATCH_MP (Q.SPECL [`n`, `&(LENGTH s)`]
                   INT_ZERO_LET_TRANS)
         (CONJ (ASSUME ``(0 : int) <= n``)
               (ASSUME ``(n : int) < &(LENGTH s)``))) >>
  `0 < m` by
    ACCEPT_TAC
      (MATCH_MP (Q.SPECL [`&(LENGTH s)`, `m`]
                   INT_ZERO_LTE_TRANS)
         (CONJ (ASSUME ``(0 : int) < &(LENGTH s)``)
               (ASSUME ``&(LENGTH s) <= (m : int)``))) >>
  `LENGTH s <= Num m` by intLib.ARITH_TAC >>
  `LENGTH (DROP (Num n) s) <= Num m /\
   LENGTH (DROP (Num n) s) <= LENGTH s` by
    simp [listTheory.LENGTH_DROP] >>
  simp [smt_seq_extract_def, listTheory.TAKE_LENGTH_TOO_LONG] >>
  `~(m <= 0)` by intLib.ARITH_TAC >>
  `~(LENGTH s <= Num n)` by intLib.ARITH_TAC >>
  `s <> []` by (Cases_on `s` >> fs []) >>
  simp []
QED

Theorem smt_seq_replace_take_splice[local]:
  !pre t post. TAKE (LENGTH pre) (pre ++ t ++ post) = pre
Proof
  Induct >> simp []
QED

Theorem smt_seq_replace_drop_splice[local]:
  !pre t post.
    DROP (LENGTH pre + LENGTH t) (pre ++ t ++ post) = post
Proof
  metis_tac [listTheory.LENGTH_APPEND, listTheory.APPEND_ASSOC,
             rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem smt_seq_replace_splice_identity[local]:
  TAKE (LENGTH pre) (pre ++ t ++ post) ++ t ++
  DROP (LENGTH pre + LENGTH t) (pre ++ t ++ post) =
  pre ++ t ++ post
Proof
  simp [smt_seq_replace_take_splice, smt_seq_replace_drop_splice]
QED

Theorem smt_seq_replace_id:
  smt_seq_replace (s : 'a list) t t = s
Proof
  rw [smt_seq_replace_def, smt_seq_replace_raw_def] >>
  Cases_on `smt_seq_indexof_aux t 0 s` >> simp [] >>
  drule smt_seq_indexof_aux_split >>
  strip_tac >>
  qpat_x_assum `LENGTH pre + 0 = x` (SUBST_ALL_TAC o SYM) >>
  simp [smt_seq_replace_splice_identity]
QED

Theorem smt_seq_replace_prefix:
  smt_seq_replace ((t : 'a list) ++ rest) t r = r ++ rest
Proof
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smt_seq_indexof_aux_prefix,
        rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem smt_seq_replace_empty:
  smt_seq_replace (t : 'a list) [] s = s ++ t
Proof
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smt_seq_indexof_aux_empty]
QED

Theorem smt_seq_replace_absent:
  ~IS_SUBLIST (s : 'a list) t ==> (smt_seq_replace s t r = s)
Proof
  strip_tac >>
  `smt_seq_indexof_aux t 0 s = NONE` by
    metis_tac [smt_seq_indexof_aux_none] >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def]
QED

Theorem smt_seq_replace_raw_absent[local]:
  ~IS_SUBLIST (s : 'a list) t ==>
  (smt_seq_replace_raw s t u = s)
Proof
  strip_tac >>
  `smt_seq_indexof_aux t 0 s = NONE` by
    metis_tac [smt_seq_indexof_aux_none] >>
  simp [smt_seq_replace_raw_def]
QED

Theorem smt_seq_replace_raw_hit[local]:
  IS_SUBLIST (s : 'a list) t ==>
  ?pre post.
    (s = pre ++ t ++ post) /\
    (smt_seq_replace_raw s t u = pre ++ u ++ post)
Proof
  strip_tac >>
  Cases_on `smt_seq_indexof_aux t 0 s` >>
  fs [smt_seq_indexof_aux_none] >>
  drule smt_seq_indexof_aux_split >>
  strip_tac >>
  qpat_x_assum `LENGTH pre + 0 = x` (SUBST_ALL_TAC o SYM) >>
  qexistsl [`pre`, `post`] >>
  simp [smt_seq_replace_raw_def, smt_seq_replace_take_splice,
        smt_seq_replace_drop_splice]
QED

Theorem smt_seq_replace_contains_replacement:
  IS_SUBLIST (smt_seq_replace (s : 'a list) t u) u <=>
  IS_SUBLIST s t \/ IS_SUBLIST s u
Proof
  rw [smt_seq_replace_def] >>
  Cases_on `IS_SUBLIST s t`
  >- (drule_then (qspec_then `u` strip_assume_tac)
        smt_seq_replace_raw_hit >>
      rw [] >>
      rw [rich_listTheory.IS_SUBLIST_APPEND] >>
      qexistsl [`pre`, `post`] >> simp []) >>
  simp [smt_seq_replace_raw_absent]
QED

Theorem smt_seq_replace_preserves_contains:
  IS_SUBLIST (s : 'a list) u /\ IS_SUBLIST r u ==>
  IS_SUBLIST (smt_seq_replace s t r) u
Proof
  Cases_on `IS_SUBLIST s t`
  >- metis_tac [smt_seq_replace_contains_replacement,
                smt_seq_contains_trans] >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_avoids_outer:
  ~IS_SUBLIST (s : 'a list) t /\ ~IS_SUBLIST s u ==>
  ~IS_SUBLIST s (smt_seq_replace t r u)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST t r`
  >- (CCONTR_TAC >>
      `IS_SUBLIST (smt_seq_replace t r u) u` by
        metis_tac [smt_seq_replace_contains_replacement] >>
      metis_tac [smt_seq_contains_trans]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_contains_refl[local]:
  IS_SUBLIST (s : 'a list) s
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`[]`, `[]`] >> simp []
QED

Theorem smt_seq_contains_length_bound[local]:
  IS_SUBLIST (s : 'a list) t ==> LENGTH t <= LENGTH s
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >> simp []
QED

Theorem smt_seq_contains_length_equal[local]:
  IS_SUBLIST (s : 'a list) t /\ (LENGTH s = LENGTH t) ==> (s = t)
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  `!a b c : num.
     (a + (b + c) = c) ==> (a = 0) /\ (b = 0)` by decide_tac >>
  `(LENGTH l = 0) /\ (LENGTH l' = 0)` by
    (qpat_x_assum `!a b c. _` (mp_tac o
       Q.SPECL [`LENGTH l`, `LENGTH l'`, `LENGTH t`]) >>
     impl_tac >- fs [] >>
     simp []) >>
  fs []
QED

Theorem smt_seq_contains_antisym[local]:
  IS_SUBLIST (s : 'a list) t /\ IS_SUBLIST t s ==> (s = t)
Proof
  metis_tac [smt_seq_contains_length_bound,
             smt_seq_contains_length_equal,
             arithmeticTheory.LESS_EQUAL_ANTISYM]
QED

Theorem smt_seq_replace_self_nil_forward[local]:
  (smt_seq_replace (x : 'a list) y x = []) ==> (x = [])
Proof
  strip_tac >>
  `IS_SUBLIST (smt_seq_replace x y x) x` by
    simp [smt_seq_replace_contains_replacement,
          smt_seq_contains_refl] >>
  fs [rich_listTheory.IS_SUBLIST_APPEND] >>
  metis_tac [listTheory.APPEND_eq_NIL]
QED

Theorem smt_seq_replace_self_nil_reverse[local]:
  ((x : 'a list) = []) ==> (smt_seq_replace x y x = [])
Proof
  strip_tac >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smt_seq_indexof_aux_def] >>
  BasicProvers.every_case_tac >> simp []
QED

Theorem smt_seq_replace_self_empty_eq:
  (LENGTH (empty : 'a list) = 0) ==>
  ((smt_seq_replace x y x = empty) <=> (x = empty))
Proof
  Cases_on `empty` >>
  simp [] >>
  metis_tac [smt_seq_replace_self_nil_forward,
             smt_seq_replace_self_nil_reverse]
QED

Theorem smt_seq_replace_self_source_reverse[local]:
  (smt_seq_replace (x : 'a list) y x = y) ==> (x = y)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (`IS_SUBLIST (smt_seq_replace x y x) x` by
        metis_tac [smt_seq_replace_contains_replacement,
                   smt_seq_contains_refl] >>
      `IS_SUBLIST y x` by metis_tac [] >>
      metis_tac [smt_seq_contains_antisym]) >>
  fs [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_self_source_eq:
  (smt_seq_replace (x : 'a list) y x = y) <=> (x = y)
Proof
  metis_tac [smt_seq_replace_self,
             smt_seq_replace_self_source_reverse]
QED

Theorem smt_seq_replace_self_contains:
  IS_SUBLIST (smt_seq_replace (x : 'a list) y x) y <=>
  IS_SUBLIST x y
Proof
  Cases_on `IS_SUBLIST x y`
  >- (`IS_SUBLIST (smt_seq_replace x y x) x` by
        metis_tac [smt_seq_replace_contains_replacement,
                   smt_seq_contains_refl] >>
      metis_tac [smt_seq_contains_trans]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_self_target:
  LENGTH (x : 'a list) <= LENGTH y ==>
  (smt_seq_replace x y x = x)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (`x = y` by
        metis_tac [smt_seq_contains_length_bound,
                   smt_seq_contains_length_equal,
                   arithmeticTheory.LESS_EQUAL_ANTISYM] >>
      simp [smt_seq_replace_self]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_source_target_absent:
  ~IS_SUBLIST (z : 'a list) w ==>
  (smt_seq_replace x w (smt_seq_replace z x y) =
   smt_seq_replace x w z)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x w`
  >- (`~IS_SUBLIST z x` by metis_tac [smt_seq_contains_trans] >>
      simp [smt_seq_replace_absent]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_target_self:
  smt_seq_replace (x : 'a list) y (smt_seq_replace y x y) = x
Proof
  Cases_on `IS_SUBLIST x y`
  >- (Cases_on `IS_SUBLIST y x`
      >- (`x = y` by metis_tac [smt_seq_contains_antisym] >>
          simp [smt_seq_replace_self]) >>
      simp [smt_seq_replace_absent, smt_seq_replace_id]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_target_absent:
  ~IS_SUBLIST (x : 'a list) z ==>
  (smt_seq_replace x y (smt_seq_replace y z w) = x)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (`~IS_SUBLIST y z` by
        (CCONTR_TAC >> metis_tac [smt_seq_contains_trans]) >>
      simp [smt_seq_replace_absent, smt_seq_replace_id]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_source_self:
  smt_seq_replace (x : 'a list) (smt_seq_replace y x y) z =
  smt_seq_replace x y z
Proof
  Cases_on `IS_SUBLIST x y`
  >- (`~IS_SUBLIST y x \/ (x = y)` by
        metis_tac [smt_seq_contains_antisym] >>
      fs [smt_seq_replace_absent, smt_seq_replace_self]) >>
  `IS_SUBLIST (smt_seq_replace y x y) y` by
    metis_tac [smt_seq_replace_contains_replacement,
               smt_seq_contains_refl] >>
  `~IS_SUBLIST x (smt_seq_replace y x y)` by
    (CCONTR_TAC >> metis_tac [smt_seq_contains_trans]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_source_inverse_absent1:
  ~IS_SUBLIST (y : 'a list) z ==>
  (smt_seq_replace x (smt_seq_replace y x z) y =
   smt_seq_replace x y y)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST y x`
  >- (`IS_SUBLIST (smt_seq_replace y x z) z` by
        metis_tac [smt_seq_replace_contains_replacement] >>
      `~IS_SUBLIST x (smt_seq_replace y x z)` by
        (CCONTR_TAC >>
         `IS_SUBLIST x z` by metis_tac [smt_seq_contains_trans] >>
         metis_tac [smt_seq_contains_trans]) >>
      `~IS_SUBLIST x y \/ (x = y)` by
        metis_tac [smt_seq_contains_antisym] >>
      fs [smt_seq_replace_absent, smt_seq_replace_id]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_source_inverse_absent2:
  ~IS_SUBLIST (y : 'a list) z ==>
  (smt_seq_replace x (smt_seq_replace y x z) x =
   smt_seq_replace x y x)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST y x`
  >- (`IS_SUBLIST (smt_seq_replace y x z) z` by
        metis_tac [smt_seq_replace_contains_replacement] >>
      `~IS_SUBLIST x (smt_seq_replace y x z)` by
        (CCONTR_TAC >>
         `IS_SUBLIST x z` by metis_tac [smt_seq_contains_trans] >>
         metis_tac [smt_seq_contains_trans]) >>
      `~IS_SUBLIST x y \/ (x = y)` by
        metis_tac [smt_seq_contains_antisym] >>
      fs [smt_seq_replace_absent, smt_seq_replace_self]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_source_inverse_absent3:
  ~IS_SUBLIST (x : 'a list) z /\ ~IS_SUBLIST x w ==>
  (smt_seq_replace x (smt_seq_replace y z w) u =
   smt_seq_replace x y u)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST y z`
  >- (`IS_SUBLIST (smt_seq_replace y z w) w` by
        metis_tac [smt_seq_replace_contains_replacement] >>
      `~IS_SUBLIST x (smt_seq_replace y z w)` by
        (CCONTR_TAC >> metis_tac [smt_seq_contains_trans]) >>
      `~IS_SUBLIST x y` by
        (CCONTR_TAC >> metis_tac [smt_seq_contains_trans]) >>
      simp [smt_seq_replace_absent]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_nested_dual_self:
  smt_seq_replace (x : 'a list) (smt_seq_replace x y x) x = x
Proof
  irule smt_seq_replace_self_target >>
  `IS_SUBLIST (smt_seq_replace x y x) x` by
    metis_tac [smt_seq_replace_contains_replacement,
               smt_seq_contains_refl] >>
  metis_tac [smt_seq_contains_length_bound]
QED

Theorem smt_seq_replace_nested_dual_ite1:
  ~IS_SUBLIST (x : 'a list) z ==>
  (smt_seq_replace x (smt_seq_replace x y z) w =
   if IS_SUBLIST x y then x else w)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (`IS_SUBLIST (smt_seq_replace x y z) z` by
        metis_tac [smt_seq_replace_contains_replacement] >>
      `~IS_SUBLIST x (smt_seq_replace x y z)` by
        (CCONTR_TAC >> metis_tac [smt_seq_contains_trans]) >>
      simp [smt_seq_replace_absent]) >>
  simp [smt_seq_replace_absent, smt_seq_replace_self]
QED

Theorem smt_seq_append_prefix_of_length[local]:
  (a ++ b = c ++ d) /\ LENGTH c <= LENGTH a ==>
  ?e. a = c ++ e
Proof
  rw [listTheory.APPEND_EQ_APPEND] >>
  fs [] >>
  Cases_on `l` >>
  fs []
QED

Theorem smt_seq_suffix_factor_base[local]:
  (y ++ b = c ++ z ++ b ++ d) ==> IS_SUBLIST y z
Proof
  strip_tac >>
  `LENGTH (c ++ z) <= LENGTH y` by
    (qpat_x_assum `_ = _` (mp_tac o AP_TERM ``LENGTH``) >>
     simp [] >> decide_tac) >>
  `?e. y = (c ++ z) ++ e` by
    metis_tac [smt_seq_append_prefix_of_length,
               listTheory.APPEND_ASSOC] >>
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`c`, `e`] >>
  simp []
QED

Theorem smt_seq_replace_factor_comparable[local]:
  (a ++ y ++ b = c ++ a ++ z ++ b ++ d) ==>
  IS_SUBLIST y z \/ IS_SUBLIST z y
Proof
  qid_spec_tac `c` >>
  Induct_on `a`
  >- (gen_tac >>
      strip_tac >>
      `y ++ b = c ++ z ++ b ++ d` by
        (qpat_x_assum `_ = _` mp_tac >>
         simp [listTheory.APPEND_ASSOC]) >>
      disj1_tac >>
      irule smt_seq_suffix_factor_base >>
      qexistsl [`b`, `c`, `d`] >>
      simp []) >>
  rpt gen_tac >>
  Cases_on `c`
  >- (simp [listTheory.APPEND_ASSOC] >>
      strip_tac >>
      disj1_tac >>
      irule smt_seq_suffix_factor_base >>
      qexistsl [`b`, `[]`, `d`] >>
      simp []) >>
  strip_tac >>
  fs [listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_replace_raw_incomparable[local]:
  IS_SUBLIST (s : 'a list) t /\ ~IS_SUBLIST t u /\ ~IS_SUBLIST u t ==>
  ~IS_SUBLIST s (smt_seq_replace_raw s t u)
Proof
  strip_tac >>
  drule_then (qspec_then `u` strip_assume_tac)
    smt_seq_replace_raw_hit >>
  CCONTR_TAC >>
  fs [] >>
  qpat_x_assum `IS_SUBLIST s (smt_seq_replace_raw s t u)`
    (mp_tac o REWRITE_RULE [rich_listTheory.IS_SUBLIST_APPEND]) >>
  strip_tac >>
  qpat_x_assum `s = pre ++ t ++ post` SUBST_ALL_TAC >>
  qpat_x_assum
    `smt_seq_replace_raw (pre ++ t ++ post) t u = pre ++ u ++ post`
    SUBST_ALL_TAC >>
  fs [listTheory.APPEND_ASSOC] >>
  qpat_x_assum
    `pre ++ t ++ post = _ ++ pre ++ u ++ post ++ _`
    (mp_tac o MATCH_MP smt_seq_replace_factor_comparable) >>
  simp [rich_listTheory.IS_SUBLIST_APPEND]
QED

Theorem smt_seq_replace_incomparable_not_contained[local]:
  IS_SUBLIST (x : 'a list) y /\
  ~IS_SUBLIST y z /\ ~IS_SUBLIST z y ==>
  ~IS_SUBLIST x (smt_seq_replace x y z)
Proof
  rw [smt_seq_replace_def] >>
  metis_tac [smt_seq_replace_raw_incomparable]
QED

Theorem smt_seq_replace_nested_dual_ite2:
  ~IS_SUBLIST (y : 'a list) z /\ ~IS_SUBLIST z y ==>
  (smt_seq_replace x (smt_seq_replace x y z) w =
   if IS_SUBLIST x y then x else w)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (`~IS_SUBLIST x (smt_seq_replace x y z)` by
        metis_tac [smt_seq_replace_incomparable_not_contained] >>
      simp [smt_seq_replace_absent]) >>
  simp [smt_seq_replace_absent, smt_seq_replace_self]
QED

Theorem smt_seq_replace_pattern_self_contains:
  IS_SUBLIST (s : 'a list) (smt_seq_replace t s t) <=>
  IS_SUBLIST s t
Proof
  Cases_on `IS_SUBLIST t s`
  >- (eq_tac
      >- (strip_tac >>
          `IS_SUBLIST (smt_seq_replace t s t) t` by
            metis_tac [smt_seq_replace_contains_replacement,
                       smt_seq_contains_refl] >>
          metis_tac [smt_seq_contains_trans]) >>
      strip_tac >>
      `s = t` by metis_tac [smt_seq_contains_antisym] >>
      simp [smt_seq_replace_self, smt_seq_contains_refl]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_empty_source_contains:
  (LENGTH (empty : 'a list) = 0) ==>
  (IS_SUBLIST s (smt_seq_replace empty s t) <=>
   (empty = smt_seq_replace empty s t))
Proof
  rw [] >>
  Cases_on `s`
  >- simp [smt_seq_replace_def, smt_seq_replace_raw_def,
           smt_seq_indexof_aux_def, rich_listTheory.IS_SUBLIST_APPEND] >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_def,
        smt_seq_indexof_aux_def, rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`[]`, `h::t'`] >> simp []
QED

Theorem smt_seq_indexof_zero_nonnegative[local]:
  (0 <= smt_seq_indexof (s : 'a list) t 0 <=> IS_SUBLIST s t)
Proof
  rw [smt_seq_indexof_def] >>
  eq_tac
  >- (Cases_on `smt_seq_indexof_aux t 0 s` >>
      simp [] >>
      drule smt_seq_indexof_aux_split >>
      strip_tac >>
      rw [rich_listTheory.IS_SUBLIST_APPEND] >>
      qexistsl [`pre`, `post`] >>
      simp [])
  >- (strip_tac >>
      Cases_on `smt_seq_indexof_aux t 0 s` >>
      fs [smt_seq_indexof_aux_none])
QED

Theorem smt_seq_replace_raw_append_some[local]:
  (smt_seq_indexof_aux (t : 'a list) 0 s = SOME n) ==>
  (smt_seq_replace_raw (s ++ u) t r =
   smt_seq_replace_raw s t r ++ u)
Proof
  strip_tac >>
  `n + LENGTH t <= LENGTH s` by
    (drule smt_seq_indexof_aux_split >> strip_tac >> fs []) >>
  `smt_seq_indexof_aux t 0 (s ++ u) = SOME n` by
    metis_tac [smt_seq_indexof_aux_append_some] >>
  asm_rewrite_tac [smt_seq_replace_raw_def] >>
  simp [listTheory.TAKE_APPEND1, listTheory.DROP_APPEND1,
        listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_replace_concat_after_match[local]:
  IS_SUBLIST (s : 'a list) t ==>
  (smt_seq_replace (s ++ u) t r = smt_seq_replace s t r ++ u)
Proof
  strip_tac >>
  Cases_on `smt_seq_indexof_aux t 0 s`
  >- fs [smt_seq_indexof_aux_none] >>
  simp [smt_seq_replace_def, smt_seq_replace_raw_append_some]
QED

Theorem smt_seq_replace_known_match_suffix:
  smt_seq_replace ((prefix ++ needle) ++ suffix) needle replacement =
  smt_seq_replace (prefix ++ needle) needle replacement ++ suffix
Proof
  irule smt_seq_replace_concat_after_match >>
  simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`prefix`, `[]`] >>
  simp []
QED

Theorem smt_seq_is_sublist_singleton[local]:
  IS_SUBLIST (s : 'a list) [h] <=> MEM h s
Proof
  Induct_on `s` >>
  simp [rich_listTheory.IS_SUBLIST, boolTheory.EQ_SYM_EQ]
QED

Theorem smt_seq_is_sublist_append_len_one[local]:
  (LENGTH (sub : 'a list) = 1) ==>
  (IS_SUBLIST (s ++ t) sub <=>
   IS_SUBLIST s sub \/ IS_SUBLIST t sub)
Proof
  Cases_on `sub` >> fs [] >>
  Cases_on `t'` >>
  simp [smt_seq_is_sublist_singleton]
QED

Theorem smt_seq_replace_raw_contains_len_one[local]:
  (LENGTH (w : 'a list) = 1) /\ ~IS_SUBLIST y w ==>
  (IS_SUBLIST (smt_seq_replace_raw x y z) w <=>
   IS_SUBLIST x w \/ (IS_SUBLIST x y /\ IS_SUBLIST z w))
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST x y`
  >- (drule_then (qspec_then `z` strip_assume_tac)
        smt_seq_replace_raw_hit >>
      rw [] >>
      simp [smt_seq_is_sublist_append_len_one] >>
      tautLib.TAUT_TAC) >>
  simp [smt_seq_replace_raw_absent]
QED

Theorem smt_seq_replace_contains_len_one:
  (LENGTH (w : 'a list) = 1) /\ ~IS_SUBLIST y w ==>
  (IS_SUBLIST (smt_seq_replace x y z) w <=>
   IS_SUBLIST x w \/ (IS_SUBLIST x y /\ IS_SUBLIST z w))
Proof
  strip_tac >>
  rw [smt_seq_replace_def] >>
  metis_tac [smt_seq_replace_raw_contains_len_one]
QED

Theorem smt_seq_replace_self_contains_len_one:
  (LENGTH (w : 'a list) = 1) ==>
  (IS_SUBLIST (smt_seq_replace x y x) w <=> IS_SUBLIST x w)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST y w`
  >- (Cases_on `IS_SUBLIST x y`
      >- (`IS_SUBLIST x w` by metis_tac [smt_seq_contains_trans] >>
          `IS_SUBLIST (smt_seq_replace x y x) x` by
            metis_tac [smt_seq_replace_contains_replacement,
                       smt_seq_contains_refl] >>
          metis_tac [smt_seq_contains_trans]) >>
      simp [smt_seq_replace_absent]) >>
  metis_tac [smt_seq_replace_contains_len_one]
QED

Theorem smt_seq_replace_concat_contained_suffix[local]:
  (LENGTH (t : 'a list) = 1) /\ IS_SUBLIST s u ==>
  (smt_seq_replace (s ++ u) t r = smt_seq_replace s t r ++ u)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST s t`
  >- simp [smt_seq_replace_concat_after_match] >>
  Cases_on `t` >> fs [] >>
  qpat_x_assum `t' = []` SUBST_ALL_TAC >>
  fs [smt_seq_is_sublist_singleton,
      rich_listTheory.IS_SUBLIST_APPEND, listTheory.MEM_APPEND] >>
  qpat_x_assum `s = _` SUBST_ALL_TAC >>
  fs [listTheory.MEM_APPEND, smt_seq_replace_absent,
      smt_seq_is_sublist_singleton]
QED

Theorem smt_seq_replace_repeated_segment_suffix:
  (LENGTH (sub : 'a list) = 1) ==>
  (smt_seq_replace ((prefix ++ middle ++ suffix) ++ middle) sub replacement =
   smt_seq_replace (prefix ++ middle ++ suffix) sub replacement ++ middle)
Proof
  strip_tac >>
  irule smt_seq_replace_concat_contained_suffix >>
  simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexistsl [`prefix`, `suffix`] >>
  simp [listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_replace_find:
  0 <= smt_seq_indexof (s : 'a list) t 0 ==>
  (smt_seq_replace s t r =
   (smt_seq_extract s 0 (smt_seq_indexof s t 0) ++ r) ++
   smt_seq_extract s
     (smt_seq_indexof s t 0 + &(LENGTH t)) (&(LENGTH s)))
Proof
  strip_tac >>
  fs [smt_seq_indexof_def] >>
  Cases_on `smt_seq_indexof_aux t 0 s` >> fs [] >>
  drule smt_seq_indexof_aux_split >>
  strip_tac >>
  qpat_x_assum `LENGTH pre + 0 = x` (SUBST_ALL_TAC o SYM) >>
  fs [smt_seq_replace_def, smt_seq_replace_raw_def,
      smt_seq_extract_def, listTheory.TAKE_APPEND1,
      rich_listTheory.TAKE_LENGTH_APPEND,
      rich_listTheory.DROP_LENGTH_APPEND,
      listTheory.APPEND_ASSOC] >>
  Cases_on `pre` >> Cases_on `t` >> Cases_on `post` >>
  simp [smt_seq_extract_def, integerTheory.INT_OF_NUM_ADD,
        rich_listTheory.DROP_LENGTH_APPEND,
        listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_replace_find_append:
  0 <= smt_seq_indexof (s : 'a list) t 0 ==>
  (smt_seq_replace (s ++ u) t r =
   smt_seq_extract s 0 (smt_seq_indexof s t 0) ++
   (r ++
    (smt_seq_extract s
       (smt_seq_indexof s t 0 + &(LENGTH t)) (&(LENGTH s)) ++ u)))
Proof
  metis_tac [smt_seq_indexof_zero_nonnegative,
             smt_seq_replace_concat_after_match,
             smt_seq_replace_find, listTheory.APPEND_ASSOC]
QED

Theorem smt_seq_indexof_aux_suc[local]:
  !s t n.
    smt_seq_indexof_aux t (SUC n) s =
    OPTION_MAP SUC (smt_seq_indexof_aux t n s)
Proof
  Induct >> Cases_on `t` >> rw [smt_seq_indexof_aux_def] >> simp []
QED

Theorem smt_seq_replace_raw_eq_source_pattern[local]:
  IS_SUBLIST (s : 'a list) t /\
  (smt_seq_replace_raw s t r = s) ==> (r = t)
Proof
  strip_tac >>
  drule_then (qspec_then `r` strip_assume_tac)
    smt_seq_replace_raw_hit >>
  `pre ++ r ++ post = pre ++ t ++ post` by metis_tac [] >>
  `r ++ post = t ++ post` by metis_tac [listTheory.APPEND_11] >>
  metis_tac [listTheory.APPEND_11]
QED

Theorem smt_seq_replace_no_change_reverse[local]:
  y <> (z : 'a list) /\ (smt_seq_replace x y z = x) ==>
  ~IS_SUBLIST x y
Proof
  strip_tac >> CCONTR_TAC >>
  `smt_seq_replace_raw x y z = x` by
    fs [smt_seq_replace_def] >>
  metis_tac [smt_seq_replace_raw_eq_source_pattern]
QED

Theorem smt_seq_replace_no_change_eq:
  y <> (z : 'a list) ==>
  ((smt_seq_replace x y z = x) <=> ~IS_SUBLIST x y)
Proof
  metis_tac [smt_seq_replace_absent,
             smt_seq_replace_no_change_reverse]
QED

Theorem smt_seq_replace_equal_length:
  (LENGTH (t : 'a list) = LENGTH r) ==>
  (LENGTH (smt_seq_replace s t r) = LENGTH s)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST s t`
  >- (drule_then (qspec_then `r` strip_assume_tac)
        smt_seq_replace_raw_hit >>
      fs [smt_seq_replace_def]) >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_target_equal_length_forward[local]:
  (LENGTH (y : 'a list) = LENGTH z) /\ ((x = y) \/ (x = z)) ==>
  (smt_seq_replace x y z = z)
Proof
  strip_tac >>
  fs [smt_seq_replace_self, smt_seq_replace_self_target]
QED

Theorem smt_seq_replace_target_equal_length_reverse[local]:
  (LENGTH (y : 'a list) = LENGTH z) /\
  (smt_seq_replace x y z = z) ==>
  ((x = y) \/ (x = z))
Proof
  strip_tac >>
  Cases_on `x = y` >> simp [] >>
  Cases_on `IS_SUBLIST x y` >> fs [smt_seq_replace_absent] >>
  `LENGTH (smt_seq_replace x y z) = LENGTH x` by
    metis_tac [smt_seq_replace_equal_length] >>
  `LENGTH x = LENGTH y` by metis_tac [] >>
  metis_tac [smt_seq_contains_length_equal]
QED

Theorem smt_seq_replace_target_equal_length_eq:
  (LENGTH (y : 'a list) = LENGTH z) ==>
  ((smt_seq_replace x y z = z) <=> ((x = y) \/ (x = z)))
Proof
  metis_tac [smt_seq_replace_target_equal_length_forward,
             smt_seq_replace_target_equal_length_reverse]
QED

Theorem smt_seq_indexof_aux_first[local]:
  !s t n.
    (smt_seq_indexof_aux t 0 s = SOME n) ==>
    IS_PREFIX (DROP n s) t /\
    !m. m < n ==> ~IS_PREFIX (DROP m s) t
Proof
  Induct
  >- simp [smt_seq_indexof_aux_def] >>
  rpt gen_tac >>
  rw [smt_seq_indexof_aux_def] >>
  assume_tac (Q.SPECL [`s`, `t`, `0`] smt_seq_indexof_aux_suc) >>
  Cases_on `smt_seq_indexof_aux t 0 s` >>
  fs [] >>
  Cases_on `m` >> fs []
QED

Theorem smt_seq_indexof_aux_first_intro[local]:
  !n s t.
    IS_PREFIX (DROP n s) t /\
    (!m. m < n ==> ~IS_PREFIX (DROP m s) t) ==>
    (smt_seq_indexof_aux t 0 s = SOME n)
Proof
  Induct THENL
  [Cases_on `s` >> rw [smt_seq_indexof_aux_def],
   rpt gen_tac >>
   (Cases_on `s` THENL
    [simp [] >> strip_tac >>
       first_x_assum (qspec_then `0` mp_tac) >> simp [],
     rw [smt_seq_indexof_aux_def] THENL
     [disj2_tac >> qexists_tac `0` >> simp [],
      qpat_x_assum `!s t. _`
        (qspecl_then [`t'`, `t`] mp_tac) >>
      impl_tac
      >- (simp [] >> rpt strip_tac >>
          first_x_assum (qspec_then `SUC m` mp_tac) >> simp []) >>
      strip_tac >>
      assume_tac
        (Q.SPECL [`t'`, `t`, `0`] smt_seq_indexof_aux_suc) >>
      fs []]])]
QED

Theorem smt_seq_inserted_source_no_early[local]:
  (y = pre ++ w ++ post) /\ (LENGTH pre = n) /\
  (!m. m < n ==> ~IS_PREFIX (DROP m y) w) ==>
  !m. m < n ==>
    ~IS_PREFIX (DROP m (pre ++ y ++ post)) y
Proof
  rpt strip_tac >>
  fs [rich_listTheory.IS_PREFIX_APPEND] >>
  qpat_x_assum `DROP m (pre ++ y ++ post) = y ++ l`
    (mp_tac o AP_TERM ``DROP n``) >>
  simp [listTheory.DROP_APPEND1, listTheory.DROP_APPEND2,
        listTheory.APPEND_ASSOC] >>
  strip_tac >>
  first_x_assum (qspec_then `m` mp_tac) >>
  simp [] >>
  `IS_PREFIX ((DROP m pre ++ w ++ post) ++ post) w` by
    (rw [rich_listTheory.IS_PREFIX_APPEND] >>
     qexists_tac `post ++ l` >> fs [listTheory.APPEND_ASSOC]) >>
  `LENGTH w <= LENGTH (DROP m pre ++ w ++ post)` by simp [] >>
  `IS_PREFIX (DROP m pre ++ w ++ post) w` by
    metis_tac [smt_seq_is_prefix_append_short] >>
  fs [rich_listTheory.IS_PREFIX_APPEND] >>
  qexists_tac `l''` >>
  simp [listTheory.DROP_APPEND1] >>
  decide_tac
QED

Theorem smt_seq_replace_raw_lookahead_hit[local]:
  IS_SUBLIST (y : 'a list) w ==>
  (smt_seq_replace_raw (smt_seq_replace_raw y w y) y z =
   smt_seq_replace_raw y w z)
Proof
  strip_tac >>
  Cases_on `smt_seq_indexof_aux w 0 y`
  >- fs [smt_seq_indexof_aux_none] >>
  drule smt_seq_indexof_aux_first >>
  strip_tac >>
  qpat_x_assum `smt_seq_indexof_aux w 0 y = SOME x`
    (fn th => assume_tac th >>
       mp_tac (MATCH_MP smt_seq_indexof_aux_split th)) >>
  strip_tac >>
  qpat_x_assum `LENGTH pre + 0 = x` (SUBST_ALL_TAC o SYM) >>
  `smt_seq_replace_raw y w y = pre ++ y ++ post` by
    simp [smt_seq_replace_raw_def, smt_seq_replace_take_splice,
          smt_seq_replace_drop_splice] >>
  `smt_seq_indexof_aux y 0 (pre ++ y ++ post) =
     SOME (LENGTH pre)` by
    (irule smt_seq_indexof_aux_first_intro >>
     conj_tac
     >- (match_mp_tac smt_seq_inserted_source_no_early >> fs []) >>
     simp [rich_listTheory.DROP_LENGTH_APPEND,
           rich_listTheory.IS_PREFIX_APPEND] >>
     qexists_tac `post` >>
     simp [listTheory.DROP_APPEND1, listTheory.APPEND_ASSOC]) >>
  qpat_x_assum `y = pre ++ w ++ post` SUBST_ALL_TAC >>
  fs [smt_seq_replace_raw_def, smt_seq_replace_take_splice,
      smt_seq_replace_drop_splice, listTheory.APPEND_ASSOC] >>
  simp [listTheory.TAKE_APPEND1, listTheory.DROP_APPEND1]
QED

Theorem smt_seq_replace_lookahead_hit[local]:
  IS_SUBLIST (y : 'a list) w ==>
  (smt_seq_replace (smt_seq_replace y w y) y z =
   smt_seq_replace y w z)
Proof
  rw [smt_seq_replace_def] >>
  metis_tac [smt_seq_replace_raw_lookahead_hit]
QED

Theorem smt_seq_replace_length_le[local]:
  IS_SUBLIST (s : 'a list) t /\ LENGTH r <= LENGTH t ==>
  LENGTH (smt_seq_replace s t r) <= LENGTH s
Proof
  strip_tac >>
  drule_then (qspec_then `r` strip_assume_tac)
    smt_seq_replace_raw_hit >>
  fs [smt_seq_replace_def]
QED

Theorem smt_seq_replace_nested_lookahead_id_simp:
  w <> (z : 'a list) /\ LENGTH z <= LENGTH w ==>
  (smt_seq_replace (smt_seq_replace y w y) y z =
   smt_seq_replace (smt_seq_replace y w z) y z)
Proof
  strip_tac >>
  Cases_on `IS_SUBLIST y w`
  >- (`smt_seq_replace (smt_seq_replace y w y) y z =
         smt_seq_replace y w z` by
        metis_tac [smt_seq_replace_lookahead_hit] >>
      `LENGTH (smt_seq_replace y w z) <= LENGTH y` by
        metis_tac [smt_seq_replace_length_le] >>
      `~IS_SUBLIST (smt_seq_replace y w z) y` by
        (CCONTR_TAC >>
         `LENGTH y <= LENGTH (smt_seq_replace y w z)` by
           metis_tac [smt_seq_contains_length_bound] >>
         `LENGTH (smt_seq_replace y w z) = LENGTH y` by
           decide_tac >>
         `smt_seq_replace y w z = y` by
           metis_tac [smt_seq_contains_length_equal] >>
         metis_tac [smt_seq_replace_no_change_eq]) >>
      simp [smt_seq_replace_absent]) >>
  simp [smt_seq_replace_absent, smt_seq_replace_self]
QED

Theorem smt_seq_replace_raw_singleton_cons[local]:
  smt_seq_replace_raw (h::s) [a] [b] =
  if h = a then b::s else h::smt_seq_replace_raw s [a] [b]
Proof
  simp [smt_seq_replace_raw_def, smt_seq_indexof_aux_def,
        rich_listTheory.IS_PREFIX] >>
  Cases_on `h = a` >> simp [smt_seq_indexof_aux_suc] >>
  assume_tac (SIMP_RULE (srw_ss()) []
    (ISPECL [``s:'a list``, ``[a:'a]``, ``0:num``]
      smt_seq_indexof_aux_suc)) >>
  Cases_on `smt_seq_indexof_aux [a] 0 s` >>
  fs [arithmeticTheory.ADD1]
QED

Theorem smt_seq_replace_raw_singleton_nil[local]:
  smt_seq_replace_raw ([] : 'a list) [a] [b] = []
Proof
  simp [smt_seq_replace_raw_def, smt_seq_indexof_aux_def]
QED

Theorem smt_seq_replace_raw_singleton_eq_nil[local]:
  (smt_seq_replace_raw (s : 'a list) [a] [b] = []) <=> (s = [])
Proof
  Cases_on `s` >>
  simp [smt_seq_replace_raw_singleton_nil,
        smt_seq_replace_raw_singleton_cons] >>
  Cases_on `h = a` >> simp []
QED

Theorem smt_seq_replace_raw_singleton_take[local]:
  !n s.
    TAKE n (smt_seq_replace_raw s [a] [b]) =
    smt_seq_replace_raw (TAKE n s) [a] [b]
Proof
  rpt gen_tac >> qid_spec_tac `s` >> Induct_on `n` >>
  Cases_on `s` >>
  simp [smt_seq_replace_raw_singleton_nil,
        smt_seq_replace_raw_singleton_cons] >>
  Cases_on `h = a` >> fs [boolTheory.EQ_SYM_EQ]
QED

Theorem smt_seq_replace_raw_length_one_take[local]:
  (LENGTH (t : 'a list) = 1) /\ (LENGTH r = 1) ==>
  (TAKE n (smt_seq_replace_raw s t r) =
   smt_seq_replace_raw (TAKE n s) t r)
Proof
  strip_tac >>
  Cases_on `t` >> fs [] >>
  Cases_on `r` >> fs [] >>
  MATCH_ACCEPT_TAC smt_seq_replace_raw_singleton_take
QED

Theorem smt_seq_extract_replace_len_one:
  (LENGTH (t : 'a list) = LENGTH r) /\ (LENGTH t = 1) ==>
  (smt_seq_extract (smt_seq_replace s t r) 0 n =
   smt_seq_replace (smt_seq_extract s 0 n) t r)
Proof
  strip_tac >>
  `LENGTH r = 1` by decide_tac >>
  fs [listTheory.LENGTH_EQ_1] >>
  Cases_on `n <= 0` >>
  Cases_on `s = []` >>
  simp [smt_seq_extract_def, smt_seq_replace_def,
        smt_seq_replace_raw_length_one_take,
        smt_seq_replace_raw_singleton_eq_nil,
        smt_seq_replace_raw_singleton_nil]
QED

Theorem smt_seq_replace_raw_empty_singleton[local]:
  (smt_seq_replace_raw (s : 'a list) [c] [] = []) <=>
  ((s = []) \/ (s = [c]))
Proof
  Cases_on `IS_SUBLIST s [c]`
  >- (drule_then (qspec_then `[]` strip_assume_tac)
        smt_seq_replace_raw_hit >>
      fs [] >>
      eq_tac >> strip_tac >> fs [] >>
      Cases_on `pre` >> Cases_on `post` >> fs []) >>
  `IS_SUBLIST [c] [c]` by
    (rw [rich_listTheory.IS_SUBLIST_APPEND] >>
     qexistsl [`[]`, `[]`] >> simp []) >>
  fs [smt_seq_replace_raw_absent] >>
  metis_tac []
QED

Theorem smt_seq_is_prefix_singleton[local]:
  (((s : 'a list) = []) \/ (s = [c])) <=> isPREFIX s [c]
Proof
  Cases_on `s` >> simp [listTheory.isPREFIX] >>
  Cases_on `t` >> simp [listTheory.isPREFIX]
QED

Theorem smt_seq_replace_empty_result_len_one:
  (LENGTH (empty : 'a list) = 0) /\ (LENGTH y = 1) ==>
  ((smt_seq_replace x y empty = empty) <=> isPREFIX x y)
Proof
  Cases_on `empty` >> fs [] >>
  Cases_on `y` >> fs [] >>
  Cases_on `t` >> fs [smt_seq_replace_def,
                       smt_seq_replace_raw_empty_singleton,
                       smt_seq_is_prefix_singleton]
QED

Theorem smt_seq_contains_empty_source[local]:
  IS_SUBLIST ([] : 'a list) s <=> (s = [])
Proof
  eq_tac >> simp [rich_listTheory.IS_SUBLIST_APPEND] >>
  strip_tac >>
  Cases_on `l` >> Cases_on `l'` >> fs []
QED

Theorem smt_seq_replace_empty_result_nonempty_forward[local]:
  z <> ([] : 'a list) /\ (smt_seq_replace x y z = []) ==>
  ((x = []) /\ y <> [])
Proof
  strip_tac >>
  `~IS_SUBLIST x y` by
    (CCONTR_TAC >>
     `IS_SUBLIST (smt_seq_replace x y z) z` by
       metis_tac [smt_seq_replace_contains_replacement] >>
     qpat_x_assum `smt_seq_replace x y z = []` SUBST_ALL_TAC >>
     fs [smt_seq_contains_empty_source]) >>
  `x = []` by metis_tac [smt_seq_replace_absent] >>
  fs [smt_seq_contains_empty_source]
QED

Theorem smt_seq_replace_empty_result_nonempty_reverse[local]:
  (x = ([] : 'a list)) /\ y <> [] ==>
  (smt_seq_replace x y z = [])
Proof
  strip_tac >>
  `~IS_SUBLIST ([] : 'a list) y` by
    fs [smt_seq_contains_empty_source] >>
  simp [smt_seq_replace_absent]
QED

Theorem smt_seq_replace_empty_result_nonempty:
  (LENGTH (empty : 'a list) = 0) /\ z <> empty ==>
  ((smt_seq_replace x y z = empty) <=>
   ((x = empty) /\ y <> empty))
Proof
  Cases_on `empty` >> fs [] >>
  metis_tac [smt_seq_replace_empty_result_nonempty_forward,
             smt_seq_replace_empty_result_nonempty_reverse]
QED

Theorem smt_seq_replace_empty_source_nonempty:
  (LENGTH (empty : 'a list) = 0) /\ z <> empty ==>
  ((smt_seq_replace empty x y = z) <=>
   ((x = empty) /\ (y = z)))
Proof
  Cases_on `empty` >> fs [] >>
  Cases_on `x = []` >>
  simp [smt_seq_replace_empty, smt_seq_contains_empty_source,
        smt_seq_replace_absent]
QED

(* The all-occurrences variant consumes a matching source segment before
   continuing.  The fuel is structural: a nonempty match drops at least one
   element, while a mismatch consumes the head. *)
Definition smt_seq_replace_all_aux_def:
  (smt_seq_replace_all_aux 0 (s : 'a list) t u = s) /\
  (smt_seq_replace_all_aux (SUC fuel) [] t u = []) /\
  (smt_seq_replace_all_aux (SUC fuel) (h::s) t u =
     if IS_PREFIX (h::s) t then
       u ++ smt_seq_replace_all_aux fuel (DROP (LENGTH t) (h::s)) t u
     else h::smt_seq_replace_all_aux fuel s t u)
End

Definition smt_seq_replace_all_def:
  smt_seq_replace_all (s : 'a list) t u =
    if t = [] then s else smt_seq_replace_all_aux (LENGTH s) s t u
End

Theorem smt_seq_replace_all_empty:
  ((t : 'a list) = []) ==> (smt_seq_replace_all s t u = s)
Proof
  simp [smt_seq_replace_all_def]
QED

Theorem smt_seq_replace_all_aux_nil[local]:
  !fuel t u. smt_seq_replace_all_aux fuel ([] : 'a list) t u = []
Proof
  Cases >> simp [smt_seq_replace_all_aux_def]
QED

Theorem smt_seq_replace_all_nil:
  smt_seq_replace_all ([] : 'a list) t u = []
Proof
  simp [smt_seq_replace_all_def, smt_seq_replace_all_aux_nil]
QED

Theorem smt_seq_replace_all_aux_fuel[local]:
  !fuel s (t : 'a list) u other.
    t <> [] /\ LENGTH s <= fuel /\ LENGTH s <= other ==>
    (smt_seq_replace_all_aux fuel s t u =
      smt_seq_replace_all_aux other s t u)
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  Cases_on `s` >> fs [smt_seq_replace_all_aux_nil] >>
  Cases_on `other` >> fs [smt_seq_replace_all_aux_def] >>
  rw [] >> first_x_assum irule >> fs [listTheory.LENGTH_DROP] >>
  Cases_on `t` >> fs [] >> decide_tac
QED

Theorem smt_seq_replace_all_prefix:
  (t : 'a list) <> [] ==>
  (smt_seq_replace_all (t ++ s) t u = u ++ smt_seq_replace_all s t u)
Proof
  strip_tac >>
  Cases_on `t` >> fs [] >>
  simp [smt_seq_replace_all_def, smt_seq_replace_all_aux_def,
        rich_listTheory.IS_PREFIX_APPEND,
        rich_listTheory.DROP_LENGTH_APPEND] >>
  irule smt_seq_replace_all_aux_fuel >> simp []
QED

Theorem smt_seq_replace_all_every:
  EVERY P (s : 'a list) /\ EVERY P u ==>
  EVERY P (smt_seq_replace_all s t u)
Proof
  `!n s. EVERY P s /\ EVERY P u ==>
     EVERY P (smt_seq_replace_all_aux n s t u)` suffices_by
    (strip_tac >> rw [smt_seq_replace_all_def] >> metis_tac []) >>
  Induct >> Cases_on `s` >>
  rw [smt_seq_replace_all_aux_def, listTheory.EVERY_APPEND,
      rich_listTheory.EVERY_DROP]
QED

Theorem smt_seq_replace_all_self:
  (s : 'a list) <> [] ==> (smt_seq_replace_all s s u = u)
Proof
  Cases_on `s` >> fs [] >>
  simp [smt_seq_replace_all_def, smt_seq_replace_all_aux_def,
        smt_seq_replace_all_aux_nil,
        rich_listTheory.IS_PREFIX_REFL]
QED

Theorem smt_seq_replace_all_aux_absent[local]:
  !s t u. ~IS_SUBLIST (s : 'a list) t ==>
    (smt_seq_replace_all_aux (LENGTH s) s t u = s)
Proof
  Induct
  >- simp [smt_seq_replace_all_aux_def] >>
  rpt gen_tac >>
  strip_tac >>
  `smt_seq_indexof_aux t 0 (h::s) = NONE` by
    simp [smt_seq_indexof_aux_none] >>
  fs [smt_seq_indexof_aux_def] >>
  `~IS_SUBLIST s t` by
    metis_tac [smt_seq_indexof_aux_none] >>
  simp [smt_seq_replace_all_aux_def] >>
  first_x_assum irule
QED

Theorem smt_seq_replace_all_aux_id[local]:
  !fuel s t. LENGTH (s : 'a list) <= fuel /\ t <> [] ==>
    (smt_seq_replace_all_aux fuel s t t = s)
Proof
  Induct
  >- (rpt gen_tac >> strip_tac >>
      `s = []` by (Cases_on `s` >> fs []) >>
      simp [smt_seq_replace_all_aux_def]) >>
  rpt gen_tac >> strip_tac >>
  Cases_on `s`
  >- simp [smt_seq_replace_all_aux_def] >>
  rw [smt_seq_replace_all_aux_def]
  >- (`LENGTH (DROP (LENGTH t) (h::t')) <= fuel` by
        (simp [listTheory.LENGTH_DROP] >>
         Cases_on `t` >> fs [] >> decide_tac) >>
      `smt_seq_replace_all_aux fuel
         (DROP (LENGTH t) (h::t')) t t =
       DROP (LENGTH t) (h::t')` by
        (first_x_assum irule >> simp []) >>
      `t ++ DROP (LENGTH t) (h::t') = h::t'` by
        (fs [rich_listTheory.IS_PREFIX_APPEND] >>
         simp [rich_listTheory.DROP_LENGTH_APPEND]) >>
      metis_tac []) >>
  first_x_assum irule >>
  fs [] >>
  decide_tac
QED

Theorem smt_seq_replace_all_absent:
  ~IS_SUBLIST (s : 'a list) t ==> (smt_seq_replace_all s t u = s)
Proof
  strip_tac >>
  rw [smt_seq_replace_all_def] >>
  simp [smt_seq_replace_all_aux_absent]
QED

Theorem smt_seq_replace_all_id:
  smt_seq_replace_all (s : 'a list) t t = s
Proof
  rw [smt_seq_replace_all_def] >>
  simp [smt_seq_replace_all_aux_id]
QED

(* cvc5's update replaces the segment beginning at i.  Like LUPDATE it is
   a no-op outside the source sequence; its replacement is clipped at the
   end of that source sequence. *)
Definition smt_seq_update_def:
  smt_seq_update (s : 'a list) (i : int) (t : 'a list) =
    if i < 0 \/ LENGTH s <= Num i then s
    else TAKE (Num i) s ++ TAKE (LENGTH s - Num i) t ++
      DROP (Num i + LENGTH t) s
End

Theorem smt_seq_update_concat_first:
  (0 <= i) /\ (i + &(LENGTH u) < &(LENGTH s)) ==>
  (smt_seq_update (s ++ tail) i (u : 'a list) =
    smt_seq_extract s 0 i ++ u ++
    smt_seq_extract s (i + &(LENGTH u)) (&(LENGTH s)) ++ tail)
Proof
  strip_tac >>
  `~(i < 0)` by intLib.ARITH_TAC >>
  `0 <= i + &(LENGTH u)` by intLib.ARITH_TAC >>
  `Num (i + &(LENGTH u)) = Num i + LENGTH u` by intLib.ARITH_TAC >>
  `Num (&(LENGTH s)) = LENGTH s` by intLib.ARITH_TAC >>
  `Num i + LENGTH u < LENGTH s` by intLib.ARITH_TAC >>
  `s <> []` by (Cases_on `s` >> fs []) >>
  Cases_on `i = 0` >-
    simp [smt_seq_extract_def, smt_seq_update_def,
          listTheory.TAKE_APPEND1, listTheory.DROP_APPEND1,
          listTheory.TAKE_LENGTH_TOO_LONG] >>
  `~(i <= 0)` by intLib.ARITH_TAC >>
  `~(i + &(LENGTH u) < 0)` by intLib.ARITH_TAC >>
  simp [smt_seq_extract_def, smt_seq_update_def,
        listTheory.TAKE_APPEND1, listTheory.DROP_APPEND1,
        listTheory.TAKE_LENGTH_TOO_LONG]
QED

Theorem list_eq_append_same_length[local]:
  (LENGTH (s : 'a list) = LENGTH t) ==>
  ((s = t ++ u) <=> (s = t) /\ (u = []))
Proof
  metis_tac [listTheory.APPEND_11_LENGTH, listTheory.APPEND_NIL]
QED

Theorem list_eq_prepend_same_length[local]:
  (LENGTH (s : 'a list) = LENGTH t) ==>
  ((s = u ++ t) <=> (s = t) /\ (u = []))
Proof
  metis_tac [listTheory.APPEND_11_LENGTH, listTheory.APPEND]
QED

Theorem list_append_neq_same_length:
  (LENGTH (s : 'a list) = LENGTH t) /\ s <> t ==>
  ((s ++ u = t ++ v) = F)
Proof
  simp [CONJUNCT1 listTheory.APPEND_11_LENGTH]
QED

Theorem list_neq_append_same_int_length[local]:
  (((s : 'a list) = t) <=> F) ==>
  ((&LENGTH s : int) = &LENGTH t) ==>
  ((s = t ++ u) <=> F)
Proof
  simp [list_eq_append_same_length]
QED

Theorem list_neq_prepend_same_int_length[local]:
  (((s : 'a list) = t) <=> F) ==>
  ((&LENGTH s : int) = &LENGTH t) ==>
  ((s = u ++ t) <=> F)
Proof
  simp [list_eq_prepend_same_length]
QED

Theorem list_neq_append2_same_int_length:
  (((s : 'a list) = t) <=> F) ==>
  ((&LENGTH s : int) = &LENGTH t) ==>
  ((s = t ++ u ++ v) <=> F)
Proof
  metis_tac [list_neq_append_same_int_length, listTheory.APPEND_ASSOC]
QED

Theorem list_neq_prepend2_same_int_length:
  (((s : 'a list) = t) <=> F) ==>
  ((&LENGTH s : int) = &LENGTH t) ==>
  ((s = (u ++ v) ++ t) <=> F)
Proof
  metis_tac [list_neq_prepend_same_int_length]
QED

Theorem list_is_suffix_drop[local]:
  IS_SUFFIX (t : 'a list) s <=>
  (s = DROP (LENGTH t - LENGTH s) t)
Proof
  metis_tac [rich_listTheory.IS_SUFFIX_IMP_DROP,
             rich_listTheory.IS_SUFFIX_EQ_DROP']
QED

(* cvc5's [string_length_pos], as [smtstr_length_positive_split] states it
   for strings. *)
Theorem smt_seq_length_positive_split:
  ((&(LENGTH (s : 'a list)) = 0i) /\ (s = [])) \/ &(LENGTH s) > 0i
Proof
  rewrite_tac [integerTheory.int_gt] >>
  Cases_on `s` >> simp []
QED

(* cvc5's reduction of [seq.extract], in the form of
   [smtstr_substr_reduction]. *)
Theorem smt_seq_extract_reduction:
  (if i >= 0 /\ &(LENGTH (s : 'a list)) > i /\ n > 0 then
     (s =
        smt_seq_extract s 0 i ++ smt_seq_extract s i n ++
        smt_seq_extract s (i + n) (&(LENGTH s) - (i + n))) /\
     (&(LENGTH (smt_seq_extract s 0 i)) = i) /\
     ((&(LENGTH (smt_seq_extract s (i + n) (&(LENGTH s) - (i + n)))) =
         &(LENGTH s) - (i + n)) \/
      (&(LENGTH (smt_seq_extract s (i + n) (&(LENGTH s) - (i + n)))) = 0i)) /\
     &(LENGTH (smt_seq_extract s i n)) <= n
   else (smt_seq_extract s i n = [])) /\
  (smt_seq_extract s i n = smt_seq_extract s i n)
Proof
  rewrite_tac [Q.SPECL [`i`, `0`] integerTheory.int_ge,
               Q.SPECL [`n`, `0`] integerTheory.int_gt] >>
  reverse (rw [])
  >- (simp [smt_seq_extract_def] >> rw [] >> intLib.ARITH_TAC) >>
  `?k m. (i = &k) /\ (n = &m)` by
    (Cases_on `i` >> Cases_on `n` >> fs []) >>
  `k < LENGTH s /\ 0 < m` by (fs [] >> intLib.ARITH_TAC) >>
  `smt_seq_extract s 0 (&k) = TAKE k s` by
    (rw [smt_seq_extract_def] >> fs []) >>
  `smt_seq_extract s (&k) (&m) = TAKE m (DROP k s)` by
    simp [smt_seq_extract_def] >>
  `smt_seq_extract s (&k + &m) (&(LENGTH s) - (&k + &m)) =
   DROP (k + m) s` by
    (rw [smt_seq_extract_def, integerTheory.INT_ADD] >>
     Cases_on `k + m < LENGTH s` >>
     simp [integerTheory.INT_SUB, listTheory.DROP_LENGTH_TOO_LONG,
           listTheory.TAKE_LENGTH_TOO_LONG, listTheory.LENGTH_DROP] >>
     intLib.ARITH_TAC) >>
  fs [listTheory.LENGTH_TAKE_EQ, listTheory.LENGTH_DROP] >>
  rw [] >> TRY intLib.ARITH_TAC >>
  simp [GSYM listTheory.TAKE_SUM, listTheory.TAKE_DROP]
QED

Theorem smt_seq_prefix_extract:
  isPREFIX (s : 'a list) t <=> (s = smt_seq_extract t 0 (&(LENGTH s)))
Proof
  Cases_on `s = []` >- simp [smt_seq_extract_def] >>
  `0 < LENGTH s` by (Cases_on `s` >> fs []) >>
  Cases_on `t = []` >- simp [smt_seq_extract_def] >>
  `0 < LENGTH t` by (Cases_on `t` >> fs []) >>
  simp [smt_seq_extract_def] >>
  eq_tac
  >- metis_tac [rich_listTheory.IS_PREFIX_IMP_TAKE]
  >- (disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
      metis_tac [rich_listTheory.IS_PREFIX_APPEND, listTheory.TAKE_DROP])
QED

Theorem smt_seq_suffix_extract:
  IS_SUFFIX (t : 'a list) s <=>
  (s = smt_seq_extract t (&(LENGTH t) - &(LENGTH s)) (&(LENGTH s)))
Proof
  Cases_on `s = []` >-
    simp [smt_seq_extract_def, list_is_suffix_drop] >>
  Cases_on `LENGTH s <= LENGTH t`
  >- (`0 < LENGTH s` by (Cases_on `s` >> fs []) >>
      `~(LENGTH t <= LENGTH t - LENGTH s)` by decide_tac >>
      `Num (&(LENGTH t) - &(LENGTH s)) = LENGTH t - LENGTH s`
        by intLib.ARITH_TAC >>
      `Num (&(LENGTH s)) = LENGTH s` by intLib.ARITH_TAC >>
      simp [list_is_suffix_drop, smt_seq_extract_def,
            integerTheory.INT_LT_SUB_RADD, listTheory.LENGTH_DROP,
            listTheory.TAKE_LENGTH_TOO_LONG]) >>
  `LENGTH t < LENGTH s` by decide_tac >>
  `~IS_SUFFIX t s` by
    (rw [rich_listTheory.IS_SUFFIX_APPEND] >>
     strip_tac >>
     fs [listTheory.LENGTH_APPEND]) >>
  simp [smt_seq_extract_def, integerTheory.INT_LT_SUB_RADD]
QED

Theorem list_suffix_equal_length:
  LENGTH (t : 'a list) <= LENGTH s ==>
  (IS_SUFFIX t s <=> (s = t))
Proof
  rw [rich_listTheory.IS_SUFFIX_APPEND] >>
  eq_tac
  >- (strip_tac >>
      fs [listTheory.LENGTH_APPEND] >>
      `LENGTH l = 0` by decide_tac >>
      fs []) >>
  strip_tac >>
  qexists `[]` >>
  simp []
QED

Theorem list_suffix_length_one:
  (LENGTH (t : 'a list) = 1) ==>
  (IS_SUFFIX t s <=> IS_SUBLIST t s)
Proof
  Cases_on `t` >> fs [] >>
  Cases_on `t'` >> fs [] >>
  rw [rich_listTheory.IS_SUFFIX_APPEND,
      rich_listTheory.IS_SUBLIST_APPEND] >>
  eq_tac
  >- (strip_tac >>
      qexists `l` >>
      qexists `[]` >>
      simp []) >>
  strip_tac >>
  Cases_on `s = []`
  >- (qexists `[h]` >> simp []) >>
  qexists `l` >>
  `0 < LENGTH s` by (Cases_on `s` >> fs []) >>
  `1 = LENGTH l + LENGTH s + LENGTH l'` by
    (qpat_x_assum `[h] = _`
       (assume_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
     fs [listTheory.LENGTH_APPEND]) >>
  `LENGTH l' = 0` by
    decide_tac >>
  fs []
QED

(* SMT-LIB's bit-vector division operators.  bvudiv, bvsdiv and bvsmod agree
   with HOL's word_div, word_quot and word_smod only for a nonzero divisor:
   SMT-LIB fixes the zero-divisor results, HOL's differ (word_div, word_quot)
   or are unspecified (word_smod).  The translation emits these constants,
   whose zero-divisor branches are SMT-LIB's, and rewrites HOL's operators to
   them with the word_*_smt_bv* theorems.  bvurem and bvsrem agree with
   word_mod and word_rem everywhere. *)
Definition smt_bvudiv_def:
  smt_bvudiv (s :'a word) t = if t = 0w then UINT_MAXw else word_div s t
End

Definition smt_bvsdiv_def:
  smt_bvsdiv (s :'a word) t =
    if t = 0w then (if word_msb s then 1w else UINT_MAXw) else word_quot s t
End

Definition smt_bvsmod_def:
  smt_bvsmod (s :'a word) t = if t = 0w then s else integer_word$word_smod s t
End

(* SMT-LIB's native conversions between Int and bit-vectors,
   bv2nat (ubv_to_int) and int2bv (int_to_bv). *)
Definition smt_bv2nat_def:
  smt_bv2nat (w :'a word) = (&w2n w) :int
End

Definition smt_int2bv_def:
  smt_int2bv (i :int) = (i2w i) :'a word
End

Theorem smt_int2bv_equality:
  (smt_int2bv i = (w:'a word)) <=>
    (i % &dimword(:'a) = smt_bv2nat w)
Proof
  PURE_REWRITE_TAC
    [smt_int2bv_def, smt_bv2nat_def, GSYM integer_wordTheory.w2n_i2w,
     integerTheory.INT_INJ, wordsTheory.w2n_11, boolTheory.REFL_CLAUSE]
QED

Theorem smt_int2bv_equality_right:
  ((w:'a word) = smt_int2bv i) <=>
    (smt_bv2nat w = i % &dimword(:'a))
Proof
  metis_tac [smt_int2bv_equality]
QED

Theorem n2w_smt_int2bv:
  !n. (n2w n : 'a word) = smt_int2bv (&n)
Proof
  rw [smt_int2bv_def, GSYM integer_wordTheory.i2w_pos]
QED

Theorem w2i_smt_bv2nat:
  !w :'a word. w2i w = if word_msb w then -smt_bv2nat (-w) else smt_bv2nat w
Proof
  rw [smt_bv2nat_def, integer_wordTheory.w2i_def]
QED

Theorem word_div_smt_bvudiv:
  !s t. word_div s t = if t = 0w then 0w else smt_bvudiv s t
Proof
  rw [smt_bvudiv_def, wordsTheory.word_div_def]
QED

Theorem word_quot_smt_bvsdiv:
  !s t. word_quot s t = if t = 0w then 0w else smt_bvsdiv s t
Proof
  rw [smt_bvsdiv_def, wordsTheory.word_quot_def, wordsTheory.word_div_def]
QED

Theorem word_smod_smt_bvsmod:
  !s t. integer_word$word_smod s t =
          if t = 0w then integer_word$word_smod s 0w else smt_bvsmod s t
Proof
  rw [smt_bvsmod_def]
QED

(* The facts that tie a quotient to its remainder and its dividend, for the
   abstraction of products and quotients (SmtNonlinearAbstract). *)
Theorem word_div_mod_division:
  !a b : 'a word.
    b <> 0w ==> word_mod a b <+ b /\ (a = word_div a b * b + word_mod a b)
Proof
  rpt gen_tac >> strip_tac >>
  `0 < w2n b` by (Cases_on `b` >> fs []) >>
  mp_tac (Q.SPEC `w2n (b : 'a word)` arithmeticTheory.DIVISION) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `w2n (a : 'a word)` strip_assume_tac) >>
  conj_tac
  >- (`w2n b < dimword (:'a)` by simp [wordsTheory.w2n_lt] >>
      `w2n a MOD w2n b < dimword (:'a)` by decide_tac >>
      simp [wordsTheory.word_mod_def, wordsTheory.word_lo_n2w,
            wordsTheory.WORD_LO]) >>
  `word_div a b * b + word_mod a b =
   n2w (w2n a DIV w2n b * w2n b + w2n a MOD w2n b)` by
    rewrite_tac [wordsTheory.word_div_def, wordsTheory.word_mod_def,
      GSYM wordsTheory.word_add_n2w, GSYM wordsTheory.word_mul_n2w,
      wordsTheory.n2w_w2n] >>
  pop_assum SUBST1_TAC >>
  qpat_x_assum `w2n a = _` (fn th => rewrite_tac [SYM th]) >>
  rewrite_tac [wordsTheory.n2w_w2n]
QED

Theorem word_div_ls_dividend:
  !a b : 'a word. b <> 0w ==> word_div a b <=+ a
Proof
  rpt gen_tac >> strip_tac >>
  `0 < w2n b` by (Cases_on `b` >> fs []) >>
  `w2n a DIV w2n b <= w2n a` by simp [arithmeticTheory.DIV_LESS_EQ] >>
  `w2n a < dimword (:'a)` by simp [wordsTheory.w2n_lt] >>
  `w2n a DIV w2n b < dimword (:'a)` by decide_tac >>
  simp [wordsTheory.word_div_def, wordsTheory.WORD_LS]
QED

Theorem smt_bvudiv_mod_division:
  !a b : 'a word.
    (b <> 0w ==> word_mod a b <+ b) /\
    (a = smt_bvudiv a b * b + word_mod a b)
Proof
  rpt gen_tac >> Cases_on `b = 0w`
  >- simp [wordsTheory.word_mod_def] >>
  mp_tac (SPEC_ALL word_div_mod_division) >>
  asm_simp_tac bool_ss [smt_bvudiv_def]
QED

Theorem smt_bvudiv_ls_dividend:
  !a b : 'a word. b <> 0w ==> smt_bvudiv a b <=+ a
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [smt_bvudiv_def, word_div_ls_dividend]
QED

(* The definitions above agree with the SMT-LIB standard: bvudiv and bvurem
   as given by the FixedSizeBitVectors theory
   (https://smt-lib.org/theories-FixedSizeBitVectors.shtml), bvsdiv, bvsrem
   and bvsmod as the abbreviations of the QF_BV logic
   (https://smt-lib.org/logics-all.shtml#QF_BV), with the most significant
   bit read by word_msb. *)
Theorem smt_bvudiv_smtlib:
  !s t. smt_bvudiv s t =
          if w2n t = 0 then UINT_MAXw else n2w (w2n s DIV w2n t)
Proof
  rw [smt_bvudiv_def, wordsTheory.word_div_def] >> fs []
QED

Theorem word_mod_smtlib:
  !s t. word_mod s t = if w2n t = 0 then s else n2w (w2n s MOD w2n t)
Proof
  rw [wordsTheory.word_mod_def]
QED

Theorem smt_bvsdiv_smtlib:
  !s t. smt_bvsdiv s t =
          if ~word_msb s /\ ~word_msb t then smt_bvudiv s t
          else if word_msb s /\ ~word_msb t then -smt_bvudiv (-s) t
          else if ~word_msb s /\ word_msb t then -smt_bvudiv s (-t)
          else smt_bvudiv (-s) (-t)
Proof
  rw [smt_bvsdiv_def, smt_bvudiv_def, wordsTheory.word_quot_def] >> fs []
QED

Theorem word_rem_smtlib:
  !s t. word_rem s t =
          if ~word_msb s /\ ~word_msb t then word_mod s t
          else if word_msb s /\ ~word_msb t then -word_mod (-s) t
          else if ~word_msb s /\ word_msb t then word_mod s (-t)
          else -word_mod (-s) (-t)
Proof
  rpt gen_tac >> Cases_on `word_msb s` >> Cases_on `word_msb t` >>
  asm_simp_tac bool_ss [wordsTheory.word_rem_def]
QED

Theorem int_mod_rem[local]:
  !a b :int. b <> 0 ==>
        (int_mod a b =
         if (int_rem a b = 0) \/ ((a < 0) <=> (b < 0)) then int_rem a b
         else int_rem a b + b)
Proof
  rpt strip_tac >> Cases_on `a = 0`
  >- simp [integerTheory.INT_REM0, integerTheory.INT_MOD0] >>
  irule integerTheory.INT_MOD_UNIQUE >>
  qspec_then `b` mp_tac integerTheory.INT_REMQUOT >> asm_rewrite_tac [] >>
  disch_then (qspec_then `a` strip_assume_tac) >>
  qabbrev_tac `r = int_rem a b` >> qabbrev_tac `q = int_quot a b` >>
  rw [] >>
  FIRST [
    qexists_tac `q` >> qabbrev_tac `qb = q * b` >>
    fs [integerTheory.INT_ABS] >> rw [] >> fs [] >> intLib.ARITH_TAC,
    qexists_tac `q - 1` >> simp [integerTheory.INT_SUB_RDISTRIB] >>
    qabbrev_tac `qb = q * b` >>
    fs [integerTheory.INT_ABS] >> rw [] >> fs [] >> intLib.ARITH_TAC]
QED

(* A remainder is smaller than the divisor, so it is a word's value. *)
Theorem w2i_i2w_int_rem[local]:
  !s t : 'a word. t <> 0w ==>
    (w2i (i2w (w2i s rem w2i t) : 'a word) = w2i s rem w2i t)
Proof
  rpt strip_tac >>
  `w2i t <> 0` by simp [integer_wordTheory.w2i_eq_0] >>
  qspec_then `w2i t` mp_tac integerTheory.INT_REMQUOT >> asm_rewrite_tac [] >>
  disch_then (qspec_then `w2i s` strip_assume_tac) >>
  qabbrev_tac `r = int_rem (w2i s) (w2i t)` >>
  irule integer_wordTheory.w2i_i2w >>
  assume_tac (Q.ISPEC `t:'a word` integer_wordTheory.w2i_ge) >>
  assume_tac (Q.ISPEC `t:'a word` integer_wordTheory.w2i_le) >>
  fs [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
      integerTheory.INT_ABS] >>
  rw [] >> fs [] >> intLib.ARITH_TAC
QED

Theorem word_smod_rem[local]:
  !s t. t <> 0w ==>
        (integer_word$word_smod s t =
         let r = word_rem s t in
         if (r = 0w) \/ (word_msb s <=> word_msb t) then r else r + t)
Proof
  rpt strip_tac >>
  simp [integer_wordTheory.word_smod_def, integer_wordTheory.word_rem] >>
  `w2i t <> 0` by simp [integer_wordTheory.w2i_eq_0] >>
  simp [int_mod_rem] >>
  `w2i (i2w (w2i s rem w2i t) : 'a word) = w2i s rem w2i t`
    by simp [w2i_i2w_int_rem] >>
  qabbrev_tac `r = int_rem (w2i s) (w2i t)` >>
  `(i2w r = 0w :'a word) <=> (r = 0)` by
    metis_tac [integer_wordTheory.w2i_eq_0] >>
  simp [integer_wordTheory.w2i_lt_0, GSYM wordsTheory.word_msb_neg] >>
  rw [] >> fs [] >>
  qpat_x_assum `w2i (i2w r) = r` (fn th =>
    CONV_TAC (LAND_CONV (RAND_CONV (LAND_CONV (REWR_CONV (SYM th)))))) >>
  ONCE_REWRITE_TAC [wordsTheory.WORD_ADD_COMM] >>
  REWRITE_TAC [integer_wordTheory.word_add_i2w]
QED

(* Positive, representable factors let nested signed quotients share the
   circuit for their product. The inner quotient stays in signed range. *)
Theorem int_quot_compose_pos[local]:
  !i m n. 0n < m /\ 0n < n ==>
            ((i quot &m) quot &n = i quot &(m * n))
Proof
  rpt gen_tac >> qspec_then `i` STRUCT_CASES_TAC integerTheory.INT_NUM_CASES >>
  simp [integerTheory.INT_QUOT, integerTheory.INT_QUOT_NEG,
        GSYM arithmeticTheory.NOT_ZERO_LT_ZERO, arithmeticTheory.MULT_POS,
        arithmeticTheory.DIV_DIV_DIV_MULT, arithmeticTheory.MULT_COMM]
QED

Theorem int_quot_range_pos[local]:
  !i m l h. l <= i /\ i <= h /\ l <= 0i /\ 0i <= h /\ 0n < m ==>
              l <= i quot &m /\ i quot &m <= h
Proof
  rpt gen_tac >> qspec_then `i` STRUCT_CASES_TAC integerTheory.INT_NUM_CASES >>
  simp [integerTheory.INT_QUOT, integerTheory.INT_QUOT_NEG,
        GSYM arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  rpt strip_tac >> qmatch_goalsub_rename_tac `k DIV m` >>
  `k DIV m <= k` by simp [arithmeticTheory.DIV_LESS_EQ] >>
  `&(k DIV m) <= (&k:int)` by simp [] >> intLib.ARITH_TAC
QED

Theorem SMT_BVSDIV_COMPOSE_POS:
  !x:'a word m n. 0n < m /\ 0n < n /\ m * n < words$INT_MIN(:'a) ==>
    (smt_bvsdiv (smt_bvsdiv x (n2w m)) (n2w n) =
     smt_bvsdiv x (n2w (m * n)))
Proof
  rpt strip_tac >>
  `m <= m * n /\ n <= m * n`
    by simp [Once arithmeticTheory.MULT_COMM, arithmeticTheory.GREATER_EQ,
             arithmeticTheory.LE_MULT_RCANCEL] >>
  `m < words$INT_MIN(:'a) /\ n < words$INT_MIN(:'a)` by decide_tac >>
  `m < dimword(:'a) /\ n < dimword(:'a) /\ m * n < dimword(:'a)`
    by metis_tac [wordsTheory.INT_MIN_LT_DIMWORD,
                  arithmeticTheory.LESS_TRANS] >>
  `(n2w m : 'a word) <> 0w /\ (n2w n : 'a word) <> 0w /\
   (n2w (m * n) : 'a word) <> 0w`
    by simp [wordsTheory.n2w_11, arithmeticTheory.LESS_MOD,
             arithmeticTheory.MULT_POS,
             GSYM arithmeticTheory.NOT_ZERO_LT_ZERO] >>
  `integer_word$INT_MIN(:'a) <= w2i x quot &m /\
   w2i x quot &m <= integer_word$INT_MAX(:'a)`
    by (irule int_quot_range_pos >>
        simp [integer_wordTheory.w2i_ge, integer_wordTheory.w2i_le,
              integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def,
              wordsTheory.ZERO_LT_INT_MIN] >>
        intLib.ARITH_TAC) >>
  simp [smt_bvsdiv_def, integer_wordTheory.word_quot,
        integer_wordTheory.w2i_n2w_pos, integer_wordTheory.w2i_i2w,
        int_quot_compose_pos]
QED

(* HOL's word_sdiv rounds toward minus infinity, so it is one less than
   bvsdiv when the division is inexact and the operands' signs differ, which
   is when bvsmod and bvsrem differ. *)
Theorem int_div_quot[local]:
  !a b :int. b <> 0 ==>
        (a / b = a quot b - (if a % b = a rem b then 0 else 1))
Proof
  rpt strip_tac >>
  `a = a / b * b + a % b` by metis_tac [integerTheory.INT_DIVISION] >>
  `a = a quot b * b + a rem b` by metis_tac [integerTheory.INT_REMQUOT] >>
  `a / b * b = (a quot b - (if a % b = a rem b then 0 else 1)) * b`
    suffices_by metis_tac [integerTheory.INT_EQ_RMUL] >>
  rw [integerTheory.INT_SUB_RZERO] >- (
    `a / b * b + a rem b = a quot b * b + a rem b` by metis_tac [] >>
    fs [integerTheory.INT_EQ_RADD]) >>
  `a % b = a rem b + b` by (
     mp_tac (Q.SPECL [`a`, `b`] int_mod_rem) >> metis_tac []) >>
  `a / b * b + (a rem b + b) = a quot b * b + a rem b` by metis_tac [] >>
  rewrite_tac [integerTheory.INT_SUB_RDISTRIB, integerTheory.INT_MUL_LID] >>
  qabbrev_tac `x = a / b * b` >> qabbrev_tac `y = a quot b * b` >>
  qabbrev_tac `r = a rem b` >>
  qpat_x_assum `x + (r + b) = y + r` mp_tac >> intLib.ARITH_TAC
QED

Theorem word_sdiv_smt_bvsdiv:
  !s t. integer_word$word_sdiv s t =
          if t = 0w then integer_word$word_sdiv s 0w
          else smt_bvsdiv s t -
                 (if smt_bvsmod s t = word_rem s t then 0w else 1w)
Proof
  rpt gen_tac >> Cases_on `t = 0w` >- simp [] >>
  `w2i t <> 0` by simp [integer_wordTheory.w2i_eq_0] >>
  `word_rem s t = i2w (w2i s rem w2i t)`
    by simp [integer_wordTheory.word_rem] >>
  `smt_bvsmod s t = i2w (w2i s % w2i t)`
    by simp [smt_bvsmod_def, integer_wordTheory.word_smod_def] >>
  `w2i (i2w (w2i s % w2i t) : 'a word) = w2i s % w2i t` by (
    irule integer_wordTheory.w2i_i2w >>
    qspecl_then [`w2i s`, `w2i t`] mp_tac integerTheory.INT_MOD_BOUNDS >>
    asm_rewrite_tac [] >>
    assume_tac (Q.ISPEC `t:'a word` integer_wordTheory.w2i_ge) >>
    assume_tac (Q.ISPEC `t:'a word` integer_wordTheory.w2i_le) >>
    fs [integer_wordTheory.INT_MIN_def, integer_wordTheory.INT_MAX_def] >>
    rw [] >> intLib.ARITH_TAC) >>
  `smt_bvsdiv s t = i2w (w2i s quot w2i t)`
    by simp [smt_bvsdiv_def, integer_wordTheory.word_quot] >>
  `(smt_bvsmod s t = word_rem s t) <=> (w2i s % w2i t = w2i s rem w2i t)`
    by metis_tac [w2i_i2w_int_rem] >>
  asm_rewrite_tac [integer_wordTheory.word_sdiv_def] >>
  qspecl_then [`w2i s`, `w2i t`] mp_tac int_div_quot >>
  asm_rewrite_tac [] >> disch_then SUBST1_TAC >>
  rw [integerTheory.INT_SUB_RZERO, wordsTheory.WORD_SUB_RZERO] >>
  `i2w (-1) = -1w : 'a word` by simp [integer_wordTheory.i2w_def] >>
  asm_rewrite_tac [integerTheory.int_sub, wordsTheory.word_sub_def,
    GSYM integer_wordTheory.word_i2w_add]
QED

Theorem smt_bvsmod_smtlib:
  !s t. smt_bvsmod s t =
          let abs_s = (if ~word_msb s then s else -s);
              abs_t = (if ~word_msb t then t else -t);
              u = word_mod abs_s abs_t
          in
            if u = 0w then u
            else if ~word_msb s /\ ~word_msb t then u
            else if word_msb s /\ ~word_msb t then -u + t
            else if ~word_msb s /\ word_msb t then u + t
            else -u
Proof
  rpt gen_tac >> Cases_on `t = 0w`
  >- (simp [smt_bvsmod_def, wordsTheory.word_mod_def] >> rw [] >>
      fs [wordsTheory.word_msb_neg] >> pop_assum mp_tac >> rw [] >>
      fs [GSYM wordsTheory.WORD_NEG_MUL]) >>
  simp [smt_bvsmod_def, word_smod_rem, word_rem_smtlib] >>
  Cases_on `word_msb s` >> Cases_on `word_msb t` >>
  asm_simp_tac bool_ss [LET_THM] >> rw [] >> fs []
QED

(* cvc5's CPC proof format totalizes integer Euclidean division and modulus.
   Unlike HOL's ediv/emod, these operators have specified zero-divisor
   branches, so model them explicitly in the shared HolSmt theory. *)
Definition smt_ediv_total_def:
  smt_ediv_total a b = if b = 0 then 0 else ediv a b
End

Definition smt_emod_total_def:
  smt_emod_total a b = if b = 0 then a else emod a b
End

Theorem smt_ediv_reduction:
  !a b. ediv a b = if b = 0 then ediv a 0 else smt_ediv_total a b
Proof
  rpt gen_tac >> Cases_on `b = 0` >> simp [smt_ediv_total_def]
QED

Theorem smt_emod_reduction:
  !a b. emod a b = if b = 0 then emod a 0 else smt_emod_total a b
Proof
  rpt gen_tac >> Cases_on `b = 0` >> simp [smt_emod_total_def]
QED

(* Euclidean remainder depends only on the magnitude of the divisor.
   At zero both branches still denote the same unspecified remainder. *)
Theorem smt_emod_cond_neg:
  emod a (if p then -b else b) = emod a b
Proof
  Cases_on `p` >> simp [integerTheory.EMOD_DEF]
QED

Theorem smt_rdiv_reduction:
  !a b. smt_rdiv a b = if b = 0 then smt_rdiv a 0 else a / b
Proof
  rpt gen_tac >> Cases_on `b = 0` >> simp [smt_rdiv_eq_div]
QED

Theorem smt_rdiv_integer_divisor_reduction:
  !a b. smt_rdiv a (real_of_int b) =
    if b = 0 then smt_rdiv a 0 else a / real_of_int b
Proof
  rpt gen_tac >>
  qspecl_then [`a`, `real_of_int b`] mp_tac smt_rdiv_reduction >> simp []
QED

Theorem smt_real_abs_reduction:
  !a:real. abs a = if a < 0 then -a else a
Proof
  PURE_REWRITE_TAC [realaxTheory.real_abs, GSYM realTheory.REAL_NOT_LT,
                    COND_NEG] >> simp []
QED

Theorem smt_ediv_total_compute[compute]:
  smt_ediv_total a b =
    if b = 0 then 0 else if 0 < b then a / b else -(a / -b)
Proof
  simp [smt_ediv_total_def, integerTheory.EDIV_DEF]
QED

Theorem smt_emod_total_compute[compute]:
  smt_emod_total a b = if b = 0 then a else a % ABS b
Proof
  simp [smt_emod_total_def, integerTheory.EMOD_DEF]
QED

Theorem smt_ediv_total_eq_ediv:
  !a b. b <> 0 ==> (smt_ediv_total a b = ediv a b)
Proof
  simp [smt_ediv_total_def]
QED

Theorem smt_emod_total_eq_emod:
  !a b. b <> 0 ==> (smt_emod_total a b = emod a b)
Proof
  simp [smt_emod_total_def]
QED

Theorem smt_ediv_total_one:
  !a. smt_ediv_total a 1 = a
Proof
  simp [smt_ediv_total_def, integerTheory.EDIV_DEF]
QED

Theorem smt_ediv_total_zero:
  !a. smt_ediv_total a 0 = 0
Proof
  simp [smt_ediv_total_def]
QED

Theorem smt_emod_total_one:
  !a. smt_emod_total a 1 = 0
Proof
  simp [smt_emod_total_def, integerTheory.EMOD_DEF,
        integerTheory.INT_MOD_1]
QED

Theorem smt_emod_total_zero:
  !a. smt_emod_total a 0 = a
Proof
  simp [smt_emod_total_def]
QED

Theorem smt_ediv_total_neg:
  !a b. b < 0 ==> (smt_ediv_total a b = -smt_ediv_total a (-b))
Proof
  rpt gen_tac >> strip_tac >>
  `b <> 0` by intLib.ARITH_TAC >>
  `0 < -b` by intLib.ARITH_TAC >>
  `~(0 < b)` by intLib.ARITH_TAC >>
  `-b <> 0` by intLib.ARITH_TAC >>
  ASM_SIMP_TAC bossLib.arith_ss [smt_ediv_total_def,
    integerTheory.EDIV_DEF]
QED

Theorem smt_emod_total_neg:
  !a b. b < 0 ==> (smt_emod_total a b = smt_emod_total a (-b))
Proof
  rpt gen_tac >> strip_tac >>
  `b <> 0` by intLib.ARITH_TAC >>
  `0 < -b` by intLib.ARITH_TAC >>
  `~(0 < b)` by intLib.ARITH_TAC >>
  `-b <> 0` by intLib.ARITH_TAC >>
  ASM_SIMP_TAC bossLib.arith_ss [smt_emod_total_def,
    integerTheory.EMOD_DEF, integerTheory.INT_ABS_NEG]
QED

(* cvc5's integer logarithm and power-of-two test: int.log2 is the floor of
   the binary logarithm, and 0 for a non-positive argument; int.ispow2 holds
   for the positive powers of two. *)
Definition smt_int_log2_def:
  smt_int_log2 (x:int) = if x <= 0 then 0:int else &(LOG2 (Num x))
End

Definition smt_int_ispow2_def:
  smt_int_ispow2 (x:int) <=> 0 < x /\ (x = 2 ** LOG2 (Num x))
End

Theorem int_two_exp[local]:
  !n. 2 ** n = &(2 ** n) :int
Proof
  simp [integerTheory.INT_EXP]
QED

Theorem smt_int_log2_pow2:
  !n. smt_int_log2 (2 ** n) = &n
Proof
  simp [smt_int_log2_def, int_two_exp, bitTheory.LOG2_TWOEXP]
QED

Theorem smt_int_log2_bounds:
  !u. let k = smt_int_log2 u in
    (0 < u ==>
      (if k < 0 then 0 else 2 ** Num k) <= u /\
      u < (if k + 1 < 0 then 0 else 2 ** Num (k + 1))) /\
    (~(0 < u) ==> (k = 0))
Proof
  gen_tac >> PURE_REWRITE_TAC [LET_THM] >> BETA_TAC >> conj_tac
  >- (strip_tac >>
      `0 <= u` by intLib.ARITH_TAC >>
      drule integerTheory.NUM_POSINT_EXISTS >>
      disch_then (Q.X_CHOOSE_THEN `n` SUBST_ALL_TAC) >>
      fs [smt_int_log2_def, integerTheory.INT_LE, integerTheory.INT_ADD,
          int_two_exp, bitTheory.LOG2_def] >>
      mp_tac (Q.SPECL [`2`, `n`] logrootTheory.LOG) >>
      simp [arithmeticTheory.ADD1]) >>
  simp [smt_int_log2_def, integerTheory.INT_NOT_LT]
QED

Theorem smt_int_ispow2_iff:
  !x. smt_int_ispow2 x <=> ?n. x = 2 ** n
Proof
  rw [smt_int_ispow2_def, EQ_IMP_THM]
  >- (qexists_tac `LOG2 (Num x)` >> first_assum ACCEPT_TAC)
  >> simp [int_two_exp, bitTheory.LOG2_TWOEXP]
QED

(* cvc5's [@indexed_root_predicate k (x ~ 0) p] states [x ~ r], where r is
   the k-th smallest real root of the polynomial p in x, counted from 1. *)
Definition smt_real_root_def:
  smt_real_root (k:num) (p:real -> real) =
    @r. (p r = 0:real) /\ (CARD {s | s < r /\ (p s = 0:real)} = k - 1)
End

Theorem smt_emod_ediv_neg:
  !a b. b < 0 ==> (emod a b = a - b * ediv a b)
Proof
  rpt gen_tac >> strip_tac >>
  SUBGOAL_THEN ``(-b:int) <> 0`` ASSUME_TAC THEN1 intLib.ARITH_TAC >>
  SUBGOAL_THEN ``(0:int) < -b`` ASSUME_TAC THEN1 intLib.ARITH_TAC >>
  SUBGOAL_THEN ``~((0:int) < b)`` ASSUME_TAC THEN1 intLib.ARITH_TAC >>
  MP_TAC (Q.SPEC `a:int`
    (MATCH_MP (Q.SPEC `-b:int` integerTheory.INT_DIVISION)
      (ASSUME ``(-b:int) <> 0``))) >>
  STRIP_TAC >>
  ASM_SIMP_TAC bossLib.arith_ss [integerTheory.EDIV_DEF,
    integerTheory.EMOD_DEF, integerTheory.INT_ABS] >>
  intLib.ARITH_TAC
QED

Theorem smt_emod_ediv_pos:
  !a b. 0 < b ==> (emod a b = a - b * ediv a b)
Proof
  rpt gen_tac >> strip_tac >>
  SUBGOAL_THEN ``(b:int) <> 0`` ASSUME_TAC THEN1 intLib.ARITH_TAC >>
  SUBGOAL_THEN ``~((b:int) < 0)`` ASSUME_TAC THEN1 intLib.ARITH_TAC >>
  MP_TAC (Q.SPEC `a:int`
    (MATCH_MP (Q.SPEC `b:int` integerTheory.INT_DIVISION)
      (ASSUME ``(b:int) <> 0``))) >>
  STRIP_TAC >>
  ASM_SIMP_TAC bossLib.arith_ss [integerTheory.EDIV_DEF,
    integerTheory.EMOD_DEF, integerTheory.INT_ABS] >>
  intLib.ARITH_TAC
QED

(* SMT-LIB's integer div/mod specification: the arithmetic th-lemma replay
   instantiates it for each ediv/emod operation it meets. *)
Theorem smt_ediv_emod_division:
  !a b. b <> 0 ==>
    (a = ediv a b * b + emod a b) /\ 0 <= emod a b /\ emod a b < ABS b
Proof
  rpt gen_tac >> strip_tac >>
  `ABS b <> 0` by simp [integerTheory.INT_ABS_EQ0] >>
  drule integerTheory.INT_DIVISION >>
  disch_then (qspec_then `a` mp_tac) >>
  REWRITE_TAC [integerTheory.EMOD_DEF, integerTheory.EDIV_DEF] >>
  Cases_on `0 < b` >> ASM_REWRITE_TAC [] >| [
    `(ABS b = b) /\ ~(b < 0)` by intLib.ARITH_TAC >> ASM_REWRITE_TAC [],
    `(ABS b = -b) /\ ~(-b < 0)` by intLib.ARITH_TAC >>
    ASM_REWRITE_TAC [integerTheory.INT_MUL_LNEG,
      integerTheory.INT_MUL_RNEG] >>
    intLib.ARITH_TAC]
QED

Theorem smt_ediv_bounds_pos_aux:
  !q r v:int. 0 < v /\ 0 <= r /\ r < v ==>
    v * q <= q * v + r /\ q * v + r < v * (q + 1)
Proof
  rpt gen_tac >> strip_tac >> CONJ_TAC
  >- (CONV_TAC (LAND_CONV (REWR_CONV
        (Q.SPECL [`q:int`, `v:int`] integerTheory.INT_MUL_COMM))) >>
      ASM_SIMP_TAC bossLib.arith_ss [integerTheory.INT_LE_ADDR])
  >- (CONV_TAC (RAND_CONV (REWR_CONV integerTheory.INT_LDISTRIB)) >>
      CONV_TAC (RAND_CONV (LAND_CONV (REWR_CONV
        (Q.SPECL [`q:int`, `v:int`] integerTheory.INT_MUL_COMM)))) >>
      ASM_SIMP_TAC bossLib.arith_ss [integerTheory.INT_LT_LADD,
        integerTheory.INT_MUL_RID])
QED

Theorem smt_ediv_bounds_neg_aux:
  !q r v:int. v < 0 /\ 0 <= r /\ r < -v ==>
    v * -q <= q * -v + r /\ q * -v + r < v * (-q - 1)
Proof
  rpt gen_tac >> strip_tac >> CONJ_TAC
  >- (REWRITE_TAC [integerTheory.INT_MUL_RNEG] >>
      CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV
        (Q.SPECL [`q:int`, `v:int`] integerTheory.INT_MUL_COMM)))) >>
      ASM_SIMP_TAC bossLib.arith_ss [integerTheory.INT_LE_ADDR])
  >- (REWRITE_TAC [integerTheory.INT_SUB_LDISTRIB,
        integerTheory.INT_MUL_RNEG, integerTheory.INT_MUL_RID] >>
      CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (REWR_CONV
        (Q.SPECL [`v:int`, `q:int`] integerTheory.INT_MUL_COMM))))) >>
      ASM_SIMP_TAC bossLib.arith_ss [integerTheory.int_sub,
        integerTheory.INT_LT_LADD])
QED

Theorem smt_ediv_bounds_pos_bridge:
  !q r u v:int. 0 < v /\ 0 <= r /\ r < v /\
    (u = q * v + r) ==>
    v * q <= u /\ u < v * (q + 1)
Proof
  rpt gen_tac >> strip_tac >>
  METIS_TAC [smt_ediv_bounds_pos_aux]
QED

Theorem smt_ediv_bounds_neg_bridge:
  !q r u v:int. v < 0 /\ 0 <= r /\ r < -v /\
    (u = q * -v + r) ==>
    v * -q <= u /\ u < v * (-q - 1)
Proof
  rpt gen_tac >> strip_tac >>
  METIS_TAC [smt_ediv_bounds_neg_aux]
QED

Theorem smt_ediv_total_bounds:
  !u v.
    (v > 0 ==> v * smt_ediv_total u v <= u /\
               u < v * (smt_ediv_total u v + 1)) /\
    (v < 0 ==> v * smt_ediv_total u v <= u /\
               u < v * (smt_ediv_total u v + -1))
Proof
  rpt gen_tac >>
  rewrite_tac [Q.SPECL [`v`, `0`] integerTheory.int_gt,
               GSYM integerTheory.int_sub] >>
  CONJ_TAC
  >- (strip_tac >>
      `v <> 0` by intLib.ARITH_TAC >>
      MP_TAC (Q.SPEC `u:int`
        (MATCH_MP (Q.SPEC `v:int` integerTheory.INT_DIVISION)
          (ASSUME ``(v:int) <> 0``))) >>
      STRIP_TAC >>
      `~((v:int) < 0)` by intLib.ARITH_TAC >>
      Q.PAT_X_ASSUM `if (v:int) < 0 then _ else _`
        (fn h => MP_TAC h >>
          ASM_SIMP_TAC bossLib.arith_ss [] >>
          STRIP_TAC >>
          ASM_SIMP_TAC bossLib.arith_ss [smt_ediv_total_def,
            integerTheory.EDIV_DEF] >>
          MATCH_MP_TAC (Q.SPECL
            [`u / v:int`, `u % v:int`, `u:int`, `v:int`]
            smt_ediv_bounds_pos_bridge) >>
          CONJ_TAC
          >- ACCEPT_TAC (ASSUME ``(0:int) < v``)
          >- (CONJ_TAC
              >- ACCEPT_TAC (ASSUME ``(0:int) <= u % v``)
              >- (CONJ_TAC
                  >- ACCEPT_TAC (ASSUME ``(u % v:int) < v``)
                  >- ACCEPT_TAC
                    (ASSUME ``(u:int) = u / v * v + u % v``)))))
  >- (strip_tac >>
      `(-v:int) <> 0` by intLib.ARITH_TAC >>
      `0 < (-v:int)` by intLib.ARITH_TAC >>
      `~((-v:int) < 0)` by intLib.ARITH_TAC >>
      `~((0:int) < v)` by intLib.ARITH_TAC >>
      `(v:int) <> 0` by intLib.ARITH_TAC >>
      MP_TAC (Q.SPEC `u:int`
        (MATCH_MP (Q.SPEC `-v:int` integerTheory.INT_DIVISION)
          (ASSUME ``(-v:int) <> 0``))) >>
      STRIP_TAC >>
      Q.PAT_X_ASSUM `if (-v:int) < 0 then _ else _`
        (fn h => MP_TAC h >>
          ASM_SIMP_TAC bossLib.arith_ss [] >>
          STRIP_TAC >>
          ASM_SIMP_TAC bossLib.arith_ss [smt_ediv_total_def,
            integerTheory.EDIV_DEF] >>
          MATCH_MP_TAC (Q.SPECL
            [`u / -v:int`, `u % -v:int`, `u:int`, `v:int`]
            smt_ediv_bounds_neg_bridge) >>
          CONJ_TAC
          >- ACCEPT_TAC (ASSUME ``(v:int) < 0``)
          >- (CONJ_TAC
              >- ACCEPT_TAC (ASSUME ``(0:int) <= u % -v``)
              >- (CONJ_TAC
                  >- ACCEPT_TAC (ASSUME ``(u % -v:int) < -v``)
                  >- ACCEPT_TAC
                    (ASSUME ``(u:int) = u / -v * -v + u % -v``)))))
QED

(* The bounds for a literal divisor, whose sign is known. *)
Theorem smt_ediv_total_bounds_pos:
  !u v.
    v > 0 ==>
    v * smt_ediv_total u v <= u /\ u < v * (smt_ediv_total u v + 1)
Proof
  metis_tac [smt_ediv_total_bounds]
QED

Theorem smt_ediv_total_bounds_neg:
  !u v.
    v < 0 ==>
    v * smt_ediv_total u v <= u /\ u < v * (smt_ediv_total u v + -1)
Proof
  metis_tac [smt_ediv_total_bounds]
QED

(* cvc5's [arith-elim-lt]. *)
Theorem smt_int_elim_lt:
  !x y:int. x < y <=> ~(x >= y)
Proof
  rewrite_tac [integerTheory.int_ge, integerTheory.INT_NOT_LE]
QED

Theorem smt_real_elim_lt:
  !x y:real. x < y <=> ~(x >= y)
Proof
  rewrite_tac [realTheory.real_ge, realTheory.REAL_NOT_LE]
QED

(* cvc5's [int_tight_ub] and [int_tight_lb]: [b] is the greatest integer
   below, or the least one above, the integer or real bound [t]. *)
Theorem smt_int_tight_ub:
  !s t b:int. s < t /\ t <= b + 1 ==> s <= b
Proof
  intLib.ARITH_TAC
QED

Theorem smt_int_tight_lb:
  !s t b:int. s > t /\ b <= t + 1 ==> s >= b
Proof
  intLib.ARITH_TAC
QED

Theorem smt_real_int_tight_ub:
  !s t b. real_of_int s < t /\ t <= real_of_int b + 1 ==> s <= b
Proof
  rpt strip_tac >>
  rewrite_tac [integerTheory.INT_LE_LT1, GSYM intrealTheory.real_of_int_lt,
               intrealTheory.real_of_int_add,
               intrealTheory.real_of_int_num] >>
  match_mp_tac realTheory.REAL_LTE_TRANS >> qexists_tac `t` >>
  asm_rewrite_tac []
QED

Theorem smt_real_int_tight_lb:
  !s t b. real_of_int s > t /\ real_of_int b <= t + 1 ==> s >= b
Proof
  rpt strip_tac >>
  rewrite_tac [integerTheory.int_ge, integerTheory.INT_LE_LT1,
               GSYM intrealTheory.real_of_int_lt,
               intrealTheory.real_of_int_add,
               intrealTheory.real_of_int_num] >>
  match_mp_tac realTheory.REAL_LET_TRANS >> qexists_tac `t + 1` >>
  asm_rewrite_tac [realTheory.REAL_LT_RADD, GSYM realTheory.real_gt]
QED

Theorem smt_emod_total_ediv:
  !a b. smt_emod_total a b = a - b * smt_ediv_total a b
Proof
  gen_tac >> gen_tac >> Cases_on `b = 0` THENL
  [ simp [smt_ediv_total_def, smt_emod_total_def],
    ASM_REWRITE_TAC [smt_ediv_total_def, smt_emod_total_def] >>
    Cases_on `b < 0` THENL
    [ ACCEPT_TAC (Q.SPEC `a:int`
        (MATCH_MP smt_emod_ediv_neg
          (ASSUME ``(b:int) < 0``))),
      `0 < b` by intLib.ARITH_TAC >>
      ACCEPT_TAC (Q.SPEC `a:int`
        (MATCH_MP smt_emod_ediv_pos
          (ASSUME ``(0:int) < b``))) ] ]
QED

Theorem smt_int_abs_gt:
  !x y : int.
    (ABS x > ABS y) =
    if x >= 0 then
      if y >= 0 then x > y else x > -y
    else if y >= 0 then -x > y else -x > -y
Proof
  rw [integerTheory.INT_ABS, integerTheory.INT_GT,
      integerTheory.INT_GE, integerTheory.int_le]
QED

Theorem smt_int_abs_mul_gt:
  !a b t u : int.
    (ABS a > ABS b) /\ (ABS t = ABS u) /\ t <> 0 ==>
    (ABS (a * t) > ABS (b * u))
Proof
  rpt strip_tac >>
  `0 < ABS t` by simp [] >>
  `0 < ABS a - ABS b` by
    fs [integerTheory.INT_SUB_LT, integerTheory.INT_GT] >>
  `0 < (ABS a - ABS b) * ABS t` by
    (match_mp_tac (REWRITE_RULE [integerTheory.INT_0]
       integerTheory.INT_LT_MUL) >> fs []) >>
  fs [GSYM integerTheory.INT_ABS_MUL, integerTheory.INT_GT,
      integerTheory.int_sub, integerTheory.INT_RDISTRIB,
      GSYM integerTheory.INT_NEG_LMUL] >>
  Q.PAT_X_ASSUM `ABS t = ABS u`
    (fn th => REWRITE_TAC [GSYM th]) >>
  intLib.ARITH_TAC
QED

  (* exclusive or *)
  val xor_def = bossLib.Define `xor x y = ~(x <=> y)`

Theorem xor_gate_cnf:
  (p = xor q r) <=>
    (~p \/ q \/ r) /\ (~p \/ ~q \/ ~r) /\
    (p \/ q \/ ~r) /\ (p \/ ~q \/ r)
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

(* The Boolean view of the conditionals used to encode one-bit results. *)
Theorem word1_conditional_bits:
  !p (w:1 word).
    (((if p then 1w else 0w) = w) <=> (p <=> word_bit 0 w)) /\
    ((w = (if p then 1w else 0w)) <=> (p <=> word_bit 0 w)) /\
    (((if p then 0w else 1w) = w) <=> (~p <=> word_bit 0 w)) /\
    ((w = (if p then 0w else 1w)) <=> (~p <=> word_bit 0 w)) /\
    (word_bit 0 (if p then 1w else 0w :1 word) <=> p) /\
    (word_bit 0 (if p then 0w else 1w :1 word) <=> ~p)
Proof
  rpt gen_tac >> Cases_on `p` >> simp [] >> blastLib.BBLAST_TAC
QED

  (* array_ext[T] yields an index i such that select A i <> select B i
     (provided A and B are different arrays of type T) *)
  val array_ext_def = bossLib.Define `array_ext A B = @i. A i <> B i`

Theorem sing_choice:
  !s:'a set. SING s <=> (s = {CHOICE s})
Proof
  PURE_REWRITE_TAC [pred_setTheory.SING_DEF] >>
  metis_tac [pred_setTheory.CHOICE_SING]
QED

  (* translation of HOL constants *)

  val int_ceiling_floor = s ("int_ceiling_floor",
    M [intrealTheory.INT_CEILING_NEG, realTheory.REAL_NEGNEG]
      ``!r. clgtoks r = -flrtoks (-r)``)

  (* used for Z3 proof reconstruction *)

  val _ = s ("ALL_DISTINCT_NIL", S ``ALL_DISTINCT [] = T``)
  val _ = s ("ALL_DISTINCT_CONS", S
    ``!h t. ALL_DISTINCT (h::t) = ~MEM h t /\ ALL_DISTINCT t``)
  val _ = s ("NOT_MEM_NIL", S ``!x. ~MEM x [] = T``)
  val _ = s ("NOT_MEM_CONS", S ``!x h t. ~MEM x (h::t) = (x <> h) /\ ~MEM x t``)
  val _ = s ("AND_T", T ``!p. p /\ T <=> p``)
  val _ = s ("T_AND", T ``(T /\ p <=> T /\ q) ==> (p <=> q)``)
  val _ = s ("F_OR", T ``(F \/ p <=> F \/ q) ==> (p <=> q)``)
  val _ = s ("CONJ_CONG", T ``(p <=> q) ==> (r <=> s) ==> (p /\ r <=> q /\ s)``)
  val _ = s ("NOT_NOT_ELIM", T ``!p. ~~p ==> p``)
  val _ = s ("NOT_NOT_INTRO", T ``!p. p <=> ~~p``)
  val _ = s ("NOT_REVERSE", T ``(p <=> ~q) ==> (q <=> ~p)``)
  val _ = s ("NOT_FALSE", T ``!p. p ==> ~p ==> F``)
  val _ = s ("NEG_IFF_1_1", T ``(q <=> p) ==> ~(p <=> ~q)``)
  val _ = s ("NEG_IFF_1_2", T ``~(p <=> ~q) ==> (q <=> p)``)
  val _ = s ("NEG_IFF_2_1", T ``(p <=> ~q) ==> ~(p <=> q)``)
  val _ = s ("NEG_IFF_2_2", T ``~(p <=> q) ==> (p <=> ~q)``)
  val _ = s ("IMP_DISJ_1", T ``(p ==> q) ==> ~p \/ q``)
  val _ = s ("IMP_DISJ_2", T ``(~p ==> q) ==> p \/ q``)
  val _ = s ("IMP_FALSE", T ``!p. (~p ==> F) ==> p``)
  val _ = s ("AND_IMP_INTRO_SYM", T ``p /\ q ==> r <=> p ==> q ==> r``)
  val _ = s ("VALID_IFF_TRUE", T ``!p. p ==> (p <=> T)``)
  val _ = s ("NOT_P_OR_P", T ``~p \/ p``)
  val _ = s ("SKOLEM_FORALL", P ``?a. ~(!x. P x) <=> ~(P a)``)
  val _ = s ("SKOLEM_EXISTS", P ``?a. (?x. P x) <=> P a``)

  val num_forall_to_int = s ("NUM_FORALL_TO_INT",
    M [integerTheory.INT_POS, integerTheory.NUM_OF_INT,
       integerTheory.INT_OF_NUM]
      ``!P. (!n :num. P n) <=> (!i :int. 0 <= i ==> P (Num i))``)
  val _ = s ("NUM_EXISTS_TO_INT",
    M [integerTheory.INT_POS, integerTheory.NUM_OF_INT,
       integerTheory.INT_OF_NUM]
      ``!P. (?n :num. P n) <=> (?i :int. 0 <= i /\ P (Num i))``)

  val num_to_int_guarded = s ("NUM_TO_INT_GUARDED",
    M [integerTheory.INT_OF_NUM]
      ``!i :int. 0 <= i ==> (integer$int_of_num (Num i) = i)``)

(* Use the guarded integer carrier of the ordinary num transfer when
   a set still accepts natural values as data. *)
Theorem sing_choice_num:
  !s:num set. SING s <=> !i:int.
    0 <= i ==> (s (Num i) <=> (i = &(CHOICE s)))
Proof
  GEN_TAC >>
  PURE_REWRITE_TAC [sing_choice, pred_setTheory.EXTENSION,
                    pred_setTheory.IN_SING, pred_setTheory.SPECIFICATION] >>
  CONV_TAC (LAND_CONV (Conv.HO_REWR_CONV num_forall_to_int)) >>
  PURE_REWRITE_TAC [GSYM integerTheory.INT_INJ] >>
  SIMP_TAC bool_ss [num_to_int_guarded]
QED

Theorem sing_choice_pointwise:
  !s:'a set. SING s <=> !x. s x <=> (x = CHOICE s)
Proof
  PURE_REWRITE_TAC [sing_choice, pred_setTheory.EXTENSION,
                    pred_setTheory.IN_SING, pred_setTheory.SPECIFICATION] >>
  simp []
QED

Theorem sing_choice_num_range:
  !s:num set. SING s <=> ((0:int) <= &(CHOICE s) /\
    (!i:int. 0 <= i ==> (s (Num i) <=> (i = &(CHOICE s)))))
Proof
  simp [integerTheory.INT_POS, sing_choice_num]
QED

  (* Bags are functions into num.  Relativizing that codomain by the same
     proved R1 pass used for a bare num gives the Int-array representation
     exactly its required pointwise non-negativity condition. *)
Theorem BAG_FORALL_TO_INT:
  !P. (!b : 'a -> num. P b) <=>
      (!c : 'a -> int. (!x. 0 <= c x) ==> P (\x. Num (c x)))
Proof
  gen_tac >> eq_tac
  >- (strip_tac >> gen_tac >> strip_tac >>
      qpat_x_assum `!b. P b`
        (fn th => ACCEPT_TAC (Q.SPEC `\x. Num (c x)` th)))
  >> strip_tac >> gen_tac >>
     qpat_x_assum `!c. (!x. 0 <= c x) ==> P (\x. Num (c x))`
       (mp_tac o Q.SPEC `\x. &(b x)`) >>
     Q.SUBGOAL_THEN `(\x. b x) = b` (fn th => simp[th]) >>
     simp[boolTheory.FUN_EQ_THM]
QED

Theorem BAG_EXISTS_TO_INT:
  !P. (?b : 'a -> num. P b) <=>
      (?c : 'a -> int. (!x. 0 <= c x) /\ P (\x. Num (c x)))
Proof
  gen_tac >> eq_tac
  >- (strip_tac >> qexists_tac `\x. &(b x)` >>
      Q.SUBGOAL_THEN `(\x. b x) = b` (fn th => simp[th]) >>
      simp[boolTheory.FUN_EQ_THM])
  >> strip_tac >> qexists_tac `\x. Num (c x)` >>
     qpat_x_assum `P (\x. Num (c x))` ACCEPT_TAC
QED

  (* NUM_FLOOR is the natural-valued floor.  Below zero it is definitionally
     zero, so this closes the non-positive branch before num-to-int transfer
     instead of leaving a num-valued operator for the SMT encoder. *)
  val num_floor_nonpos = s ("num_floor_nonpos",
    M [realTheory.NUM_FLOOR_BASE, realTheory.REAL_LT_01,
       realTheory.REAL_LET_TRANS]
      ``!r. r <= 0 ==> (realax$NUM_FLOOR r = 0)``)

  (* Associativity of saturated natural subtraction.  Normalizing this
     identity before SMT translation avoids an otherwise large ite-expanded
     checked cvc5 arithmetic replay. *)
Theorem num_sub_assoc:
    !x y z:num. x - y - z = x - (y + z)
Proof
    Induct_on `x` >> simp[]
QED

Theorem num_floor_zero:
    realax$NUM_FLOOR 0r = 0n
Proof
    irule num_floor_nonpos >> simp[realTheory.REAL_LE_REFL]
QED

Theorem num_ceiling_zero:
    realax$NUM_CEILING 0r = 0n
Proof
    simp [int_ceiling_floor]
QED

  (* The cvc5 floor-introduction replay rule uses the remainder formulation
     of the floor
     bounds.  Derive it once from HOL's canonical floor interval theorem. *)
Theorem int_floor_remainder_bounds:
    !r.
      (0r <= r - real_of_int (intreal$INT_FLOOR r) /\
       r - real_of_int (intreal$INT_FLOOR r) < 1r)
Proof
    METIS_TAC [intrealTheory.INT_FLOOR_BOUNDS',
      R ``!r f:real.
          (r - 1r < f /\ f <= r) ==>
          (0r <= r - f /\ r - f < 1r)``]
QED

Theorem smt_is_int_reduction:
  !r. (intreal$is_int r <=> (r = real_of_int (intreal$INT_FLOOR r))) /\
      (0r <= r - real_of_int (intreal$INT_FLOOR r) /\
       r - real_of_int (intreal$INT_FLOOR r) < 1r)
Proof
  simp [intrealTheory.is_int_def, int_floor_remainder_bounds]
QED

Theorem real_of_int_eq_floor:
  !i r. (real_of_int i = r) <=>
        (i = intreal$INT_FLOOR r) /\ intreal$is_int r
Proof
  PURE_REWRITE_TAC [intrealTheory.is_int_def] >>
  metis_tac [real_of_ratTheory.INT_FLOOR_REAL_OF_INT]
QED

Theorem real_of_int_ge_ceiling:
  !i r. real_of_int i >= r <=> i >= intreal$INT_CEILING r
Proof
  rw [realTheory.real_ge, integerTheory.INT_GE] >>
  reverse eq_tac >-
    metis_tac [intrealTheory.INT_CEILING_BOUNDS,
               intrealTheory.real_of_int_le, realTheory.REAL_LE_TRANS] >>
  strip_tac >> CCONTR_TAC >>
  `i <= intreal$INT_CEILING r - 1` by intLib.ARITH_TAC >>
  metis_tac [intrealTheory.INT_CEILING_BOUNDS,
             intrealTheory.real_of_int_le,
             realTheory.REAL_LET_TRANS, realTheory.REAL_NOT_LT]
QED

Theorem real_of_int_ge_floor:
  !i r. real_of_int i >= r <=>
        i > intreal$INT_FLOOR r \/
        (i = intreal$INT_FLOOR r) /\ intreal$is_int r
Proof
  rpt gen_tac >>
  `intreal$is_int r = (real_of_int (intreal$INT_FLOOR r) = r)` by
    metis_tac [intrealTheory.is_int_def] >>
  Cases_on `real_of_int (intreal$INT_FLOOR r) = r` >>
  ASM_SIMP_TAC boolSimps.bool_ss
    [real_of_int_ge_ceiling, intrealTheory.INT_CEILING_INT_FLOOR,
     boolTheory.LET_THM] >>
  intLib.ARITH_TAC
QED

Theorem int_floor_zero[local]:
    intreal$INT_FLOOR 0r = 0i
Proof
    simp [intrealTheory.INT_FLOOR]
QED

Theorem int_floor_nonneg[local]:
    !r. 0r <= r ==> 0i <= intreal$INT_FLOOR r
Proof
    rpt strip_tac >> Cases_on `r = 0r` >- simp [int_floor_zero] >>
    `0r < r` by metis_tac [realTheory.REAL_LE_LT] >>
    `intreal$INT_FLOOR 0r <= intreal$INT_FLOOR r` by
      metis_tac [intrealTheory.INT_FLOOR_MONO] >>
    metis_tac [int_floor_zero]
QED

Theorem int_floor_nonpos[local]:
    !r. r <= 0r ==> intreal$INT_FLOOR r <= 0i
Proof
    rpt strip_tac >> Cases_on `r = 0r` >- simp [int_floor_zero] >>
    `r < 0r` by metis_tac [realTheory.REAL_LE_LT] >>
    `intreal$INT_FLOOR r <= intreal$INT_FLOOR 0r` by
      metis_tac [intrealTheory.INT_FLOOR_MONO] >>
    metis_tac [int_floor_zero]
QED

Theorem int_max_id[local]:
    !i:int. 0i <= i ==> (integer$int_max 0 i = i)
Proof
    rpt strip_tac >> simp [integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem int_max_zero[local]:
    !i:int. i <= 0i ==> (integer$int_max 0 i = 0)
Proof
    rpt strip_tac >> simp [integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem int_ceiling_nonneg[local]:
    !r. 0r <= r ==> 0i <= intreal$INT_CEILING r
Proof
    rpt strip_tac >>
    `-r <= 0r` by simp[] >>
    `intreal$INT_FLOOR (-r) <= 0i` by
      metis_tac [int_floor_nonpos] >>
    rw [int_ceiling_floor] >> intLib.ARITH_TAC
QED

Theorem int_ceiling_nonpos[local]:
    !r. r <= 0r ==> intreal$INT_CEILING r <= 0i
Proof
    rpt strip_tac >>
    `0r <= -r` by simp[] >>
    `0i <= intreal$INT_FLOOR (-r)` by
      metis_tac [int_floor_nonneg] >>
    rw [int_ceiling_floor] >> intLib.ARITH_TAC
QED

Theorem int_num_ceiling_total:
    !r. &(realax$NUM_CEILING r) =
        integer$int_max 0 (intreal$INT_CEILING r)
Proof
    gen_tac >> Cases_on `0r <= r`
    >- (rw [intrealTheory.INT_NUM_CEILING] >>
        sym_tac >> metis_tac [int_max_id, int_ceiling_nonneg])
    >- (`r <= 0r` by metis_tac [realTheory.REAL_NOT_LE,
                                 realTheory.REAL_LT_IMP_LE] >>
        rw [realTheory.NUM_CEILING_BASE] >>
        sym_tac >> metis_tac [int_max_zero, int_ceiling_nonpos,
                              int_ceiling_floor])
QED

  val _ = s ("num_ceiling_to_int_eq",
    M [int_num_ceiling_total, integerTheory.INT_INJ]
      ``!r n. (realax$NUM_CEILING r = n) <=>
          (integer$int_max 0 (intreal$INT_CEILING r) = &n)``)

Theorem int_num_floor_total:
    !r. &(realax$NUM_FLOOR r) =
        integer$int_max 0 (intreal$INT_FLOOR r)
Proof
    gen_tac >> Cases_on `0r <= r`
    >- (rw [intrealTheory.INT_NUM_FLOOR] >>
        sym_tac >> metis_tac [int_max_id, int_floor_nonneg])
    >- (`r <= 0r` by metis_tac [realTheory.REAL_NOT_LE,
                                 realTheory.REAL_LT_IMP_LE] >>
        rw [num_floor_nonpos] >>
        sym_tac >> metis_tac [int_max_zero, int_floor_nonpos])
QED

  val _ = s ("num_floor_to_int_eq",
    M [int_num_floor_total, integerTheory.INT_INJ]
      ``!r n. (realax$NUM_FLOOR r = n) <=>
          (integer$int_max 0 (intreal$INT_FLOOR r) = &n)``)

  val _ = s ("INT_NUM_EDIV",
    prove(
      ``!n m. integer$int_of_num (n DIV m) =
          if integer$int_of_num m = 0i then 0i
          else integer$ediv (integer$int_of_num n) (integer$int_of_num m)``,
      rpt strip_tac >> Cases_on `m` >- fs[] >>
      `integer$int_of_num (SUC n') <> 0i`
        by fs[integerTheory.INT_INJ] >>
      `0i < integer$int_of_num (SUC n')`
        by fs[integerTheory.INT_LT] >>
      metis_tac[integerTheory.INT_DIV, integerTheory.INT_DIV_EDIV]))

  val _ = s ("INT_NUM_EMOD",
    prove(
      ``!n m. integer$int_of_num (n MOD m) =
          if integer$int_of_num m = 0i then integer$int_of_num n
          else integer$emod (integer$int_of_num n) (integer$int_of_num m)``,
      rpt strip_tac >> Cases_on `m` >- fs[] >>
      `integer$int_of_num (SUC n') <> 0i`
        by fs[integerTheory.INT_INJ] >>
      `0i < integer$int_of_num (SUC n')`
        by fs[integerTheory.INT_LT] >>
      metis_tac[integerTheory.INT_MOD, integerTheory.INT_MOD_EMOD]))

  (* used for Z3's proof rule def-axiom *)

  val _ = s ("d001", T ``~(p <=> q) \/ ~p \/ q``)
  val _ = s ("d002", T ``~(p <=> q) \/ p \/ ~q``)
  val _ = s ("d003", T ``(p <=> ~q) \/ ~p \/ q``)
  val _ = s ("d004", T ``(~p <=> q) \/ p \/ ~q``)
  val _ = s ("d005", T ``(p <=> q) \/ ~p \/ ~q``)
  val _ = s ("d006", T ``(p <=> q) \/ p \/ q``)
  val _ = s ("d007", T ``~(~p <=> q) \/ p \/ q``)
  val _ = s ("d008", T ``~(p <=> ~q) \/ p \/ q``)
  val _ = s ("d009", T ``~p \/ q \/ ~(p <=> q)``)
  val _ = s ("d010", T ``p \/ ~q \/ ~(p <=> q)``)
  val _ = s ("d011", T ``p \/ q \/ ~(~p <=> q)``)
  val _ = s ("d012", T ``p \/ q \/ ~(p <=> ~q)``)
  val _ = s ("d013", T ``(~p /\ ~q) \/ p \/ q``)
  val _ = s ("d014", T ``(~p /\ q) \/ p \/ ~q``)
  val _ = s ("d015", T ``(p /\ ~q) \/ ~p \/ q``)
  val _ = s ("d016", T ``(p /\ q) \/ ~p \/ ~q``)
  val _ = s ("d017", P ``p \/ (y = if p then x else y)``)
  val _ = s ("d018", P ``~p \/ (x = if p then x else y)``)
  val _ = s ("d019", P ``p \/ ((if p then x else y) = y)``)
  val _ = s ("d020", P ``~p \/ ((if p then x else y) = x)``)
  val _ = s ("d021", P ``p \/ q \/ ~(if p then r else q)``)
  val _ = s ("d022", P ``~p \/ q \/ ~(if p then q else r)``)
  val _ = s ("d023", P ``(if p then q else r) \/ ~p \/ ~q``)
  val _ = s ("d024", P ``(if p then q else r) \/ p \/ ~r``)
  val _ = s ("d025", P ``(if p then ~q else r) \/ ~p \/ q``)
  val _ = s ("d026", P ``(if p then q else ~r) \/ p \/ r``)
  val _ = s ("d027", P ``~(if p then q else r) \/ ~p \/ q``)
  val _ = s ("d028", P ``~(if p then q else r) \/ p \/ r``)

  (* used for Z3's proof rule rewrite *)

  val _ = s ("r001", P ``(x = y) <=> (y = x)``)
  val _ = s ("r002", P ``(x = x) <=> T``)
  val _ = s ("r003", T ``(p <=> T) <=> p``)
  val _ = s ("r004", T ``(T <=> p) <=> p``)
  val _ = s ("r005", T ``(p <=> F) <=> ~p``)
  val _ = s ("r006", T ``(F <=> p) <=> ~p``)
  val _ = s ("r007", T ``(~p <=> ~q) <=> (p <=> q)``)
  val _ = s ("r008", T ``~(p <=> ~q) <=> (p <=> q)``)
  val _ = s ("r009", T ``~(~p <=> q) <=> (p <=> q)``)
  val _ = s ("r010", T ``(~p <=> q) <=> (p <=/=> q)``)

  val _ = s ("r011", P ``(if T then x else y) = x``)
  val _ = s ("r012", P ``(if F then x else y) = y``)
  val _ = s ("r014", T ``(if p then q else T) <=> (q \/ ~p)``)
  val _ = s ("r015", T ``(if p then q else ~q) <=> (p <=> q)``)
  val _ = s ("r016", T ``(if p then q else ~q) <=> (q <=> p)``)
  val _ = s ("r017", T ``(if p then ~q else q) <=> (p <=> ~q)``)
  val _ = s ("r018", T ``(if p then ~q else q) <=> (~q <=> p)``)
  val _ = s ("r019", P ``(if ~p then x else y) = (if p then y else x)``)
  val _ = s ("r020", P
    ``(if p then (if q then x else y) else x) = (if p /\ ~q then y else x)``)
  val _ = s ("r022", P
    ``(if p then (if q then x else y) else y) = (if p /\ q then x else y)``)
  val _ = s ("r024", P
    ``(if p then x else (if p then y else z)) = (if p then x else z)``)
  val _ = s ("r026", P
    ``(if p then x else (if q then x else y)) = (if q \/ p then x else y)``)
  val _ = s ("r027", P
    ``(if p then x = y else x = z) <=> (x = if p then y else z)``)
  val _ = s ("r028", P
    ``(if p then x = y else y = z) <=> (y = if p then x else z)``)
  val _ = s ("r029", P
    ``(if p then x = y else z = y) <=> (y = if p then x else z)``)

  val _ = s ("r031", T ``(~p ==> q) <=> (q \/ p)``)
  val _ = s ("r032", T ``~(p ==> q) <=> ~(~p \/ q)``)
  val _ = s ("r037", T ``(p ==> q) <=> (~p \/ q)``)
  val _ = s ("r038", T ``(p ==> q) <=> (q \/ ~p)``)
  val _ = s ("r039", T ``(T ==> p) <=> p``)
  val _ = s ("r040", T ``(p ==> T) <=> T``)
  val _ = s ("r041", T ``(F ==> p) <=> T``)
  val _ = s ("r042", T ``(p ==> p) <=> T``)
  val _ = s ("r043", T ``((p <=> q) ==> r) <=> (r \/ (q <=> ~p))``)

  val _ = s ("r044", T ``~T <=> F``)
  val _ = s ("r045", T ``~F <=> T``)
  val _ = s ("r046", T ``~~p <=> p``)

  val _ = s ("r047", T ``p \/ q <=> q \/ p``)
  val _ = s ("r048", T ``p \/ T <=> T``)
  val _ = s ("r049", T ``p \/ ~p <=> T``)
  val _ = s ("r050", T ``~p \/ p <=> T``)
  val _ = s ("r051", T ``T \/ p <=> T``)
  val _ = s ("r052", T ``p \/ F <=> p``)
  val _ = s ("r053", T ``F \/ p <=> p``)

  val _ = s ("r054", T ``p /\ q <=> q /\ p``)
  val _ = s ("r055", T ``p /\ T <=> p``)
  val _ = s ("r056", T ``T /\ p <=> p``)
  val _ = s ("r057", T ``p /\ F <=> F``)
  val _ = s ("r058", T ``F /\ p <=> F``)
  val _ = s ("r059", T ``p /\ q <=> ~(~p \/ ~q)``)
  val _ = s ("r060", T ``~p /\ q <=> ~(p \/ ~q)``)
  val _ = s ("r061", T ``p /\ ~q <=> ~(~p \/ q)``)
  val _ = s ("r062", T ``~p /\ ~q <=> ~(p \/ q)``)

  val _ = s ("r067", U [combinTheory.APPLY_UPDATE_ID] ``(x =+ f x) f = f``)

  val _ = s ("r068", S ``ALL_DISTINCT [x; x] <=> F``)

  val _ = s ("r219", R ``0 + (x :real) = x``)
  val _ = s ("r220", R ``(x :real) + 0 = x``)
  val _ = s ("r221", R ``(x :real) + y = y + x``)
  val _ = s ("r222", R ``(x :real) + x = 2 * x``)
  val _ = s ("r223", R ``(x :real) + y + z = x + (y + z)``)
  val _ = s ("r224", R ``(x :real) + y + z = x + (z + y)``)
  val _ = s ("r225", R ``(x :real) + (y + z) = y + (z + x)``)
  val _ = s ("r226", R ``(x :real) + (y + z) = y + (x + z)``)

  val _ = s ("r227", R ``0 - (x :real) = -x``)
  val _ = s ("r228", R ``0 - u * (x :real) = -u * x``)
  val _ = s ("r229", R ``(x :real) - 0 = x``)
  val _ = s ("r230", R ``(x :real) - y = x + -1 * y``)
  val _ = s ("r231", R ``(x :real) - y = -1 * y + x``)
  val _ = s ("r232", R ``(x :real) - u * y = x + -u * y``)
  val _ = s ("r233", R ``(x :real) - u * y = -u * y + x``)
  val _ = s ("r234", R ``(x :real) + y - z = x + (y + -1 * z)``)
  val _ = s ("r235", R ``(x :real) + y - z = x + (-1 * z + y)``)
  val _ = s ("r236", R ``(x :real) + y - u * z = -u * z + (x + y)``)
  val _ = s ("r237", R ``(x :real) + y - u * z = x + (-u * z + y)``)
  val _ = s ("r238", R ``(x :real) + y - u * z = x + (y + -u * z)``)

  val _ = s ("r239", R ``0 * (x :real) = 0``)
  val _ = s ("r240", R ``1 * (x :real) = x``)

  val _ = s ("r241", W ``0w + x = x``)
  val _ = s ("r242", W ``(x :'a word) + y = y + x``)
  val _ = s ("r243", W ``1w + (1w + x) = 2w + x``)
  val _ = s ("r244", Drule.EQT_ELIM
    (wordsLib.WORD_ARITH_CONV ``((x :'a word) + z = y + x) <=> (y = z)``))

  (* E1(c)/D1: ten public-family repeats took 1.539s through these
     width-specific rewrite caches versus 6.197s through general BBLAST
     (75.2% win).  rewrite(9)(proforma) require_fastpath-gates the family. *)
  val _ = s ("r245", Drule.UNDISCH_ALL (bossLib.PROVE
    [wordsTheory.word_concat_0] ``FINITE univ(:'a) ==> x < dimword(:'b) ==>
      ((0w :'a word) @@ (n2w x :'b word) = (n2w x :'c word))``))
  val _ = s ("r246", Drule.UNDISCH (simpLib.SIMP_PROVE bossLib.std_ss
    [wordsTheory.w2w_n2w, Thm.SYM (Drule.SPEC_ALL wordsTheory.MOD_DIMINDEX)]
    ``x < dimword(:'a) ==> (w2w (n2w x :'a word) = (n2w x :'b word))``))
  val _ = s ("r247", Drule.UNDISCH_ALL (bossLib.PROVE
    [wordsTheory.word_concat_0_eq] ``FINITE univ(:'a) ==>
      dimindex(:'b) <= dimindex(:'c) ==> y < dimword(:'b) ==>
      (((0w :'a word) @@ (x :'b word) = (n2w y :'c word)) <=> (x = n2w y))``))
  val _ = s ("r248", Drule.UNDISCH_ALL (bossLib.PROVE
      [wordsTheory.word_concat_0_eq] ``FINITE univ(:'a) ==>
      dimindex(:'b) <= dimindex(:'c) ==> y < dimword(:'b) ==>
      (((0w :'a word) @@ (x :'b word) = (n2w y :'c word)) <=> (n2w y = x))``))
  val _ = s ("r249", Drule.UNDISCH_ALL (bossLib.PROVE
    [wordsTheory.word_concat_0_eq] ``FINITE univ(:'a) ==>
      dimindex(:'b) <= dimindex(:'c) ==> y < dimword(:'b) ==>
      (((n2w y :'c word) = (0w :'a word) @@ (x :'b word)) <=> (x = n2w y))``))
  val _ = s ("r250", Drule.UNDISCH_ALL (bossLib.PROVE
    [wordsTheory.word_concat_0_eq] ``FINITE univ(:'a) ==>
      dimindex(:'b) <= dimindex(:'c) ==> y < dimword(:'b) ==>
      (((n2w y :'c word) = (0w :'a word) @@ (x :'b word)) <=> (n2w y = x))``))

  val _ = s ("r251", W ``x && y = y && x``)
  val _ = s ("r252", W ``x && y && z = y && x && z``)
  val _ = s ("r253", W ``x && y && z = (x && y) && z``)
  val _ = s ("r254", W ``(1w = (x :word1) && y) <=> (1w = x) /\ (1w = y)``)
  val _ = s ("r255", W ``(1w = (x :word1) && y) <=> (1w = y) /\ (1w = x)``)
  val _ = s ("r256", W ``(7 >< 0) (x :word8) = x``)
  val _ = s ("r257", W ``x <+ y <=> ~(y <=+ x)``)
  val _ = s ("r258", W ``(x :'a word) * y = y * x``)
  val _ = s ("r259", W ``(0 >< 0) (x :word1) = x``)
  val _ = s ("r260", W ``(x && y) && z = x && y && z``)
  val _ = s ("r261", W ``0w || x = x``)

  (* used for Z3's proof rule th_lemma *)

  val _ = s ("t001", U [boolTheory.EQ_SYM_EQ, combinTheory.UPDATE_def]
    ``(x = y) \/ (f x = (y =+ z) f x)``)
  val _ = s ("t002", U [boolTheory.EQ_SYM_EQ, combinTheory.UPDATE_def]
    ``(x = y) \/ (f y = (x =+ z) f y)``)
  val _ = s ("t003", U [boolTheory.EQ_SYM_EQ, combinTheory.UPDATE_def]
    ``(x = y) \/ ((y =+ z) f x = f x)``)
  val _ = s ("t004", U [boolTheory.EQ_SYM_EQ, combinTheory.UPDATE_def]
    ``(x = y) \/ ((x =+ z) f y = f y)``)
  val _ = s ("t005", Tactical.prove
    (``(f = g) \/ (f (array_ext f g) <> g (array_ext f g))``,
      Tactic.DISJ_CASES_TAC
        (Thm.SPEC ``?x. f x <> g x`` boolTheory.EXCLUDED_MIDDLE)
      >> Rewrite.REWRITE_TAC [array_ext_def]
      >> bossLib.METIS_TAC []))

  val _ = s ("t006", A ``((x :int) <> y) \/ (x <= y)``)
  val _ = s ("t007", A ``((x :int) <> y) \/ (x >= y)``)
  val _ = s ("t008", A ``((x :int) <> y) \/ (x + -1 * y >= 0)``)
  val _ = s ("t009", A ``((x :int) <> y) \/ (x + -1 * y <= 0)``)
  val _ = s ("t010", A ``((x :int) = y) \/ ~(x <= y) \/ ~(x >= y)``)
  val _ = s ("t011", A ``~((x :int) <= 0) \/ x <= 1``)
  val _ = s ("t012", A ``~((x :int) <= -1) \/ x <= 0``)
  val _ = s ("t013", A ``~((x :int) >= 0) \/ x >= -1``)
  val _ = s ("t014", A ``~((x :int) >= 0) \/ ~(x <= -1)``)
  val _ = s ("t015", A ``(x :int) >= y \/ x <= y``)

  val _ = s ("t016", R ``(x :real) <> y \/ x + -1 * y >= 0``)

  val _ = s ("t017", Tactical.prove (``(x :'a word) <> ~x``,
    let
      val RW = bossLib.RW_TAC (bossLib.++ (bossLib.bool_ss, fcpLib.FCP_ss))
    in
      RW []
      >> Tactic.EXISTS_TAC ``0 :num``
      >> RW [wordsTheory.DIMINDEX_GT_0, wordsTheory.word_1comp_def]
      >> tautLib.TAUT_TAC
    end))
  val _ = s ("t018", W ``(x = y) ==> x ' i ==> y ' i``)
  val _ = s ("t019", S ``(1w = ~(x :word1)) \/ x ' 0``)
  val _ = s ("t020", S ``(x :word1) ' 0 ==> (0w = ~x)``)
  val _ = s ("t021", S ``(x :word1) ' 0 ==> (1w = x)``)
  val _ = s ("t022", S ``~((x :word1) ' 0) ==> (0w = x)``)
  val _ = s ("t023", S ``~((x :word1) ' 0) ==> (1w = ~x)``)
  val _ = s ("t024", S ``(0w = ~(x :word1)) \/ ~(x ' 0)``)
  val _ = s ("t025", U []
    ``(1w = ~(x :word1) || ~y) \/ ~(~(x ' 0) \/ ~(y ' 0))``)
  (* E1(c)/D1: ten public-family repeats took 0.139s through these
     width-specific th-lemma caches versus 1.500s through the general
     arith-to-BV route (90.7% win).  The th-lemma proforma rung is gated. *)
  val _ = s ("t026", U []
    ``(0w = (x :word8)) \/ x ' 0 \/ x ' 1 \/ x ' 2 \/ x ' 3 \/ x ' 4 \/ x ' 5 \/ x ' 6 \/ x ' 7``)
  val _ = s ("t027", S
    ``(((x :word1) = 1w) <=> p) <=> (x = if p then 1w else 0w)``)
  val _ = s ("t028", S
    ``((1w = (x :word1)) <=> p) <=> (x = if p then 1w else 0w)``)
  val _ = s ("t029", S
    ``(p <=> ((x :word1) = 1w)) <=> (x = if p then 1w else 0w)``)
  val _ = s ("t030", S
    ``(p <=> (1w = (x :word1))) <=> (x = if p then 1w else 0w)``)
  val _ = s ("t031", B
    ``(0w:word32 = 0xFFFFFFFFw * sw2sw (x :word8)) ==> ~(x ' 0)``)
  val _ = s ("t032", B
    ``(0w:word32 = 0xFFFFFFFFw * sw2sw (x :word8)) ==> ~(x ' 1 <=> ~(x ' 0))``)
  val _ = s ("t033", B ``(0w:word32 = 0xFFFFFFFFw * sw2sw (x :word8)) ==>
      ~(x ' 2 <=> ~(x ' 0) /\ ~(x ' 1))``)
  val _ = s ("t034", M [
      simpLib.SIMP_PROVE bossLib.bool_ss [
        wordsTheory.WORD_ADD_BIT0, wordsLib.WORD_DECIDE ``1w :'a word ' 0``
      ] ``x ' 0 ==> ~(1w + (x :'a word)) ' 0``
    ] ``(1w + (x :'a word) = y) ==> x ' 0 ==> ~(y ' 0)``)
  val _ = s ("t035", S ``(1w = x :word1) \/ (0 >< 0) x <> (1w :word1)``)

  (* used to prove hypotheses of other proforma theorems (recursively) *)

  val _ = s ("p001", wordsTheory.ZERO_LT_dimword)  (* ``0 < dimword(:'a)`` *)
  val _ = s ("p002", wordsTheory.ONE_LT_dimword)  (* ``1 < dimword(:'a)`` *)

  val _ = s ("TO_WORD_EXTRACT", boolLib.TAC_PROOF (([],
        “(!w : 'a word.
            dimindex(:'b) < dimindex(:'a) ==>
            (w2w w : 'b word = (dimindex(:'b) - 1 >< 0) w)) /\
         (!w : 'a word.
            dimindex(:'b) < dimindex(:'a) ==>
            (sw2sw w : 'b word = (dimindex(:'b) - 1 >< 0) w))”),
        BasicProvers.SRW_TAC [wordsLib.WORD_BIT_EQ_ss] []))

(* ------------------------------------------------------------------------
   Fixed laws used by the replay libraries.  They are stated and proved
   here once, rather than when HolSmtLib is loaded.
   ------------------------------------------------------------------------ *)

(* Clause rearrangement and resolution (SmtClause) *)
Theorem clause_move:
  !(a:bool) p b. (a \/ (p \/ b)) = (p \/ (a \/ b))
Proof
  rpt gen_tac >> tautLib.TAUT_TAC
QED

Theorem clause_associate:
  !(a:bool) b c. ((a \/ b) \/ c) = (a \/ (b \/ c))
Proof
  rpt gen_tac >> tautLib.TAUT_TAC
QED

Theorem clause_positive_resolution:
  !(p:bool) a b. (p \/ a) ==> (~p \/ b) ==> (a \/ b)
Proof
  rpt gen_tac >> tautLib.TAUT_TAC
QED

Theorem clause_negative_resolution:
  !(p:bool) a b. (~p \/ a) ==> (p \/ b) ==> (a \/ b)
Proof
  rpt gen_tac >> tautLib.TAUT_TAC
QED

(* Idempotence and polarity laws (SmtSkeletonProve) *)
Theorem disj_idempotent:
  (p \/ p) <=> p
Proof
  tautLib.TAUT_TAC
QED

Theorem conj_idempotent:
  (p /\ p) <=> p
Proof
  tautLib.TAUT_TAC
QED

Theorem polarity_conj_neg:
  (p /\ ~p) <=> F
Proof
  tautLib.TAUT_TAC
QED

Theorem polarity_neg_conj:
  (~p /\ p) <=> F
Proof
  tautLib.TAUT_TAC
QED

Theorem polarity_eq_neg:
  (p <=> ~p) <=> F
Proof
  tautLib.TAUT_TAC
QED

Theorem polarity_neg_eq:
  (~p <=> p) <=> F
Proof
  tautLib.TAUT_TAC
QED

(* Compaction of Z3's shared bitwise-comparison recurrence
   (SmtStringProve) *)
Theorem compact_char_compare:
  ((~d /\ c) \/ (~d /\ r) \/ (c /\ r)) <=> ((c /\ ~d) \/ ((c <=> d) /\ r))
Proof
  tautLib.TAUT_TAC
QED

(* cvc5 CNF equivalence and XOR clauses (CPC_ProofReplay) *)
Theorem cnf_equiv_neg1:
  (p <=> q) \/ p \/ q
Proof
  tautLib.TAUT_TAC
QED

Theorem cnf_equiv_neg2:
  (p <=> q) \/ ~p \/ ~q
Proof
  tautLib.TAUT_TAC
QED

Theorem cnf_equiv_pos1:
  ~(p <=> q) \/ ~p \/ q
Proof
  tautLib.TAUT_TAC
QED

Theorem cnf_equiv_pos2:
  ~(p <=> q) \/ p \/ ~q
Proof
  tautLib.TAUT_TAC
QED

Theorem cnf_xor_neg1:
  xor p q \/ ~p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem cnf_xor_neg2:
  xor p q \/ p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem cnf_xor_pos1:
  ~xor p q \/ p \/ q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem cnf_xor_pos2:
  ~xor p q \/ ~p \/ ~q
Proof
  REWRITE_TAC [xor_def] >> tautLib.TAUT_TAC
QED

Theorem NEGATED_IMPLICATION_ANTECEDENT:
  !p q. ~(p ==> q) ==> p
Proof
  tautLib.TAUT_TAC
QED

(* Integer and real arithmetic (Z3_ProofReplay) *)
Theorem INT_LE_RMUL_EXP:
  !a b n:int. 0 <= n ==> a <= b ==> a * n <= b * n
Proof
  rpt strip_tac >> Cases_on `n = 0` >- asm_simp_tac intLib.int_ss [] >>
  `0 < n` by intLib.ARITH_TAC >>
  metis_tac [integerTheory.INT_LE_MONO, integerTheory.INT_MUL_COMM]
QED

Theorem INT_LE_LMUL_EXP:
  !a b n:int. 0 <= n ==> a <= b ==> n * a <= n * b
Proof
  metis_tac [INT_LE_RMUL_EXP, integerTheory.INT_MUL_COMM]
QED

Theorem INT_LE_MUL2:
  !x1 x2 y1 y2:int.
    0 <= x1 /\ 0 <= y1 /\ x1 <= x2 /\ y1 <= y2 ==> x1 * y1 <= x2 * y2
Proof
  rpt strip_tac >>
  `x1 * y1 <= x2 * y1` by metis_tac [INT_LE_RMUL_EXP] >>
  `x2 * y1 <= x2 * y2`
    by metis_tac [INT_LE_LMUL_EXP, integerTheory.INT_LE_TRANS] >>
  metis_tac [integerTheory.INT_LE_TRANS]
QED

Theorem REAL_ZERO_FACTOR_NONNEG:
  !x:real. !y:real. x <= 0 ==> x >= 0 ==> 0 <= x * y
Proof
  rpt strip_tac >>
  `x = 0` by metis_tac [realTheory.REAL_LE_ANTISYM, realTheory.real_ge] >>
  asm_rewrite_tac [realTheory.REAL_MUL_LZERO, realTheory.REAL_LE_REFL]
QED

Theorem REAL_ZERO_FACTOR_NONNEG_CLAUSE:
  !x:real. !y:real. 0 <= x * y \/ ~(x <= 0) \/ ~(x >= 0)
Proof
  metis_tac [REAL_ZERO_FACTOR_NONNEG]
QED

Theorem SMT_RDIV_CANCEL_CLAUSE:
  ((y:real) = 0) \/ (x = y * smt_rdiv x y)
Proof
  Cases_on `y = 0` >- asm_rewrite_tac [] >>
  asm_simp_tac (srw_ss()) [smt_rdiv_eq_div, realTheory.REAL_DIV_LMUL]
QED

Theorem real_div_cancel_clause:
  !a b:real. (b = 0) \/ (b * (a / b) = a)
Proof
  metis_tac [realTheory.REAL_DIV_LMUL]
QED

Theorem real_div_zero_clause:
  !a b:real. (b <> 0) \/ (a / b = 0)
Proof
  rpt gen_tac >> Cases_on `b = 0` >>
  simp [realTheory.real_div, realTheory.REAL_INV_0]
QED

Theorem SMT_RDIV_INTRO_CANCEL_CLAUSE:
  (smt_rdiv x y = (k:real)) ==> ((y = 0) \/ (y * k = x))
Proof
  metis_tac [SMT_RDIV_CANCEL_CLAUSE]
QED

(* Sequence laws (SmtSeqProve) *)
Theorem smt_seq_drop_el:
  !l n. n < LENGTH l ==> (DROP n l = EL n l :: DROP (n + 1) l)
Proof
  ACCEPT_TAC rich_listTheory.DROP_EL_CONS
QED

Theorem smt_seq_num_successor:
  !i:int. 0 <= i ==> (Num (i + 1) = Num i + 1)
Proof
  rpt strip_tac
  >> ‘&(Num i) = i’ by simp [integerTheory.INT_OF_NUM]
  >> asm_simp_tac bool_ss [integerTheory.NUM_INT_ADD]
QED

Theorem smt_seq_append_singleton:
  [h] ++ t = h :: t
Proof
  REWRITE_TAC [listTheory.APPEND]
QED

Theorem smt_seq_head_tail:
  (&LENGTH (s:'a list) = (0:int)) \/ (s = [EL 0 s] ++ DROP 1 s)
Proof
  Cases_on `s` >> rw []
QED

Theorem smt_seq_unit_el0:
  ([x:'a] = s) ==> (EL 0 s = x)
Proof
  metis_tac [listTheory.EL, listTheory.HD]
QED

Theorem smt_seq_nth_unit:
  smt_seq_nth [x:'a] 0 = x
Proof
  rw [smt_seq_nth_def]
QED

(* SMT sequence nth is deliberately unspecified out of range; Z3 rewrites
   it to an if whose out-of-range branch preserves that application. *)
Theorem smt_seq_nth_boundary:
  smt_seq_nth (s:'a list) i =
  if i < 0 \/ &LENGTH s <= i then smt_seq_nth s i else EL (Num i) s
Proof
  Cases_on `i < 0 \/ &LENGTH s <= i` >> asm_simp_tac (srw_ss()) [] >>
  irule smt_seq_nth_def >> intLib.ARITH_TAC
QED

Theorem smt_seq_replace_all_aux_unit[local]:
  !s:'a list.
    smt_seq_replace_all_aux (LENGTH s) s [x] [y] =
    MAP (\e. if x = e then y else e) s
Proof
  Induct >>
  RW_TAC std_ss [smt_seq_replace_all_aux_def, listTheory.isPREFIX_THM,
    listTheory.LENGTH, listTheory.DROP_compute, listTheory.MAP,
    listTheory.APPEND] >>
  asm_rewrite_tac []
QED

Theorem smt_seq_replace_all_unit:
  smt_seq_replace_all (s:'a list) [x] [y] =
  MAP (\e. if x = e then y else e) s
Proof
  SIMP_TAC std_ss [smt_seq_replace_all_def, smt_seq_replace_all_aux_unit,
    listTheory.NOT_CONS_NIL]
QED

Theorem IS_SUBLIST_refl:
  !(x:'a list). IS_SUBLIST x x
Proof
  rw [rich_listTheory.IS_SUBLIST_APPEND] >>
  qexists_tac `[]` >> qexists_tac `[]` >> rw []
QED

(* Z3 array laws over functions a, b : 'a -> 'b (Z3_ProformaThms) *)
Theorem z3_array_store_select_same:
  ((i:'a) =+ (e:'b)) a i = e
Proof
  rw [combinTheory.APPLY_UPDATE_THM]
QED

Theorem z3_array_store_select_other:
  (i:'a) <> j ==> ((i =+ (e:'b)) a j = a j)
Proof
  rw [combinTheory.APPLY_UPDATE_THM]
QED

Theorem z3_array_store_store_same:
  ((i:'a) =+ (f:'b)) ((i =+ e) a) = (i =+ f) a
Proof
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM]
QED

Theorem z3_array_store_store_swap:
  (i:'a) <> j ==> ((j =+ (f:'b)) ((i =+ e) a) = (i =+ e) ((j =+ f) a))
Proof
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >> metis_tac []
QED

Theorem z3_array_store2_select_inner:
  (i:'a) <> j ==> ((j =+ (f:'b)) ((i =+ e) a) i = e)
Proof
  rw [combinTheory.APPLY_UPDATE_THM]
QED

Theorem z3_array_store2_select_outer:
  (i:'a) <> j ==> ((j =+ (f:'b)) ((i =+ e) a) j = f)
Proof
  rw [combinTheory.APPLY_UPDATE_THM]
QED

Theorem z3_array_ext_imp:
  (!i:'a. (a:'a -> 'b) i = b i) ==> (a = b)
Proof
  rw [FUN_EQ_THM]
QED

Theorem z3_array_ext_eq:
  ((a:'a -> 'b) = b) <=> !i. a i = b i
Proof
  rw [FUN_EQ_THM]
QED

(* Z3 sets as Bool-valued arrays (Z3_ProformaThms) *)
Theorem z3_set_subset_map:
  ((s:'a set) SUBSET t) <=> ((\x. x IN s /\ x NOTIN t) = EMPTY)
Proof
  rw [pred_setTheory.SUBSET_DEF, pred_setTheory.EXTENSION] >> metis_tac []
QED

Theorem z3_set_store_map_not:
  (\x. ~(((i:'a) =+ (v:bool)) s x)) = (i =+ ~v) (\x. ~s x)
Proof
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  rpt COND_CASES_TAC >> rw []
QED

Theorem z3_set_ext_imp:
  (!x:'a. x IN s <=> x IN t) ==> (s = t)
Proof
  rw [pred_setTheory.EXTENSION]
QED

Theorem z3_set_in_empty:
  F <=> (x:'a) IN EMPTY
Proof
  rw [pred_setTheory.NOT_IN_EMPTY]
QED

Theorem z3_set_in_univ:
  ((x:'a) IN UNIV) <=> T
Proof
  rw [pred_setTheory.IN_UNIV]
QED

(* In the count-array encoding, a bag insertion stores the incremented
   integer count at one index. *)
Theorem z3_bag_count_insert:
  &(bag$BAG_INSERT (e:'a) b x) : int =
  ((e =+ (&(b e) + 1i)) (\k. &(b k))) x
Proof
  simp [bagTheory.BAG_INSERT, combinTheory.APPLY_UPDATE_THM,
        int_arithTheory.INT_NUM_COND, GSYM integerTheory.INT_OF_NUM_ADD,
        EQ_SYM_EQ]
QED

(* How the Z3 set encoding writes INSERT and DELETE: as array stores *)
Theorem z3_set_insert_update:
  (x:'a) INSERT s = (x =+ T) s
Proof
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM, pred_setTheory.INSERT_DEF,
      pred_setTheory.GSPECIFICATION] >>
  rw [] >> metis_tac [pred_setTheory.SPECIFICATION]
QED

Theorem z3_set_delete_update:
  (s:'a set) DELETE x = (x =+ F) s
Proof
  rw [FUN_EQ_THM, combinTheory.APPLY_UPDATE_THM] >>
  rw [] >> metis_tac [pred_setTheory.SPECIFICATION, pred_setTheory.IN_DELETE]
QED

Theorem z3_num_abs:
  Num (ABS i) = Num i
Proof
  REWRITE_TAC [integerTheory.INT_ABS] >> COND_CASES_TAC >>
  REWRITE_TAC [integerTheory.Num_neg]
QED

(* Z3 intro-def of a conditional: the definition's four clauses
   (Z3_ProofReplay) *)
Theorem z3_intro_def_cond:
  !k c a b. (k = if c then a else b) ==>
            (~c \/ (k = a)) /\ (~c \/ (a = k)) /\ (c \/ (k = b)) /\
            (c \/ (b = k))
Proof
  rpt gen_tac >> Cases_on `c` >> SIMP_TAC bool_ss [EQ_SYM_EQ]
QED

(* cvc5's divider (uDivModRec): restoring division, one dividend bit a
   level, over the word circuit's ripple-carry adder *)
Theorem DIV_MOD_RESTORING_STEP[local]:
  !A B. 0 < B ==>
    let S = 2 * ((A DIV 2) MOD B) + A MOD 2 in
    (A DIV B = 2 * ((A DIV 2) DIV B) + (if S < B then 0 else 1)) /\
    (A MOD B = if S < B then S else S - B)
Proof
  rpt strip_tac >> simp_tac std_ss [LET_THM] >>
  `(A = A DIV 2 * 2 + A MOD 2) /\ A MOD 2 < 2 /\
   (A DIV 2 = A DIV 2 DIV B * B + A DIV 2 MOD B) /\ A DIV 2 MOD B < B`
    by metis_tac [arithmeticTheory.DIVISION, DECIDE ``0 < 2n``] >>
  qabbrev_tac `Q = A DIV 2 DIV B` >> qabbrev_tac `R = A DIV 2 MOD B` >>
  qabbrev_tac `D = A DIV 2` >> qabbrev_tac `P = A MOD 2` >>
  `A = 2 * Q * B + (2 * R + P)` by DECIDE_TAC >>
  Cases_on `2 * R + P < B` >> asm_simp_tac std_ss [] >| [
    conj_tac >| [
      irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `2 * R + P`,
      irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `2 * Q`],
    conj_tac >| [
      irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `2 * R + P - B`,
      irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `2 * Q + 1`]] >>
  simp [arithmeticTheory.RIGHT_ADD_DISTRIB]
QED

Theorem BSUM_N2W[local]:
  !i x y c. i < dimindex(:'a) ==>
    (blast$BSUM i ($' (n2w x :'a word)) ($' (n2w y :'a word)) c <=>
     BIT i (x + y + if c then 1 else 0))
Proof
  rpt strip_tac >> REWRITE_TAC [GSYM blastTheory.BSUM_LEM] >>
  MATCH_MP_TAC blastTheory.BSUM_EQ >>
  srw_tac [ARITH_ss] [wordsTheory.word_index]
QED

(* An adder with a carry in, as blastTheory.BITWISE_ADD without one *)
Theorem WORD_ADD_CARRY_BSUM:
  !x y:'a word c.
    x + y + (if c then 1w else 0w) = FCP i. blast$BSUM i ($' x) ($' y) c
Proof
  Cases >> Cases >> Cases_on `c` >>
  srw_tac [fcpLib.FCP_ss]
    [wordsTheory.word_add_n2w, wordsTheory.word_index, BSUM_N2W]
QED

Theorem WORD_DIVMOD_ZERO:
  !b:'a word. b <> 0w ==> (0w // b = 0w) /\ (word_mod 0w b = 0w)
Proof
  Cases >> srw_tac [] [wordsTheory.word_div_def, wordsTheory.word_mod_def,
    arithmeticTheory.ZERO_DIV]
QED

(* The bits of bvudiv and bvurem, by whether the divisor is zero *)
Theorem WORD_DIVMOD_INDEX:
  !a b:'a word k. k < dimindex(:'a) ==>
    ((smt_bvudiv a b ' k <=> if b = 0w then T else (a // b) ' k) /\
     (word_mod a b ' k <=> if b = 0w then a ' k else word_mod a b ' k))
Proof
  rpt strip_tac >> Cases_on `b = 0w` >>
  asm_simp_tac bool_ss [smt_bvudiv_def, wordsTheory.word_T] >>
  srw_tac [] [wordsTheory.word_mod_def]
QED

Theorem BIT_TWICE_PLUS[local]:
  !Q s i. s < 2 ==>
    (BIT i (2 * Q + s) <=> if i = 0 then s = 1 else BIT (i - 1) Q)
Proof
  rpt strip_tac >> Cases_on `i` >| [
    `(s = 0) \/ (s = 1)` by DECIDE_TAC >>
    simp [bitTheory.BIT0_ODD, arithmeticTheory.ODD_ADD,
      arithmeticTheory.ODD_MULT],
    simp [GSYM bitTheory.BIT_DIV2] >>
    `(2 * Q + s) DIV 2 = Q` suffices_by simp [] >>
    irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `s` >> simp []]
QED

Theorem N2W_LSR_1[local]:
  !A. A < dimword(:'a) ==> ((n2w A :'a word) >>> 1 = n2w (A DIV 2))
Proof
  rpt strip_tac >>
  REWRITE_TAC [GSYM wordsTheory.w2n_11, wordsTheory.w2n_lsr] >>
  `A DIV 2 <= A` by simp [arithmeticTheory.DIV_LESS_EQ] >> simp []
QED

Theorem N2W_LSL_1[local]:
  !X. 2 * X < dimword(:'a) ==> ((n2w X :'a word) << 1 = n2w (2 * X))
Proof
  rpt strip_tac >> REWRITE_TAC [wordsTheory.word_lsl_n2w] >> rw [] >>
  `dimindex(:'a) = 1`
    by (assume_tac wordsTheory.DIMINDEX_GT_0 >> DECIDE_TAC) >>
  fs [wordsTheory.dimword_def] >> `X = 0` by DECIDE_TAC >> simp []
QED

Theorem ODD_BIT_WORD[local]:
  !A. A < dimword(:'a) ==>
    ((if (if (n2w A :'a word) ' 0 <=> T then T else F) then 1w else 0w) =
     (n2w (A MOD 2) :'a word))
Proof
  rpt strip_tac >>
  simp [wordsTheory.word_index, wordsTheory.DIMINDEX_GT_0,
    bitTheory.BIT0_ODD] >>
  Cases_on `ODD A` >> fs [arithmeticTheory.ODD_EVEN, arithmeticTheory.MOD_2]
QED

(* One level of the divider for a nonzero divisor: r is the partial
   remainder of x >>> 1 shifted in front of x's lowest bit, by cvc5's
   adder; x <+ y and r <+ y are its subtractors' carries. *)
Theorem WORD_DIVMOD_STEP:
  !x y:'a word. y <> 0w ==>
    let r = word_mod (x >>> 1) y << 1 + 0w +
            (if (if x ' 0 <=> T then T else F) then 1w else 0w) in
    (!i. i < dimindex(:'a) ==>
         (word_mod x y ' i <=>
          if x <+ y then x ' i else if r <+ y then r ' i else (r - y) ' i)) /\
    ((x // y) ' 0 <=> if x <+ y then F else if r <+ y then F else T) /\
    (!i. 0 < i /\ i < dimindex(:'a) ==>
         ((x // y) ' i <=>
          if x <+ y then F else (x >>> 1 // y) ' (i - 1)))
Proof
  rpt gen_tac >>
  qspec_then `x` (qx_choose_then `A` strip_assume_tac)
    wordsTheory.ranged_word_nchotomy >>
  qspec_then `y` (qx_choose_then `B` strip_assume_tac)
    wordsTheory.ranged_word_nchotomy >>
  rpt BasicProvers.VAR_EQ_TAC >> strip_tac >> simp_tac std_ss [LET_THM] >>
  `0 < B` by (Cases_on `B` >> fs []) >>
  qabbrev_tac `M = A DIV 2 MOD B` >>
  qabbrev_tac `Rm = 2 * M + A MOD 2` >>
  `M <= A DIV 2 /\ A DIV 2 <= A` by simp [Abbr `M`,
    arithmeticTheory.MOD_LESS_EQ, arithmeticTheory.DIV_LESS_EQ] >>
  `A DIV 2 < dimword(:'a) /\ 2 * M < dimword(:'a) /\ Rm <= A` by (
    qunabbrev_tac `Rm` >>
    mp_tac (Q.SPEC `A` (MATCH_MP arithmeticTheory.DIVISION
      (DECIDE ``0 < 2n``))) >>
    DECIDE_TAC) >>
  Q.SUBGOAL_THEN `((n2w A :'a word) >>> 1 = n2w (A DIV 2)) /\
   (word_mod (n2w (A DIV 2)) (n2w B) :'a word = n2w M) /\
   ((n2w M :'a word) << 1 = n2w (2 * M)) /\
   ((if (n2w A :'a word) ' 0 then 1w else 0w) = (n2w (A MOD 2) :'a word))`
    (fn th => REWRITE_TAC [th]) >- (mp_tac (Q.SPEC `A` ODD_BIT_WORD) >>
      simp [N2W_LSR_1, N2W_LSL_1, wordsTheory.word_mod_def, Abbr `M`]) >>
  `(n2w (2 * M) + 0w + n2w (A MOD 2) :'a word) = n2w Rm`
    by simp [wordsTheory.word_add_n2w, Abbr `Rm`] >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  Q.SUBGOAL_THEN `(n2w A <+ (n2w B :'a word) <=> A < B) /\
   (n2w Rm <+ (n2w B :'a word) <=> Rm < B)`
    (fn th => REWRITE_TAC [th]) >- simp [wordsTheory.word_lo_n2w] >>
  asm_simp_tac std_ss [wordsTheory.word_mod_def, wordsTheory.word_div_def,
    wordsTheory.w2n_n2w, arithmeticTheory.LESS_MOD] >>
  Cases_on `A < B` >- asm_simp_tac std_ss [arithmeticTheory.LESS_MOD,
    arithmeticTheory.LESS_DIV_EQ_ZERO, wordsTheory.word_index,
    bitTheory.BIT_ZERO, wordsTheory.word_0, wordsTheory.DIMINDEX_GT_0] >>
  mp_tac (Q.SPECL [`A`, `B`] DIV_MOD_RESTORING_STEP) >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  qspecl_then [`A DIV 2 DIV B`, `if Rm < B then 0 else 1`]
    (fn th => mp_tac (Q.GEN `i` (Q.SPEC `i` th))) BIT_TWICE_PLUS >>
  `(if Rm < B then 0 else 1) < 2n` by rw [] >>
  asm_simp_tac std_ss [] >> rpt strip_tac >>
  asm_simp_tac arith_ss [wordsTheory.word_index] >>
  Cases_on `Rm < B` >>
  fs [GSYM wordsTheory.n2w_sub, wordsTheory.word_index,
    wordsTheory.DIMINDEX_GT_0]
QED

(* The bits of the bitwise words mk_bbterm recovers, in cvc5's form *)
Theorem WORD_BITWISE_INDEX:
  !v w:'a word i. i < dimindex(:'a) ==>
    ((v && w) ' i <=> v ' i /\ w ' i) /\
    ((v || w) ' i <=> v ' i \/ w ' i) /\
    ((v ?? w) ' i <=> xor (v ' i) (w ' i)) /\
    ((~v) ' i <=> ~(v ' i))
Proof
  srw_tac [fcpLib.FCP_ss] [wordsTheory.word_and_def, wordsTheory.word_or_def,
    wordsTheory.word_xor_def, wordsTheory.word_1comp_def, xor_def]
QED

Theorem MOD_2EXP_SUC_BIT[local]:
  !n m. n MOD 2 ** SUC m = n MOD 2 ** m + if BIT m n then 2 ** m else 0
Proof
  rpt gen_tac >>
  `n MOD 2 ** m <= n MOD 2 ** SUC m` by
    (irule bitTheory.MOD_2EXP_MONO >> simp []) >>
  REWRITE_TAC [GSYM bitTheory.SBIT_def, bitTheory.BIT_SLICE_THM,
    bitTheory.SLICE_def, bitTheory.MOD_2EXP_def] >>
  simp []
QED

Theorem WORD_INDEX_BIT[local]:
  !b:'a word m. m < dimindex(:'a) ==> (b ' m <=> BIT m (w2n b))
Proof
  Cases >> rpt strip_tac >>
  simp [wordsTheory.word_index, wordsTheory.w2n_n2w,
    arithmeticTheory.LESS_MOD]
QED

(* cvc5's barrel shifters: stage m shifts by 2 ** m where the amount's
   bit m is set; the last stage's word where the amount is below the
   width, else the word shifted by the width. *)
Theorem WORD_SHIFT_BV_STAGES:
  !n x b:'a word. dimindex(:'a) <= 2 ** n ==>
    (x <<~ b =
     if b <+ n2w (dimindex(:'a)) then x << (w2n b MOD 2 ** n)
     else x << dimindex(:'a)) /\
    (x >>>~ b =
     if b <+ n2w (dimindex(:'a)) then x >>> (w2n b MOD 2 ** n)
     else x >>> dimindex(:'a)) /\
    (x >>~ b =
     if b <+ n2w (dimindex(:'a)) then x >> (w2n b MOD 2 ** n)
     else x >> dimindex(:'a))
Proof
  rpt strip_tac >>
  `w2n (n2w (dimindex(:'a)) : 'a word) = dimindex(:'a)` by
    REWRITE_TAC [wordsTheory.w2n_n2w, MATCH_MP arithmeticTheory.LESS_MOD
      wordsTheory.dimindex_lt_dimword] >>
  `w2n b < dimindex(:'a) ==> w2n b < 2 ** n` by
    metis_tac [arithmeticTheory.LESS_LESS_EQ_TRANS] >>
  ASM_REWRITE_TAC [wordsTheory.word_lsl_bv_def, wordsTheory.word_lsr_bv_def,
    wordsTheory.word_asr_bv_def, wordsTheory.WORD_LO] >>
  Cases_on `w2n b < dimindex(:'a)` >>
  fs [arithmeticTheory.NOT_LESS, arithmeticTheory.LESS_MOD,
    wordsTheory.LSL_LIMIT, wordsTheory.LSR_LIMIT, wordsTheory.ASR_LIMIT]
QED

Theorem WORD_SHIFT_STAGE_ZERO:
  !(x:'a word) (b:'a word).
    (x << (w2n b MOD 2 ** 0) = x) /\ (x >>> (w2n b MOD 2 ** 0) = x) /\
    (x >> (w2n b MOD 2 ** 0) = x)
Proof
  simp [wordsTheory.SHIFT_ZERO]
QED

Theorem WORD_SHIFT_STAGE:
  !(x:'a word) (b:'a word) m. m < dimindex(:'a) ==>
    (x << (w2n b MOD 2 ** SUC m) =
     if b ' m then x << (w2n b MOD 2 ** m) << 2 ** m
     else x << (w2n b MOD 2 ** m)) /\
    (x >>> (w2n b MOD 2 ** SUC m) =
     if b ' m then x >>> (w2n b MOD 2 ** m) >>> 2 ** m
     else x >>> (w2n b MOD 2 ** m)) /\
    (x >> (w2n b MOD 2 ** SUC m) =
     if b ' m then x >> (w2n b MOD 2 ** m) >> 2 ** m
     else x >> (w2n b MOD 2 ** m))
Proof
  rpt strip_tac >>
  `b ' m <=> BIT m (w2n b)` by simp [WORD_INDEX_BIT] >>
  ASM_REWRITE_TAC [MOD_2EXP_SUC_BIT] >>
  Cases_on `BIT m (w2n b)` >>
  ASM_REWRITE_TAC [wordsTheory.LSL_ADD, wordsTheory.LSR_ADD,
    wordsTheory.ASR_ADD, arithmeticTheory.ADD_0]
QED

Theorem WORD_ASR_STAGE_MSB:
  !c y:'a word t. word_msb (if c then y >> t else y) <=> word_msb y
Proof
  rw [] >>
  `0 < dimindex(:'a)` by simp [wordsTheory.DIMINDEX_GT_0] >>
  `dimindex(:'a) - 1 < dimindex(:'a)` by simp [] >>
  simp [wordsTheory.word_msb_def, wordsTheory.word_asr_def,
    fcpTheory.FCP_BETA] >>
  rw [] >> `t = 0` by simp [] >> simp []
QED

(* cvc5's unsigned comparison chain, from bit 0 up *)
Theorem WORD_LO_STAGES:
  !a b:'a word n. (n = dimindex(:'a)) ==>
    (a <+ b <=> w2n a MOD 2 ** n < w2n b MOD 2 ** n)
Proof
  rw [wordsTheory.WORD_LO] >>
  simp [GSYM wordsTheory.dimword_def, wordsTheory.w2n_lt,
    arithmeticTheory.LESS_MOD]
QED

Theorem WORD_LO_STAGE_ZERO:
  !(a:'a word) (b:'a word). w2n a MOD 2 ** 0 < w2n b MOD 2 ** 0 <=> F
Proof
  simp []
QED

Theorem WORD_LO_STAGE:
  !(a:'a word) (b:'a word) m. m < dimindex(:'a) ==>
    (w2n a MOD 2 ** SUC m < w2n b MOD 2 ** SUC m <=>
     (a ' m <=> b ' m) /\ w2n a MOD 2 ** m < w2n b MOD 2 ** m \/
     ~(a ' m) /\ b ' m)
Proof
  rpt strip_tac >>
  `(a ' m <=> BIT m (w2n a)) /\ (b ' m <=> BIT m (w2n b))` by
    ASM_SIMP_TAC bool_ss [WORD_INDEX_BIT] >>
  ASM_REWRITE_TAC [MOD_2EXP_SUC_BIT] >>
  `w2n a MOD 2 ** m < 2 ** m /\ w2n b MOD 2 ** m < 2 ** m` by
    (conj_tac >> irule arithmeticTheory.MOD_LESS >>
     REWRITE_TAC [bitTheory.ZERO_LT_TWOEXP]) >>
  Cases_on `BIT m (w2n a)` >> Cases_on `BIT m (w2n b)` >>
  ASM_REWRITE_TAC [] >> simp []
QED

(* cvc5's negation: ~x plus 0w with carry in T *)
Theorem WORD_NEG_BSUM:
  !x:'a word. -x = FCP i. blast$BSUM i ($' (~x)) ($' (0w:'a word)) T
Proof
  gen_tac >> REWRITE_TAC [wordsTheory.WORD_NEG] >>
  MATCH_ACCEPT_TAC (REWRITE_RULE [wordsTheory.WORD_ADD_0, COND_CLAUSES]
    (Q.SPECL [`~x`, `0w`, `T`] WORD_ADD_CARRY_BSUM))
QED

(* Word rewrites (Library) *)
Theorem WORD_BIT_EXTRACT =
  simpLib.SIMP_PROVE (bossLib.std_ss ++ wordsLib.WORD_BIT_EQ_ss)
    [wordsLib.WORD_DECIDE “1w :word1 ' 0”]
    “!w:'a word i. i < dimindex (:'a) ==> (w ' i = ((i >< i) w = 1w:word1))”

Theorem WORD_SHIFT_BV =
  simpLib.SIMP_PROVE bossLib.bool_ss [wordsTheory.word_shift_bv]
    “(!w:'a word n. n < dimword (:'a) ==> (w << n = w <<~ n2w n)) /\
     (!w:'a word n. n < dimword (:'a) ==> (w >> n = w >>~ n2w n)) /\
     (!w:'a word n. n < dimword (:'a) ==> (w >>> n = w >>>~ n2w n))”

Theorem bit_field_insert_rwt =
  simpLib.SIMP_RULE (bossLib.bool_ss ++ boolSimps.LET_ss) []
    wordsTheory.bit_field_insert

(* Multiplier and extraction bit-blasting (CPC_ProofReplay) *)
Theorem FOLDL_COUNT_LIST:
  (FOLDL f e (COUNT_LIST 0) = e) /\
  (FOLDL f e (COUNT_LIST (SUC n)) = f (FOLDL f e (COUNT_LIST n)) n)
Proof
  REWRITE_TAC [rich_listTheory.COUNT_LIST_SNOC, listTheory.FOLDL,
    listTheory.FOLDL_SNOC]
QED

Theorem BSUM_BCARRY_XOR:
  (blast$bsum r a c <=> xor (xor r a) c) /\
  (blast$bcarry r a c <=> r /\ a \/ xor r a /\ c) /\
  (blast$bsum r F F <=> r) /\ (blast$bcarry r F F <=> F)
Proof
  Cases_on `r` >> Cases_on `a` >> Cases_on `c` >>
  REWRITE_TAC [blastTheory.bsum_def, blastTheory.bcarry_def, xor_def]
QED

Theorem WORD_CONCAT_INDEX:
  FINITE univ(:'a) /\ FINITE univ(:'b) /\
  (dimindex(:'c) = dimindex(:'a) + dimindex(:'b)) ==>
  !i. i < dimindex(:'c) ==>
      ((((v:'a word) @@ (w:'b word)):'c word) ' i <=>
       if i < dimindex(:'b) then w ' i else v ' (i - dimindex(:'b)))
Proof
  rpt strip_tac >>
  `i < dimindex(:'a + 'b)` by metis_tac [fcpTheory.index_sum] >>
  Cases_on `i < dimindex(:'b)` >>
  `i < dimindex(:'b) \/ i - dimindex(:'b) < dimindex(:'a)`
    by DECIDE_TAC >>
  asm_simp_tac (std_ss ++ boolSimps.LET_ss ++ ARITH_ss)
    [wordsTheory.word_concat_def, wordsTheory.w2w, wordsTheory.word_join_def,
     wordsTheory.word_or_def, wordsTheory.word_lsl_def, fcpTheory.FCP_BETA,
     fcpTheory.index_sum]
QED

Theorem WORD_EXTRACT_INDEX:
  !h l (w:'a word) i.
    i < dimindex(:'b) /\ i + l <= h /\ h < dimindex(:'a) ==>
    ((((h >< l) w):'b word) ' i <=> w ' (i + l))
Proof
  rpt strip_tac >> `i < dimindex(:'a)` by DECIDE_TAC >>
  asm_simp_tac (srw_ss() ++ ARITH_ss) [wordsTheory.word_extract_def,
    wordsTheory.w2w, wordsTheory.word_bits_def, fcpTheory.FCP_BETA,
    arithmeticTheory.MIN_DEF]
QED

Theorem WORD_SINGLETON_INDEX:
  ((((if b then 1w else 0w):'a word) ' 0) <=> b) /\
  (((1w:'a word) ' 0) <=> T) /\ (((0w:'a word) ' 0) <=> F)
Proof
  Cases_on `b` >>
  srw_tac [] [wordsTheory.word_index, wordsTheory.DIMINDEX_GT_0]
QED

(* Numeral exponent unfoldings (SmtLib, SmtLib_NumericStock) *)
Theorem INT_EXP_1 =
  Drule.GEN_ALL
    (simpLib.SIMP_RULE pureSimps.pure_ss
      [Thm.CONJUNCT1 integerTheory.int_exp, integerTheory.INT_MUL_RID,
       Conv.GSYM arithmeticTheory.ONE]
      (Thm.SPEC numSyntax.zero_tm
        (Thm.SPEC (Term.mk_var ("i", intSyntax.int_ty))
          (Thm.CONJUNCT2 integerTheory.int_exp))))

Theorem INT_EXP_BASE_1 =
  Drule.GEN_ALL
    (simpLib.SIMP_RULE pureSimps.pure_ss
      [Drule.GEN_ALL (Thm.CONJUNCT1 (Drule.SPEC_ALL arithmeticTheory.EXP_1)),
       integerTheory.INT]
      (Thm.SPEC (Term.mk_var ("n", numSyntax.num))
        (Thm.SPEC (numSyntax.mk_numeral Arbnum.one) integerTheory.INT_EXP)))

Theorem INT_EXP_2 =
  Drule.GEN_ALL
    (simpLib.SIMP_RULE pureSimps.pure_ss
      [INT_EXP_1, Conv.GSYM arithmeticTheory.TWO]
      (Thm.SPEC (numSyntax.mk_numeral Arbnum.one)
        (Thm.SPEC (Term.mk_var ("i", intSyntax.int_ty))
          (Thm.CONJUNCT2 integerTheory.int_exp))))

Theorem INT_EXP_3 =
  Drule.GEN_ALL
    (simpLib.SIMP_RULE pureSimps.pure_ss
      [INT_EXP_2, integerTheory.INT_MUL_ASSOC]
      (numLib.REDUCE_RULE
        (Thm.SPEC (numSyntax.mk_numeral (Arbnum.fromInt 2))
          (Thm.SPEC (Term.mk_var ("i", intSyntax.int_ty))
            (Thm.CONJUNCT2 integerTheory.int_exp)))))

Theorem REAL_POW_3 =
  Drule.GEN_ALL
    (simpLib.SIMP_RULE pureSimps.pure_ss
      [realTheory.POW_2, realTheory.REAL_MUL_ASSOC]
      (numLib.REDUCE_RULE
        (Thm.SPEC (numSyntax.mk_numeral (Arbnum.fromInt 2))
          (Thm.SPEC (Term.mk_var ("x", realSyntax.real_ty))
            (Thm.CONJUNCT2 realTheory.pow)))))

(* Nested remainder laws over any operands: a remainder stands
   for its dividend inside a remainder by the same divisor, and terms
   with equal remainders keep them in a sum or product with the same
   term on either side. *)
Theorem smt_emod_total_absorb:
  !c r. c <> 0 ==>
        (smt_emod_total (smt_emod_total r c) c = smt_emod_total r c)
Proof
  rpt strip_tac >> simp [smt_emod_total_def, integerTheory.EMOD_DEF]
QED

Theorem smt_emod_total_add_left:
  !c a b s. c <> 0 ==> (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (a + s) c = smt_emod_total (b + s) c)
Proof
  rpt gen_tac >> strip_tac >> `ABS c <> 0` by simp [] >>
  asm_simp_tac (srw_ss()) [smt_emod_total_def, integerTheory.EMOD_DEF] >>
  strip_tac >>
  metis_tac [integerTheory.INT_MOD_PLUS]
QED

Theorem smt_emod_total_add_right:
  !c a b s. c <> 0 ==> (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (s + a) c = smt_emod_total (s + b) c)
Proof
  rpt gen_tac >> strip_tac >> `ABS c <> 0` by simp [] >>
  asm_simp_tac (srw_ss()) [smt_emod_total_def, integerTheory.EMOD_DEF] >>
  strip_tac >>
  metis_tac [integerTheory.INT_MOD_PLUS]
QED

Theorem INT_MOD_MUL_MOD[local]:
  !k x s. k <> 0 ==> ((x % k * s) % k = (x * s) % k)
Proof
  rpt strip_tac >>
  `x * s = x / k * s * k + x % k * s`
    by (CONV_TAC (LAND_CONV (LAND_CONV (REWR_CONV (CONJUNCT1
          (Q.SPEC `x` (MATCH_MP integerTheory.INT_DIVISION
             (ASSUME ``k <> 0i``))))))) >>
        simp [integerTheory.INT_RDISTRIB,
              AC integerTheory.INT_MUL_ASSOC integerTheory.INT_MUL_COMM]) >>
  pop_assum SUBST1_TAC >>
  simp [integerTheory.INT_MOD_ADD_MULTIPLES]
QED

Theorem smt_emod_total_mult_left:
  !c a b s. c <> 0 ==> (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (a * s) c = smt_emod_total (b * s) c)
Proof
  rpt gen_tac >> strip_tac >> `ABS c <> 0` by simp [] >>
  asm_simp_tac (srw_ss()) [smt_emod_total_def, integerTheory.EMOD_DEF] >>
  strip_tac >>
  metis_tac [INT_MOD_MUL_MOD]
QED

Theorem smt_emod_total_mult_right:
  !c a b s. c <> 0 ==> (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (s * a) c = smt_emod_total (s * b) c)
Proof
  rpt gen_tac >> strip_tac >> `ABS c <> 0` by simp [] >>
  asm_simp_tac (srw_ss()) [smt_emod_total_def, integerTheory.EMOD_DEF] >>
  strip_tac >>
  metis_tac [INT_MOD_MUL_MOD, integerTheory.INT_MUL_COMM]
QED

(* The zero divisor also respects congruence: its remainder is the input. *)
Theorem smt_emod_total_congruence:
  (!c r. smt_emod_total (smt_emod_total r c) c = smt_emod_total r c) /\
  (!c a b s. (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (a + s) c = smt_emod_total (b + s) c)) /\
  (!c a b s. (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (s + a) c = smt_emod_total (s + b) c)) /\
  (!c a b s. (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (a * s) c = smt_emod_total (b * s) c)) /\
  (!c a b s. (smt_emod_total a c = smt_emod_total b c) ==>
            (smt_emod_total (s * a) c = smt_emod_total (s * b) c))
Proof
  rpt conj_tac >> rpt gen_tac >> Cases_on `c = 0` >>
  simp [smt_emod_total_zero] >>
  metis_tac [smt_emod_total_absorb,
             smt_emod_total_add_left, smt_emod_total_add_right,
             smt_emod_total_mult_left, smt_emod_total_mult_right]
QED

Theorem smt_emod_total_divides:
  !c r. c int_divides r <=> (smt_emod_total r c = 0)
Proof
  rpt gen_tac >> Cases_on `c = 0` >-
    simp [smt_emod_total_zero, integerTheory.INT_DIVIDES_MOD0] >>
  `ABS c <> 0` by simp [] >>
  `ABS c int_divides r <=> c int_divides r` by
    rw [integerTheory.INT_ABS, integerTheory.INT_DIVIDES_NEG] >>
  ASM_SIMP_TAC pureSimps.pure_ss [smt_emod_total_compute] >>
  metis_tac [integerTheory.INT_DIVIDES_MOD0]
QED

(* Z3's indexed sequence operations take an arbitrary integer start index. *)
Definition smt_seq_mapi_def:
  (smt_seq_mapi f (i : int) ([] : 'a list) = ([] : 'b list)) /\
  (smt_seq_mapi f i (x::xs) = f i x :: smt_seq_mapi f (i + 1) xs)
End

Definition smt_seq_foldli_def:
  (smt_seq_foldli f (i : int) (a : 'b) ([] : 'a list) = a) /\
  (smt_seq_foldli f i a (x::xs) = smt_seq_foldli f (i + 1) (f i a x) xs)
End

Definition smt_seq_last_indexof_def:
  smt_seq_last_indexof (s : 'a list) t =
    case smt_seq_indexof_aux (REVERSE t) 0 (REVERSE s) of
      NONE => (-1 : int)
    | SOME i => &(LENGTH s) - &(LENGTH t) - &i
End

(* Equality on this carrier is equality of languages, as in SMT-LIB. *)
Datatype:
  smtseq_reglan = SmtSeqLanguage ('a list -> bool)
End

Definition smt_seq_to_re_def:
  smt_seq_to_re (s : 'a list) = SmtSeqLanguage (\t. t = s)
End

Definition smt_seq_in_re_def:
  smt_seq_in_re s (SmtSeqLanguage accepts) <=> accepts s
End

(* Inspect prefix lengths in ascending order, starting at [n]. *)
Definition smt_seq_re_prefix_def:
  (smt_seq_re_prefix s r n 0 =
     if smt_seq_in_re (TAKE n s) r then SOME n else NONE) /\
  (smt_seq_re_prefix s r n (SUC fuel) =
     if smt_seq_in_re (TAKE n s) r then SOME n
     else smt_seq_re_prefix s r (SUC n) fuel)
End

(* Allow a zero-length prefix for replace_re, but skip it for replace_re_all. *)
Definition smt_seq_find_re_def:
  smt_seq_find_re allow_empty s r =
    let n = if allow_empty then 0 else 1 in
      if LENGTH s < n then NONE
      else smt_seq_re_prefix s r n (LENGTH s - n)
End

Definition smt_seq_replace_re_def:
  (smt_seq_replace_re [] r u =
    if smt_seq_in_re [] r then u else []) /\
  (smt_seq_replace_re (x::xs) r u =
    case smt_seq_find_re T (x::xs) r of
      NONE => x::smt_seq_replace_re xs r u
    | SOME n => u ++ DROP n (x::xs))
End

Definition smt_seq_replace_re_all_aux_def:
  (smt_seq_replace_re_all_aux 0 s r u = s) /\
  (smt_seq_replace_re_all_aux (SUC fuel) s r u =
     case s of
       [] => []
     | x::xs =>
         case smt_seq_find_re F s r of
           NONE => x::smt_seq_replace_re_all_aux fuel xs r u
         | SOME n => u ++ smt_seq_replace_re_all_aux fuel (DROP n s) r u)
End

Definition smt_seq_replace_re_all_def:
  smt_seq_replace_re_all s r u =
    smt_seq_replace_re_all_aux (LENGTH s) s r u
End

(* Keep the Z3 spelling separate from cvc5's seq.replace_all on emission. *)
Definition smt_seq_z3_replace_all_def:
  smt_seq_z3_replace_all s t u = smt_seq_replace_all s t u
End

Theorem smt_seq_mapi_append:
  !xs i. smt_seq_mapi f i (xs ++ ys) =
    smt_seq_mapi f i xs ++ smt_seq_mapi f (i + &(LENGTH xs)) ys
Proof
  Induct >> simp [smt_seq_mapi_def, integerTheory.INT,
    AC integerTheory.INT_ADD_ASSOC integerTheory.INT_ADD_COMM]
QED

Theorem smt_seq_foldli_append:
  !xs i a. smt_seq_foldli f i a (xs ++ ys) =
    smt_seq_foldli f (i + &(LENGTH xs)) (smt_seq_foldli f i a xs) ys
Proof
  Induct >> simp [smt_seq_foldli_def, integerTheory.INT,
    AC integerTheory.INT_ADD_ASSOC integerTheory.INT_ADD_COMM]
QED

Theorem smt_seq_last_indexof_empty:
  smt_seq_last_indexof s [] = &(LENGTH s)
Proof
  simp [smt_seq_last_indexof_def, smt_seq_indexof_aux_empty]
QED

Theorem smt_seq_last_indexof_self:
  smt_seq_last_indexof s s = 0
Proof
  simp [smt_seq_last_indexof_def, smt_seq_indexof_aux_self]
QED

Theorem smt_seq_in_to_re:
  smt_seq_in_re s (smt_seq_to_re t) <=> (s = t)
Proof
  simp [smt_seq_in_re_def, smt_seq_to_re_def]
QED

(* ---------------------------------------------------------------------- *)
(* Nonlinear arithmetic replay                                             *)
(* ---------------------------------------------------------------------- *)

Theorem smt_int_floor_bounds:
  !x. real_of_int (INT_FLOOR x) <= x /\
      x < real_of_int (INT_FLOOR x) + 1
Proof
  ACCEPT_TAC (SIMP_RULE bool_ss [intrealTheory.real_of_int_add,
                                intrealTheory.real_of_int_num]
                       intrealTheory.INT_FLOOR_BOUNDS)
QED

Theorem smt_num_floor:
  !x. realax$NUM_FLOOR x = Num (integer$int_max 0 (INT_FLOOR x))
Proof
  simp [GSYM int_num_floor_total]
QED

Theorem smt_num_ceiling:
  !x. realax$NUM_CEILING x = Num (integer$int_max 0 (INT_CEILING x))
Proof
  simp [GSYM int_num_ceiling_total]
QED

Theorem smt_int_le_real:
  !a b:int. a <= b ==> 0 <= real_of_int b - real_of_int a
Proof
  simp [realTheory.REAL_SUB_LE]
QED

Theorem smt_int_lt_real:
  !a b:int. a < b ==> 0 <= real_of_int b - real_of_int a - 1
Proof
  rpt strip_tac >>
  `a + 1 <= b` by intLib.ARITH_TAC >>
  `real_of_int (a + 1) <= real_of_int b`
    by ASM_REWRITE_TAC [intrealTheory.real_of_int_le] >>
  full_simp_tac bool_ss
    [intrealTheory.real_of_int_add, intrealTheory.real_of_int_num] >>
  ntac 2 (pop_assum mp_tac) >> RealArith.REAL_ARITH_TAC
QED

Theorem smt_int_eq_le:
  !a b:int. (a = b) ==> a <= b /\ b <= a
Proof
  simp [integerTheory.INT_LE_REFL]
QED

Theorem smt_real_eq_by_bounds:
  !c x y:real. c <> 0 ==> 0 <= c * (x - y) ==> 0 <= -(c * (x - y)) ==> (x = y)
Proof
  rpt strip_tac >>
  `c * (x - y) = 0`
    by (rpt (pop_assum mp_tac) >> RealArith.REAL_ARITH_TAC) >>
  `(c = 0) \/ (x - y = 0)`
    by ASM_REWRITE_TAC [GSYM realTheory.REAL_ENTIRE] >>
  pop_assum mp_tac >> ASM_REWRITE_TAC [realTheory.REAL_SUB_0]
QED

Theorem smt_factor_pos:
  !x:real. 0 < x ==>
    (!q. 0 <= x * q <=> 0 <= q) /\
    (!q. 0 < x * q <=> 0 < q)
Proof
  gen_tac >> strip_tac >> conj_tac >> gen_tac
  >- (mp_tac (Q.SPECL [`x`, `0r`, `q`] realTheory.REAL_LE_LMUL) >>
      asm_rewrite_tac [realTheory.REAL_MUL_RZERO]) >>
  irule realTheory.REAL_LT_LMUL_0 >> asm_rewrite_tac []
QED

Theorem smt_factor_neg:
  !x:real. x < 0 ==>
    (!q. 0 <= x * q <=> 0 <= -q) /\
    (!q. 0 < x * q <=> 0 < -q)
Proof
  gen_tac >> strip_tac >> conj_tac >> gen_tac
  >- (mp_tac (Q.SPECL [`x`, `0r`, `q`] realTheory.REAL_LE_LMUL_NEG) >>
      asm_rewrite_tac [realTheory.REAL_MUL_RZERO, realTheory.REAL_NEG_GE0]) >>
  mp_tac (Q.SPECL [`x`, `0r`, `q`] realTheory.REAL_LT_LMUL_NEG) >>
  asm_rewrite_tac [realTheory.REAL_MUL_RZERO, realTheory.REAL_NEG_GT0]
QED

Theorem smt_real_sign_split:
  !x:real. x < 0 \/ (x = 0) \/ 0 < x
Proof
  RealArith.REAL_ARITH_TAC
QED

Theorem smt_strict_power:
  !x n. 0 < x ==> 0 < x pow n
Proof
  Cases_on `n` >> simp [realTheory.POW_POS_LT]
QED

Theorem real_of_int_pow:
  !x n. real_of_int (x ** n) = real_of_int x pow n
Proof
  gen_tac >> Induct >>
  simp [integerTheory.INT_POW, realTheory.pow, intrealTheory.real_of_int_mul]
QED

Theorem smt_int_neq:
  !a b:int. a <> b <=> a < b \/ b < a
Proof
  intLib.ARITH_TAC
QED

Theorem smt_real_neq:
  !a b:real. a <> b <=> a < b \/ b < a
Proof
  RealArith.REAL_ARITH_TAC
QED

(* the spellings of the absolute value in solver output *)
Theorem smt_int_abs_spellings:
  !i:int.
    ((if i < 0 then -i else i) = ABS i) /\
    ((if i < 0 then -1 * i else i) = ABS i) /\
    ((if i <= 0 then -i else i) = ABS i) /\
    ((if i <= 0 then -1 * i else i) = ABS i) /\
    ((if 0 <= i then i else -i) = ABS i) /\
    ((if 0 <= i then i else -1 * i) = ABS i) /\
    ((if 0 < i then i else -i) = ABS i) /\
    ((if 0 < i then i else -1 * i) = ABS i) /\
    (ABS (-1 * i) = ABS i)
Proof
  intLib.ARITH_TAC
QED

Theorem smt_int_sign:
  !d:int. 0 <= d \/ d < 0
Proof
  intLib.ARITH_TAC
QED

Theorem smt_int_abs_sign:
  (!d:int. 0 <= d ==> (ABS d = d)) /\ (!d:int. d < 0 ==> (ABS d = -d))
Proof
  intLib.ARITH_TAC
QED

Theorem smt_emod_neg:
  !a b. emod a b = emod a (-b)
Proof
  simp [integerTheory.EMOD_DEF, integerTheory.INT_ABS_NEG]
QED

Theorem smt_ediv_neg:
  !a b. b <> 0 ==> (ediv a b = -ediv a (-b))
Proof
  rpt strip_tac >>
  Cases_on `0 < b` >>
  `if 0 < b then ~(0 < -b) else 0 < -b` by intLib.ARITH_TAC >>
  pop_assum mp_tac >>
  ASM_REWRITE_TAC [integerTheory.EDIV_DEF] >>
  simp [integerTheory.INT_NEGNEG]
QED

(* a negative divisor, or argument of the absolute value *)
Theorem smt_int_negative_divisor:
  !d:int. d < 0 ==>
    (ABS d = -d) /\ (!a. emod a d = emod a (-d)) /\
    (!a. ediv a d = -ediv a (-d))
Proof
  rpt strip_tac
  >- (pop_assum mp_tac >> intLib.ARITH_TAC)
  >- MATCH_ACCEPT_TAC smt_emod_neg >>
  MATCH_MP_TAC smt_ediv_neg >> pop_assum mp_tac >> intLib.ARITH_TAC
QED

Theorem smt_int_cofactor_split:
  !q:int. q <= -1 \/ (q = 0) \/ 1 <= q
Proof
  intLib.ARITH_TAC
QED

(* Equations between concatenations (SmtSeqEquations). *)

Theorem list_eq_self_middle:
  !x a b. (x = a ++ (x ++ b)) <=> (a = []) /\ (b = [])
Proof
  rpt gen_tac >>
  reverse eq_tac >- simp [] >>
  disch_then (mp_tac o AP_TERM ``LENGTH : 'a list -> num``) >>
  REWRITE_TAC [listTheory.LENGTH_APPEND, GSYM listTheory.LENGTH_NIL] >>
  decide_tac
QED

Theorem list_snoc_11:
  !x y a b. (x ++ [a] = y ++ [b]) <=> (x = y) /\ (a = b)
Proof
  simp [GSYM listTheory.SNOC_APPEND, listTheory.SNOC_11] >>
  metis_tac []
QED

Theorem not_iff_cases:
  !p q. ~(p <=> q) <=> (p /\ ~q) \/ (~p /\ q)
Proof
  rpt Cases >> simp []
QED

(* The number of times [e] stands in a list, as [n + s]: [n] counts the
   elements known to be [e], [s] sums what the other parts contribute. *)
Theorem list_count_nil:
  !e. LENGTH (FILTER ($= e) []) = 0 + 0
Proof
  simp []
QED

Theorem list_count_hit:
  !e t n s. (LENGTH (FILTER ($= e) t) = n + s) ==>
            (LENGTH (FILTER ($= e) (e::t)) = SUC n + s)
Proof
  simp [arithmeticTheory.ADD_CLAUSES]
QED

Theorem list_count_miss:
  !e h t c. e <> h ==> (LENGTH (FILTER ($= e) t) = c) ==>
            (LENGTH (FILTER ($= e) (h::t)) = c)
Proof
  simp []
QED

Theorem list_count_segment:
  !e a b n s.
    (LENGTH (FILTER ($= e) b) = n + s) ==>
    (LENGTH (FILTER ($= e) (a ++ b)) = n + (LENGTH (FILTER ($= e) a) + s))
Proof
  simp [listTheory.FILTER_APPEND_DISTRIB]
QED

(* Word operations that the translation has no symbol for, stated by the
   operations it has (Library.word_definition_ss). *)

open wordsTheory arithmeticTheory

Theorem word_join_concat:
  !(v:'a word) (w:'b word). word_join v w = (v @@ w) : ('a + 'b) word
Proof
  rewrite_tac [word_concat_def, w2w_id]
QED

Definition smt_reverse_bits_def:
  (smt_reverse_bits (w:'a word) 0 = 0w) /\
  (smt_reverse_bits w (SUC i) =
     smt_reverse_bits w i || ((w >>> i) && 1w) << (dimindex(:'a) - 1 - i))
End

Theorem smt_reverse_bit[local]:
  !(w:'a word) i j.
    i < dimindex(:'a) /\ j < dimindex(:'a) ==>
    ((((w >>> i) && 1w) << (dimindex(:'a) - 1 - i)) ' j <=>
     (j = dimindex(:'a) - 1 - i) /\ w ' i)
Proof
  rpt strip_tac >> Cases_on `j = dimindex(:'a) - 1 - i` >>
  asm_simp_tac (arith_ss ++ fcpLib.FCP_ss)
    [word_lsl_def, word_and_def, word_lsr_def, word_index, DIMINDEX_GT_0]
  >- simp [bitTheory.BIT0_ODD] >>
  Cases_on `dimindex(:'a) <= i + (j + 1)` >> asm_simp_tac std_ss [] >>
  `~BIT (i + (j + 1) - dimindex(:'a)) 1` suffices_by simp [] >>
  irule bitTheory.NOT_BIT_GT_TWOEXP >>
  simp [ONE_LT_EXP]
QED

Theorem smt_reverse_bits_bit:
  !n (w:'a word) j.
    n <= dimindex(:'a) /\ j < dimindex(:'a) ==>
    ((smt_reverse_bits w n) ' j <=>
     dimindex(:'a) - 1 - j < n /\ w ' (dimindex(:'a) - 1 - j))
Proof
  Induct >> rpt gen_tac >> strip_tac >>
  asm_simp_tac std_ss [smt_reverse_bits_def, word_0,
    prim_recTheory.NOT_LESS_0] >>
  `n <= dimindex(:'a) /\ n < dimindex(:'a)` by decide_tac >>
  asm_simp_tac std_ss [word_or_def, fcpTheory.FCP_BETA, smt_reverse_bit] >>
  Cases_on `j = dimindex(:'a) - 1 - n` >| [
    `dimindex(:'a) - 1 - j = n` by decide_tac >>
    asm_simp_tac std_ss [prim_recTheory.LESS_SUC_REFL,
      prim_recTheory.LESS_REFL] >>
    Cases_on `w ' n` >> asm_simp_tac arith_ss [],
    `(dimindex(:'a) - 1 - j < SUC n) <=> (dimindex(:'a) - 1 - j < n)`
      by decide_tac >>
    asm_simp_tac std_ss [] >>
    Cases_on `w ' (dimindex(:'a) - 1 - j)` >> asm_simp_tac std_ss [] >>
    decide_tac
  ]
QED

Theorem word_reverse_bits:
  !w:'a word. word_reverse w = smt_reverse_bits w (dimindex(:'a))
Proof
  rw [fcpTheory.CART_EQ, word_reverse_def, fcpTheory.FCP_BETA,
      smt_reverse_bits_bit, DIMINDEX_GT_0]
QED

Theorem saturate_mul_word:
  !a b:'a word.
    FINITE univ(:'a) /\ (dimindex(:'b) = 2 * dimindex(:'a)) ==>
    (saturate_mul a b =
     if w2w (UINT_MAXw : 'a word) <+ (w2w a * w2w b : 'b word)
     then UINT_MAXw else a * b)
Proof
  rpt strip_tac >>
  assume_tac (Q.ISPEC `a:'a word` w2n_lt) >>
  assume_tac (Q.ISPEC `b:'a word` w2n_lt) >>
  `dimword(:'b) = dimword(:'a) * dimword(:'a)`
    by asm_simp_tac std_ss [dimword_def, TIMES2, EXP_ADD] >>
  `0 < dimword(:'a)` by rewrite_tac [ZERO_LT_dimword] >>
  `w2n a * w2n b < dimword(:'b)`
    by (asm_rewrite_tac [] >>
        `?d. dimword(:'a) = SUC d` by (Cases_on `dimword(:'a)` >> fs []) >>
        `w2n a <= d /\ w2n b <= d` by decide_tac >>
        `w2n a * w2n b <= d * d` by (irule LESS_MONO_MULT2 >>
           asm_rewrite_tac []) >>
        asm_simp_tac std_ss [MULT_CLAUSES] >> decide_tac) >>
  `dimword(:'a) <= dimword(:'b)`
    by (asm_rewrite_tac [] >>
        Cases_on `dimword(:'a)` >> fs [MULT_CLAUSES]) >>
  `w2n (UINT_MAXw : 'a word) = dimword(:'a) - 1`
    by (simp_tac std_ss [word_T_def, wordsTheory.UINT_MAX_def, w2n_n2w] >>
        irule LESS_MOD >> decide_tac) >>
  `w2n (w2w (UINT_MAXw : 'a word) : 'b word) = dimword(:'a) - 1`
    by (simp_tac std_ss [Once w2w_def, w2n_n2w] >>
        asm_rewrite_tac [] >> irule LESS_MOD >>
        qpat_x_assum `dimword(:'b) = _` (fn th => rewrite_tac [GSYM th]) >>
        decide_tac) >>
  `w2n (w2w a * w2w b : 'b word) = w2n a * w2n b`
    by (`w2n a < dimword(:'b) /\ w2n b < dimword(:'b)` by decide_tac >>
        asm_simp_tac std_ss [w2w_def, word_mul_n2w, w2n_n2w, LESS_MOD]) >>
  asm_rewrite_tac [saturate_mul_def, saturate_n2w_def, WORD_LO] >>
  Cases_on `dimword(:'a) <= w2n a * w2n b`
  >- (`dimword(:'a) - 1 < w2n a * w2n b` by decide_tac >>
      asm_simp_tac bool_ss []) >>
  `~(dimword(:'a) - 1 < w2n a * w2n b)` by decide_tac >>
  asm_simp_tac bool_ss [word_mul_def]
QED

Theorem add_with_carry_word:
  !x y:'a word c.
    add_with_carry (x, y, c) =
    (x + y + (if c then 1w else 0w),
     (if c then ~x <=+ y else ~x <+ y),
     (word_msb x <=> word_msb y) /\
     (word_msb x <=/=> word_msb (x + y + (if c then 1w else 0w))))
Proof
  rpt gen_tac >> simp_tac std_ss [add_with_carry_def, LET_THM] >>
   `w2n x < dimword(:'a) /\ w2n y < dimword(:'a)` by rw [w2n_lt] >>
   `w2n (~x) = dimword(:'a) - 1 - w2n x` by
     (Q.ISPEC_THEN `x` STRUCT_CASES_TAC ranged_word_nchotomy >>
      asm_simp_tac std_ss [word_1comp_n2w, w2n_n2w, LESS_MOD] >>
      `dimword(:'a) - 1 - n < dimword(:'a)` by decide_tac >>
      asm_simp_tac std_ss [LESS_MOD]) >>
   `n2w (w2n x + w2n y + if c then 1 else 0) =
      x + y + (if c then 1w else 0w)` by
     (Cases_on `c` >>
      ASM_REWRITE_TAC [GSYM word_add_n2w, n2w_w2n, WORD_ADD_0]) >>
   asm_simp_tac std_ss [w2n_n2w] >>
   `!s. (s MOD dimword(:'a) <> s) <=> dimword(:'a) <= s` by
     (rpt strip_tac >> Cases_on `s < dimword(:'a)` >> fs [] >>
      `s MOD dimword(:'a) < dimword(:'a)` by rw [MOD_LESS, ZERO_LT_dimword] >>
      decide_tac) >>
   qpat_x_assum `n2w _ = _` (K ALL_TAC) >>
   first_x_assum (fn th => REWRITE_TAC [th]) >>
   Cases_on `c` >> rw [WORD_LO, WORD_LS]
QED

Theorem carry_DIV[local]:
  !x a b:num. b <= a /\ a < x ==> ((a + (x - b)) DIV x = 1)
Proof
  rpt strip_tac >> `0 < x` by decide_tac >>
  asm_simp_tac std_ss [DIV_EQ_X] >> decide_tac
QED

Theorem nzcv_word:
  !a b:'a word.
    nzcv a b =
    (word_msb (a - b), a - b = 0w, b <=+ a,
     (word_msb a <=/=> word_msb b) /\ (word_msb (a - b) <=/=> word_msb a))
Proof
  rpt gen_tac >> simp_tac std_ss [nzcv_def, LET_THM] >>
  `n2w (w2n a + w2n (-b)) = a - b` by
     REWRITE_TAC [word_sub_def, GSYM word_add_n2w, n2w_w2n] >>
  asm_simp_tac std_ss [] >>
  Cases_on `b = 0w` >- simp [WORD_0_LS] >>
  assume_tac (Q.ISPEC `a:'a word` w2n_lt) >>
  assume_tac (Q.ISPEC `b:'a word` w2n_lt) >>
  `w2n b <> 0` by rw [w2n_eq_0] >>
  `w2n (-b) = dimword(:'a) - w2n b` by
     (rewrite_tac [word_2comp_def, w2n_n2w] >> irule LESS_MOD >>
      decide_tac) >>
  `BIT (dimindex(:'a)) (w2n a + (dimword(:'a) - w2n b)) <=>
   w2n b <= w2n a` suffices_by simp [WORD_LS] >>
  rewrite_tac [bitTheory.BIT_def, bitTheory.BITS_THM] >>
  `SUC (dimindex(:'a)) - dimindex(:'a) = 1` by decide_tac >>
  asm_rewrite_tac [GSYM dimword_def, EXP_1] >>
  Cases_on `w2n b <= w2n a`
  >- (`(w2n a + (dimword(:'a) - w2n b)) DIV dimword(:'a) = 1` by
        (irule carry_DIV >> conj_tac >> first_assum ACCEPT_TAC) >>
      asm_simp_tac arith_ss []) >>
  `(w2n a + (dimword(:'a) - w2n b)) DIV dimword(:'a) = 0` by
     (irule LESS_DIV_EQ_ZERO >> decide_tac) >>
  asm_simp_tac arith_ss []
QED

Theorem word_rrx_word:
  !c (w:'a word).
    word_rrx (c, w) =
    (word_lsb w, w >>> 1 || (if c then INT_MINw else 0w))
Proof
  rw [word_rrx_def, word_lsb_def, fcpTheory.CART_EQ, word_or_def,
       word_lsr_def, word_L, word_0, fcpTheory.FCP_BETA] >>
   Cases_on `i = dimindex (:'a) - 1` >> asm_simp_tac arith_ss [] >>
   `i + 1 < dimindex (:'a)` by decide_tac >> asm_simp_tac std_ss []
QED

Theorem word_sign_extend_word:
  !n (w:'a word).
    word_sign_extend n w =
    if n = 0 then (if word_lsb w then UINT_MAXw else 0w)
    else if dimindex(:'a) <= n then w
    else (w << (dimindex(:'a) - n)) >> (dimindex(:'a) - n)
Proof
  rpt gen_tac >>
  `!j. j < dimindex(:'a) ==> (w ' j = BIT j (w2n w))` by
    (rpt strip_tac >> qspec_then `w` (fn th => CONV_TAC (LAND_CONV
       (ONCE_REWRITE_CONV [GSYM th]))) n2w_w2n >>
     asm_simp_tac std_ss [word_index]) >>
  `w2n w < 2 ** dimindex(:'a)` by rw [GSYM dimword_def, w2n_lt] >>
  `!m. ~(m = 0) ==> (w2n w MOD 2 ** m = BITS (m - 1) 0 (w2n w))` by
    (Cases >> rw [bitTheory.BITS_ZERO3, ADD1]) >>
  rw [word_sign_extend_def, fcpTheory.CART_EQ, word_index, word_asr_def,
      word_lsl_def, word_msb_def, word_lsb_def, word_T, fcpTheory.FCP_BETA,
      word_0]
  >- (asm_simp_tac std_ss [WORD_NEG_1_T, word_T, word_index,
        bitTheory.BIT_EXP_SUB1] >>
      asm_simp_tac std_ss [bitTheory.SIGN_EXTEND_def, LET_THM, EXP, MOD_1,
        bitTheory.BIT_ZERO, SUB_0, bitTheory.BIT_EXP_SUB1])
  >- asm_simp_tac std_ss [bitTheory.SIGN_EXTEND_def, LET_THM, EXP, MOD_1,
       bitTheory.BIT_ZERO, SUB_0]
  >- (`i < n /\ 0 + i <= n - 1` by decide_tac >>
      `n <= dimindex(:'a) ==> i < n` by ASM_REWRITE_TAC [] >>
      `BIT i (BITS (n - 1) 0 (w2n w)) = BIT i (w2n w)` by
        (imp_res_tac bitTheory.BIT_OF_BITS_THM >> fs []) >>
      asm_simp_tac std_ss [bitTheory.BIT_SIGN_EXTEND]) >>
  `n < dimindex(:'a)` by decide_tac >>
  `(dimindex(:'a) <= i + dimindex(:'a) - n) <=> ~(i < n)` by decide_tac >>
  asm_simp_tac std_ss [bitTheory.BIT_SIGN_EXTEND,
    bitTheory.BIT_OF_BITS_THM] >>
  `n <= dimindex(:'a)` by decide_tac >>
  asm_simp_tac std_ss [] >>
  Cases_on `i < n` >> asm_simp_tac std_ss [] >>
  `0 + i <= n - 1` by decide_tac >>
  `BIT i (BITS (n - 1) 0 (w2n w)) = BIT i (w2n w)` by
    (imp_res_tac bitTheory.BIT_OF_BITS_THM >> fs []) >>
  asm_simp_tac std_ss []
QED

Theorem word_signed_bits_word:
  !h l (w:'a word).
    (h --- l) w =
    if l <= MIN h (dimindex(:'a) - 1) then
      (w << (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1))) >>
      (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1) + l)
    else 0w
Proof
  rpt gen_tac >> rw [word_signed_bits_def, fcpTheory.CART_EQ, word_asr_def,
     word_lsl_def, word_msb_def, fcpTheory.FCP_BETA, word_0, DIMINDEX_GT_0] >>
   qabbrev_tac `m = MIN h (dimindex (:'a) - 1)` >>
   `0 < dimindex(:'a)` by rw [DIMINDEX_GT_0] >>
   `m < dimindex(:'a)` by (simp [Abbr `m`, MIN_DEF] >> rw []) >>
   `dimindex (:'a) - 1 - (dimindex (:'a) - (m + 1)) = m` by decide_tac >>
   Cases_on `i + l <= m`
   >- (`MIN (i + l) m = i + l` by rw [MIN_DEF] >>
       `~(dimindex (:'a) <= i + (dimindex (:'a) - (m + 1) + l))`
         by decide_tac >>
       asm_simp_tac std_ss []) >>
   `MIN (i + l) m = m` by rw [MIN_DEF] >>
   `dimindex (:'a) <= i + (dimindex (:'a) - (m + 1) + l)` by decide_tac >>
   asm_simp_tac std_ss []
QED

Theorem word_extract_high:
  !h l (w:'a word).
    dimindex(:'a) <= h ==>
    (((h >< l) w : 'b word) = (dimindex(:'a) - 1 >< l) w)
Proof
  rw [word_extract_def] >>
  `dimindex(:'a) - 1 < h` by (assume_tac DIMINDEX_GT_0 >> decide_tac) >>
  imp_res_tac WORD_BITS_MIN_HIGH >> fs []
QED

Theorem word_bits_high:
  !h l (w:'a word).
    dimindex(:'a) <= h ==> ((h -- l) w = (dimindex(:'a) - 1 -- l) w)
Proof
  rw [] >>
  `dimindex(:'a) - 1 < h` by (assume_tac DIMINDEX_GT_0 >> decide_tac) >>
  imp_res_tac WORD_BITS_MIN_HIGH >> fs []
QED

Theorem word_extract_empty:
  !h l (w:'a word). h < l ==> (((h >< l) w : 'b word) = 0w)
Proof
  rw [word_extract_def, WORD_BITS_ZERO, w2w_0]
QED

(* Number constants that the translation has no symbol for, stated by the
   operations it has (SmtLib). *)

Theorem MODEQ_MOD:
  !n a b. MODEQ n a b <=> (a MOD n = b MOD n)
Proof
  Cases >| [
    REWRITE_TAC [arithmeticTheory.MODEQ_DEF, arithmeticTheory.MULT_CLAUSES,
      arithmeticTheory.ADD_CLAUSES, arithmeticTheory.MOD_0] >>
    bossLib.simp [],
    MATCH_MP_TAC arithmeticTheory.MODEQ_NONZERO_MODEQUALITY >>
    REWRITE_TAC [prim_recTheory.LESS_0]
  ]
QED

Theorem divides_MOD:
  !a b. divides a b <=> (b MOD a = 0)
Proof
  Cases >| [
    bossLib.simp [dividesTheory.ZERO_DIVIDES, arithmeticTheory.MOD_0],
    GEN_TAC >> MATCH_MP_TAC dividesTheory.DIVIDES_MOD_0 >>
    REWRITE_TAC [prim_recTheory.LESS_0]
  ]
QED

(* Constants on options, sums, pairs, lists and characters that the
   translation has no symbol for, stated by case analysis and by the
   operations it has (SmtLib). *)

Theorem IS_SOME_smt:
  !x:'a option. IS_SOME x <=> ~(x = NONE)
Proof
  Cases >> REWRITE_TAC [optionTheory.IS_SOME_DEF, optionTheory.NOT_SOME_NONE]
QED

Theorem OPTION_ALL_smt:
  !P (x:'a option). OPTION_ALL P x <=> option_CASE x T (\y. P y)
Proof
  gen_tac >> Cases >> bossLib.simp []
QED

Theorem OPTION_APPLY_smt:
  !f (x:'a option). OPTION_APPLY f x =
    option_CASE f NONE (\g:'a -> 'b. OPTION_MAP g x)
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_BIND_smt:
  !m (f:'a -> 'b option). OPTION_BIND m f = option_CASE m NONE (\x. f x)
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_CHOICE_smt:
  !m (n:'a option). OPTION_CHOICE m n = option_CASE m n (\x. SOME x)
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_GUARD_smt:
  !b. OPTION_GUARD b = if b then SOME () else NONE
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_IGNORE_BIND_smt:
  !m1 (m2:'b option).
    OPTION_IGNORE_BIND (m1:'a option) m2 = option_CASE m1 NONE (\x. m2)
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_JOIN_smt:
  !x:'a option option. OPTION_JOIN x = option_CASE x NONE (\y. y)
Proof
  Cases >> bossLib.simp []
QED

Theorem OPTION_MAP_smt:
  !(f:'a -> 'b) x. OPTION_MAP f x = option_CASE x NONE (\y. SOME (f y))
Proof
  gen_tac >> Cases >> bossLib.simp []
QED

Theorem OPTION_MAP2_smt:
  !(f:'a -> 'b -> 'c) x y.
    OPTION_MAP2 f x y =
    option_CASE x NONE (\a. option_CASE y NONE (\b. SOME (f a b)))
Proof
  gen_tac >> Cases >> Cases >> bossLib.simp []
QED

Theorem OPTREL_smt:
  !R (x:'a option) (y:'b option).
    OPTREL R x y <=>
    option_CASE x (y = NONE) (\a. option_CASE y F (\b. R a b))
Proof
  gen_tac >> Cases >> Cases >> bossLib.simp [optionTheory.OPTREL_def]
QED

Theorem ISL_smt:
  !x:'a + 'b. ISL x <=> sum_CASE x (\a. T) (\b. F)
Proof
  Cases >> bossLib.simp []
QED

Theorem ISR_smt:
  !x:'a + 'b. ISR x <=> sum_CASE x (\a. F) (\b. T)
Proof
  Cases >> bossLib.simp []
QED

Theorem SUM_ALL_smt:
  !P Q (x:'a + 'b). SUM_ALL P Q x <=> sum_CASE x (\a. P a) (\b. Q b)
Proof
  gen_tac >> gen_tac >> Cases >> bossLib.simp []
QED

Theorem SUM_MAP_smt:
  !(f:'a -> 'c) (g:'b -> 'd) x.
    SUM_MAP f g x = sum_CASE x (\a. INL (f a)) (\b. INR (g b))
Proof
  gen_tac >> gen_tac >> Cases >> bossLib.simp []
QED

Theorem FORALL_UNCURRY_smt:
  !f:'a -> 'b -> bool. (!) (UNCURRY f) <=> !a b. f a b
Proof
  gen_tac >> CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM ETA_AX)))) >>
  bossLib.simp [pairTheory.FORALL_PROD]
QED

Theorem EXISTS_UNCURRY_smt:
  !f:'a -> 'b -> bool. (?) (UNCURRY f) <=> ?a b. f a b
Proof
  gen_tac >> CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV (GSYM ETA_AX)))) >>
  bossLib.simp [pairTheory.EXISTS_PROD]
QED

Theorem LEX_smt:
  !R1 R2 (p:'a # 'b) q.
    (R1 LEX R2) p q <=>
    R1 (FST p) (FST q) \/ (FST p = FST q) /\ R2 (SND p) (SND q)
Proof
  gen_tac >> gen_tac >> Cases >> Cases >> bossLib.simp [pairTheory.LEX_DEF]
QED

Theorem RPROD_smt:
  !R1 R2 (p:'a # 'b) (q:'c # 'd).
    (R1 ### R2) p q <=> R1 (FST p) (FST q) /\ R2 (SND p) (SND q)
Proof
  gen_tac >> gen_tac >> Cases >> Cases >> bossLib.simp [pairTheory.RPROD_DEF]
QED

Theorem oHD_smt:
  !l:'a list. oHD l = list_CASE l NONE (\h t. SOME h)
Proof
  Cases >> bossLib.simp [listTheory.oHD_def]
QED

Theorem char_eq_ORD:
  !c n. n < 256 ==>
    ((c = CHR n) <=> (ORD c = n)) /\ ((CHR n = c) <=> (ORD c = n))
Proof
  bossLib.metis_tac [stringTheory.ORD_CHR_RWT, stringTheory.CHR_ORD]
QED

(* Membership in the sets that the option, sum and pair types give. *)

Theorem IN_setFST_smt:
  !(x:'a) (p:'a # 'b). x IN setFST p <=> (x = FST p)
Proof
  simp_tac bool_ss [pairTheory.setFST_def, IN_DEF] >> bossLib.simp []
QED

Theorem IN_setSND_smt:
  !(x:'b) (p:'a # 'b). x IN setSND p <=> (x = SND p)
Proof
  simp_tac bool_ss [pairTheory.setSND_def, IN_DEF] >> bossLib.simp []
QED

Theorem IN_setL_smt:
  !(x:'a) (s:'a + 'b). x IN setL s <=> sum_CASE s (\a. x = a) (\b. F)
Proof
  gen_tac >> Cases >> bossLib.simp [sumTheory.setL_def, IN_DEF]
QED

Theorem IN_setR_smt:
  !(x:'b) (s:'a + 'b). x IN setR s <=> sum_CASE s (\a. F) (\b. x = b)
Proof
  gen_tac >> Cases >> bossLib.simp [sumTheory.setR_def, IN_DEF]
QED

Theorem IN_SUM_FIN_smt:
  !A B (ab:'a + 'b).
    ab IN SUM_FIN A B <=> sum_CASE ab (\a. a IN A) (\b. b IN B)
Proof
  rpt gen_tac >> Cases_on `ab` >> bossLib.simp [sumTheory.IN_SUM_FIN_THM]
QED

Theorem SUM_REL_smt:
  !R1 R2 (x:'a + 'b) (y:'c + 'd).
    SUM_REL R1 R2 x y <=>
    sum_CASE x (\a. ISL y /\ R1 a (OUTL y)) (\b. ISR y /\ R2 b (OUTR y))
Proof
  rpt gen_tac >> Cases_on `x` >> bossLib.simp [sumTheory.SUM_REL_def]
QED

(* A bit field with bounds that are not literals, by shifts: the field is
   moved to the top of the word and down again. *)
Theorem word_bits_shifts:
  !h l (w:'a word).
    (h -- l) w =
    (w << (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1)))
      >>> (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1) + l)
Proof
  rpt gen_tac >>
  `0 < dimindex(:'a)` by rewrite_tac [fcpTheory.DIMINDEX_GT_0] >>
  `MIN h (dimindex(:'a) - 1) < dimindex(:'a)` by
    (rw [MIN_DEF] >> decide_tac) >>
  qabbrev_tac `m = MIN h (dimindex(:'a) - 1)` >>
  asm_simp_tac std_ss [fcpTheory.CART_EQ, word_bits_def] >>
  qx_gen_tac `i` >> strip_tac >>
  asm_simp_tac std_ss [word_lsr_def, word_lsl_def, fcpTheory.FCP_BETA] >>
  `(i + l <= h /\ i + l <= dimindex(:'a) - 1) <=> (i + l <= m)` by
    (simp_tac std_ss [Abbr `m`, MIN_DEF] >> rw [] >>
     decide_tac) >>
  Cases_on `i + l <= m` >> asm_simp_tac std_ss [] >| [
    `i + (dimindex(:'a) - 1 - m + l) < dimindex(:'a) /\
     dimindex(:'a) - 1 - m <= i + (dimindex(:'a) - 1 - m + l) /\
     (i + (dimindex(:'a) - 1 - m + l) - (dimindex(:'a) - 1 - m) = i + l) /\
     dimindex(:'a) <= 1 + (m + (i + (dimindex(:'a) - 1 - m + l)))`
      by decide_tac >>
    asm_simp_tac std_ss [fcpTheory.FCP_BETA],
    `~(i + (dimindex(:'a) - 1 - m + l) < dimindex(:'a))` by decide_tac >>
    asm_simp_tac std_ss []
  ]
QED

Theorem word_extract_shifts:
  !h l (w:'a word).
    (h >< l) w =
    w2w ((w << (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1)))
           >>> (dimindex(:'a) - 1 - MIN h (dimindex(:'a) - 1) + l)) : 'b word
Proof
  rewrite_tac [word_extract_def, combinTheory.o_THM, GSYM word_bits_shifts]
QED

(* The first [n] bits of [word_modify f w]. *)
Definition smt_word_modify_def:
  (smt_word_modify f (w:'a word) 0 = 0w : 'a word) /\
  (smt_word_modify f w (SUC i) =
     smt_word_modify f w i || (if f i (w ' i) then 1w << i else 0w))
End

Theorem smt_word_modify_bit[local]:
  !n f (w:'a word) j.
    n <= dimindex(:'a) /\ j < dimindex(:'a) ==>
    ((smt_word_modify f w n) ' j <=> j < n /\ f j (w ' j))
Proof
  Induct >> rpt gen_tac >> strip_tac
  >- asm_simp_tac arith_ss [smt_word_modify_def, word_0] >>
  `n <= dimindex(:'a) /\ n < dimindex(:'a)` by decide_tac >>
  `((if f n (w ' n) then 1w << n else 0w) : 'a word) ' j <=>
   (j = n) /\ f n (w ' n)` by (
    `!i. i < dimindex(:'a) ==> ((1w:'a word) ' i <=> (i = 0))` by (
      rpt strip_tac >> asm_simp_tac std_ss [word_index] >>
      Cases_on `i = 0` >- simp [bitTheory.BIT0_ODD] >>
      simp [] >> irule bitTheory.NOT_BIT_GT_TWOEXP >>
      simp [ONE_LT_EXP]) >>
    Cases_on `f n (w ' n)` >>
    asm_simp_tac std_ss [word_0, word_lsl_def, fcpTheory.FCP_BETA] >>
    Cases_on `n <= j` >> asm_simp_tac arith_ss []) >>
  asm_simp_tac std_ss [smt_word_modify_def, word_or_def,
    fcpTheory.FCP_BETA] >>
  Cases_on `j = n` >> asm_simp_tac arith_ss [] >>
  `j < SUC n <=> j < n` by decide_tac >> asm_simp_tac std_ss []
QED

Theorem word_modify_smt:
  !f (w:'a word). word_modify f w = smt_word_modify f w (dimindex(:'a))
Proof
  rw [fcpTheory.CART_EQ, word_modify_def, fcpTheory.FCP_BETA,
      smt_word_modify_bit]
QED

(* The left fold over the bits of [w] below [n], from the top down.  The
   accumulator occurs once, so unrolling the fold cannot duplicate it. *)
Definition smt_word_fold_def:
  (smt_word_fold f (w:'a word) acc 0 = acc) /\
  (smt_word_fold f w acc (SUC i) =
     smt_word_fold f w
       ((acc /\ (f T (w ' i) <=> ~f F (w ' i))) <=> ~f F (w ' i)) i)
End

Theorem smt_word_fold_FOLDL[local]:
  !n f (w:'a word) acc.
    smt_word_fold f w acc n =
    FOLDL f acc (GENLIST (\i. w ' (n - 1 - i)) n)
Proof
  Induct >> rpt gen_tac
  >- simp [smt_word_fold_def] >>
  `!a b. ((a /\ (f T b <=> ~f F b)) <=> ~f F b) = f a b` by (
    Cases >> gen_tac >> Cases_on `f F b` >> Cases_on `f T b` >>
    asm_rewrite_tac []) >>
  asm_simp_tac std_ss [smt_word_fold_def, listTheory.GENLIST_CONS,
    listTheory.FOLDL, combinTheory.o_DEF] >>
  `!i. SUC n - 1 - SUC i = n - SUC i` by decide_tac >>
  `!i. n - 1 - i = n - SUC i` by decide_tac >>
  `SUC n - 1 - 0 = n` by decide_tac >>
  asm_simp_tac bool_ss []
QED

Theorem FCP_K_word1[local]:
  !b. $FCP (K b) = (if b then 1w else 0w) : 1 word
Proof
  gen_tac >> Cases_on `b` >>
  rw [fcpTheory.CART_EQ, fcpTheory.FCP_BETA, word_index, word_0] >>
  `i = 0` by fs [] >> simp [bitTheory.BIT0_ODD]
QED

Theorem word_reduce_smt:
  !f (w:'a word).
    word_reduce f w =
    if smt_word_fold f w (w ' (dimindex(:'a) - 1)) (dimindex(:'a) - 1)
    then 1w else 0w
Proof
  rpt gen_tac >>
  `0 < dimindex(:'a)` by rewrite_tac [fcpTheory.DIMINDEX_GT_0] >>
  `?n. dimindex(:'a) = SUC n` by (
    Cases_on `dimindex(:'a)` >> fs []) >>
  `!i. SUC n - 1 - SUC i = n - 1 - i` by decide_tac >>
  `SUC n - 1 - 0 = n` by decide_tac >>
  `SUC n - 1 = n` by decide_tac >>
  asm_simp_tac std_ss [word_reduce_def, listTheory.GENLIST_CONS,
    listTheory.HD, listTheory.TL, combinTheory.o_DEF, smt_word_fold_FOLDL] >>
  `!i. n - 1 - i = n - SUC i` by decide_tac >>
  asm_simp_tac std_ss [FCP_K_word1, LET_THM, listTheory.HD, listTheory.TL]
QED

(* DEST_STRING takes a string apart once. *)
Theorem DEST_STRING_smt:
  !s. DEST_STRING s = list_CASE s NONE (\c r. SOME (c,r))
Proof
  Cases >> bossLib.simp [stringTheory.DEST_STRING_def]
QED

(* A string is one SMT sort and not a datatype, so a case analysis on it is a
   test for the empty string. *)
Theorem string_case_smt:
  !(s:string) (n:'b) f.
    list_CASE s n f = if s = "" then n else f (HD s) (TL s)
Proof
  Cases >> bossLib.simp []
QED

(* Shifts and rotations by an amount that is not a literal, by the shifts by
   a word. *)
Theorem word_shifts_smt:
  (!(w:'a word) n. w << n = w <<~ n2w (MIN n (dimindex(:'a)))) /\
  (!(w:'a word) n. w >> n = w >>~ n2w (MIN n (dimindex(:'a)))) /\
  (!(w:'a word) n. w >>> n = w >>>~ n2w (MIN n (dimindex(:'a))))
Proof
  `!n. MIN n (dimindex(:'a)) < dimword(:'a)` by
    (gen_tac >> assume_tac dimindex_lt_dimword >>
     rw [arithmeticTheory.MIN_DEF] >> decide_tac) >>
  rewrite_tac [word_lsl_bv_def, word_asr_bv_def, word_lsr_bv_def,
    w2n_n2w] >>
  asm_simp_tac bool_ss [arithmeticTheory.LESS_MOD] >>
  rpt conj_tac >> rpt gen_tac >>
  Cases_on `n < dimindex(:'a)` >>
  TRY (`MIN n (dimindex(:'a)) = n` by
        (rw [arithmeticTheory.MIN_DEF] >> decide_tac) >>
       pop_assum (fn th => rewrite_tac [th]) >> NO_TAC) >>
  `MIN n (dimindex(:'a)) = dimindex(:'a)` by
    (rw [arithmeticTheory.MIN_DEF] >> decide_tac) >>
  `dimindex(:'a) <= n /\ dimindex(:'a) <= dimindex(:'a)` by decide_tac >>
  asm_simp_tac bool_ss [LSL_LIMIT, LSR_LIMIT, ASR_LIMIT]
QED

Theorem word_rotates_smt:
  (!(w:'a word) n. w #>> n =
     (w >>>~ n2w (n MOD dimindex(:'a)) ||
      w <<~ n2w (dimindex(:'a) - n MOD dimindex(:'a)))) /\
  (!(w:'a word) n. w #<< n =
     (w <<~ n2w (n MOD dimindex(:'a)) ||
      w >>>~ n2w (dimindex(:'a) - n MOD dimindex(:'a))))
Proof
  `dimindex(:'a) < dimword(:'a) /\ 0 < dimindex(:'a)` by
    rewrite_tac [dimindex_lt_dimword, DIMINDEX_GT_0] >>
  `!n. n MOD dimindex(:'a) < dimindex(:'a) /\
       n MOD dimindex(:'a) < dimword(:'a) /\
       dimindex(:'a) - n MOD dimindex(:'a) < dimword(:'a)` by
    (gen_tac >>
     `n MOD dimindex(:'a) < dimindex(:'a)` by
       asm_simp_tac std_ss [MOD_LESS] >>
     decide_tac) >>
  asm_simp_tac std_ss [word_lsl_bv_def, word_lsr_bv_def, w2n_n2w,
    LESS_MOD] >>
  conj_tac >> rpt gen_tac
  >- (once_rewrite_tac [WORD_OR_COMM] >>
      simp_tac std_ss [bitstringTheory.word_ror_alt, LET_THM]) >>
  once_rewrite_tac [word_rol_def] >>
  simp_tac std_ss [bitstringTheory.word_ror_alt, LET_THM] >>
  Cases_on `n MOD dimindex(:'a) = 0`
  >- asm_simp_tac arith_ss [LSL_LIMIT, LSR_LIMIT, SHIFT_ZERO, WORD_OR_CLAUSES,
       ZERO_MOD] >>
  `n MOD dimindex(:'a) < dimindex(:'a)` by asm_simp_tac std_ss [] >>
  `(dimindex(:'a) - n MOD dimindex(:'a)) MOD dimindex(:'a) =
   dimindex(:'a) - n MOD dimindex(:'a)` by
    (irule LESS_MOD >> decide_tac) >>
  `dimindex(:'a) - (dimindex(:'a) - n MOD dimindex(:'a)) =
   n MOD dimindex(:'a)` by decide_tac >>
  asm_simp_tac bool_ss []
QED

Theorem smt_list_suffix_nil:
  !p : 'a list. IS_SUFFIX p [] /\ (IS_SUFFIX [] p <=> (p = []))
Proof
  simp [rich_listTheory.IS_SUFFIX_APPEND] >> metis_tac [listTheory.APPEND_NIL]
QED

Theorem smt_list_suffix_appends:
  !p x y : 'a list. IS_SUFFIX (y ++ p) (x ++ p) <=> IS_SUFFIX y x
Proof
  simp [rich_listTheory.IS_SUFFIX_APPEND, listTheory.APPEND_ASSOC,
        listTheory.APPEND_11]
QED

Theorem smt_list_suffix_antisym:
  !x y : 'a list. IS_SUFFIX y x /\ IS_SUFFIX x y ==> (x = y)
Proof
  rpt strip_tac >>
  `REVERSE x <<= REVERSE y /\ REVERSE y <<= REVERSE x` by
    asm_simp_tac bool_ss [rich_listTheory.IS_PREFIX_REVERSE] >>
  `REVERSE x = REVERSE y` by metis_tac [listTheory.isPREFIX_ANTISYM] >>
  metis_tac [listTheory.REVERSE_REVERSE]
QED

Theorem smt_list_suffix_take:
  !short long : 'a list.
    IS_SUFFIX long short ==>
    (long = TAKE (LENGTH long - LENGTH short) long ++ short)
Proof
  rw [rich_listTheory.IS_SUFFIX_APPEND] >>
  simp [rich_listTheory.TAKE_LENGTH_APPEND]
QED

Theorem smt_list_suffix_snoc:
  !a b (x : 'a list) y.
    IS_SUFFIX (y ++ [b]) (x ++ [a]) <=> (b = a) /\ IS_SUFFIX y x
Proof
  simp [GSYM listTheory.SNOC_APPEND, rich_listTheory.IS_SUFFIX]
QED

Definition smt_lex_le_def:
  smt_lex_le r x y <=> LLEX r x y \/ (x = y)
End

Theorem smt_lex_irrefl[local]:
  irreflexive r ==> !x. ~LLEX r x x
Proof
  simp [relationTheory.irreflexive_def] >> strip_tac >>
  Induct >> simp []
QED

Theorem smt_lex_common_prefix:
  !r. irreflexive r ==>
    ((!p x y. LLEX r (p ++ x) (p ++ y) <=> LLEX r x y) /\
     (!p x y. smt_lex_le r (p ++ x) (p ++ y) <=> smt_lex_le r x y))
Proof
  gen_tac >> strip_tac >>
  `!p x y. LLEX r (p ++ x) (p ++ y) <=> LLEX r x y` by
    (Induct >> simp [] >> fs [relationTheory.irreflexive_def]) >>
  simp [smt_lex_le_def, listTheory.APPEND_11]
QED

Theorem smt_lex_order:
  !r. StrongLinearOrder r ==> StrongLinearOrder (LLEX r)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder] >>
  rpt strip_tac
  >- metis_tac [smt_lex_irrefl, relationTheory.irreflexive_def]
  >- metis_tac [listTheory.LLEX_transitive] >>
  fs [relationTheory.trichotomous] >>
  `total (RC r)` by
    (simp [relationTheory.total_def, relationTheory.RC_DEF] >> metis_tac []) >>
  drule listTheory.LLEX_total >>
  simp [relationTheory.total_def, relationTheory.RC_DEF] >> metis_tac []
QED

Theorem smt_lex_steps:
  !r. StrongLinearOrder (LLEX r) ==>
    ((!x. ~LLEX r x x) /\
     (!x y. ~LLEX r x y <=> smt_lex_le r y x) /\
     (!x y. ~smt_lex_le r x y <=> LLEX r y x) /\
     (!x y. smt_lex_le r x y /\ smt_lex_le r y x ==> (x = y)) /\
     (!x y z. LLEX r x y /\ LLEX r y z ==> LLEX r x z) /\
     (!x y z. LLEX r x y /\ smt_lex_le r y z ==> LLEX r x z) /\
     (!x y z. smt_lex_le r x y /\ LLEX r y z ==> LLEX r x z) /\
     (!x y z. smt_lex_le r x y /\ smt_lex_le r y z ==> smt_lex_le r x z))
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous, smt_lex_le_def] >>
  metis_tac []
QED

Theorem smt_lex_num_order:
  StrongLinearOrder ($< : num -> num -> bool)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  decide_tac
QED

Theorem smt_lex_int_order:
  StrongLinearOrder ($< : int -> int -> bool)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  intLib.ARITH_TAC
QED

Theorem smt_lex_real_order:
  StrongLinearOrder ($< : real -> real -> bool)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  realLib.REAL_ARITH_TAC
QED

Theorem smt_lex_char_order:
  StrongLinearOrder char_lt
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  simp [stringTheory.char_lt_def, GSYM stringTheory.ORD_11] >>
  decide_tac
QED

Theorem smt_lex_word_lo_order:
  StrongLinearOrder (word_lo : 'a word -> 'a word -> bool)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  metis_tac [wordsTheory.WORD_LOWER_TRANS, wordsTheory.WORD_LOWER_CASES,
             wordsTheory.WORD_LOWER_OR_EQ]
QED

Theorem smt_lex_word_lt_order:
  StrongLinearOrder (word_lt : 'a word -> 'a word -> bool)
Proof
  simp [relationTheory.StrongLinearOrder, relationTheory.StrongOrder,
        relationTheory.irreflexive_def, relationTheory.transitive_def,
        relationTheory.trichotomous] >>
  rpt conj_tac >> rpt gen_tac >>
  metis_tac [wordsTheory.WORD_LESS_TRANS, wordsTheory.WORD_LESS_CASES,
             wordsTheory.WORD_LESS_OR_EQ]
QED

Theorem smt_lex_nil_right:
  !r x. ~LLEX r x []
Proof
  simp []
QED

Theorem smt_lex_le_nil_left:
  !r x. smt_lex_le r [] x <=> T
Proof
  Cases_on `x` >> simp [smt_lex_le_def, listTheory.LLEX_def]
QED

Theorem smt_lex_le_nil_right:
  !r x. smt_lex_le r x [] <=> (x = [])
Proof
  simp [smt_lex_le_def]
QED

Theorem smt_lex_le_expand:
  !r x y. smt_lex_le r x y <=> LLEX r x y \/ (x = y)
Proof
  simp [smt_lex_le_def]
QED

Theorem smt_lex_cons_less:
  !r a b x y. r a b ==> LLEX r (a::x) (b::y)
Proof
  simp []
QED

Theorem smt_lex_cons_greater:
  !r a b x y. ~r a b /\ a <> b ==> ~LLEX r (a::x) (b::y)
Proof
  simp []
QED

Theorem smt_string_lex_le:
  !x y. string_le x y <=> smt_lex_le char_lt x y
Proof
  simp [stringTheory.string_le_def, stringTheory.string_lt_LLEX,
        smt_lex_le_def, boolTheory.DISJ_COMM]
QED

(* A one-bit shift has only a zero and a one count. *)
Theorem word1_shift_projections:
  ((x : word1) <<~ y) ' 0 <=> x ' 0 /\ ~(y ' 0)
Proof
  wordsLib.Cases_on_word_value `x` >>
  wordsLib.Cases_on_word_value `y` >> EVAL_TAC
QED

Theorem word1_right_shift_projections:
  (((x : word1) >>>~ y) ' 0 <=> x ' 0 /\ ~(y ' 0)) /\
  (((x : word1) >>~ y) ' 0 <=> x ' 0)
Proof
  wordsLib.Cases_on_word_value `x` >>
  wordsLib.Cases_on_word_value `y` >> EVAL_TAC
QED

Theorem smt_array_eq_at_choice =
let
  open HolKernel
  val t = ``!f g:'a->'b. (f = g) <=>
                (f (@x. f x <> g x) = g (@x. f x <> g x))``
  val (vars, core) = boolSyntax.strip_forall t
  val (whole, point) = boolSyntax.dest_eq core
  val witness = rand (boolSyntax.lhs point)
  val ext = Conv.REWR_CONV boolTheory.FUN_EQ_THM whole
  val not_all = Thm.AP_TERM boolSyntax.negation ext
  val exists = Conv.CONV_RULE
    (Conv.NOT_FORALL_CONV)
    (Thm.EQ_MP not_all (Thm.ASSUME (boolSyntax.mk_neg whole)))
  val differs = Drule.SELECT_RULE exists
  val falsehood = Thm.MP (Thm.NOT_ELIM differs) (Thm.ASSUME point)
  val forward = Thm.DISCH whole (Thm.AP_THM (Thm.ASSUME whole) witness)
  val backward = Thm.DISCH point (Thm.CCONTR whole falsehood)
in Thm.GENL vars (Drule.IMP_ANTISYM_RULE forward backward) end

Theorem smt_cond_eq_left:
  !p (x:'a) y z.
    ((if p then x else y) = z) <=> ((p /\ (x = z)) \/ (~p /\ (y = z)))
Proof
  Cases >> simp []
QED

Theorem smt_cond_eq_right:
  !p (x:'a) y z.
    (z = (if p then x else y)) <=> ((p /\ (z = x)) \/ (~p /\ (z = y)))
Proof
  Cases >> simp []
QED

Theorem NAT_DIVMOD_BINARY_LEVEL[local]:
  !A B. 0 < B ==>
    let S = 2 * ((A DIV 2) MOD B) + A MOD 2 in
    (A DIV B = 2 * ((A DIV 2) DIV B) + (if S < B then 0 else 1)) /\
    (A MOD B = if S < B then S else S - B)
Proof
  rpt strip_tac >> simp_tac std_ss [LET_THM] >>
  `A = A DIV 2 * 2 + A MOD 2` by simp [GSYM arithmeticTheory.DIVISION] >>
  `A MOD 2 < 2` by simp [] >>
  `A DIV 2 = A DIV 2 DIV B * B + A DIV 2 MOD B`
    by simp [GSYM arithmeticTheory.DIVISION] >>
  `A DIV 2 MOD B < B` by simp [] >>
  qabbrev_tac `q = A DIV 2 DIV B` >> qabbrev_tac `r = A DIV 2 MOD B` >>
  qabbrev_tac `d = A DIV 2` >> qabbrev_tac `p = A MOD 2` >>
  `A = 2 * q * B + (2 * r + p)` by DECIDE_TAC >>
  Cases_on `2 * r + p < B` >> asm_simp_tac std_ss [] >| [
    conj_tac >| [
      irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `2 * r + p`,
      irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `2 * q`],
    conj_tac >| [
      irule arithmeticTheory.DIV_UNIQUE >> qexists_tac `2 * r + p - B`,
      irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `2 * q + 1`]] >>
  simp [arithmeticTheory.RIGHT_ADD_DISTRIB]
QED

Theorem NAT_DIVMOD_TWO[local]:
  !n. 2 * (n DIV 2) + n MOD 2 = n
Proof
  gen_tac >>
  assume_tac (SIMP_RULE arith_ss [] (Q.SPEC `n`
    (MATCH_MP arithmeticTheory.DIVISION (DECIDE ``0 < 2n``)))) >>
  DECIDE_TAC
QED

Theorem WORD_DIVMOD_ZERO_DIVISOR_LEVEL[local]:
  !x:'a word.
   let r = n2w (2 * w2n (word_mod (x >>> 1) 0w) + w2n x MOD 2) : 'a word in
   (word_mod x 0w = if r <+ 0w then r else r - 0w) /\
   (smt_bvudiv x 0w =
     n2w (2 * w2n (smt_bvudiv (x >>> 1) 0w) +
       (if r <+ 0w then 0 else 1)))
Proof
  gen_tac >>
  simp_tac std_ss [LET_THM, smt_bvudiv_def, word_mod_smtlib, word_0_n2w,
    WORD_LO, WORD_SUB_RZERO, w2n_lsr, NAT_DIVMOD_TWO, n2w_w2n] >>
  `2 * w2n (UINT_MAXw:'a word) + 1 = 1 * dimword(:'a) + (dimword(:'a) - 1)` by
    (simp [word_T_def, UINT_MAX_def, w2n_n2w, ZERO_LT_dimword] >>
     assume_tac ONE_LT_dimword >> DECIDE_TAC) >>
  asm_rewrite_tac [word_T_def, UINT_MAX_def, n2w_11] >>
  simp [arithmeticTheory.MOD_TIMES, ZERO_LT_dimword]
QED

Theorem WORD_DIVMOD_NONZERO_DIVISOR_LEVEL[local]:
  !x b:'a word. b <> 0w ==>
   let r = n2w (2 * w2n (word_mod (x >>> 1) b) + w2n x MOD 2) : 'a word in
   (word_mod x b = if r <+ b then r else r - b) /\
   (smt_bvudiv x b =
     n2w (2 * w2n (smt_bvudiv (x >>> 1) b) + (if r <+ b then 0 else 1)))
Proof
  rpt strip_tac >> simp_tac std_ss [LET_THM] >>
  `w2n (x >>> 1) = w2n x DIV 2` by simp [w2n_lsr] >>
  `0 < w2n b` by (Cases_on `b` >> fs []) >>
  `w2n x < dimword(:'a) /\ w2n b < dimword(:'a)` by simp [w2n_lt] >>
  qspecl_then [`w2n x`, `w2n b`] mp_tac NAT_DIVMOD_BINARY_LEVEL >>
  asm_simp_tac std_ss [LET_THM] >> strip_tac >>
  `w2n x DIV 2 MOD w2n b <= w2n x DIV 2`
    by simp [arithmeticTheory.MOD_LESS_EQ] >>
  assume_tac (Q.SPEC `w2n (x:'a word)` NAT_DIVMOD_TWO) >>
  qabbrev_tac `m = w2n x DIV 2 MOD w2n b` >>
  `m < dimword(:'a) /\ 2 * m + w2n x MOD 2 < dimword(:'a)` by DECIDE_TAC >>
  `w2n x DIV 2 DIV w2n b < dimword(:'a)` by
    (`w2n x DIV 2 DIV w2n b <= w2n x DIV 2 /\ w2n x DIV 2 <= w2n x`
      by simp [arithmeticTheory.DIV_LESS_EQ] >> DECIDE_TAC) >>
  asm_simp_tac std_ss [smt_bvudiv_def, word_mod_def, word_div_def, w2n_n2w,
    WORD_LO, arithmeticTheory.LESS_MOD] >>
  Cases_on `2 * m + w2n x MOD 2 < w2n b` >> asm_simp_tac std_ss [] >>
  `n2w (w2n b) = b` by simp [n2w_w2n] >>
  metis_tac [n2w_sub, arithmeticTheory.NOT_LESS]
QED

Theorem WORD_DIVMOD_BINARY_LEVEL[local]:
  !x b:'a word.
   let r = n2w (2 * w2n (word_mod (x >>> 1) b) + w2n x MOD 2) : 'a word in
   (word_mod x b = if r <+ b then r else r - b) /\
   (smt_bvudiv x b =
     n2w (2 * w2n (smt_bvudiv (x >>> 1) b) + (if r <+ b then 0 else 1)))
Proof
  rpt gen_tac >> Cases_on `b = 0w` >>
  metis_tac [WORD_DIVMOD_ZERO_DIVISOR_LEVEL, WORD_DIVMOD_NONZERO_DIVISOR_LEVEL]
QED

Theorem WORD_DIVMOD_LEVEL:
  !k x b:'a word. k < dimindex(:'a) ==>
   (word_mod (x >>> k) b =
     let r = (word_mod (x >>> (k+1)) b) << 1 + (if x ' k then 1w else 0w) in
       if r <+ b then r else r - b) /\
   (smt_bvudiv (x >>> k) b =
     let r = (word_mod (x >>> (k+1)) b) << 1 + (if x ' k then 1w else 0w) in
       (smt_bvudiv (x >>> (k+1)) b) << 1 + (if r <+ b then 0w else 1w))
Proof
  rpt gen_tac >> strip_tac >>
  `!a:'a word c. a << 1 + n2w c = n2w (2 * w2n a + c)` by
     (rpt gen_tac >> Cases_on `a` >>
      simp [WORD_MUL_LSL, word_mul_n2w, word_add_n2w]) >>
  `(if x ' k then 1w else 0w) = n2w (w2n (x >>> k) MOD 2) : 'a word` by
    (`(x:'a word) ' k = (x >>> k) ' 0`
      by simp [word_lsr_def, fcpTheory.FCP_BETA, DIMINDEX_GT_0] >>
     pop_assum SUBST1_TAC >> Cases_on `x >>> k` >>
     simp [word_index, DIMINDEX_GT_0, bitTheory.BIT0_ODD,
           bitTheory.ODD_MOD2_LEM] >>
     assume_tac (Q.SPEC `n`
       (MATCH_MP arithmeticTheory.MOD_LESS (DECIDE ``0 < 2n``))) >>
     rw [] >> `n MOD 2 = 0` by DECIDE_TAC >> asm_rewrite_tac []) >>
  `x >>> (k+1) = (x >>> k) >>> 1` by simp [LSR_ADD] >>
  pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
  simp_tac std_ss [LET_THM] >> asm_rewrite_tac [] >>
  qspecl_then [`x >>> k`, `b`] strip_assume_tac
    (SIMP_RULE std_ss [LET_THM] WORD_DIVMOD_BINARY_LEVEL) >>
  conj_tac >- metis_tac [] >>
  pop_assum (fn th => CONV_TAC (LHS_CONV (REWR_CONV th))) >>
  rw [] >>
  qpat_x_assum `!a c. _`
    (qspecl_then [`smt_bvudiv (x >>> (k + 1)) b`, `0`] mp_tac) >>
  simp []
QED

Theorem SMT_BVSDIV_UNSIGNED:
  !s t:'a word. smt_bvsdiv s t =
   let u = smt_bvudiv (if word_msb s then -s else s)
                     (if word_msb t then -t else t) in
     if word_msb s = word_msb t then u else -u
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >>
  rewrite_tac [smt_bvsdiv_smtlib] >>
  Cases_on `word_msb s` >> Cases_on `word_msb t` >> asm_simp_tac bool_ss []
QED

Theorem WORD_REM_UNSIGNED:
  !s t:'a word. word_rem s t =
   let u = word_mod (if word_msb s then -s else s)
                   (if word_msb t then -t else t) in
     if word_msb s then -u else u
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >>
  rewrite_tac [word_rem_smtlib] >>
  Cases_on `word_msb s` >> Cases_on `word_msb t` >> asm_simp_tac bool_ss []
QED

Theorem SMT_BVSMOD_UNSIGNED:
  !s t:'a word. smt_bvsmod s t =
    let u = word_mod (if word_msb s then -s else s)
                     (if word_msb t then -t else t) in
      if u = 0w then u
      else if ~word_msb s /\ ~word_msb t then u
      else if word_msb s /\ ~word_msb t then -u + t
      else if ~word_msb s /\ word_msb t then u + t
      else -u
Proof
  rpt gen_tac >> simp_tac std_ss [LET_THM] >>
  rewrite_tac [smt_bvsmod_smtlib, LET_THM] >>
  Cases_on `word_msb s` >> Cases_on `word_msb t` >> asm_simp_tac bool_ss []
QED

Theorem WORD_MOD_ZERO:
  !b:'a word. word_mod 0w b = 0w
Proof
  gen_tac >> Cases_on `b = 0w` >>
  asm_simp_tac std_ss [word_mod_smtlib] >>
  `0 < w2n b` by (Cases_on `b` >> fs []) >>
  simp [word_mod_def, word_0_n2w]
QED

Theorem SMT_BVUDIV_ZERO:
  !b:'a word. smt_bvudiv 0w b = if b = 0w then UINT_MAXw else 0w
Proof
  gen_tac >> Cases_on `b = 0w` >>
  asm_simp_tac std_ss [smt_bvudiv_def] >>
  `0 < w2n b` by (Cases_on `b` >> fs []) >>
  simp [word_div_def, word_0_n2w, arithmeticTheory.ZERO_DIV]
QED

Theorem SMT_BVUDIV_SELF:
  !x:'a word. smt_bvudiv x x = if x = 0w then UINT_MAXw else 1w
Proof
  (gen_tac THEN Cases_on `x = 0w`) THENL
    [simp [smt_bvudiv_def],
     (`w2n x <> 0` by fs []) THEN
     (`w2n x DIV w2n x = 1` by
       (irule arithmeticTheory.DIV_ID THEN DECIDE_TAC)) THEN
     asm_simp_tac std_ss [smt_bvudiv_def, word_div_def]]
QED

Theorem SMT_BVSDIV_SELF:
  !x:'a word. smt_bvsdiv x x = if x = 0w then UINT_MAXw else 1w
Proof
  gen_tac >> simp_tac std_ss [SMT_BVSDIV_UNSIGNED, LET_THM] >>
  Cases_on `word_msb x` >>
  asm_simp_tac bool_ss [SMT_BVUDIV_SELF, WORD_NEG_EQ_0]
QED

Theorem SMT_BVUDIV_ODD_FACTOR:
  !a:'a word k m. 0 < m /\ 2 ** k * m < dimword(:'a) ==>
    (smt_bvudiv a (n2w (2 ** k * m)) = smt_bvudiv (a >>> k) (n2w m))
Proof
  rpt strip_tac >>
  `0 < 2 ** k * m` by simp [arithmeticTheory.MULT_POS] >>
  `1n <= 2 ** k` by simp [arithmeticTheory.ONE_LE_EXP] >>
  `1 * m <= 2 ** k * m`
    by asm_simp_tac std_ss [arithmeticTheory.LE_MULT_RCANCEL] >>
  `m < dimword(:'a)` by
    (irule arithmeticTheory.LESS_EQ_LESS_TRANS >>
     qexists_tac `2 ** k * m` >> asm_rewrite_tac [] >> fs []) >>
  `!n. (n DIV (2 ** k)) DIV m = n DIV (2 ** k * m)` by
    (irule arithmeticTheory.DIV_DIV_DIV_MULT >> simp []) >>
  asm_simp_tac std_ss [smt_bvudiv_def, word_div_def, word_0_n2w,
    n2w_11, w2n_lsr, w2n_n2w, arithmeticTheory.LESS_MOD] >>
  simp []
QED

Theorem WORD_MOD_ODD_FACTOR:
  !a:'a word k m. 0 < m /\ 2 ** k * m < dimword(:'a) ==>
    (word_mod a (n2w (2 ** k * m)) =
     a - smt_bvudiv (a >>> k) (n2w m) * n2w (2 ** k * m))
Proof
  rpt strip_tac >>
  `0 < 2 ** k * m` by simp [arithmeticTheory.MULT_POS] >>
  `(n2w (2 ** k * m) : 'a word) <> 0w` by
    simp [n2w_11, arithmeticTheory.LESS_MOD, word_0_n2w] >>
  `a = smt_bvudiv a (n2w (2 ** k * m)) * n2w (2 ** k * m) +
       word_mod a (n2w (2 ** k * m))` by
    metis_tac [smt_bvudiv_mod_division] >>
  `smt_bvudiv a (n2w (2 ** k * m)) = smt_bvudiv (a >>> k) (n2w m)` by
    metis_tac [SMT_BVUDIV_ODD_FACTOR] >>
  metis_tac [WORD_ADD_SUB2]
QED

(* Read an additive update at the query index, as with bag insertion. *)
Theorem smt_bag_additive_update_read:
  !a i j (n:int). ((i =+ (a i + n)) a) j =
    a j + (if j = i then n else 0)
Proof
  rw [combinTheory.APPLY_UPDATE_THM]
QED

Theorem smt_bag_count_sum_not_less:
  !n m:num. ~(n + m < m)
Proof
  decide_tac
QED

Theorem smt_bag_insert_count:
  !e b x. BAG_INSERT (e:'a) b x = b x + (if x = e then 1 else 0)
Proof
  rw [bagTheory.BAG_INSERT]
QED

Theorem smt_bag_member_count:
  !x b. BAG_IN (x:'a) b <=> 0 < b x
Proof
  simp [bagTheory.BAG_IN, bagTheory.BAG_INN] >> decide_tac
QED

Theorem smt_bag_inter_count:
  !b c x. BAG_INTER b c (x:'a) = MIN (b x) (c x)
Proof
  simp [bagTheory.BAG_INTER, arithmeticTheory.MIN_DEF]
QED

Theorem smt_bag_merge_count:
  !b c x. BAG_MERGE b c (x:'a) = MAX (b x) (c x)
Proof
  simp [bagTheory.BAG_MERGE, arithmeticTheory.MAX_DEF]
QED

Theorem smt_min_repeat:
  !x y. (MIN (MIN x y) x = MIN x y) /\
        (MIN (MIN x y) y = MIN x y) /\
        (MIN x (MIN x y) = MIN x y) /\
        (MIN y (MIN x y) = MIN x y)
Proof
  rw [arithmeticTheory.MIN_DEF] >> decide_tac
QED

Theorem smt_max_repeat:
  !x y. (MAX (MAX x y) x = MAX x y) /\
        (MAX (MAX x y) y = MAX x y) /\
        (MAX x (MAX x y) = MAX x y) /\
        (MAX y (MAX x y) = MAX x y)
Proof
  rw [arithmeticTheory.MAX_DEF] >> decide_tac
QED

Theorem smt_int_count_order:
  !x y:int. (x - y <= 0 <=> x <= y) /\
            (x - y < 0 <=> x < y) /\
            (x < y \/ x <= y <=> x <= y) /\
            (x <= y \/ x < y <=> x <= y)
Proof
  intLib.ARITH_TAC
QED

Theorem smt_nat_count_order:
  !x y:num. (x < y \/ x <= y <=> x <= y) /\
            (x <= y \/ x < y <=> x <= y)
Proof
  decide_tac
QED

Theorem smt_int_abs_le:
  !x:int. (if 0 <= x then x else -x) = ABS x
Proof
  rw [integerTheory.INT_ABS] >> intLib.ARITH_TAC
QED

Theorem smt_nat_extrema_le:
  !x y:num. ((if x <= y then x else y) = MIN x y) /\
            ((if x <= y then y else x) = MAX x y)
Proof
  rw [arithmeticTheory.MIN_DEF, arithmeticTheory.MAX_DEF] >> decide_tac
QED

Theorem smt_int_extrema_le:
  !x y:int. ((if x <= y then x else y) = int_min x y) /\
            ((if x <= y then y else x) = int_max x y)
Proof
  rw [integerTheory.INT_MIN, integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem smt_int_min_comm:
  !x y:int. int_min x y = int_min y x
Proof
  rw [integerTheory.INT_MIN] >> intLib.ARITH_TAC
QED

Theorem smt_int_max_comm:
  !x y:int. int_max x y = int_max y x
Proof
  rw [integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem smt_int_min_repeat:
  !x y:int. (int_min x x = x) /\
            (int_min (int_min x y) x = int_min x y) /\
            (int_min (int_min x y) y = int_min x y) /\
            (int_min x (int_min x y) = int_min x y) /\
            (int_min y (int_min x y) = int_min x y)
Proof
  rw [integerTheory.INT_MIN] >> intLib.ARITH_TAC
QED

Theorem smt_int_max_repeat:
  !x y:int. (int_max x x = x) /\
            (int_max (int_max x y) x = int_max x y) /\
            (int_max (int_max x y) y = int_max x y) /\
            (int_max x (int_max x y) = int_max x y) /\
            (int_max y (int_max x y) = int_max x y)
Proof
  rw [integerTheory.INT_MAX] >> intLib.ARITH_TAC
QED

Theorem smt_bag_inter_count_left:
  !b c x. (BAG_INTER b c (x:'a) = b x) <=> b x <= c x
Proof
  rw [bagTheory.BAG_INTER] >> decide_tac
QED

Theorem smt_bag_sub_inter:
  !b c:'a bag. SUB_BAG b c <=> (BAG_INTER b c = b)
Proof
  simp [bagTheory.SUB_BAG_LEQ, boolTheory.FUN_EQ_THM, smt_bag_inter_count_left]
QED
