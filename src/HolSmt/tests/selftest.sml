(* Copyright (c) 2009-2012 Tjark Weber. All rights reserved. *)

(* HolSmtLib tests *)
open HolKernel Parse boolLib bossLib;

val _ =
  case Thm.getCT () of
    NONE => new_theory "scratch"
  | SOME _ => ()

val _ = print "Testing HolSmtLib\n"

local
  fun check prover expected executable prove =
    let
      val selection = if expected = "" then "<unconfigured>" else expected
      val actual = executable ()
      val () =
        if actual = selection then ()
        else raise Fail (prover ^ " selected " ^ actual ^ ", expected " ^
                         selection)
    in
      if expected <> "" then ()
      else
        ((ignore (prove boolSyntax.T);
          raise Fail (prover ^ " proved a goal while disabled"))
         handle HOL_ERR err =>
           if top_structure_of err = prover andalso
              String.isPrefix (prover ^ " not configured:") (message_of err)
           then () else raise HOL_ERR err)
    end
in
  val _ =
    case OS.Process.getEnv "HOL4_SELFTEST_EXPECT_Z3" of
      NONE => ()
    | SOME z3 =>
        ((check "Z3" z3 Z3.executable_string HolSmtLib.Z3_PROVE;
          check "CVC" (valOf (OS.Process.getEnv "HOL4_SELFTEST_EXPECT_CVC"))
            CVC.executable_string HolSmtLib.CVC_PROVE;
          print "solver selection successful\n";
          OS.Process.exit OS.Process.success)
         handle e =>
           (print (General.exnMessage e ^ "\n");
            OS.Process.exit OS.Process.failure))
end

val _ = HOLFlags.set_bflag (Parse.avoid_unicode, true)
val _ = HOLFlags.set_flag (Library.trace_flag, 0)

(*****************************************************************************)
(* check whether SMT solvers are installed                                   *)
(*****************************************************************************)

val _ = if CVC.is_configured () then () else
  print "(cvc5 not configured, some tests will be skipped.)\n"

val _ = if Yices.is_configured () then () else
  print "(Yices not configured, some tests will be skipped.)\n"

val _ = if Z3.is_configured () then () else
  print "(Z3 not configured, some tests will be skipped.)\n"

(*****************************************************************************)
(* utility functions                                                         *)
(*****************************************************************************)

(* Raises Fail under HOL4_SELFTEST_KEEP_GOING (which sets
   Globals.interactive), else exits with a failure. *)
fun die s =
  if !Globals.interactive then raise Fail s
  else (print ("\n" ^ s ^ "\n"); OS.Process.exit OS.Process.failure)

fun term_with_types t =
  HOLFlags.with_bflags [(Parse.show_types, true)] Hol_pp.term_to_string t

fun check_oracle_tags name thm =
  Library.check_oracle_tags (Option.getOpt (Thm.getCT (), "-")) name thm

(* An SMT-LIB script through the drivers' typechecking entry point. *)
fun parse_script options text =
  SmtLib_Parser.typecheck_script_with_options options
    (SmtLib_Parser.parse_script_string text)

(* provable terms: theorem expected *)
fun expect_thm check_oracles name smt_tac t =
  let
    open boolLib
    val thm = Tactical.TAC_PROOF (([], t), smt_tac)
      handle Feedback.HOL_ERR holerr =>
         die ("Test of solver '" ^ name ^ "' failed on term '" ^
          term_with_types t ^ "': exception HOL_ERR (in " ^
          top_structure_of holerr ^ "." ^ top_function_of holerr ^
          " " ^ locn.toString (top_location_of holerr) ^
          ", message: " ^ message_of holerr ^ ")")
    val (oracles, _) = Tag.dest_tag (Thm.tag thm)
    val oracle_tags = List.filter (String.isPrefix "CPC_") oracles
  in
    if not (null oracle_tags) then
      die ("Test of solver '" ^ name ^ "' failed on term '" ^
        term_with_types t ^ "': proof replay produced oracle tag(s): " ^
        String.concatWith ", " oracle_tags)
    else if null (Thm.hyp thm) andalso Thm.concl thm ~~ t then ()
    else
      die ("Test of solver '" ^ name ^ "' failed on term '" ^
        term_with_types t ^ "': theorem differs (" ^
        Hol_pp.thm_to_string thm ^ ")");
    if check_oracles then check_oracle_tags name thm else ()
  end

(* unprovable terms: satisfiability expected *)
fun expect_sat name smt_tac t =
  let
    (* Unfortunately, we need to disable `include_theorems` when expecting a
       `sat` answer. This is needed because certain theorems (such as
       `integerTheory.INT`) which we need to add to solve certain goals (e.g.
       those containing `num` terms) also completely prevent SMT solvers from
       finding a satisfiable model for unprovable goals. *)
    val () = HolSmtLib.include_theorems := false
    val _ = Tactical.TAC_PROOF (([], t), smt_tac)
  in
    die ("Test of solver '" ^ name ^ "' failed on term '" ^
      term_with_types t ^ "': exception expected")
  end handle Feedback.HOL_ERR holerr =>
    if top_structure_of holerr = "HolSmtLib" andalso
       (top_function_of holerr = "GENERIC_SMT_TAC" orelse
        top_function_of holerr = "ORACLE_SMT_TAC") andalso
       (message_of holerr =
          "solver reports negated term to be 'satisfiable'" orelse
        message_of holerr =
          "solver reports negated term to be 'satisfiable' (model returned)")
    then
      (* re-enable inclusion of theorems, i.e. restore the default setting *)
      HolSmtLib.include_theorems := true
    else
      die ("Test of solver '" ^ name ^ "' failed on term '" ^
        term_with_types t ^
        "': exception HOL_ERR has unexpected argument values (in " ^
        top_structure_of holerr ^ "." ^
        top_function_of holerr ^
        " " ^ locn.toString (top_location_of holerr) ^
        ", message: " ^ message_of holerr ^ ")")

(* terms that no solver may prove *)
fun expect_no_proof name smt_tac t =
  if Lib.can (fn () => Tactical.TAC_PROOF (([], t), smt_tac)) () then
    die ("Test of solver '" ^ name ^ "' proved the term '" ^
      term_with_types t ^ "'")
  else ()

local

fun mk_test_fun is_configured expect_fun name smt_tac =
  if is_configured then
    (fn g =>
      let
        val _ =
          if OS.Process.getEnv "HOL4_SELFTEST_PROGRESS" = SOME "1" then
            print ("\n" ^ name ^ ": " ^ term_with_types g ^ "\n")
          else
            ()
      in
        expect_fun name smt_tac g; print "."
      end)
  else
    Lib.K ()

(*****************************************************************************)
(* a built-in automated semi-decision procedure that *very* loosely          *)
(* resembles SMT solvers (in terms of coverage; not so much in terms of      *)
(* performance)                                                              *)
(*****************************************************************************)

fun auto_tac (_, t) (_ : Context.t) =
  let
    val simpset = bossLib.++ (bossLib.srw_ss (), wordsLib.WORD_ss)
    val simp_thms =
    let
      open arithmeticTheory integerTheory realTheory
    in
      [
        (* arithmeticTheory *)
        EXP, EXP_1, EXP_2,
        (* integerTheory *)
        EDIV_DEF, EMOD_DEF, INT_ABS, INT_MAX, INT_MIN, int_exp, int_quot,
        int_rem,
        (* realTheory *)
        EXP_2, POW_2, REAL_POW_LT,
        (* others *)
        boolTheory.LET_THM
      ]
    end
    val t_eq_t' =
      simpLib.SIMP_CONV simpset simp_thms t
      handle Conv.UNCHANGED =>
        Thm.REFL t
    val t' = boolSyntax.rhs (Thm.concl t_eq_t')
    fun quiet f x = Feedback.quiet_messages f x
    val t'_thm = quiet bossLib.DECIDE t'
      handle Feedback.HOL_ERR _ =>
        quiet (bossLib.METIS_PROVE []) t'
      handle Feedback.HOL_ERR _ =>
        quiet intLib.ARITH_PROVE t'
      handle Feedback.HOL_ERR _ =>
        quiet realLib.REAL_ARITH t'
      handle Feedback.HOL_ERR _ =>
        quiet wordsLib.WORD_DECIDE t'
      handle Feedback.HOL_ERR _ =>
        quiet Tactical.TAC_PROOF (([], t'), blastLib.BBLAST_TAC)
      handle Feedback.HOL_ERR _ =>
        Drule.EQT_ELIM (bossLib.EVAL t')
    val thm = Thm.EQ_MP (Thm.SYM t_eq_t') t'_thm
  in
    ([], fn _ => thm)
  end

val thm_AUTO =
  mk_test_fun true (expect_thm true) "AUTO"
    (Tactical.THEN (Library.SET_SIMP_TAC, auto_tac))

fun mk_CVC expect_fun =
  mk_test_fun (CVC.is_configured ()) expect_fun "cvc5" HolSmtLib.CVC_ORACLE_TAC

val thm_CVC = mk_CVC (expect_thm false)
val sat_CVC = mk_CVC expect_sat
val no_CVC = mk_CVC expect_no_proof

fun mk_Yices expect_fun =
  mk_test_fun (Yices.is_configured ()) expect_fun "Yices"
    HolSmtLib.YICES_ORACLE_TAC

val thm_YO = mk_Yices (expect_thm false)
val sat_YO = mk_Yices expect_sat

fun mk_Z3 expect_fun =
  mk_test_fun (Z3.is_configured ()) expect_fun "Z3" HolSmtLib.Z3_ORACLE_TAC

val thm_Z3 = mk_Z3 (expect_thm false)
val sat_Z3 = mk_Z3 expect_sat
val no_Z3 = mk_Z3 expect_no_proof

fun mk_Z3p expect_fun =
  mk_test_fun (Z3.is_configured ()) expect_fun "Z3 (proofs)" HolSmtLib.Z3_TAC

val thm_Z3p = mk_Z3p (expect_thm true)
val sat_Z3p = mk_Z3p expect_sat

fun mk_Z3_v4 expect_fun =
  mk_test_fun (Z3.is_v4_configured ()) expect_fun "Z3" HolSmtLib.Z3_ORACLE_TAC

val thm_Z3_v4 = mk_Z3_v4 (expect_thm false)
val sat_Z3_v4 = mk_Z3_v4 expect_sat

fun mk_Z3p_v4 expect_fun =
  mk_test_fun (Z3.is_v4_configured ()) expect_fun "Z3 (proofs)"
    HolSmtLib.Z3_TAC

val thm_Z3p_v4 = mk_Z3p_v4 (expect_thm true)
val sat_Z3p_v4 = mk_Z3p_v4 expect_sat

(* Preserve the result of the original checked query. If the solver
   reports UNKNOWN, use an elementary HOL preparation before asking
   the same checked tactic to prove each resulting goal. *)
fun z3_checked_with_preparation configured prepare =
  let
    fun tactic goal context =
      case Z3.Z3_SMT_Prover goal of
        SolverSpec.UNKNOWN NONE =>
          (prepare THEN HolSmtLib.Z3_TAC) goal context
      | result => HolSmtLib.GENERIC_SMT_TAC (Lib.K result) goal context
  in mk_test_fun configured (expect_thm true) "Z3 (proofs)" tactic end

val z3_checked_mod = z3_checked_with_preparation (Z3.is_v4_configured ())
  (Cases_on `n`)
val z3_checked_odd = z3_checked_with_preparation (Z3.is_configured ())
  (Cases_on `n` THEN PURE_REWRITE_TAC [arithmeticTheory.ODD])
val z3_checked_division = z3_checked_with_preparation (Z3.is_v4_configured ())
  (STRIP_TAC THEN ASM_SIMP_TAC (bool_ss ++ intSimps.INT_ARITH_ss)
    [integerTheory.INT_DIV_EDIV])

val z3_checked_set_implication =
  z3_checked_with_preparation (Z3.is_configured ())
    (MATCH_MP_TAC boolTheory.EQ_IMPLIES THEN AP_THM_TAC THEN AP_TERM_TAC)

(* Z3 4.12--4.15 report "proof is not available" on the proof-enabled
   command for the genuine satisfiable HO witness below.  Z3 4.11 returns
   SAT, so retain that boundary check without treating later versions'
   missing proof response as a reconstruction failure. *)
fun is_z3_411 () =
  Z3.is_configured () andalso
  String.isPrefix "4.11." Z3.Z3version

val sat_Z3p_v411 =
  mk_test_fun (is_z3_411 ()) expect_sat
    "Z3 (proofs, 4.11)" HolSmtLib.Z3_TAC

fun mk_CVCp expect_fun =
  mk_test_fun (CVC.is_configured ()) expect_fun "cvc5 (proofs)"
    HolSmtLib.CVC_TAC

val thm_CVCp = mk_CVCp (expect_thm true)
val sat_CVCp = mk_CVCp expect_sat

(* For a goal that only a retry proves: the first call runs out of time. *)
val thm_CVCp_retry =
  Lib.with_flag (SolverSpec.timeout_milliseconds, 5000) thm_CVCp

fun thm_CVCp_declaration_logic (logic, declaration_sorts) t =
  if CVC.is_configured () then
    let
      val (_, script) = CVC.goal_to_SmtLib_translation ([], t)
      val text = String.concat script
    in
      if String.isSubstring ("(set-logic " ^ logic ^ ")") text andalso
         String.isSubstring declaration_sorts text then thm_CVCp t
      else die text
    end
  else ()

(* Checked cvc5 on higher-order goals, with the quantifiers and premises
   stripped. *)
val thm_CVCp_ho =
  mk_test_fun (CVC.is_configured ()) (expect_thm true)
    "cvc5 (higher-order proofs)"
    (REPEAT STRIP_TAC THEN HolSmtLib.CVC_TAC)

(* The negated conjunction of an SMT-LIB script's assertions: proved when
   they are unsatisfiable. *)
fun smtlib_goal text =
  boolSyntax.mk_neg (boolSyntax.list_mk_conj
    (#assertions (parse_script SmtLib_Parser.default_typecheck_options text)))

(*****************************************************************************)
(* HOL definitions (e.g., user-defined data types)                           *)
(*****************************************************************************)

val _ = new_constant ("array_uf_fun", ``:'b -> 'b``)

val _ = new_constant ("array_result_f", ``:int -> bool -> bool -> int option``)
val _ = new_constant ("array_result_g", ``:int -> bool -> bool -> int option``)
val _ = new_constant ("array_argument",
                      ``:(bool -> bool -> int option) -> int``)

val _ = bossLib.Hol_datatype `dt1 = foo | bar | baz`

val _ = bossLib.Hol_datatype `dirn = NS | EW`

val flc_def = Define `flc d = case d of NS => EW | EW => NS`

(* An uninterpreted set-valued function: translated with one argument and an
   array-of-Bool result, which cvc5's proof redeclares with a curried sort. *)
val _ = new_constant ("smt_set_of", ``:'a -> 'b -> bool``)

fun expect_flc_checked name solver goal =
  let
    val solver_calls = ref 0
    fun counted_solver subgoal =
      (solver_calls := !solver_calls + 1; solver subgoal)
    val tactic = Tactical.THEN
      (Rewrite.PURE_REWRITE_TAC [flc_def], counted_solver)
    val _ = expect_thm true name tactic goal
  in
    if !solver_calls = 1 then ()
    else die (name ^ " did not receive the unfolded flc goal exactly once")
  end

val thm_flc_Z3p =
  mk_test_fun (Z3.is_v4_configured ()) expect_flc_checked
    "Z3 (proofs)" HolSmtLib.Z3_TAC

val thm_flc_CVCp =
  mk_test_fun (CVC.is_configured ()) expect_flc_checked
    "cvc5 (proofs)" HolSmtLib.CVC_TAC

val _ = bossLib.Hol_datatype `person = <| employed :bool; age :num |>`

val _ = bossLib.Hol_datatype `
  dt_tree = dtLeaf | dtNode of dt_forest ;
  dt_forest = dtNilF | dtConsF of dt_tree => dt_forest`

val _ = bossLib.Hol_datatype
  `smt_rec = <| smt_count : int; smt_flag : bool |>`

val _ = bossLib.Hol_datatype
  `smt_fun_rec = <| smt_fun : int -> bool -> int |>`

val _ = bossLib.Hol_datatype
  `smt_set_rec = <| smt_set : int -> bool; smt_size : int |>`

val _ = bossLib.Hol_datatype `smt_light = SmtRed | SmtAmber | SmtGreen`

val _ = new_constant ("smtlib_ho_rank2", ``:int -> bool -> int``)

val _ = new_constant ("residual_nat_uf", ``:num -> num``)
val _ = new_constant ("residual_guard_uf", ``:bool -> num``)

fun residual_num_test configured name tactic =
  Lib.with_flag (SolverSpec.timeout_milliseconds, 2500)
    (mk_test_fun configured (expect_thm true) name
       (REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN tactic))

val residual_num_cvc =
  residual_num_test (CVC.is_configured ()) "cvc5 residual num"
    HolSmtLib.CVC_TAC

val residual_num_z3 =
  residual_num_test (Z3.is_configured ()) "Z3 residual num"
    HolSmtLib.Z3_TAC

val residual_num_tests = [residual_num_z3, residual_num_cvc]

(* The v4 groups require Z3 4 for checked Z3 replay. *)
val thm_all = [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]
val thm_all_v4 = [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p_v4, thm_CVCp]
val thm_no_yices = [thm_AUTO, thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]
val thm_no_yices_v4 = [thm_AUTO, thm_CVC, thm_Z3, thm_Z3p_v4, thm_CVCp]
val sat_all = [sat_CVC, sat_YO, sat_Z3, sat_Z3p, sat_CVCp]
val sat_no_yices = [sat_CVC, sat_Z3, sat_Z3p, sat_CVCp]

in

(*****************************************************************************)
(* test cases                                                                *)
(*****************************************************************************)

  val tests = [
    (* Arithmetic in an opaque constant's argument retains its meaning. *)
    (``!n m. m <= n ==> residual_nat_uf (n - m + m) = residual_nat_uf n``,
      residual_num_tests),
    (``!n:num. n = 2 ==> residual_nat_uf (n * n) = residual_nat_uf 4``,
      residual_num_tests),
    (``!n m p q:num. !c:num option.
       c = SOME (n + m) ==> c = SOME (p + q) ==>
       residual_nat_uf (n + m) = residual_nat_uf (p + q)``, residual_num_tests),
    (``!n m k:num. !b:bool. m <= n ==>
       residual_nat_uf ((if b then n - m + m else m) + k) =
       residual_nat_uf ((if b then n else m) + k)``, residual_num_tests),
    (``!n m:num. m <= residual_nat_uf n ==>
       residual_nat_uf (residual_nat_uf n - m + m) =
       residual_nat_uf (residual_nat_uf n)``, residual_num_tests),
    (``!n:num. residual_nat_uf n < 2 ==>
       residual_nat_uf (residual_nat_uf n DIV 2) = residual_nat_uf 0``,
      residual_num_tests),
    (``!n m:num. !i:int. i < 0 ==>
       residual_nat_uf ((if &(residual_nat_uf m) < i then m else 0) + n) =
       residual_nat_uf n``, residual_num_tests),
    (``!n m:num. !i:int. i < 0 ==>
       residual_nat_uf (if &(residual_nat_uf m) < i then m + n else n) =
       residual_nat_uf n``, residual_num_tests),
    (``!n m:num. !i:int. i < 0 ==>
       residual_nat_uf
         (if residual_guard_uf (&(residual_nat_uf m) < i) = residual_guard_uf F
          then n else n + m) = residual_nat_uf n``, residual_num_tests),
    (``!n m:num. !i:int. i < 0 ==>
       residual_nat_uf
         ((if (?x:int. x <= 0 /\ &(residual_nat_uf m) < i + x)
           then m else 0) + n) = residual_nat_uf n``, [residual_num_cvc]),
    (``!s:string. !n m:num. STRLEN s = 0 ==> n + m = 0 ==>
       residual_nat_uf (STRLEN s) = residual_nat_uf (n + m)``,
      residual_num_tests),
    (``!s t:string. !n m:num. STRLEN (STRCAT s t) = n + m ==>
       residual_nat_uf (STRLEN (STRCAT s t)) = residual_nat_uf (n + m)``,
      residual_num_tests),
    (``!b c:bool bag. !x:bool. !n m:num. !i:int. i < 0 ==>
       residual_nat_uf (if &(BAG_UNION b c x) < i then m + n else n) =
       residual_nat_uf n``, [residual_num_cvc, residual_num_z3]),
    (``!b c:bool bag. !x:bool. !n m:num. !i:int. i < 0 ==>
       residual_nat_uf ((if &(BAG_UNION b c x) < i then m else 0) + n) =
       residual_nat_uf n``, [residual_num_cvc]),
    (``!n m:num. residual_nat_uf n = n + m ==>
       residual_nat_uf (residual_nat_uf n) = residual_nat_uf (n + m)``,
      residual_num_tests),
    (``!n:num. !i:int. Num i = n + 1 ==>
       residual_nat_uf (n + 1) = residual_nat_uf (Num i)``, residual_num_tests),
    (``!i:int. !m:num. m <= Num i ==>
       residual_nat_uf (Num i - m + m) = residual_nat_uf (Num i)``,
      residual_num_tests),
    (``!s:string. !n m:num. STRLEN s = n ==>
       residual_nat_uf (STRLEN s + m) = residual_nat_uf (n + m)``,
      residual_num_tests),
    (``!n. residual_nat_uf ((n + n) DIV 2) = residual_nat_uf n``,
      residual_num_tests),
    (``!n. residual_nat_uf ((n + n) MOD 2) = residual_nat_uf 0``,
      residual_num_tests),
    (``!n m. n < m ==> residual_nat_uf (n - m) = residual_nat_uf 0``,
      residual_num_tests),
    (``!n m. m = 0 ==> residual_nat_uf (n DIV m) = residual_nat_uf 0``,
      residual_num_tests),
    (``!n m. m = 0 ==> residual_nat_uf (n MOD m) = residual_nat_uf n``,
      residual_num_tests),
    (``!n m. m <= n ==>
       residual_nat_uf (residual_nat_uf (n - m + m) + 1) =
       residual_nat_uf (residual_nat_uf n + 1)``, residual_num_tests),
    (``!n m. (!x. residual_nat_uf (n + x) = residual_nat_uf n) ==>
       residual_nat_uf (m + n) = residual_nat_uf n``, residual_num_tests),
    (``!n m. m <= n ==>
       (!b:bool. P b (residual_nat_uf (n - m + m))) ==>
       P q (residual_nat_uf n)``, residual_num_tests),
    (``!n m. (!x. residual_nat_uf (x + x) = residual_nat_uf n) ==>
       residual_nat_uf (2 * m) = residual_nat_uf n``, [residual_num_z3]),
    (``!n m:num. !b:bool. m <= n ==>
       residual_nat_uf (if b then n - m + m else m) =
       residual_nat_uf (if b then n else m)``, residual_num_tests),
    (``!n m x y:num. x < y ==>
       residual_nat_uf (if x < y then 0 else 1) = residual_nat_uf (n + m) ==>
       residual_nat_uf 0 = residual_nat_uf (n + m)``, residual_num_tests),
    (``!n m. residual_nat_uf (n + m) = 0 ==> "abc" <> "ab"``,
      residual_num_tests),


    (``(~P (s:'a) \/ ((x:'b) = y)) ==> P s ==> (y = x)``, [thm_Z3p, thm_CVCp]),

    (* propositional logic *)
    (* A wide clause with a repeated literal and permuted units. Leaving
       one alternative open admits a counterexample. *)
    (``(p1 \/ p2 \/ p3 \/ p4 \/ p5 \/ p6 \/ p7 \/ p8 \/ p9 \/ p1 \/ q) /\
       ~p9 /\ ~p3 /\ ~p1 /\ ~p5 /\ ~p7 /\ ~p2 /\ ~p4 /\ ~p8 /\ ~p6
       ==> q``, [thm_CVCp, thm_Z3p]),
    (``(p1 \/ p2 \/ p3 \/ p4 \/ p5 \/ p6 \/ p7 \/ p8 \/ p9 \/ p1 \/ q) /\
       ~p9 /\ ~p3 /\ ~p1 /\ ~p5 /\ ~p7 /\ ~p2 /\ ~p4 /\ ~p8
       ==> q``, [sat_CVCp, sat_Z3p]),
    (``(p \/ q \/ p) /\ (~q \/ r) /\ (~p \/ s) ==> s \/ r``,
      [thm_CVCp, thm_Z3p]),
    (``((a \/ b) \/ p) /\ (~(a \/ b) \/ q) ==> q \/ p``,
      [thm_CVCp, thm_Z3p]),
    (* Use a disjunction both as a unit and through its two branches.
       Dropping one branch must leave a counterexample. *)
    (``((a \/ b) <=> r) /\ (r \/ s) /\ (r \/ ~s) /\
       (~a \/ p) /\ (~b \/ p) ==> p``, [thm_CVCp, thm_Z3p]),
    (``((a \/ b) <=> r) /\ (r \/ s) /\ (r \/ ~s) /\
       (~a \/ p) ==> p``, [sat_CVCp, sat_Z3p]),
    (``!w:word16. w && 0xFFF8w = word_lsl (word_lsr w 3) 3``,
      [thm_Z3p, thm_CVCp]),
    (``!w:word16. word_1comp w = 0w ==> w = -1w``, [thm_Z3p, thm_CVCp]),
    (``LENGTH (xs:word8 list) <= 19 ==> 4 * LENGTH xs < 65536``,
      [thm_Z3p, thm_CVCp]),
    (``T``, thm_all),

    (* Seq/Set/Bag checked-replay smoke tests.  `bool` has finite carrier,
       so the cvc5 rows exercise its native finite Set/Bag guard.  The MAP
       row is deliberately Z3-only: seq.map is unavailable in cvc5. *)
    (``LENGTH ((xs : int list) ++ ys) = LENGTH xs + LENGTH ys``,
      [thm_Z3p_v4, thm_CVCp]),
    (``MAP (\x : int. x + 1) ((xs : int list) ++ ys) =
        MAP (\x. x + 1) xs ++ MAP (\x. x + 1) ys``, [thm_Z3p_v4]),
    (* Set preprocessing smoke tests. *)
    (``(x : bool) IN (s UNION t) <=> x IN (t UNION s)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(x : int) IN (s UNION t) <=> x IN s \/ x IN t``,
      [thm_CVC, thm_Z3p, thm_CVCp]),
    (``((a:int =+ f a) f) = (f:int -> int)``, [thm_CVCp]),
    (``(s:'a set) DIFF s = {}``, [thm_CVCp]),
    (``(x:'a) INSERT (x INSERT s) = x INSERT s``, [thm_CVCp]),
    (``FINITE (s:int set) ==> (SING s <=> (s = {CHOICE s}))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``SING (s:num set) <=> ({CHOICE s} = s)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``SING (s:num set) ==> (x IN s <=> (x = CHOICE s))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``SING (s:num set) ==> (3 IN s <=> (3 = CHOICE s))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``SING (s:num set) ==> (x + 2 IN s <=> (x + 2 = CHOICE s))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``!s:int set. SING {CHOICE s} /\ (SING s ==> CHOICE s IN s)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``!s:num set. SING {CHOICE s} /\ (SING s ==> CHOICE s IN s)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(?x:int. s = {x}) ==> SING s``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(?s:int set. SING s /\ 0 IN s) <=>
       (?s:int set. 0 IN s /\ (s = {CHOICE s}))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``FINITE (s:int set) /\ SING s ==> (x IN s <=> x = CHOICE s)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(a INSERT (s:int set)) b <=> (b = a \/ s b)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``!x:int. ((1 INSERT (2 INSERT {})) x <=> (x = 1 \/ x = 2))``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``~(({}:int set) x)``, [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),

    (``HolSmt$xor p q <=> (p <=> ~q)``, [thm_CVCp]),

    (* Checked tactics prove these by their second, interpreted question. *)
    (``(x : 'a) IN s DIFF t ==> x NOTIN t``, [thm_Z3p, thm_CVCp]),
    (``(x : 'a) IN s DELETE y ==> x <> y``, [thm_Z3p, thm_CVCp]),
    (``(x : 'a) IN y INSERT s /\ x <> y ==> x IN s``, [thm_Z3p, thm_CVCp]),
    (* The preprocessing exposes these applications below UNION and in the
       extensionality of an equation. *)
    (``(x : 'a) IN (s DIFF t) UNION u ==> x IN s \/ x IN u``,
      [thm_Z3p, thm_CVCp]),
    (``(x : 'a) NOTIN s ==> (s DELETE x = s)``, [thm_Z3p, thm_CVCp]),
    (* Z3 proves this by the first question, cvc5 by the interpreted one. *)
    (``(x : 'a) IN s DELETE y /\ (s DELETE y = t) ==> x IN t``,
      [thm_Z3p, thm_CVCp]),
    (``!(a:'a) b. CARD {a; b} = 2 <=> a <> b``, [thm_CVCp]),
    (``!(a:'a) b c. CARD {a; b; c} = 3 <=>
        a <> b /\ a <> c /\ b <> c``, [thm_CVCp]),
    (``BAG_IN (x : bool) (BAG_INSERT y EMPTY_BAG) <=> x = y``,
      [thm_Z3p, thm_CVCp]),
    (``BAG_UNION (BAG_UNION (a:int bag) b) (BAG_UNION c d) =
        BAG_UNION (BAG_UNION a c) (BAG_UNION d b)``, [thm_Z3p, thm_CVCp]),
    (``BAG_INTER (a:int bag) b = BAG_INTER b a``, [thm_Z3p, thm_CVCp]),
    (``BAG_UNION (a (k:bool):bool bag) b = BAG_UNION b (a k)``, [thm_Z3p]),
    (``BAG_UNION (a T:bool bag) b = BAG_UNION b (a F)``, [sat_Z3p]),
    (``BAG_IN (x:bool) (if p then a else b:bool bag) <=>
        0i < &((if p then a else b) x)``, [thm_Z3p]),
    (``BAG_IN (x:bool) (if p then a else b:bool bag) <=>
        0i < &((if p then b else a) x)``, [sat_Z3p]),
    (``BAG_IN (x:word8) (a T) /\ BAG_IN x (a F) ==>
        0i < &(a p x)``, [thm_Z3p]),
    (``(k:bool) = j ==>
        (BAG_IN (x:bool) ((if p then a else b) k) <=>
         0i < &((if p then a else b) j x))``, [thm_Z3p]),
    (``!(b:int -> num) x.
        FINITE_BAG b ==> BAG_IN x b ==> 0i < &(b x)``, [thm_CVCp_ho]),
    (``!(p:(int -> int) -> bool) (b:int -> num) x.
        p (\k. k + 1) ==> FINITE_BAG b ==> BAG_IN x b ==>
        (if &(b x) <= 0i then 0i else 1i) = 1i``, [thm_CVCp_ho, thm_Z3p]),
    (Thm.concl combinTheory.UPDATE_def, [thm_Z3p, thm_CVCp]),
    (``(smt_set_of (a : 'a) = (s : 'b set)) /\ (a = b) ==>
        (s = smt_set_of b)``, [thm_Z3p_v4, thm_CVCp]),
    (* Sets in cvc5's array encoding: a singleton, an applied set and an
       applied bound set must all stay Arrays, in the assumptions too. *)
    (``(x : num) = y /\ P {x} ==> (P : (num -> bool) -> bool) {y}``,
      [thm_CVC, thm_Z3p, thm_CVCp]),
    (``(a : num) IN s ==> s a``, [thm_CVC, thm_Z3p, thm_CVCp]),
    (``(!x : num. x IN s ==> x IN t) /\ s b ==> t b``,
      [thm_CVC, thm_Z3p, thm_CVCp]),
    (``(a : num) IN (if c then s else t) /\ c ==> a IN s``,
      [thm_CVC, thm_CVCp, thm_Z3p]),
    (* A shared collection argument keeps UPDATE as an Array under 2.7. *)
    (``(s:bool set) = t /\ f s /\ f (\x:bool. x) /\
       f ((T =+ T) s) ==> f ((T =+ T) t)``, [thm_CVC, thm_CVCp]),
    (* The conditional marks UPDATE's result without a separate base use. *)
    (``P (if c then ((0 =+ T) s) else ({}:int set)) /\ ~c ==> P {}``,
      [thm_CVC, thm_CVCp_ho, thm_Z3p]),
    (* A record selector and EMPTY must share the conditional's Array sort;
       checked replay reconstructs the normalized selector under the UF. *)
    (``(r : smt_set_rec) = q /\
       P (if p then r.smt_set else {}) ==>
       (P : (int -> bool) -> bool) (if p then q.smt_set else {})``,
      [thm_CVC, thm_Z3p, thm_CVCp_ho]),

    (``F``, sat_all),
    (``p = (p:bool)``, thm_all),
    (``p ==> p``, thm_all),
    (``p \/ ~ p``, thm_all),
    (``p /\ q ==> q /\ p``, thm_all),
    (``(p ==> q) /\ (q ==> p) ==> (p = q)``, thm_all),
    (``(p ==> q) /\ (q ==> p) <=> (p = q)``, thm_all),
    (``p \/ q ==> p /\ q``, sat_all),
    (* a conjunction or disjunction nested as a left operand is one
       operand of the enclosing n-ary application *)
    (``((p /\ q) /\ r ==> s) /\ p /\ q /\ r ==> s``, [thm_CVCp]),
    (``((p \/ q) \/ r ==> s) /\ (p \/ q \/ r) ==> s``, [thm_CVCp]),
    (* cvc5 regroups a disjunction that is nested as a last operand, and
       later selects its operands *)
    (``(!x:'a. P x \/ (Q x \/ R x)) /\ (!x. ~(Q x \/ R x)) ==> !x. P x``,
      [thm_CVCp]),
    (* the same, beside many hypotheses that the proof does not use *)
    (let
       fun var name i =
         Term.mk_var (name ^ Int.toString i, intSyntax.int_ty)
       fun irrelevant i = intSyntax.mk_less
         (intSyntax.mk_plus (var "a" i, var "b" i), var "c" i)
     in
       boolSyntax.mk_imp (boolSyntax.list_mk_conj
         (List.tabulate (30, irrelevant) @
          [``?x:'a y:'a. P x y /\ (Q x \/ (Q y \/ R x))``,
           ``!x:'a y:'a. ~P x y``]), boolSyntax.F)
     end, [thm_CVCp]),
    (``if p then (q ==> p) else (p ==> q)``, thm_all),
    (``case p of T => p | F => ~ p``, thm_all),
    (``case p of T => (q ==> p) | F => (p ==> q)``, thm_all),

    (* Native HOL strings use the proved injection. *)
    (``STRCAT (STRCAT (s:string) t) u = STRCAT s (STRCAT t u)``,
      [thm_Z3, thm_Z3p, thm_CVCp]),
    (``isPREFIX (s:string) s``, [thm_Z3, thm_Z3p, thm_CVCp]),
    (``IS_SUFFIX (STRCAT (s:string) t) t``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``IS_SUBLIST (STRCAT (STRCAT (s:string) t) u) t``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``IS_SUFFIX (STRCAT (s:string) (STRCAT t u)) (STRCAT t u)``,
      [thm_Z3p, thm_CVCp]),
    (``~IS_SUFFIX "abc" "ab"``, [thm_Z3p, thm_CVCp]),
    (``~IS_SUBLIST "abc" "ac"``, [thm_Z3p, thm_CVCp]),
    (``IS_SUBLIST "abc" "b"``, [thm_Z3p, thm_CVCp]),
    (``isPREFIX "a" (STRCAT "a" "b")``, [thm_Z3p, thm_CVCp]),
    (``(s:string) > t <=> t < s``, [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(s:string) >= t <=> t <= s``, [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``~((s:string) < s)``, [thm_Z3, thm_Z3p, thm_CVCp]),
    (``(s:string) <= s``, [thm_Z3, thm_Z3p, thm_CVCp]),
    (* A str_inj image of a bound string, or of a term mentioning one, is an
       application of str_inj as an uninterpreted function, so the bound
       string may also occur outside the injection. *)
    (``!s:string. isPREFIX s s``, [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(!s:string t. P s /\ isPREFIX s t ==> P t) ==>
       !s t u. P s /\ isPREFIX s t /\ isPREFIX t u ==> P u``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``!s:string. P s ==> isPREFIX (f s) (STRCAT (f s) (g s))``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),

    (``(s:string) = STRCAT t u ==> STRLEN s = STRLEN t + STRLEN u``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``STRLEN (STRCAT (s:string) t) = STRLEN s + STRLEN t``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(s:string) = "abc" ==> STRLEN s = 3``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``0 <= (&(STRLEN (s:string)) : int)``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(s:string) = STRCAT t u /\ P u ==>
        STRLEN s = STRLEN t + STRLEN u``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),

    (* Native SMT-LIB Unicode strings exercise checked Z3 replay end to end. *)
    (``~((smtstring$smtstr_concat x y = smtstring$SmtStr [97; 98; 99] /\
          smtstring$smtstr_len x = 2) /\ smtstring$smtstr_len y = 2)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smtstr_len
         (smtstring$smtstr_concat
            (smtstring$SmtStr [97]) (smtstring$SmtStr [98])) =
       smtstring$smtstr_len (smtstring$SmtStr [97]) +
       smtstring$smtstr_len (smtstring$SmtStr [98])``, [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smtstr_prefixof (smtstring$SmtStr [97])
         (smtstring$smtstr_concat
            (smtstring$SmtStr [97]) (smtstring$SmtStr [98]))``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smt_in_re (smtstring$SmtStr [97])
       (smtstring$reglan_to_re (smtstring$SmtStr [97]))``,
      [thm_Z3p_v4, thm_CVCp]),
    (``~(smtstring$smt_in_re (smtstring$SmtStr [97]) r /\
         ~smtstring$smt_in_re (smtstring$SmtStr [97]) r)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smt_in_re s (smtstring$reglan_union r r) <=>
        smtstring$smt_in_re s r``, [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smt_in_re s
          (smtstring$reglan_concat r smtstring$reglan_none) <=>
        smtstring$smt_in_re s smtstring$reglan_none``, [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smt_in_re s (smtstring$reglan_star (smtstring$reglan_star r))
        <=> smtstring$smt_in_re s (smtstring$reglan_star r)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smtstr_to_int (smtstring$SmtStr [49; 50]) = 12``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtstring$smtstr_lt
         (smtstring$SmtStr [97; 98]) (smtstring$SmtStr [97; 99])``,
      [thm_Z3p_v4, thm_CVCp]),
    (* Z3 answers unknown until the ground replacement is evaluated. *)
    (``smtstring$smtstr_replace_re (smtstring$SmtStr [97; 98; 99])
         (smtstring$reglan_to_re (smtstring$SmtStr [98]))
         (smtstring$SmtStr [88]) =
       smtstring$SmtStr [97; 88; 99]``, [thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),

    (* numerals *)

    (* FIXME: SMT-LIB 2 does not provide a theory of natural numbers, but only
              integers and reals.  We should add support for naturals (via an
              embedding into integers), but for now, they are treated as
              uninterpreted. *)

    (* num *)

    (``0n = 0n``, thm_all),
    (``1n = 1n``, thm_all),
    (``0n = 1n``, sat_all),
    (``42n = 42n``, thm_all),

    (* int *)

    (``0i = 0i``, thm_all),
    (``1i = 1i``, thm_all),
    (``0i = 1i``, sat_all),
    (``42i = 42i``, thm_all),
    (``0i = ~0i``, thm_all),
    (``~0i = 0i``, thm_all),
    (``~0i = ~0i``, thm_all),
    (``~42i = ~42i``, thm_all),

    (* Live D3 regression: checked Z3 must replay the full quant-intro chain
       through relation complementation, ite polarity, and additive order. *)
    (``(!a:int. f a = if a < 30 then p (a + 1) else q a) =
       (!a. f a = if 30 <= a then q a else p (1 + a))``,
      [thm_Z3p_v4, thm_CVCp]),

    (* real *)

    (``0r = 0r``, thm_all),
    (``1r = 1r``, thm_all),
    (``0r = 1r``, sat_all),
    (``42r = 42r``, thm_all),
    (``0r = ~0r``, thm_all),
    (``~0r = 0r``, thm_all),
    (``~0r = ~0r``, thm_all),
    (``~42r = ~42r``, thm_all),
    (``~42r = 42r``, sat_all),
    (``42r = ~42r``, sat_all),

    (* arithmetic operators: SUC, +, -, *, /, DIV, MOD, ABS, MIN, MAX *)

    (* number constants that the translation states by their definitions, in
       the conclusion and in assumptions *)

    (``ABS_DIFF (m:num) n <= m + n``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``ODD n /\ (PRE n = m) ==> EVEN m``, [thm_Z3, z3_checked_odd]),
    (``num_CASE n T (\m. m < n)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``divides (m:num) 0``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``0 int_divides (x:int) <=> (x = 0)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``-1 <= SGN (x:int) /\ SGN x <= 1``, [thm_CVC, thm_Z3, thm_CVCp]),
    (``0 <= real_sgn x * (x:real)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* num *)

    (``SUC 0 = 1``, thm_all),
    (``SUC x = x + 1``, thm_all_v4),
    (``x < SUC x``, thm_all_v4),
    (``(SUC x = SUC y) = (x = y)``, thm_all_v4),
    (``SUC (x + y) = (SUC x + SUC y)``, sat_all),

    (``(x:num) + 0 = x``, thm_all_v4),
    (``0 + (x:num) = x``, thm_all_v4),
    (``(x:num) + y = y + x``, thm_all_v4),
    (``(x:num) + (y + z) = (x + y) + z``, thm_all_v4),
    (``((x:num) + y = 0) <=> (x = 0) /\ (y = 0)``, thm_all_v4),

    (* Completeness guards for the proved num-to-int transfer.  These checked
       Z3 rows use genuine free num variables that previously depended on the
       retired num bridge axioms. *)
    (``(v:num) <= v + 1``, [thm_Z3p, thm_CVC, thm_CVCp]),
    (``!n:num. v <= n + v``, [thm_Z3p, thm_CVC, thm_CVCp]),
    (``(v:num) - (w + 1) <= v``, [thm_Z3p, thm_CVC, thm_CVCp]),

    (* Rational-bound normalization can eliminate every integer-to-real
       cast before the arithmetic replay step abstracts its atoms. *)
    (``LENGTH (xs:bool list) < 10 ==> 7 * LENGTH xs < 100``,
      [thm_Z3p, thm_CVCp]),

    (``(x:num) - 0 = x``, thm_all_v4),
    (``(x:num) - y = y - x``, sat_all),
    (``(x:num) - y - z = x - (y + z)``, thm_all_v4),
    (``(x:num) <= y ==> (x - y = 0)``, thm_all_v4),
    (``((x:num) - y = 0) \/ (y - x = 0)``, thm_all_v4),

    (``(x:num) * 0 = 0``, thm_all_v4),
    (``0 * (x:num) = 0``, thm_all_v4),
    (``(x:num) * 1 = x``, thm_all_v4),
    (``1 * (x:num) = x``, thm_all_v4),
    (``(x:num) * 42 = 42 * x``, thm_all_v4),

    (* Z3 gives this proof only after quantifier elimination. *)
    (``(m:num) < n <=> ?d. n = m + SUC d``, [thm_Z3p]),
    (``(0:num) DIV 1 = 0``, thm_all),
    (``(1:num) DIV 1 = 1``, thm_all),
    (``(42:num) DIV 1 = 42``, thm_all),
    (``(0:num) DIV 42 = 0``, thm_all),
    (``(1:num) DIV 42 = 0``, thm_all),
    (``(42:num) DIV 42 = 1``, thm_all),
    (``((v:num) = v DIV 1 * 1 + v MOD 1) /\ v MOD 1 < 1``,
      [thm_Z3p, thm_CVC, thm_CVCp]),
    (``(x:num) DIV 1 = x``, thm_all_v4),
    (``(x:num) DIV 42 <= x``, thm_all_v4),
    (``((x:num) DIV 42 = x) = (x = 0)``, thm_all_v4),
    (``(x:num) DIV 0 = x``, sat_all),
    (``(x:num) DIV 0 = 0``, thm_no_yices_v4),
    (``(0:num) DIV 0 = 0``, thm_no_yices_v4),
    (``(0:num) DIV 0 = 1``, sat_all),
    (``(x:num) DIV 0 = x DIV 0``, thm_all),

    (``(0:num) MOD 1 = 0``, thm_all),
    (``(1:num) MOD 1 = 0``, thm_all),
    (``(42:num) MOD 1 = 0``, thm_all),
    (``(0:num) MOD 42 = 0``, thm_all),
    (``(1:num) MOD 42 = 1``, thm_all),
    (``(42:num) MOD 42 = 0``, thm_all),
    (``(x:num) MOD 1 = 0``, thm_all_v4),
    (``(x:num) MOD 42 < 42``, thm_all_v4),
    (``((x:num) MOD 42 = x) = (x < 42)``, thm_all_v4),
    (``(x:num) MOD 0 = x``, thm_no_yices_v4),
    (``(x:num) MOD 0 = 0``, sat_all),
    (``(0:num) MOD 0 = 0``, thm_no_yices_v4),
    (``(0:num) MOD 0 = 1``, sat_all),
    (``(x:num) MOD 0 = x MOD 0``, thm_all),

    (* cf. arithmeticTheory.DIVISION *)
    (``((x:num) = x DIV 1 * 1 + x MOD 1) /\ x MOD 1 < 1``, thm_all_v4),
    (``((x:num) = x DIV 42 * 42 + x MOD 42) /\ x MOD 42 < 42``, thm_all_v4),

    (``(x:num) ** 0 = 1``, thm_no_yices_v4),
    (``(x:num) ** 0 = 0``, sat_no_yices),
    (``(x:num) ** 1 = x``, thm_no_yices_v4),
    (``(0:num) ** 1 = 1``, sat_no_yices),
    (``(1:num) ** x = 1``, thm_no_yices_v4),
    (``(1:num) ** x = 0``, sat_no_yices),
    (``(x:num) ** 2 = x * x``, thm_no_yices_v4),
    (``(x:num) ** 2 = 2``, sat_no_yices),
    (``(x:num) ** 3 = x * x * x``, [(*thm_AUTO, thm_CVC, thm_Z3, thm_Z3p*)]),
    (``(x:num) ** 3 = 4``, sat_no_yices),
    (``0 < (x:num) ** y``, sat_no_yices),
    (``0 <= (x:num) ** y``, thm_no_yices_v4),
    (``0 < (1:num) ** y``, thm_no_yices_v4),
    (``0 < (2:num) ** y``, thm_no_yices_v4),
    (``0 < (42:num) ** y``, thm_no_yices_v4),

    (``MIN (x:num) y <= x``, thm_all_v4),
    (``MIN (x:num) y <= y``, thm_all_v4),
    (``(z:num) < x /\ z < y ==> z < MIN x y``, thm_all_v4),
    (``MIN (x:num) y < x``, sat_all),
    (``MIN (x:num) 0 = 0``, thm_all_v4),
    (``MIN (x:num) y = a ==> MIN a z <= x``,
      [thm_AUTO, thm_CVC, thm_Z3, thm_CVCp
       (*, thm_Z3p_v4: Z3 4.11 proof replay can leave ite-expansion
          definition hypotheses after the num-to-int MIN lowering. *)
       ]),

    (``MAX (x:num) y >= x``, thm_all_v4),
    (``MAX (x:num) y >= y``, thm_all_v4),
    (``(z:num) > x /\ z > y ==> z > MAX x y``, thm_all_v4),
    (``MAX (x:num) y > x``, sat_all),
    (``MAX (x:num) 0 = x``, thm_all_v4),
    (``MAX (x:num) y = a ==> x <= MAX a z``, thm_no_yices),

    (* int *)

    (``(x:int) + 0 = x``, thm_all),
    (``0 + (x:int) = x``, thm_all),
    (``(x:int) + y = y + x``, thm_all),
    (``(x:int) + (y + z) = (x + y) + z``, thm_all),
    (``(x:int) + y = 0 <=> x = 0 /\ y = 0``, sat_all),
    (``((x:int) + y = 0) = (x = ~y)``, thm_all),

    (* Affine comparisons can be constant after cancellation, impossible
       by divisibility, or provable only with the surrounding premises. *)
    (``3 * (x:int) - y < x + (2 * x - y) + 1``, [thm_Z3p, thm_CVCp]),
    (``~(6 * (x:int) - 4 * y = 3)``, [thm_Z3p, thm_CVCp]),
    (``2 * (x:int) <> 2 * y + 1``, [thm_CVCp]),
    (``3 * (x:int) + 6 * y <> 8``, [thm_CVCp]),
    (``6 * (x:int) - 4 * y = 2 /\ y <= 1 ==> x <= 1``,
      [thm_Z3p, thm_CVCp]),
    (* Clauses requiring arithmetic even though their Boolean atoms can
       consistently be assigned so as to falsify the conclusion. *)
    (``(x:int) <= y /\ y <= z ==> x < z \/ x = z``, [thm_Z3p, thm_CVCp]),
    (``(x:int) <= y /\ y <= z ==> x < z \/ x = z + 1``, [sat_Z3p, sat_CVCp]),

    (* Z3 is sent AUFNIRA (quantifier, arrays, 3 * a); its proof's Int
       sums and products must parse as Int, not reach the Real sugar. *)
    (``(!x. 0 <= (f:int -> int) x) /\ 3 * (a:int) + 2 * b = 12 /\
       b = a + 1 ==> (g:int -> 'a) a = g 2``, [thm_Z3p, thm_CVCp]),

    (``(x:int) - 0 = x``, thm_all),
    (``(x:int) - y = y - x``, sat_all),
    (``(x:int) - y - z = x - (y + z)``, thm_all),
    (``(x:int) <= y ==> (x - y = 0)``, sat_all),
    (``((x:int) - y = 0) \/ (y - x = 0)``, sat_all),
    (``(x:int) - y = x + ~y``, thm_all),

    (``(x:int) * 0 = 0``, thm_all),
    (``0 * (x:int) = 0``, thm_all),
    (``(x:int) * 1 = x``, thm_all),
    (``1 * (x:int) = x``, thm_all),
    (``(x:int) * ~1 = ~x``, thm_all),
    (``~1 * (x:int) = ~x``, thm_all),
    (``(x:int) * 42 = 42 * x``, thm_all),

    (* Direct checked-proof coverage for totalized division and modulus. *)
    (``(x:int) >= 0 ==> x / 2 <= x``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``(x:int) % 2 < 2``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``(y:int) <> 0 ==>
       ediv 0 y = 0``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``(y:int) <> 0 ==>
       emod 0 y = 0``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (* Symbolic remainder bounds. *)
    (``(y:int) = 0 \/ emod x y >= 0``,
      [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``(y:int) = 0 \/ emod x y < ABS y``,
      [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``(y:real) <> 0 ==> ((x:real) / y) * y = x``,
      [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``ediv (~7) (~2) = (4:int)``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``emod (~7) (~2) = (1:int)``, [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (* cvc5 reduces a ground real division to a literal, then rewrites with
       the equation between them *)
    (``(13:real) / 2 + 1 = 15 / 2``, [thm_CVCp]),
    (* cvc5's evaluate: the result of each ground term is a literal, spelled
       as the parser spells it *)
    (``emod 7 3 = (1:int)``, [thm_CVCp]),
    (``ediv (~7) 3 = (~3:int)``, [thm_CVCp]),
    (``HolSmt$smt_rdiv 13 2 = 13 / 2``, [thm_CVCp]),

    (* cvc5 normalizes the real bound and tightens the resulting integer
       inequality during checked replay. *)
    (``real_of_int x < 5 / 2 /\ y <= x ==> y <= 2``, [thm_CVCp]),
    (``real_of_int x > 5 / 2 /\ x <= y ==> y >= 3``, [thm_CVCp]),

    (``(~42:int) / ~42 = 1``, thm_all_v4),
    (``(~1:int) / ~42 = 0``, thm_all_v4),
    (``(0:int) / ~42 = 0``, thm_all_v4),
    (``(1:int) / ~42 = ~1``, thm_all_v4),
    (``(42:int) / ~42 = ~1``, thm_all_v4),
    (``(~42:int) / ~1 = 42``, thm_all_v4),
    (``(~1:int) / ~1 = 1``, thm_all_v4),
    (``(0:int) / ~1 = 0``, thm_all_v4),
    (``(1:int) / ~1 = ~1``, thm_all_v4),
    (``(42:int) / ~1 = ~42``, thm_all_v4),
    (``(~42:int) / 1 = ~42``, thm_all_v4),
    (``(~1:int) / 1 = ~1``, thm_all_v4),
    (``(0:int) / 1 = 0``, thm_all_v4),
    (``(1:int) / 1 = 1``, thm_all_v4),
    (``(42:int) / 1 = 42``, thm_all_v4),
    (``(~42:int) / 42 = ~1``, thm_all_v4),
    (``(~1:int) / 42 = ~1``, thm_all_v4),
    (``(0:int) / 42 = 0``, thm_all_v4),
    (``(1:int) / 42 = 0``, thm_all_v4),
    (``(42:int) / 42 = 1``, thm_all_v4),
    (``(x:int) / 1 = x``, thm_all_v4),
    (``(x:int) / ~1 = ~x``, thm_all_v4),
    (``(x:int) / 42 <= x``, sat_all),
    (``(x:int) / 42 <= ABS x``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``((x:int) / 42 = x) = (x = 0)``, sat_all),
    (``(x:int) / 42 = x <=> x = 0 \/ x = ~1``, thm_all_v4),
    (``(x:int) / 0 = x``, sat_all),
    (``(x:int) / 0 = 0``, sat_all),
    (``(0:int) / 0 = 0``, sat_all),
    (``(0:int) / 0 = 1``, sat_all),
    (``(0:int) / 0 = 1 / 0``, sat_all),
    (``(x:int) / 0 = x / 0``, thm_all),

    (* cf. integerTheory.int_div *)
    (``(x:int) < 0 ==> (x / 1 = ~(~x / 1) + if ~x % 1 = 0 then 0 else ~1)``,
      thm_all_v4),
    (``(x:int) < 0 ==> (x / 42 = ~(~x / 42) + if ~x % 42 = 0 then 0 else ~1)``,
      thm_all),
    (``0 <= (x:int) ==> (x / ~42 = ~(x / 42) + if x % 42 = 0 then 0 else ~1)``,
      thm_all),
    (``0 <= (x:int) ==> (x / ~1 = ~(x / 1) + if x % 1 = 0 then 0 else ~1)``,
      thm_all_v4),
    (``(x:int) < 0 ==> (x / ~42 = ~x / 42)``, thm_all_v4),
    (``(x:int) < 0 ==> (x / ~1 = ~x / 1)``, thm_all_v4),

    (``(~42:int) quot ~42 = 1``, thm_no_yices_v4),
    (``(~1:int) quot ~42 = 0``, thm_no_yices_v4),
    (``(0:int) quot ~42 = 0``, thm_no_yices_v4),
    (``(1:int) quot ~42 = 0``, thm_no_yices_v4),
    (``(42:int) quot ~42 = ~1``, thm_no_yices_v4),
    (``(~42:int) quot ~1 = 42``, thm_no_yices_v4),
    (``(~1:int) quot ~1 = 1``, thm_no_yices_v4),
    (``(0:int) quot ~1 = 0``, thm_no_yices_v4),
    (``(1:int) quot ~1 = ~1``, thm_no_yices_v4),
    (``(42:int) quot ~1 = ~42``, thm_no_yices_v4),
    (``(~42:int) quot 1 = ~42``, thm_no_yices_v4),
    (``(~1:int) quot 1 = ~1``, thm_no_yices_v4),
    (``(0:int) quot 1 = 0``, thm_no_yices_v4),
    (``(1:int) quot 1 = 1``, thm_no_yices_v4),
    (``(42:int) quot 1 = 42``, thm_no_yices_v4),
    (``(~42:int) quot 42 = ~1``, thm_no_yices_v4),
    (``(~1:int) quot 42 = 0``, thm_no_yices_v4),
    (``(0:int) quot 42 = 0``, thm_no_yices_v4),
    (``(1:int) quot 42 = 0``, thm_no_yices_v4),
    (``(42:int) quot 42 = 1``, thm_no_yices_v4),
    (``(x:int) quot 1 = x``, thm_no_yices_v4),
    (``(x:int) quot ~1 = ~x``, thm_no_yices_v4),
    (``(x:int) quot 42 <= x``, sat_no_yices),
    (``(x:int) quot 42 <= ABS x``,
      [thm_AUTO, thm_CVC, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``((x:int) quot 42 = x) = (x = 0)``, thm_no_yices_v4),
    (``(x:int) quot 42 = x <=> x = 0 \/ x = ~1``, sat_no_yices),
    (``(x:int) quot 0 = x``, sat_no_yices),
    (``(x:int) quot 0 = 0``, sat_no_yices),
    (``(0:int) quot 0 = 0``, sat_no_yices),
    (``(0:int) quot 0 = 1``, sat_no_yices),
    (``(0:int) quot 0 = 1 quot 0``, sat_no_yices),
    (``(x:int) quot 0 = x quot 0``, thm_no_yices),

    (* cf. integerTheory.int_quot *)
    (``(x:int) < 0 ==> (x quot 1 = ~(~x quot 1))``, thm_no_yices_v4),
    (``(x:int) < 0 ==> (x quot 42 = ~(~x quot 42))``, thm_no_yices_v4),
    (``0 <= (x:int) ==> (x quot ~42 = ~(x quot 42))``, thm_no_yices_v4),
    (``0 <= (x:int) ==> (x quot ~1 = ~(x quot 1))``, thm_no_yices_v4),
    (``(x:int) < 0 ==> (x quot ~42 = ~x quot 42)``, thm_no_yices_v4),
    (``(x:int) < 0 ==> (x quot ~1 = ~x quot 1)``, thm_no_yices_v4),

    (``(~42:int) % ~42 = 0``, thm_all_v4),
    (``(~1:int) % ~42 = ~1``, thm_all_v4),
    (``(0:int) % ~42 = 0``, thm_all_v4),
    (``(1:int) % ~42 = ~41``, thm_all_v4),
    (``(42:int) % ~42 = 0``, thm_all_v4),
    (``(~42:int) % ~1 = 0``, thm_all_v4),
    (``(~1:int) % ~1 = 0``, thm_all_v4),
    (``(0:int) % ~1 = 0``, thm_all_v4),
    (``(1:int) % ~1 = 0``, thm_all_v4),
    (``(42:int) % ~1 = 0``, thm_all_v4),
    (``(~42:int) % 1 = 0``, thm_all_v4),
    (``(~1:int) % 1 = 0``, thm_all_v4),
    (``(0:int) % 1 = 0``, thm_all_v4),
    (``(1:int) % 1 = 0``, thm_all_v4),
    (``(42:int) % 1 = 0``, thm_all_v4),
    (``(~42:int) % 42 = 0``, thm_all_v4),
    (``(~1:int) % 42 = 41``, thm_all_v4),
    (``(0:int) % 42 = 0``, thm_all_v4),
    (``(1:int) % 42 = 1``, thm_all_v4),
    (``(42:int) % 42 = 0``, thm_all_v4),
    (``(x:int) % 1 = 0``, thm_all_v4),
    (``(x:int) % ~1 = 0``, thm_all_v4),
    (``(x:int) % 42 < 42``, thm_all_v4),
    (``((x:int) % 42 = x) = (x < 42)``, sat_all),
    (``((x:int) % 42 = x) <=> (0 <= x) /\ (x < 42)``, thm_all_v4),
    (``(x:int) % 0 = x``, sat_all),
    (``(x:int) % 0 = 0``, sat_all),
    (``(0:int) % 0 = 0``, sat_all),
    (``(0:int) % 0 = 1``, sat_all),
    (``(x:int) % 0 = x % 0``, thm_all),

    (* cf. integerTheory.int_mod *)
    (``(x:int) % ~42 = x - x / ~42 * ~42``, thm_all_v4),
    (``(x:int) % ~1 = x - x / ~1 * ~1``, thm_all_v4),
    (``(x:int) % 1 = x - x / 1 * 1``, thm_all_v4),
    (``(x:int) % 42 = x - x / 42 * 42``, thm_all_v4),

    (``(~42:int) rem ~42 = 0``, thm_no_yices_v4),
    (``(~1:int) rem ~42 = ~1``, thm_no_yices_v4),
    (``(0:int) rem ~42 = 0``, thm_no_yices_v4),
    (``(1:int) rem ~42 = 1``, thm_no_yices_v4),
    (``(42:int) rem ~42 = 0``, thm_no_yices_v4),
    (``(~42:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(~1:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(0:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(1:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(42:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(~42:int) rem 1 = 0``, thm_no_yices_v4),
    (``(~1:int) rem 1 = 0``, thm_no_yices_v4),
    (``(0:int) rem 1 = 0``, thm_no_yices_v4),
    (``(1:int) rem 1 = 0``, thm_no_yices_v4),
    (``(42:int) rem 1 = 0``, thm_no_yices_v4),
    (``(~42:int) rem 42 = 0``, thm_no_yices_v4),
    (``(~1:int) rem 42 = ~1``, thm_no_yices_v4),
    (``(0:int) rem 42 = 0``, thm_no_yices_v4),
    (``(1:int) rem 42 = 1``, thm_no_yices_v4),
    (``(42:int) rem 42 = 0``, thm_no_yices_v4),
    (``(x:int) rem 1 = 0``, thm_no_yices_v4),
    (``(x:int) rem ~1 = 0``, thm_no_yices_v4),
    (``(x:int) rem 42 < 42``, thm_no_yices_v4),
    (``((x:int) rem 42 = x) = (x < 42)``, sat_no_yices),
    (``((x:int) rem 42 = x) <=> (0 <= x) /\ (x < 42)``, sat_no_yices),
    (``((x:int) rem 42 = x) <=> (-42 < x) /\ (x < 42)``, thm_no_yices_v4),
    (``(x:int) rem 0 = x``, sat_no_yices),
    (``(x:int) rem 0 = 0``, sat_no_yices),
    (``(0:int) rem 0 = 0``, sat_no_yices),
    (``(0:int) rem 0 = 1``, sat_no_yices),
    (``(x:int) rem 0 = x rem 0``, thm_no_yices),

    (* cf. integerTheory.int_rem *)
    (``(x:int) rem ~42 = x - x quot ~42 * ~42``, thm_no_yices_v4),
    (``(x:int) rem ~1 = x - x quot ~1 * ~1``, thm_no_yices_v4),
    (``(x:int) rem 1 = x - x quot 1 * 1``, thm_no_yices_v4),
    (``(x:int) rem 42 = x - x quot 42 * 42``, thm_no_yices_v4),

    (``(x:int) ** 0 = 1``, thm_no_yices_v4),
    (``(x:int) ** 0 = 0``, sat_no_yices),
    (``(x:int) ** 1 = x``,
      [(*thm_AUTO,*) thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(0:int) ** 1 = 1``, sat_no_yices),
    (``(1:int) ** x = 1``, thm_no_yices),
    (``(1:int) ** x = 0``, sat_no_yices),
    (``(-1:int) ** 1 = -1``, thm_no_yices_v4),
    (``(-1:int) ** 2 = 1``, thm_no_yices_v4),
    (``(-3:int) ** 1 = -3``, thm_no_yices_v4),
    (``(-3:int) ** 2 = 9``, thm_no_yices_v4),
    (``(x:int) ** 2 = x * x``,
      [(*thm_AUTO,*) thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(x:int) ** 2 = 2``, sat_no_yices),
    (``(x:int) ** 3 = x * x * x``,
      [(*thm_AUTO,*) thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``(x:int) ** 3 = 4``, sat_no_yices),
    (``0 < (x:int) ** y``, sat_no_yices),
    (``0 <= (x:int) ** y``, sat_no_yices),
    (``0 < (1:int) ** y``, thm_no_yices),
    (* thm_CVCp omitted after CPC failures on ``0 < (2:int) ** y`` and
       ``0 < (42:int) ** y``. *)
    (``0 < (2:int) ** y``, [thm_AUTO(*, thm_CVC, thm_Z3, thm_Z3p*)]),
    (``0 < (-2:int) ** y``, sat_no_yices),
    (``0 < (42:int) ** y``, [thm_AUTO(*, thm_CVC, thm_Z3, thm_Z3p*)]),
    (``0 < (-42:int) ** y``, sat_no_yices),

    (``ABS (x:int) >= 0``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``(ABS (x:int) = 0) = (x = 0)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``(x:int) >= 0 ==> (ABS x = x)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``(x:int) <= 0 ==> (ABS x = ~x)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``ABS (ABS (x:int)) = ABS x``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``ABS (x:int) = x``, sat_all),

    (``int_min (x:int) y <= x``, thm_all_v4),
    (``int_min (x:int) y <= y``, thm_all_v4),
    (``(z:int) < x /\ z < y ==> z < int_min x y``, thm_all_v4),
    (``int_min (x:int) y < x``, sat_all),
    (``int_min (x:int) 0 = 0``, sat_all),
    (``(x:int) >= 0 ==> (int_min x 0 = 0)``, thm_all_v4),
    (``int_min (x:int) y = a ==> int_min a z <= x``, thm_no_yices_v4),

    (``int_max (x:int) y >= x``, thm_all_v4),
    (``int_max (x:int) y >= y``, thm_all_v4),
    (``(z:int) > x /\ z > y ==> z > int_max x y``, thm_all_v4),
    (``int_max (x:int) y > x``, sat_all),
    (``(x:int) >= 0 ==> (int_max x 0 = x)``, thm_all_v4),
    (``int_max (x:int) y = a ==> x <= int_max a z``, thm_no_yices_v4),

    (* arithmetic goals with disjunctive hypotheses: the num-to-int transfer
       must not case-split them (SolverSpec.simplify accepts at most one
       subgoal) *)
    (``(x:int) + 2 <= y \/ y + 3 <= x ==> x <> y``, thm_no_yices),
    (``0 <= (t1:int) /\ 0 <= t2 /\ 0 <= t3 /\
       (t1 + 2 <= t2 \/ t2 + 3 <= t1) /\
       (t1 + 2 <= t3 \/ t3 + 2 <= t1) /\
       (t2 + 3 <= t3 \/ t3 + 2 <= t2) ==>
       7 <= t1 + 2 \/ 7 <= t2 + 3 \/ 7 <= t3 + 2``, thm_no_yices),

    (* real *)

    (``(x:real) + 0 = x``, thm_all),
    (``0 + (x:real) = x``, thm_all),
    (``(x:real) + y = y + x``, thm_all),
    (``(x:real) + (y + z) = (x + y) + z``, thm_all),
    (``(x:real) + y = 0 <=> x = 0 /\ y = 0``, sat_all),
    (``((x:real) + y = 0) = (x = ~y)``, thm_all),

    (``(x:real) - 0 = x``, thm_all),
    (``(x:real) - y = y - x``, sat_all),
    (``(x:real) - y - z = x - (y + z)``, thm_all),
    (``(x:real) <= y ==> (x - y = 0)``, sat_all),
    (``((x:real) - y = 0) \/ (y - x = 0)``, sat_all),
    (``(x:real) - y = x + ~y``, thm_all),

    (``(x:real) * 0 = 0``, thm_all),
    (``0 * (x:real) = 0``, thm_all),
    (``(x:real) * 1 = x``, thm_all),
    (``1 * (x:real) = x``, thm_all),
    (``(x:real) * 42 = 42 * x``, thm_all),

    (``(~42:real) / ~42 = 1``, thm_no_yices_v4),
    (``(~1:real) / ~42 = 0``, sat_no_yices),
    (``(0:real) / ~42 = 0``, thm_no_yices_v4),
    (``(1:real) / ~42 = ~1``, sat_no_yices),
    (``(42:real) / ~42 = ~1``, thm_no_yices_v4),
    (``(~42:real) / ~1 = 42``, thm_no_yices_v4),
    (``(~1:real) / ~1 = 1``, thm_no_yices_v4),
    (``(0:real) / ~1 = 0``, thm_no_yices_v4),
    (``(1:real) / ~1 = ~1``, thm_no_yices_v4),
    (``(42:real) / ~1 = ~42``, thm_no_yices_v4),
    (``(~42:real) / 1 = ~42``, thm_no_yices_v4),
    (``(~1:real) / 1 = ~1``, thm_no_yices_v4),
    (``(0:real) / 1 = 0``, thm_no_yices_v4),
    (``(1:real) / 1 = 1``, thm_no_yices_v4),
    (``(42:real) / 1 = 42``, thm_no_yices_v4),
    (``(~42:real) / 42 = ~1``, thm_no_yices_v4),
    (``(~1:real) / 42 = ~1``, sat_no_yices),
    (``(0:real) / 42 = 0``, thm_no_yices_v4),
    (``(1:real) / 42 = 0``, sat_no_yices),
    (``(42:real) / 42 = 1``, thm_no_yices_v4),
    (``(x:real) / 1 = x``, thm_all_v4),
    (``(x:real) / ~1 = ~x``, thm_no_yices_v4),
    (``(x:real) / 42 <= x``, sat_all),
    (``(x:real) / 42 <= abs x``,
      [thm_AUTO, thm_CVC, thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),

    (``((x:real) / 42 = x) = (x = 0)``, thm_no_yices_v4),
    (``(x:real) / 0 = x``, sat_all),
    (``(x:real) / 0 = 0``, thm_no_yices_v4),
    (``(0:real) / 0 = 0``, thm_no_yices_v4),
    (``(0:real) / 0 = 1``, sat_all),
    (``(0:real) / 0 = 1 / 0``, thm_no_yices_v4),
    (``(x:real) / 0 = x / 0``, thm_all),

    (``x > 0 ==> (x:real) / 42 < x``, thm_all_v4),
    (``x < 0 ==> (x:real) / 42 > x``, thm_all_v4),

    (``realinv 0 = 0``, thm_no_yices_v4),
    (``realinv 1 = 1``, thm_no_yices_v4),
    (``realinv (-1) = -1``, thm_no_yices_v4),
    (``realinv 42 = 1 / 42``, thm_no_yices_v4),
    (``realinv (-42) = -1 / 42``, thm_no_yices_v4),
    (* cvc5: realinv is uninterpreted, returns wrong model *)
    (``realinv (1 / 42) = 42``,
      [thm_AUTO, thm_CVC, thm_Z3, thm_Z3p_v4 (*, thm_CVCp *)]),
    (``realinv (-1 / 42) = -42``, thm_no_yices_v4),
    (``realinv x = 1 / x``, thm_no_yices_v4),
    (``realinv (-x) = -1 / x``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``realinv (1 / x) = x``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``realinv (abs x) = 1 / (abs x)``, thm_no_yices),
    (``realinv (abs x) = abs (1 / x)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_Z3p_v4, thm_CVCp]),

    (``0 < (x:real) ==> x / x = 1``, [thm_CVCp]),
    (``HolSmt$smt_rdiv 11 0 = 0``, [mk_Z3p expect_no_proof]),
    (``x < -1 \/ 1 < (x:real) ==> 1 < x pow 2``, [thm_CVCp]),

    (``(x:real) pow 0 = 1``, thm_no_yices_v4),
    (``(x:real) pow 0 = 0``, sat_no_yices),
    (``(x:real) pow 1 = x``,
      [thm_AUTO, (*thm_CVC,*) thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``(0:real) pow 1 = 1``, sat_no_yices),
    (``(1:real) pow x = 1``, thm_no_yices_v4),
    (``(1:real) pow x = 0``, sat_no_yices),
    (``(-1:real) pow 1 = -1``,
      [thm_AUTO, (*thm_CVC,*) thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``(-1:real) pow 2 = 1``, thm_no_yices_v4),
    (``(-3:real) pow 1 = -3``,
      [thm_AUTO, (*thm_CVC,*) thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``(-3:real) pow 2 = 9``, thm_no_yices_v4),
    (``(x:real) pow 2 = x * x``, thm_no_yices_v4),
    (``(x:real) pow 3 = x * x * x``,
      [thm_AUTO, (*thm_CVC,*) thm_Z3_v4, thm_Z3p_v4, thm_CVCp]),
    (``0 < (x:real) pow y``, sat_no_yices),
    (``0 <= (x:real) pow y``, sat_no_yices),
    (``0 < (1:real) pow y``, thm_no_yices_v4),
    (``0 < (2:real) pow y``, thm_no_yices_v4),
    (``0 < (-2:real) pow y``, sat_no_yices),
    (``0 < (42:real) pow y``, thm_no_yices_v4),
    (``0 < (-42:real) pow y``, sat_no_yices),

    (``abs (x:real) >= 0``, thm_all_v4),
    (``(abs (x:real) = 0) = (x = 0)``, thm_all_v4),
    (``(x:real) >= 0 ==> (abs x = x)``, thm_all_v4),
    (``(x:real) <= 0 ==> (abs x = ~x)``, thm_all_v4),
    (``abs (abs (x:real)) = abs x``, thm_all_v4),
    (``abs (x:real) = x``, sat_all),

    (``min (x:real) y <= x``, thm_all_v4),
    (``min (x:real) y <= y``, thm_all_v4),
    (``(z:real) < x /\ z < y ==> z < min x y``, thm_all_v4),
    (``min (x:real) y < x``, sat_all),
    (``min (x:real) 0 = 0``, sat_all),
    (``(x:real) >= 0 ==> (min x 0 = 0)``, thm_all_v4),
    (``min (x:real) y = a ==> min a z <= x``, thm_no_yices_v4),

    (``max (x:real) y >= x``, thm_all_v4),
    (``max (x:real) y >= y``, thm_all_v4),
    (``(z:real) > x /\ z > y ==> z > max x y``, thm_all_v4),
    (``max (x:real) y > x``, sat_all),
    (``(x:real) >= 0 ==> (max x 0 = x)``, thm_all_v4),
    (``max (x:real) y = a ==> x <= max a z``, thm_no_yices_v4),

    (* Steps that only the general step prover replays: a Z3 rewrite of
       a shifted word, and a cvc5 trust step of nonlinear arithmetic. *)
    (``(x:word8) >>> 7 = 1w <=> x < 0w``, [thm_Z3p_v4]),
    (``(x:real) * x + y * y >= 2 * x * y``, [thm_CVCp]),
    (* a word step with nested conditionals, which bit-blasting reads only
       once they are named *)
    (``(if p then (if q then (a:word8) else b) else c) >>> 1 <=+ 127w``,
      [thm_Z3p_v4]),
    (* string steps with free variables, whose literal parts are evaluated *)
    (``STRLEN (STRCAT x "ab") = STRLEN x + 2``, [thm_Z3p_v4, thm_CVCp]),
    (``IS_SUBLIST (STRCAT "ab" x) "a"``, [thm_Z3p_v4, thm_CVCp]),
    (* equations between concatenations *)
    (``STRCAT (STRCAT "<" s) ">" = STRCAT (STRCAT "<" t) ">" /\
       STRLEN s = 2 ==> STRLEN t = 2``, [thm_Z3p_v4, thm_CVCp]),
    (``(l:'a list) = [] \/ ?h t. l = h :: t``, [thm_Z3p]),
    (``(x:int list) ++ [1] ++ y = x ++ z ==> (z = [1] ++ y)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(x:int list) ++ y = z ++ w /\ LENGTH x = LENGTH z ==> (y = w)``,
      [thm_Z3p_v4]),
    (``STRCAT s "b" = STRCAT "a" s ==> F``, [thm_Z3p_v4]),
    (``(x:int list) ++ [a] = [b] ++ x ==> (a = b)``, [thm_Z3p_v4]),
    (``LENGTH (x:int list) <= 2 /\ x ++ [1] = [2] ++ x ==> F``,
      [thm_Z3p_v4]),
    (``~((x:int list) ++ y = []) ==> 0 < LENGTH x \/ 0 < LENGTH y``,
      [thm_Z3p_v4]),
    (``LENGTH (z:int list) = LENGTH (x:int list) /\ LENGTH x = 3 /\
       x ++ y = z ++ w ==> (y = w)``, [thm_Z3p_v4]),

    (* nonlinear arithmetic *)

    (* NIA: product of nonneg *)
    (``(x:int) >= 0 /\ (y:int) >= 0 ==> x * y >= 0``,
      [thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (* NIA: square nonneg *)
    (``(x:int) * x >= 0``, [thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (``(x:int) >= 4 /\ x <= 4 ==> 37 * x - 6 * (x * x) >= -37``,
      [thm_Z3p_v4, thm_CVCp]),
    (* NIA: bounded product *)
    (``(x:int) >= 5 /\ (y:int) >= 5 ==> x * y >= 25``,
      [thm_Z3, thm_Z3p, thm_CVCp]),
    (* NRA: product of nonneg *)
    (``(x:real) >= 0 /\ (y:real) >= 0 ==> x * y >= 0``,
      [thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (* NRA: square nonneg *)
    (``(x:real) * x >= 0``, [thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (* Bounded real polynomials of odd and even degree. *)
    (``2 < (x:real) /\ x <= 3 ==>
       0 < -(x pow 7) / 3 + 2 * x pow 6 - 8 * x pow 5 / 3 -
       x pow 2 + 6 * x - 8``, [thm_Z3p_v4]),
    (``3/2 <= (x:real) /\ x < 5/2 ==> x pow 8 < 390625/256``,
      [thm_Z3p_v4]),
    (* NRA: strict SOS polynomial, REAL_SOS/CSDP fallback in checked replay *)
    (``0r < 1r + 2r * (x:real) * x * x * x +
              2r * x * x * x * y - x * x * y * y +
              5r * y * y * y * y``,
      [(* thm_Z3p_v4: checked replay needs CSDP for this SOS proof. *)]),

    (* steps about products and integer division that the linear
       procedures do not prove *)
    (``(m - n) * (p:num) = m * p - n * p``, [thm_Z3p_v4, thm_CVCp]),
    (``0 < n ==> !k. (k * n) MOD n = 0``, [z3_checked_mod, thm_CVCp]),
    (``0 < (a:int) /\ 0 < b /\ 0 < c /\ 0 <= i /\ 0 <= j /\ 0 <= k ==>
       0 <= i / a + j / b + k / c /\
       i / a + j / b + k / c <= i + j + k``,
      [z3_checked_division, thm_CVCp]),
    (* Exercise the direct Euclidean-division certificate too. *)
    (``0 < (a:int) /\ 0 < b /\ 0 < c /\ 0 <= i /\ 0 <= j /\ 0 <= k ==>
       0 <= ediv i a + ediv j b + ediv k c /\
       ediv i a + ediv j b + ediv k c <= i + j + k``, [thm_Z3p_v4]),

    (* arithmetic inequalities: <, <=, >, >= *)

    (* num *)

    (``0n < 1n``, thm_all),
    (``1n < 0n``, sat_all),
    (``(x:num) < x``, sat_all),
    (``(x:num) < y ==> 42 * x < 42 * y``,
      thm_all_v4),

    (``0n <= 1n``, thm_all),
    (``1n <= 0n``, sat_all),
    (``(x:num) <= x``, thm_all_v4),
    (``(x:num) <= y ==> 42 * x <= 42 * y``, thm_all_v4),

    (``1n > 0n``, thm_all),
    (``0n > 1n``, sat_all),
    (``(x:num) > x``, sat_all),
    (``(x:num) > y ==> 42 * x > 42 * y``, thm_all_v4),

    (``1n >= 0n``, thm_all),
    (``0n >= 1n``, sat_all),
    (``(x:num) >= x``, thm_all_v4),
    (``(x:num) >= y ==> 42 * x >= 42 * y``, thm_all_v4),

    (``((x:num) < y) = (y > x)``, thm_all_v4),
    (``((x:num) <= y) = (y >= x)``, thm_all_v4),
    (``(x:num) < y /\ y <= z ==> x < z``, thm_all_v4),
    (``(x:num) <= y /\ y <= z ==> x <= z``, thm_all_v4),
    (``(x:num) > y /\ y >= z ==> x > z``, thm_all_v4),
    (``(x:num) >= y /\ y >= z ==> x >= z``, thm_all_v4),

    (``(x:num) >= 0``, thm_all_v4),
    (``0 < (x:num) /\ x <= 1 ==> (x = 1)``, thm_all_v4),

    (* int *)

    (``0i < 1i``, thm_all),
    (``1i < 0i``, sat_all),
    (``(x:int) < x``, sat_all),
    (``(x:int) < y ==> 42 * x < 42 * y``, thm_all),

    (``0i <= 1i``, thm_all),
    (``1i <= 0i``, sat_all),
    (``(x:int) <= x``, thm_all),
    (``(x:int) <= y ==> 42 * x <= 42 * y``, thm_all),

    (``1i > 0i``, thm_all),
    (``0i > 1i``, sat_all),
    (``(x:int) > x``, sat_all),
    (``(x:int) > y ==> 42 * x > 42 * y``, thm_all),

    (``1i >= 0i``, thm_all),
    (``0i >= 1i``, sat_all),
    (``(x:int) >= x``, thm_all),
    (``(x:int) >= y ==> 42 * x >= 42 * y``, thm_all),

    (``((x:int) < y) = (y > x)``, thm_all),
    (``((x:int) <= y) = (y >= x)``, thm_all),
    (``(x:int) < y /\ y <= z ==> x < z``, thm_all_v4),
    (``(x:int) <= y /\ y <= z ==> x <= z``, thm_all_v4),
    (``(x:int) > y /\ y >= z ==> x > z``, thm_all_v4),
    (``(x:int) >= y /\ y >= z ==> x >= z``, thm_all_v4),

    (``(x:int) >= 0``, [sat_YO, sat_Z3, sat_Z3p, sat_CVCp]),
    (``0 < (x:int) /\ x <= 1 ==> (x = 1)``, thm_all),

    (* real *)

    (``0r < 1r``, thm_all),
    (``1r < 0r``, sat_all),
    (``(x:real) < x``, sat_all),
    (``(x:real) < y ==> 42 * x < 42 * y``, thm_all),

    (``0r <= 1r``, thm_all),
    (``1r <= 0r``, sat_all),
    (``(x:real) <= x``, thm_all),
    (``(x:real) <= y ==> 42 * x <= 42 * y``, thm_all_v4),

    (``1r > 0r``, thm_all),
    (``0r > 1r``, sat_all),
    (``(x:real) > x``, sat_all),
    (``(x:real) > y ==> 42 * x > 42 * y``, thm_all),

    (``1r >= 0r``, thm_all),
    (``0r >= 1r``, sat_all),
    (``(x:real) >= x``, thm_all),
    (``(x:real) >= y ==> 42 * x >= 42 * y``, thm_all_v4),

    (``((x:real) < y) = (y > x)``, thm_all),
    (``((x:real) <= y) = (y >= x)``, thm_all),
    (``(x:real) < y /\ y <= z ==> x < z``, thm_all_v4),
    (``(x:real) <= y /\ y <= z ==> x <= z``, thm_all_v4),
    (``(x:real) > y /\ y >= z ==> x > z``, thm_all_v4),
    (``(x:real) >= y /\ y >= z ==> x >= z``, thm_all_v4),

    (``(x:real) >= 0``, sat_all),
    (``0 < (x:real) /\ x <= 1 ==> (x = 1)``, sat_all),

    (* conversions between numeric types *)

    (``(x:num) < 42 ==> &x < (42:int)``, thm_no_yices_v4),
    (``(x:num) < 42 ==> &x < (42:real)``,
      [thm_AUTO, thm_CVC, thm_Z3, thm_CVCp, thm_Z3p_v4]),
    (``(42:int) < x ==> (42:num) < Num x``,
      [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(x:int) < 42 ==> real_of_int x < (42:real)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:int) < -42 ==> real_of_int x < (-42:real)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (``(i:int) < 7 /\ x <= real_of_int i + 2 ==> x <= 8``, [thm_Z3p]),
    (``real_of_int (INT_FLOOR (x + y)) <= x + y``, [thm_Z3p]),
    (``(x:real) - y <= real_of_int (INT_CEILING (x - y))``, [thm_Z3p]),

    (``flr (42:real) = (42:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``flr (-42:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``flr (4/3:real) = (1:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``flr (-4/3:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``flr (0:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(x:real) < 0 ==> flr x = (0:num)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_Z3p_v4]),
    (``(x:real) <= 0 ==> flr x = (0:num)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_Z3p_v4]),

    (``clg (42:real) = (42:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``clg (-42:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``clg (4/3:real) = (2:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``clg (-4/3:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``clg (0:real) = (0:num)``, [thm_AUTO, thm_CVC, thm_Z3p, thm_CVCp]),
    (``(x:real) < 0 ==> clg x = (0:num)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_Z3p_v4]),
    (``(x:real) <= 0 ==> clg x = (0:num)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_Z3p_v4]),

    (``flrtoks (42:real) = (42:int)``, thm_no_yices),
    (``flrtoks (-42:real) = (-42:int)``, thm_no_yices),
    (``flrtoks (4/3:real) = (1:int)``, thm_no_yices_v4),
    (``flrtoks (-4/3:real) = (-2:int)``, thm_no_yices_v4),
    (``0 < (x:real) ==> ((flrtoks x): int) = &((flr x): num)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_CVCp, thm_Z3p_v4]),
    (``0 <= (x:real) ==> ((flrtoks x): int) = &((flr x): num)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_CVCp, thm_Z3p_v4]),

    (``clgtoks (42:real) = (42:int)``, thm_no_yices_v4),
    (``clgtoks (-42:real) = (-42:int)``, thm_no_yices_v4),
    (``clgtoks (4/3:real) = (2:int)``, thm_no_yices_v4),
    (``clgtoks (-4/3:real) = (-1:int)``, thm_no_yices_v4),
    (``0 < (x:real) ==> ((clgtoks x): int) = &((clg x): num)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_CVCp, thm_Z3p_v4]),
    (``0 <= (x:real) ==> ((clgtoks x): int) = &((clg x): num)``,
      [(*thm_AUTO,*) thm_CVC, thm_Z3, thm_CVCp, thm_Z3p_v4]),

    (* uninterpreted functions *)

    (``(x = y) ==> (f x = f y)``, thm_all),
    (``(x = y) ==> (f x y = f y x)``, thm_all),
    (``(f (f x) = x) /\ (f (f (f (f (f x)))) = x) ==> (f x = x)``, thm_all),
    (``(f x = f y) ==> (x = y)``, sat_all),

    (* Arrays mixed with a non-nullary UF require more than QF_AX. *)
    (``(array_uf_fun (array_uf_fun ((f:'a -> 'b) a)) = f a) /\
      (array_uf_fun (array_uf_fun (array_uf_fun
        (array_uf_fun (array_uf_fun (f a))))) = f a)
      ==> (array_uf_fun (f a) = f a)``,
      [thm_Z3, thm_Z3p_v4, thm_CVC, thm_CVCp]),
    (``(f:'a -> 'b) a = f a``, [thm_Z3, thm_Z3p_v4, thm_CVC, thm_CVCp]),

    (* A nonzero-arity declaration may consume or return an array sort. *)
    (``array_result_f (n:int) = array_result_g n /\
        (a:int) <= b /\ b <= c ==> a <= c``,
      [thm_Z3p, thm_CVCp_declaration_logic
        ("AUFDTLIA", "(Int) (Array Bool (Array Bool Option_Int))")]),
    (``array_argument (array_result_f (n:int)) =
        array_argument (array_result_g n) /\
        (a:int) <= b /\ b <= c ==> a <= c``,
      [thm_Z3p, thm_CVCp_declaration_logic
        ("AUFDTLIA", "((Array Bool (Array Bool Option_Int))) Int")]),
    (``array_result_f (n:int) p q = array_result_g n p q /\
        (a:int) <= b /\ b <= c ==> a <= c``,
      [thm_Z3p, thm_CVCp_declaration_logic
        ("QF_UFDTLIA", "(Int Bool Bool) Option_Int")]),

    (* arrays as function updates *)

    (``i <> j ==> ((i =+ e) (a :int -> int)) j = a j``,
      [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (* The SKOLEMIZE step of cvc5's proof needs the binder block that
       congruence keeps in provenance. *)
    (``i <> j ==>
        (j =+ f) ((i =+ e) (a :int -> int)) =
        (i =+ e) ((j =+ f) a)``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(!i. (a :int -> int) i = b i) ==> (a = b)``,
      [thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (* predicates *)

    (``P x ==> P x``, thm_all),
    (``P x ==> Q x``, sat_all),
    (``P x ==> P y``, sat_all),
    (``P x y ==> P x x``, sat_all),
    (``P x y ==> P y x``, sat_all),
    (``P x y ==> P y y``, sat_all),

    (* quantifiers *)

    (``!x. x = x``, thm_all),
    (* Yices 1.0.28 reports `unknown' for the next goal, while Z3 2.13
       (somewhat surprisingly, as SMT-LIB does not seem to require
       non-empty sorts) can prove it *)
    (``?x. x = x``, thm_no_yices_v4),
    (``(?y. !x. P x y) ==> (!x. ?y. P x y)``,
      [thm_AUTO, thm_YO, thm_Z3, thm_Z3p_v4, thm_CVCp]),
    (* CVC5 1.0.8 and Yices 1.0.28 report `unknown' for the next goal *)
    (``(!x. ?y. P x y) ==> (?y. !x. P x y)``,
      [(* sat_Z3, sat_Z3p: Z3 4.11 returns unknown on this polymorphic
          quantified satisfiability check. *)
       (*, sat_CVCp: cvc5 returns unknown *)]),
    (``(?x. P x) ==> !x. P x``, sat_all),
    (``?x. P x ==> !x. P x``, thm_all_v4),
    (``~(?x. P x ==> Q) <=> ~?x. ~P x \/ Q``, thm_no_yices_v4),
    (* D15: cvc5 skolems for a multi-binder negated goal must use the same
       whole-block choice terms in the CPC parser and checked replay. *)
    (``!x y:int. x <= (if x < y then y else x)``, [thm_Z3p, thm_CVCp]),
    (``!x y:int.
        x <= (if x < y then y else x) /\
        y <= (if x < y then y else x)``, [thm_Z3p, thm_CVCp]),

    (* let binders *)

    (``let x = y in let x = (x /\ z) in x <=> y /\ z``, thm_all),
    (``let x = u in let x = x in let y = v in x /\ y <=> u /\ v``, thm_all),
    (* A function-valued let binds a lambda. *)
    (``(let f = \x:int. x + 1 in f 2) = 3``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* lambda abstractions *)

    (* Equal predicates are equal sets. *)
    (``(!x. f x = g x) ==> ((\x:bool. f x) = (\x. g x))``,
      [thm_CVC, thm_Z3p, thm_CVCp]),

    (``(\x. x) = (\y. y)``, thm_all),
    (``(\x. \x. x) x x = (\y. \y. y) y x``, thm_all),
    (``(\x. x (\x. x)) = (\y. y (\x. x))``, thm_all),
    (``(\x. x (\x. x)) = (\y. y x)``, [sat_Z3p_v411, sat_CVCp]),
    (``x = (\x. x) ==>
        ((\x. x (\x. x)) = (\y. y x))``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``f x = (\x. f x) x``, thm_all),
    (``f x = (\y. f y) x``, thm_all),

    (* higher-order logic *)

    (``(H:(int -> int) -> bool) (\x. x + 1) /\ p ==>
        H (\y. y + 1)``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(\x:int. f (g x)) = (\y. f (g y))``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(\x:int. f x) = f``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(H:(bool -> int) -> bool) (smtlib_ho_rank2 x) ==>
        H (\p. smtlib_ho_rank2 x p)``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(H:(int -> int) -> bool) ($+ 1) ==> H (\x. 1 + x)``, [thm_CVCp]),
    (``(P (f x) ==> Q f) ==> P (f x) ==> Q f``, thm_all),
    (``(Q f ==> P (f x)) ==> Q f ==> P (f x)``, thm_all),

    (* tuples, FST, SND *)

    (``(x, y) = (x, z)``, sat_all),
    (``(x, y) = (z, y)``, sat_all),
    (``(x, y) = (y, x)``, sat_all),
    (``((x, y) = (y, x)) = (x = y)``, thm_all),
    (``((x, y, z) = (y, z, x)) <=> (x = y) /\ (y = z)``, thm_all),
    (``((x, y) = (u, v)) <=> (x = u) /\ (y = v)``, thm_all),

    (``y = FST (x, y)``, sat_all),
    (``x = FST (x, y)``, thm_all),
    (``(FST (x, y, z) = FST (u, v, w)) = (x = u)``, thm_all),
    (``(FST (x, y, z) = FST (u, v, w)) <=> (x = u) /\ (y = w)``, sat_all),

    (``y = SND (x, y)``, thm_all),
    (``x = SND (x, y)``, sat_all),
    (``(SND (x, y, z) = SND (u, v, w)) = (y = v)``, sat_all),
    (``(SND (x, y, z) = SND (u, v, w)) = (z = w)``, sat_all),
    (``(SND (x, y, z) = SND (u, v, w)) <=> (y = v) /\ (z = w)``, thm_all),

    (``(FST (x, y) = SND (x, y)) = (x = y)``, thm_all),
    (``(FST p = SND p) = (p = (SND p, FST p))``,
      [thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``((\p. FST p) (x, y) = (\p. SND p) (x, y)) = (x = y)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (* Symbolic list destruction must use native datatype selectors rather
       than an unconstrained unary HD symbol. *)
    (``l = [1; 2] ==> HD l = 1``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* words (i.e., bit vectors) *)

    (``x:word2 = x``, thm_all),
    (``x:word3 = x``, thm_all),
    (``x:word4 = x``, thm_all),
    (``x:word5 = x``, thm_all),
    (``x:word6 = x``, thm_all),
    (``x:word7 = x``, thm_all),
    (``!x y:word7. x + y = (x ?? y) + ((x && y) << 1)``,
      [thm_CVCp, thm_Z3p]),
    (* Both unsigned comparisons use the same sum and carry chain. *)
    (``!x y:bool[9]. (x + y <+ x) <=> (x + y <+ y)``, [thm_CVCp, thm_Z3p]),
    (``!x y z:word6. x <+ y ==> x + z <+ y + z \/ y + z <+ z``,
      [thm_CVCp, thm_Z3p]),
    (``x:word8 = x``, thm_all),
    (``x:word12 = x``, thm_all),
    (``x:word16 = x``, thm_all),
    (``x:word20 = x``, thm_all),
    (``x:word24 = x``, thm_all),
    (``x:word28 = x``, thm_all),
    (``x:word30 = x``, thm_all),
    (``x:word32 = x``, thm_all),
    (``x:word64 = x``, thm_all),

    (``x:word32 && x = x``, thm_all),
    (``x:word32 && y = y && x``, thm_all),
    (``(x:word32 && y) && z = x && (y && z)``, thm_all),
    (``x:word32 && 0w = 0w``, thm_all),
    (``x:word32 && 0w = x``, sat_all),

    (``x:word32 || x = x``, thm_all),
    (``x:word32 || y = y || x``, thm_all),
    (``(x:word32 || y) || z = x || (y || z)``, thm_all),
    (``x:word32 || 0w = 0w``, sat_all),
    (``x:word32 || 0w = x``, thm_all),

    (``x:word32 ?? x = 0w``, thm_all),
    (``x:word32 ?? y = y ?? x``, thm_all),
    (``(x:word32 ?? y) ?? z = x ?? (y ?? z)``, thm_all),
    (``x:word32 ?? 0w = 0w``, sat_all),
    (``x:word32 ?? 0w = x``, thm_all),

    (``~ ~ x:word32 = x``, thm_all),
    (``~ 0w = 0w:word32``, sat_all),

    (* Yices does not support bit-vector division *)

    (``x:word32 / 4w = x / 2w / 2w``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``x:word32 / 6w = x / 2w / 3w``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_Z3(*, thm_Z3p*)]),
    (``x:word8 / 6w = x / 2w / 3w``, [thm_Z3p]),
    (``x:word32 / x = 1w``, sat_all),
    (``x:word32 <> 0w ==> (x / x = 1w)``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``y:word8 <> 0w ==> (x / y = -x / -y)``, sat_all),
    (``y:word8 <> 0w ==> (x / y = -(-x / y))``, sat_all),
    (``y:word8 <> 0w ==> (x / y = -(x / -y))``, sat_all),
    (``x:word8 <> 0x80w /\ y <> 0w ==> (x / y = -x / -y)``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``x:word8 <> 0x80w /\ y <> 0w ==> (x / y = -(-x / y))``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``x:word8 <> 0x80w /\ y <> 0w ==> (x / y = -(x / -y))``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),

    (``x:word32 // 4w = x // 2w // 2w``,
      [thm_AUTO, thm_CVC, thm_CVCp, (*thm_YO,*) thm_Z3, thm_Z3p]),
    (``x:word32 // 6w = x // 2w // 3w``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``x:word32 // x = 1w``, sat_all),
    (``x:word32 <> 0w ==> (x // x = 1w)``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),

    (``y:word8 <> 0w ==> (x = x // y * y + word_mod x y)``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``y:word8 <> 0w ==> word_mod x y <+ y``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_Z3, thm_CVCp, thm_Z3p]),

    (``y:word8 <> 0w ==> (x = x / y * y + word_rem x y)``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),

    (``x:word8 < 0w /\ y < 0w  ==> (word_rem x y = -word_mod (-x) (-y))``,
      [(*thm_AUTO, thm_YO,*)thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``x:word8 < 0w /\ y >= 0w ==> (word_rem x y = -word_mod (-x) y)``,
      [thm_CVC, thm_CVCp (*thm_AUTO, thm_YO, thm_Z3, thm_Z3p*)]),
    (``x:word8 >= 0w /\ y < 0w ==> (word_rem x y = word_mod x (-y))``,
      [(*thm_AUTO, thm_YO,*) thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),
    (``x:word8 >= 0w /\ y >= 0w ==> (word_rem x y = word_mod x y)``,
      [thm_CVC, thm_CVCp, (*thm_AUTO, thm_YO,*) thm_Z3_v4(*, thm_Z3p_v4*)]),

    (``x:word8 < 0w /\ y < 0w  ==> (word_smod x y = -word_mod (-x) (-y))``,
      [(*thm_AUTO, thm_YO,*)thm_CVC, thm_CVCp, thm_Z3(*, thm_Z3p*)]),
    (``x:word8 < 0w /\ y >= 0w ==> (word_smod x y = -word_mod (-x) y + y)``,
      sat_no_yices),
    (``x:word8 >= 0w /\ y < 0w ==> (word_smod x y = word_mod x (-y) + y)``,
      [sat_CVC, (*sat_YO,*) sat_Z3_v4, sat_Z3p_v4, sat_CVCp]),
    (* word_smod x 0w is unspecified in HOL *)
    (``x:word8 >= 0w /\ y >= 0w ==> (word_smod x y = word_mod x y)``,
      [sat_CVC, sat_Z3_v4]),
    (``x:word8 >= 0w /\ y > 0w ==> (word_smod x y = word_mod x y)``,
      [thm_CVC, thm_CVCp, (*thm_AUTO, thm_YO,*) thm_Z3_v4(*, thm_Z3p_v4*)]),

    (``(x:word16) * y * 4w = (x * y) << 2``, [thm_CVCp]),
    (``(x:word16) // 32w = x >>> 5``, [thm_CVCp]),
    (``y:word5 <> 0w ==> x = x // y * y + word_mod x y``, [thm_CVCp]),
    (``word_mod (x:word6) x = 0w``, [thm_CVCp]),
    (``(x:13 word) // 1w = x``, [thm_CVCp]),
    (``word_mod (x:13 word) 1w = 0w``, [thm_CVCp]),
    (``(x:13 word) + x = x << 1``, [thm_CVCp]),
    (``(x:word6) <> INT_MINw /\ y <> 0w ==> x / y = -(-x / y)``,
      [thm_CVCp]),
    (``(x:word6) < 0w /\ y >= 0w ==> word_rem x y = -word_mod (-x) y``,
      [thm_CVCp]),
    (``(x:word6) >= 0w /\ y > 0w ==> word_smod x y = word_mod x y``,
      [thm_CVCp]),

    (* division by zero: HOL's values, not SMT-LIB's *)
    (``(w:word8) // 0w = 255w``, sat_no_yices),
    (``word_quot (w:word8) 0w <> 0w``, sat_no_yices),
    (``word_smod (w:word8) 0w = w``, sat_no_yices),
    (``(w:word8) // 0w = 0w``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``word_quot (w:word8) 0w = 0w``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(y = 0w) ==> ((x:word8) // y = 0w)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(y = 0w) ==> (word_quot (x:word8) y = 0w)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* constants that the translation states by other word operations *)
    (``(x:word8) <=+ saturate_add x y``, [thm_CVC, thm_Z3, thm_Z3p]),
    (``word_abs (word_abs x) = word_abs (x:word8)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``signed_saturate_add (x:word8) 0w = x``, [thm_CVC, thm_Z3, thm_CVCp]),
    (``(word_join (0w:word4) (x:word4) : (4+4) word) = w2w x``,
      [thm_CVC, thm_Z3]),
    (``word_sdiv (x:word8) 1w = x``, [thm_CVC, thm_Z3]),
    (* a numeral above the largest word, and a shift past the top bit *)
    (``(n2w 256 : word8) = 0w``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:word8) << 260 = 0w``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (``x:word32 << 0 = x``, thm_all),
    (``x:word32 << 31 = 0w``, sat_all),
    (``(x:word32 << 31 = 0w) \/ (x << 31 = 1w << 31)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_CVCp(*, thm_Z3p*)]),

    (* Yices does not support shifting by more than the word length *)

    (``x:word32 << 99 = 0w``, thm_no_yices),

    (* Yices does not support shifting by a non-constant *)

    (``x:word32 << n = x``, sat_no_yices),

    (``x:word32 <<~ 0w = x``, thm_all),
    (``x:word32 <<~ 31w = 0w``, sat_all),
    (``(x:word32 <<~ 31w = 0w) \/ (x <<~ 31w = 1w <<~ 31w)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_CVCp(*, thm_Z3p*)]),
    (``(x:word32 <<~ x) && 1w = 0w``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 <<~ y = y <<~ x``, sat_all),
    (``(x:word32 <<~ y) <<~ z = x <<~ (y <<~ z)``, sat_all),

    (``x:word32 >>> 0 = x``, thm_all),
    (``x:word32 >>> 31 = 0w``, sat_all),
    (``(x:word32 >>> 31 = 0w) \/ (x >>> 31 = 1w)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_CVCp(*, thm_Z3p*)]),

    (* Yices does not support right-shift by a (non-constant) bit-vector
       amount *)

    (``x:word32 >>>~ 0w = x``, thm_all),
    (``x:word32 >>>~ 31w = 0w``, sat_all),
    (``(x:word32 >>>~ 31w = 0w) \/ (x >>>~ 31w = 1w)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_CVCp(*, thm_Z3p*)]),
    (``(x:word32 >>>~ x) = 0w``, thm_no_yices),
    (``x:word32 >>>~ y = y >>>~ x``, sat_no_yices),
    (``(x:word32 >>>~ y) >>>~ z = x >>>~ (y >>>~ z)``, sat_no_yices),

    (* Yices does not support arithmetical shift-right *)

    (``x:word32 >> 0 = x``, thm_no_yices),
    (``x:word32 >> 31 = 0w``, sat_all),
    (``(x:word32 >> 31 = 0w) \/ (x >> 31 = 0xFFFFFFFFw)``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3(*, thm_Z3p*)]),

    (``x:word32 >>~ 0w = x``, thm_no_yices),
    (``x:word32 >>~ 31w = 0w``, sat_all),
    (``(x:word32 >>~ 31w = 0w) \/ (x >>~ 31w = 0xFFFFFFFFw)``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3(*, thm_Z3p*)]),
    (``(x:word32 >>~ x = 0w) \/ (x >>~ x = 0xFFFFFFFFw)``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_CVCp(*, thm_Z3p*)]),
    (``x:word32 >>~ y = y >>~ x``, sat_all),
    (``(x:word32 >>~ y) >>~ z = x >>~ (y >>~ z)``, sat_all),

    (* Checked bit-vector rewrites across signedness and widths. *)
    (``~((x:word8) <+ 0w)``, [thm_CVCp]),
    (``(x:word8) <=+ 255w``, [thm_CVCp]),
    (``(x:word8) <=+ y /\ y <=+ x ==> x = y``, [thm_CVCp]),
    (``(x:13 word) <=+ y /\ y <=+ x ==> x = y``, [thm_CVCp]),
    (``(0w:word8) <<~ x = 0w``, [thm_CVCp]),
    (``(0w:13 word) <<~ x = 0w``, [thm_CVCp]),
    (``(0w:word8) >>>~ x = 0w``, [thm_CVCp]),
    (``(0w:word8) >>~ x = 0w``, [thm_CVCp]),
    (``((x:word8) #<< 2) #>> 2 = x``, [thm_CVCp]),
    (``((x:13 word) #<< 4) #>> 4 = x``, [thm_CVCp]),
    (``(1 >< 0) ((3 >< 1) (x:word8) : 3 word) : 2 word = (2 >< 1) x``,
      [thm_CVCp]),
    (``(4 >< 0) ((8 >< 2) (x:13 word) : 7 word) : 5 word = (6 >< 2) x``,
      [thm_CVCp]),
    (``((7 >< 3) (x:word8) : 5 word) @@ ((2 >< 0) x : 3 word) = x``,
      [thm_CVCp]),
    (``((12 >< 5) (x:13 word) : word8) @@ ((4 >< 0) x : 5 word) = x``,
      [thm_CVCp]),
    (``(w2w (x:word8) : 13 word) <+ 256w``, [thm_CVCp]),
    (``(w2w (x:13 word) : 19 word) <+ 8192w``, [thm_CVCp]),
    (``~((x:word8) < x)``, [thm_CVCp]),
    (``(x:word8) ?? 255w = ~x``, [thm_CVCp]),
    (``(x:word8) <+ 1w <=> (x = 0w)``, [thm_CVCp]),
    (``(x:word8) <> 255w ==> x <+ x + 1w``, [thm_CVCp]),
    (``(x:word8) && 15w <=+ 15w``, [thm_CVCp]),
    (``(x:word8) <=+ x || y``, [thm_CVCp]),
    (``(x:word8) && y <=+ x``, [thm_CVCp]),
    (``(x:word8) <= y \/ y <= x``, [thm_CVCp]),
    (``(x:word32) && 1w = 0w \/ x && 1w = 1w``, [thm_CVCp]),
    (``(x:13 word) && 1w = 0w \/ x && 1w = 1w``, [thm_CVCp]),
    (``(x:word8) >+ y ==> ~(x = y)``, [thm_CVCp]),
    (``(x:word8) >=+ y \/ y >+ x``, [thm_CVCp]),
    (``(x:word8) >= y \/ y > x``, [thm_CVCp]),
    (``(x:word8) > y ==> ~(x <= y)``, [thm_CVCp]),
    (``(x:word16) <=+ y ==> ~(y <+ x)``, [thm_CVCp]),
    (``(x:word16) <= y /\ y <= z ==> x <= z``, [thm_CVCp]),
    (``(sw2sw (sw2sw (w:word8) : word8) : word8) =
       if dimindex(:8) < dimindex(:8) /\ dimindex(:8) < dimindex(:8)
       then sw2sw (w2w w : word8) else sw2sw w``, [thm_CVCp]),
    (``(sw2sw (sw2sw (w:13 word) : 13 word) : 13 word) =
       if dimindex(:13) < dimindex(:13) /\ dimindex(:13) < dimindex(:13)
       then sw2sw (w2w w : 13 word) else sw2sw w``, [thm_CVCp]),

    (* Yices does not support bit-vector rotation *)

    (``x:word32 #<< 0 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<< 32 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<< 64 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<< 1 <> x``, sat_all),

    (``x:word32 #<<~ 0w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<<~ 32w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<<~ 64w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #<<~ 1w = x``, sat_all),

    (``x:word32 #>> 0 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>> 32 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>> 64 = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>> 1 <> x``, sat_all),

    (``x:word32 #>>~ 0w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>>~ 32w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>>~ 64w = x``,
      [thm_AUTO, thm_CVC, (*thm_YO,*) thm_Z3, thm_Z3p, thm_CVCp]),
    (``x:word32 #>>~ 1w = x``, sat_all),

    (``1w:word2 @@ 1w:word2 = 5w:word4``, thm_all),
    (``((x @@ y):word32 = y @@ x) = (x:word16 = y)``,
      thm_all),

    (``(31 >< 0) x:word32 = x``, thm_all),
    (``(1 >< 0) (0w:word32) = 0w:word2``, thm_all),
    (``(32 >< 0) (x:word32) :bool[33] = w2w x``,
      [thm_AUTO, (*thm_CVC,*) thm_YO(*, thm_Z3, thm_Z3p*)]),
    (``(0 >< 1) (x:word32) = 0w:word32``,
      [thm_AUTO, (*thm_CVC,*) thm_YO(*, thm_Z3, thm_Z3p*)]),

    (``(x:word2 = y) <=> (x ' 0 = y ' 0) /\ (x ' 1 = y ' 1)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_CVCp(*, thm_Z3p*)]),

    (``0w:word32 = w2w (0w:word16)``, thm_all),
    (``0w:word32 = w2w (0w:word32)``, thm_all),
    (``0w:word32 = w2w (0w:word64)``, thm_all),
    (``x:word32 = w2w x``, thm_all),

    (``0w:word32 = sw2sw (0w:word16)``, thm_all),
    (``0w:word32 = sw2sw (0w:word32)``, thm_all),
    (``0w:word32 = sw2sw (0w:word64)``, thm_all),
    (``x:word32 = sw2sw x``, thm_all),

    (``(x:word32) + x = x``, sat_all),
    (``(x:word32) + y = y + x``, thm_all),
    (``((x:word32) + y) + z = x + (y + z)``, thm_all),
    (``(x:word32) + 0w = 0w``, sat_all),
    (``(x:word32) + 0w = x``, thm_all),

    (``(x:word32) - x = x``, sat_all),
    (``(x:word32) - x = 0w``, thm_all),
    (``(x:word32) - y = y - x``, sat_all),
    (``((x:word32) - y) - z = x - (y - z)``, sat_all),
    (``(x:word64) - (y + z) = (x - y) - z``, thm_all),
    (``(x:word32) - 0w = 0w``, sat_all),
    (``(x:word32) - 0w = x``, thm_all),

    (``(x:word32) * x = x``, sat_all),
    (``(x:word32) * y = y * x``, thm_all),
    (``((x:word32) * y) * z = x * (y * z)``, thm_all),
    (``(x:word32) * 0w = 0w``, thm_all),
    (``(x:word32) * 0w = x``, sat_all),
    (``(x:word32) * 1w = x``, thm_all),

    (``- (x:word32) = x``, sat_all),
    (``- 0w = 0w:word32``, thm_all),
    (``- - (x:word32) = x``, thm_all),

    (``0w < 1w:word32``, thm_all),
    (``~ 0w < 0w:word32``, thm_all),

    (``0w <= 1w:word32``, thm_all),
    (``x <= y:word32 <=> x < y \/ (x = y)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``~ 0w <= 0w:word32``, thm_all),

    (``1w > 0w:word32``, thm_all),
    (``0w > ~ 0w:word32``, thm_all),

    (``1w >= 0w:word32``, thm_all),
    (``x >= y:word32 <=> x > y \/ (x = y)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``0w >= ~ 0w:word32``, thm_all),

    (``0w <+ 1w:word32``, thm_all),
    (``0w <+ ~ 0w:word32``, thm_all),

    (``0w <=+ 1w:word32``, thm_all),
    (``x <=+ y:word32 <=> x <+ y \/ (x = y)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``0w <=+ ~ 0w:word32``, thm_all),

    (``1w >+ 0w:word32``, thm_all),
    (``~ 0w >+ 0w:word32``, thm_all),

    (``1w >=+ 0w:word32``, thm_all),
    (``x >=+ y:word32 <=> x >+ y \/ (x = y)``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),
    (``~ 0w >=+ 0w:word32``, thm_all),

    (* The interpreted question translates Int/bit-vector conversions. *)
    (``w2i (x:word8) = -1 ==> x = 255w``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``i2w (i:int) = (x:word8) ==> &w2n x = i % 256``,
      [thm_Z3, thm_CVC, thm_Z3p, thm_CVCp]),
    (``w2i (x:word32) = -1 ==> x = 0xFFFFFFFFw``, [thm_Z3p, thm_CVCp]),
    (``i2w i = (x:word16) ==> &w2n x = i % 65536``, [thm_Z3p, thm_CVCp]),
    (``(x:word8) = i2w i ==> &w2n x = i % 256``, [thm_Z3p, thm_CVCp]),
    (``w2i (x:word8) = 5 ==> x = 6w``, [sat_Z3, sat_CVC]),

    (* Entangled naturals retain their arithmetic and coercion laws.
       Check CVC replay explicitly: this goal once failed to replay. *)
    (``w2i (w:256 word) = &w2n w ==> Num (w2i w) = w2n w``,
      [thm_CVC, thm_Z3, thm_Z3p,
       thm_CVCp]),
    (``x = n2w (w2n (x:256 word)) ==> w2n x MOD 32 <= w2n x``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:256 word) &&
         0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFE0w =
       word_lsl (word_lsr x 5) 5``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* A word atom must not stop the num-to-int transfer when the naturals it
       guards never meet the word theory: `DIV` is only in the SMT-LIB
       fragment once `x` has been transferred to an integer. *)
    (``((w:word8) && v = v && w) /\ ((x:num) DIV 2 <= x)``,
      [thm_CVC, thm_CVCp, thm_Z3, thm_Z3p]),

    (* from Magnus Myreen *)
    (``!(a:word32) b.
     (((word_msb (a - b) <=>
        (word_msb a <=/=> word_msb b) /\
        (word_msb a <=/=> word_msb (a - b))) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb b <=/=> word_msb a) /\
        (word_msb a <=/=> word_msb (a - b))) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb a <=/=> word_msb b) /\
        (word_msb (a - b) <=/=> word_msb a)) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb b <=/=> word_msb a) /\
        (word_msb (a - b) <=/=> word_msb a)) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb a <=/=> word_msb (a - b)) /\
        (word_msb a <=/=> word_msb b)) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb a <=/=> word_msb (a - b)) /\
        (word_msb b <=/=> word_msb a)) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb (a - b) <=/=> word_msb a) /\
        (word_msb a <=/=> word_msb b)) <=> b <= a) /\
      ((word_msb (a - b) <=>
        (word_msb (a - b) <=/=> word_msb a) /\
        (word_msb b <=/=> word_msb a)) <=> b <= a) /\
      (((word_msb a <=/=> word_msb b) /\
        (word_msb a <=/=> word_msb (a - b)) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb b <=/=> word_msb a) /\
        (word_msb a <=/=> word_msb (a - b)) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb a <=/=> word_msb b) /\
        (word_msb (a - b) <=/=> word_msb a) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb b <=/=> word_msb a) /\
        (word_msb (a - b) <=/=> word_msb a) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb a <=/=> word_msb (a - b)) /\
        (word_msb a <=/=> word_msb b) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb a <=/=> word_msb (a - b)) /\
        (word_msb b <=/=> word_msb a) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb (a - b) <=/=> word_msb a) /\
        (word_msb a <=/=> word_msb b) <=> word_msb (a - b)) <=>
       b <= a) /\
      (((word_msb (a - b) <=/=> word_msb a) /\
        (word_msb b <=/=> word_msb a) <=> word_msb (a - b)) <=>
       b <= a)) /\ (a >= b <=> b <= a) /\ (a > b <=> b < a) /\
     (~(a <=+ b) <=> b <+ a) /\ (~(a <+ b) <=> b <=+ a) /\
     (a <+ b \/ (a = b) <=> a <=+ b) /\ (~(a < b) <=> b <= a) /\
     (~(a <= b) <=> b < a) /\ (a < b \/ (a = b) <=> a <= b) /\
     ((a = b) \/ a < b <=> a <= b) /\ (a <+ b \/ (a = b) <=> a <=+ b) /\
     ((a = b) \/ a <+ b <=> a <=+ b) /\
     (b <=+ a /\ a <> b <=> b <+ a) /\ (a <> b /\ b <=+ a <=> b <+ a) /\
     (b <= a /\ a <> b <=> b < a) /\ (a <> b /\ b <= a <=> b < a) /\
     (((v:word32) - w = 0w) <=> (v = w)) /\ (w - 0w = w)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_YO, thm_Z3, thm_Z3p]),

    (* from Yogesh Mahajan *)
    (``!(w: 18 word). (sw2sw w): 32 word = w2w ((16 >< 0) w: 17 word) +
     0xfffe0000w + ((0 >< 0) (~(17 >< 17) w: bool[unit]) << 17): 32 word``,
      [thm_AUTO, thm_CVC, thm_YO, thm_Z3, thm_Z3p, thm_CVCp]),

    (* The Yices translation currently rejects polymorphic-width bit
       vectors; the SMT-LIB translation treats their type -- and
       operations on them -- as uninterpreted. *)

    (``x <=+ x``, [thm_AUTO(*, thm_CVC, thm_YO, thm_Z3, thm_Z3p*)]),

    (* Constructor spines remain visible to datatype selectors. *)
    (``~(TL (x:num list) = x /\ (x = h::t))``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* data types: constructors *)

    (``foo <> bar``, [thm_AUTO, thm_CVCp, thm_YO, thm_Z3p, thm_Z3p_v4]),
    (``foo <> baz``, [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``bar <> baz``, [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``[] <> x::xs``, [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``NONE <> SOME (x:'a)``, [thm_AUTO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``h::l <> l``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``dtConsF t f <> f``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``xs <> x::xs``, [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (* cvc5 proves these with its sequence rewrites *)
    (``isPREFIX (x:'a list) x``, [thm_CVCp]),
    (``!x:int list. isPREFIX x x``, [thm_CVCp]),
    (``isPREFIX (x:'a list) y /\ LENGTH x = LENGTH y ==> x = y``,
      [thm_CVCp]),
    (``(x::xs = y::ys) <=> (x = y) /\ (xs = ys)``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4]),
    (``(SOME x = SOME y) <=> (x = y)``, [thm_AUTO, thm_Z3p, thm_CVCp]),
    (* Z3 rewrites an equation between one-field constructor applications
       to a unary conjunction in its proof. *)
    (``SOME (0 + x:int) = SOME x``, [thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (* data types: case constants *)

    (``dt1_CASE foo f b z = f``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``dt1_CASE bar f b z = b``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``dt1_CASE baz f b z = z``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``dt1_CASE x c c c = c``,
      [(*thm_AUTO,*) thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``!d. flc (flc d) = d``, [thm_flc_Z3p, thm_flc_CVCp]),
    (``list_CASE [] n c = n``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``list_CASE (x::xs) n c = c x xs``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``option_CASE (SOME x) n s = s x``,
      [thm_AUTO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``option_CASE NONE n s = n``, [thm_AUTO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (* Z3 4.14.x array+datatype compatibility coverage.  The SAT siblings
       ensure the version policy cannot accidentally collapse these queries
       into an always-UNSAT result. *)
    (``list_CASE [] (n:bool) c = c x xs``, [sat_Z3, sat_Z3p]),
    (``list_CASE (x::xs) (n:bool) c = n``, [sat_Z3, sat_Z3p]),
    (``option_CASE (SOME x) (n:bool) s = n``, [sat_Z3, sat_Z3p]),
    (``option_CASE NONE (n:bool) s = s x``, [sat_Z3, sat_Z3p]),
    (``option_CASE ov (n:bool) s = n ==>
       ov = NONE \/ ?x. ov = SOME x``, [thm_Z3, thm_Z3p, thm_CVCp]),

    (* constants on options, sums, pairs, lists and characters that the
       translation states by case analysis and by other operations *)

    (``IS_SOME (x:int option) ==> x <> NONE``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``!(a:int,b:int). a + b = b + a``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``ISL (x : int + int) \/ ISR x``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``NULL (l:int list) <=> (l = [])``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``isDigit c ==> 48 <= ORD c /\ ORD c < 58``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``#"a" <> #"b"``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (``!x::(\y:int. y > 0). x > 0``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* a defined constant stays connected to its partial applications *)
    (``OPTION_MAP (f:int->int) = g ==> OPTION_MAP f x = g x``,
      [thm_CVC, thm_Z3]),

    (* a set operator under an equation *)
    (``s UNION t = u /\ (x:int) IN s ==> x IN u``, [thm_CVC, thm_Z3, thm_Z3p]),

    (* a quantifier applied to a predicate that is no abstraction *)
    (``$! (P:int->bool) ==> P 0``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* string case mapping and search by a regular expression are cvc5
       operators; equivalence of regular expressions is SMT-LIB equality *)
    (``smtstring$smtstr_to_upper (smtstring$SmtStr [97]) =
       smtstring$SmtStr [65]``, [thm_CVC, thm_CVCp]),
    (``smtstring$smtstr_indexof_re (smtstring$SmtStr [97; 98])
         (smtstring$reglan_to_re (smtstring$SmtStr [98])) 0 = 1``,
      [thm_CVC]),
    (``smtstring$reglan_equiv r s /\ smtstring$smt_in_re x r ==>
       smtstring$smt_in_re x s``, [thm_Z3]),

    (* a regular expression is a datatype in HOL and a language for a
       solver: an oracle question may not let anything else look at one *)
    (``smtstring$reglan_equiv r s ==>
       ((f:smtstring$reglan -> int) r = f s)``, [no_CVC, no_Z3]),
    (``smtstring$reglan_equiv r s ==> (SOME r = SOME s)``, [no_CVC, no_Z3]),
    (``smtstring$reglan_equiv r s ==> ([r] = [s])``, [no_CVC, no_Z3]),
    (``smtstring$reglan_equiv r s ==> ({r} = {s})``, [no_CVC, no_Z3]),
    (``smtstring$reglan_equiv r s /\ P r ==> P s``, [no_CVC, no_Z3]),
    (``smtstring$reglan_equiv r s /\ r IN P ==> s IN P``, [no_CVC, no_Z3]),
    (``(f:smtstring$reglan -> int) (smtstring$reglan_union r r) = f r``,
      [no_CVC, no_Z3]),
    (``?!r. smtstring$reglan_equiv r smtstring$reglan_none``,
      [no_CVC, no_Z3]),
    (``!r. smtstring$smt_in_re x r ==>
           smtstring$smt_in_re x (smtstring$reglan_union r r)``, [thm_Z3]),
    (``((f:smtstring$reglan -> int) r = 1) ==> f r <> 2``,
      [thm_Z3p, thm_CVCp]),

    (* one HOL type of sets or functions gets one sort *)
    (``!(a:int,b:int). b = b``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(g:int->int->bool) = (\a:int. UNIV:int->bool) ==> 5 IN g 0``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(g:int->int->bool) = (\a:int. {}) ==> 5 NOTIN g 0``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(p:(int->bool)#int) = (UNIV, 3) ==> SND p IN FST p``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(l:(int->bool) list) = [{1}; UNIV] ==> 1 IN HD l``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(g:int->int->bool) = (\a. IMAGE (\y. y + a) {0}) ==> 5 IN g 5``,
      [thm_CVC, thm_Z3]),
    (``(u:(int->int->bool)->bool) (\a b. T) /\ s = (UNIV:int->bool) ==> u
      (\a b. T) /\ 3 IN s``,
      [thm_CVC, thm_Z3, thm_CVCp]),

    (* facts about finite sets *)
    (``FINITE {x:int}``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``FINITE (s:int->bool) ==> FINITE (x INSERT s) /\ FINITE (IMAGE f s) /\
      FINITE (s DIFF t)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``FINITE (t:int->bool) /\ s SUBSET t ==> FINITE s``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``FINITE (s:int set) /\ FINITE t ==> FINITE (s UNION t)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* unique existence of a predicate that is no abstraction *)
    (``$?! (P:int->bool) ==> ?x. P x``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``$?! (\x:int. x = 0)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* constants stated by case analysis, lambdas and other constants *)
    (``SUM_REL (\x y. x < y) (\x y. x < y) (INL (x:int) : int + int) (INL y
      : int + int) ==> x < y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``SUM_FIN s t (INL (x:int) : int + int) ==> x IN s``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``sum_case (\a:int. a) (\b:int. b) (INL x) = x``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``measure (f:int->num) x y /\ (f y = 0) ==> F``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:int) IN REST s ==> x IN s``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``SET_REL (\x y. F) (s:int set) (t:int set) ==> s = {}``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``p IN common_prefixes {l:int list} ==> p <<= l``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(DEST_STRING s = NONE) ==> (s = "")``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``TOCHAR [c] = c:char``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(char_compare a b = EQUAL) ==> (a = b)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``STR c = [c:char]``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``SWAP (p:int # int) = (SND p, FST p)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``SUB (s,n) = EL n (s:string)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``n < LENGTH (xs:int list) ==> oEL n xs = SOME (EL n xs)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:string) = y /\ STRLEN x = 1 ==> SOME x = SOME y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``STRCAT s "b" = "ab" ==> P s = P "a"``, [thm_CVC, thm_Z3, thm_Z3p]),
    (``SOME (s UNION {}) = SOME (s:int set)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``s UNION {} IN P ==> (s:int set) IN P``,
      [thm_CVC, thm_Z3, z3_checked_set_implication, thm_CVCp]),
    (``COMPL (COMPL s) = (s:int set)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(P:(int->bool)->bool) partitions s ==> ?R. P = partition R s``,
      [thm_Z3]),
    (``OPTION_APPLY NONE (x:int option) = (NONE:int option)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``OPTION_IGNORE_BIND (NONE:int option) y = (NONE:int option)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(list_CASE (s:string) 0 (\c r. 1) = 0n) ==> (s = "")``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* word operations with bounds and amounts that are variables *)
    (``(n -- 0) (x:word8) <=+ x``, [thm_CVC, thm_Z3, thm_Z3p]),
    (``(7 '' n) (x:word8) <=+ x``, [thm_CVC, thm_Z3]),
    (``7 <= h ==> ((h --- 0) (x:word8) = x)``, [thm_CVC, thm_Z3]),
    (``7 <= h ==> (((h >< 0) (x:word8)) : word8 = x)``, [thm_CVC, thm_Z3]),
    (``8 <= n ==> ((x:word8) << n = 0w)``, [thm_CVC, thm_Z3]),
    (``8 <= n ==> ((x:word8) >>> n = 0w)``, [thm_CVC, thm_Z3]),
    (``8 <= n ==> ((x:word8) >> n = if word_msb x then UINT_MAXw else 0w)``,
      [thm_CVC, thm_Z3]),
    (``(x:word8) #>> (8 * n) = x``, [thm_CVC, thm_Z3]),
    (``word_modify (\i b. ~b) (x:word4) = ~x``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``f = word_abs ==> f (0w:word8) = 0w``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``f = word_reverse ==> f (0w:word8) = 0w``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(word_reduce (\a b. a <> b) (x:word8) = 1w) ==> x <> 0w``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``reduce_nand (0w:word8) = 1w``, [thm_CVC, thm_Z3, thm_Z3p]),

    (* a value of type num that data holds is arithmetic as any other *)
    (``((if b then 7 else 0n) = 0) ==> ~b``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(SOME 1n = SOME x) ==> (x = 1)``, [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``([1n;2] = [x;y]) ==> x <> y``, [thm_CVC, thm_Z3]),
    (``((1n,2n) = p) ==> (FST p <> SND p)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(SOME (x:num) = SOME y) ==> (x = y)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(SOME (n+1) = SOME (2:num)) ==> (n = 1)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(g:num option->bool) (SOME (n+1)) ==> g (SOME (1+n))``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(MAP SUC [1;2] = [x;y]) ==> (y = 3)``, [thm_Z3]),
    (``MAP (ABS_DIFF 3) [1;5] = [2;2]``, [thm_Z3]),
    (``(ABS_DIFF 3 = g) ==> (ABS_DIFF 3 x = g x)``,
      [thm_CVC, thm_Z3, thm_Z3p]),

    (* the largest word, which the interpreted question states *)
    (``(x:word8) <> UINT_MAXw ==> x <+ x + 1w``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(x:word16) <> UINT_MAXw ==> x <+ x + 1w``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(x:word32) <> UINT_MAXw ==> x <+ x + 1w``,
      [thm_CVC, thm_Z3, thm_Z3p]),

    (* an equation with a lambda that binds a num holds pointwise *)
    (``(f = (\n:num. n + 1)) ==> (f 1 = 2)``, [thm_CVC, thm_Z3]),
    (``(f = (\n:num. n * 2)) ==> (f 3 = 6)``, [thm_CVC, thm_Z3]),
    (``MAP ($+ (1n)) [1;5] = [2;x] ==> x = 6``, [thm_Z3]),
    (``(f = ABS_DIFF) ==> (f 2 5 = 3)``, [thm_CVC, thm_Z3]),

    (* a list, string or bag literal is read as written *)
    (``[1;2] ++ (x:int list) ++ [3] = [1;2] ++ y ++ [3] ==> (x = y)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``[[T;F];[F]] ++ (x:bool list list) = [[T;F];[F]] ++ y ==>
      (x = y)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(f:int list -> int) [1;2;3] = 0 /\ (x = [1;2;3]) ==>
      (f x = 0)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``ALL_DISTINCT [1;2;3:int]``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``STRCAT "ab" x = STRCAT "a" (STRCAT "b" x)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``STRLEN (STRCAT "ab" x) = 2 + STRLEN x``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``x = #"a" ==> x <> #"b"``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``BAG_UNION b {|x:int|} = BAG_UNION c {|x|} ==> (b x = c x)``,
      [thm_CVC, thm_Z3, thm_CVCp]),

    (``BAG_UNION {|1;2|} (b:int bag) = BAG_UNION {|1;2|} c ==> b = c``,
      [thm_CVC, thm_Z3]),

    (* Carrier images preserve congruence of applications. *)
    (``(f:num->string) x = "a" /\ (f y = "b") ==> x <> y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``STRCAT ((f:num->string) x) "b" = "ab" /\ (x = y) ==> (f y = "a")``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``float_is_zero ((f:num->(8,24) float) x) /\ (x = y) ==>
       float_is_zero (f y)``, [thm_CVC, thm_Z3]),

    (* Sequence operations on HOL lists of strings keep their element sort. *)
    (``(l:string list) = ["a"] ++ m ==> HD l = "a"``,
      [thm_CVC, thm_Z3, thm_CVCp]),
    (``MEM (x:string) (l ++ m) <=> MEM x l \/ MEM x m``, [thm_CVC, thm_Z3]),

    (* strings and characters as data are told apart *)
    (``(x:string list) = ["a"] /\ (x = ["b"]) ==> F``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(f:num->string list) x = ["a"] /\ (f y = ["b"]) ==> x <> y``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``(f:num->string option) x = SOME "a" /\ (f y = SOME "b") ==>
       x <> y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(f:'a->string # num) x = ("a",1) /\ (f y = ("b",1)) ==> x <> y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(f:num->char list) x = [#"a"] /\ (f y = [#"b"]) ==> x <> y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:char option) = SOME #"a" /\ (x = SOME #"b") ==> F``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``MEM (x:string) ["a"; "b"] /\ x <> "a" ==> (x = "b")``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* a solver that lacks an operator leaves it uninterpreted *)
    (``(s = t) /\ (g (smtstring$smtstr_to_lower s) = (1:int)) ==> (g
      (smtstring$smtstr_to_lower t) = 1)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(s = t) /\ (g (smtstring$smtstr_to_upper s) = (1:int)) ==> (g
      (smtstring$smtstr_to_upper t) = 1)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(s = t) /\ (smtstring$smtstr_indexof_re s re 0 = i) /\
      (smtstring$smtstr_indexof_re t re 0 = j) ==> (i = j)``,
      [thm_CVC, thm_Z3, thm_Z3p]),
    (``float_is_zero (x:(10,5) float) /\ (P:'a->bool) y ==> ~float_is_nan
      x``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* case branches that do not depend on the constructor's argument *)
    (``option_CASE (x:int option) T (\a. T)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* ALL_DISTINCT over a non-literal list is an ordinary predicate
       application, not an n-ary distinct *)

    (``ALL_DISTINCT (s:string) /\ (STRLEN s = 2) ==> STRLEN s > 1``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),

    (* data types: theory sorts that only occur in constructor fields *)

    (``((x:int option) = y) ==> (y = x)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``((x:real option) = y) ==> (y = x)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``((x:word8 option) = y) ==> (y = x)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``((x:smtstr option) = y) ==> (y = x)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),
    (``((x:(int -> bool) option) = y) ==> (y = x)``,
      [thm_Z3, thm_Z3p, thm_CVC, thm_CVCp]),

    (* records: field selectors *)

    (``(x = y) <=> (x.employed = y.employed) /\ (x.age = y.age)``,
      [(*thm_AUTO,*) thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``x.employed = y.employed /\ x.age + 1 = y.age + 1 ==> x = y``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* predicates on sets, which the interpreted question states by
       membership.  cvc5 has no arrays indexed by sets. *)

    (``DISJOINT s t /\ (x:'a) IN s ==> x NOTIN t``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:'a) IN s ==> (f x : 'b) IN IMAGE f s``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``(x:'a) IN BIGINTER P /\ s IN P ==> x IN s``, [thm_Z3, thm_Z3p]),

    (* records: field updates *)

    (``(x with employed := e).employed = e``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),
    (``(x with age := a).employed = x.employed``,
      [thm_AUTO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (``x with <| employed := e; age := a |> =
     y with <| employed := e; age := a |>``,
      [thm_AUTO, thm_YO, thm_Z3p, thm_Z3p_v4, thm_CVCp]),

    (* records: literals *)

    (``(<| employed := e1; age := a1 |> = <| employed := e2; age := a2 |>)
     <=> (e1 = e2) /\ (a1 = a2)``, [thm_AUTO, thm_YO]),

    (* sets (as predicates -- every set expression must be applied to an
       argument!) *)

    (``x IN P <=> P x``, thm_all),

    (``x IN {x | P x} <=> P x``, thm_all),

    (``x NOTIN {}``, thm_all),
    (``x IN UNIV``, thm_all),

    (``x IN P UNION Q <=> P x \/ Q x``, thm_all),
    (``x IN P UNION {} <=> x IN P``, thm_all),
    (``x IN P UNION UNIV``, thm_all),
    (``x IN P UNION Q <=> x IN Q UNION P``, thm_all),
    (``x IN P UNION (Q UNION R) <=> x IN (P UNION Q) UNION R``, thm_all),

    (``x IN P INTER Q <=> P x /\ Q x``, thm_all),
    (``x NOTIN P INTER {}``, thm_all),
    (``x IN P INTER UNIV <=> x IN P``, thm_all),
    (``x IN P INTER Q <=> x IN Q INTER P``, thm_all),
    (``x IN P INTER (Q INTER R) <=> x IN (P INTER Q) INTER R``, thm_all),

    (* Native smtfp reaches the official FP surface.  These checked Z3 4.x
       rows cover every ground arithmetic class plus comparison, canonical
       NaN equality, conversion, and a Float16 symbolic atom.  The functional
       harness rejects every oracle tag, which also pins native_ieeeLib off. *)
    (``smtfp_add RNE
         (smtfp_bits 0w 3w 0w : (4,3) smtfp)
         (smtfp_bits 0w 3w 0w : (4,3) smtfp) =
       smtfp_bits 0w 4w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_sub RNE
         (smtfp_bits 0w 4w 0w : (4,3) smtfp)
         (smtfp_bits 0w 3w 0w : (4,3) smtfp) =
       smtfp_bits 0w 3w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_mul RNE
         (smtfp_bits 0w 4w 0w : (4,3) smtfp)
         (smtfp_bits 0w 4w 0w : (4,3) smtfp) =
       smtfp_bits 0w 5w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_div RNE
         (smtfp_bits 0w 4w 0w : (4,3) smtfp)
         (smtfp_bits 0w 4w 0w : (4,3) smtfp) =
       smtfp_bits 0w 3w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_sqrt RNE (smtfp_bits 0w 5w 0w : (4,3) smtfp) =
       smtfp_bits 0w 4w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_fma RNE
         (smtfp_bits 0w 3w 0w : (4,3) smtfp)
         (smtfp_bits 0w 3w 0w : (4,3) smtfp)
         (smtfp_bits 0w 3w 0w : (4,3) smtfp) =
       smtfp_bits 0w 4w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_rem
         (smtfp_bits 0w 5w 4w : (4,3) smtfp)
         (smtfp_bits 0w 4w 0w : (4,3) smtfp) =
       smtfp_bits 0w 3w 0w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_round_to_integral RTZ
         (smtfp_round_to_integral RNE (x : (4,3) smtfp)) =
       smtfp_round_to_integral RNE x``, [thm_Z3p_v4]),
    (``smtfp_is_zero (x : (4,3) smtfp) ==>
       smtfp_round_to_integral RTP x = x``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_round_to_integral RNA
         (smtfp_bits 1w 4w 4w : (4,3) smtfp) =
       smtfp_bits 1w 4w 8w``, [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_round_to_integral RNE
         (smtfp_bits 0w 14w 0w : (3,5) smtfp) = smtfp_pzero``, [thm_Z3p_v4]),
    (``smtfp_round_to_integral RNE
         (smtfp_bits 1w 14w 0w : (3,5) smtfp) = smtfp_nzero``, [thm_Z3p_v4]),
    (``smtfp_lt
         (smtfp_bits 0w 3w 0w : (4,3) smtfp)
         (smtfp_bits 0w 4w 0w : (4,3) smtfp)``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_bits 1w 7w 1w : (4,3) smtfp) = smtfp_nan``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_to_ubv RTZ
         (smtfp_bits 0w 4w 8w : (4,3) smtfp) : word4) = 3w``,
      [thm_Z3p_v4, thm_CVCp]),
    (* Comparison-only CPC proofs can omit the operands of private FP
       components and need not contain any classification predicates. *)
    (``smtfp_lt (x : (4,3) smtfp) y ==> ~smtfp_lt y x``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_lt (x : (4,3) smtfp) y /\ smtfp_lt y z ==> smtfp_lt x z``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_eq (x : (4,3) smtfp) y ==> ~smtfp_lt x y``, [thm_Z3p, thm_CVCp]),
    (``smtfp_is_nan (x : (10,5) smtfp) ==> ~smtfp_lt x y``, [thm_Z3p_v4]),
    (``smtfp_eq (x : (10,5) smtfp) x \/ smtfp_is_nan x``, [thm_Z3p_v4]),
    (``smtfp_min x x = (x : (4,3) smtfp)``, [thm_Z3p_v4]),
    (``smtfp_min x smtfp_ninf = (smtfp_ninf : (4,3) smtfp)``,
      [thm_Z3p_v4]),
    (* cvc5 gives this proof only with another decision heuristic. *)
    (``smtfp_lt (x : (10,5) smtfp) y /\ smtfp_lt y z ==> smtfp_lt x z``,
      [thm_CVCp_retry]),
    (* The binary32 comparison needs the large word-circuit path even
       though both FP operands are variables. *)
    (``smtfp_lt (x : (23,8) smtfp) y ==> ~smtfp_lt y x``, [thm_Z3p, thm_CVCp]),
    (``smtfp_max (x : (10,5) smtfp) x = x``, [thm_CVCp]),
    (``~smtfp_lt (smtfp_min x x) (x : (4,3) smtfp)``, [thm_CVCp]),
    (``smtfp_is_nan (x : (4,3) smtfp) /\ smtfp_is_nan y ==>
       smtfp_is_nan (smtfp_min x y)``, [thm_Z3p_v4]),
    (``!x : (4,3) smtfp. ~smtfp_lt x x``, [thm_Z3p_v4, thm_CVCp]),
    (``(!a. p (smtfp_mul RTZ (a : (23,8) smtfp) m)) =
       (!a. p (smtfp_mul RTZ (smtfp_neg (smtfp_neg a)) m))``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),
    (``p (smtfp_mul RTZ (x : (10,5) smtfp) m) ==>
       p (smtfp_mul RTZ (smtfp_neg (smtfp_neg x)) m)``,
      [thm_CVC, thm_Z3, thm_Z3p, thm_CVCp]),

    (* Tiny symbolic add/sub uses the checked Tier-3 circuit rung.  The add
       row exercises symbolic finite/exceptional dispatch against +0; the
       sub row covers symbolic exceptional dispatch. *)
    (``smtfp_add RTN (x : (1,2) smtfp) smtfp_pzero = x``, [thm_Z3p_v4]),
    (``smtfp_sub RNA (x : (1,2) smtfp) smtfp_nan = smtfp_nan``,
      [thm_Z3p_v4, thm_CVCp]),

    (* Symbolic multiplication through the word circuit: a special case of
       the dispatch and a law of the sign over every finite product. *)
    (``smtfp_is_nan (smtfp_mul m (x : (4,3) smtfp) smtfp_nan)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``~smtfp_is_negative (smtfp_mul RNE x (x : (4,3) smtfp))``, [thm_CVCp]),
    (* A bare equation between two applications of an operation. *)
    (``smtfp_mul RNE x y = smtfp_mul RNE y (x : (4,3) smtfp)``,
      [thm_Z3p_v4, thm_CVCp]),

    (``smtfp_div RNE smtfp_nan (x : (4,3) smtfp) = smtfp_nan``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_is_nan
         (smtfp_div RNE (smtfp_pzero : (4,3) smtfp) smtfp_pzero)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_is_zero (x : (10,5) smtfp) /\ smtfp_is_infinite y ==>
       smtfp_is_zero (smtfp_div RTN x y)``, [thm_Z3p_v4]),

    (``smtfp_is_nan (smtfp_sqrt RNE (smtfp_ninf : (4,3) smtfp))``,
      [thm_Z3p_v4, thm_CVCp]),
    (``smtfp_lt (x : (4,3) smtfp) smtfp_pzero ==>
       smtfp_is_nan (smtfp_sqrt RTZ x)``, [thm_Z3p_v4]),
    (``smtfp_is_zero (x : (4,3) smtfp) ==> smtfp_sqrt RNE x = x``,
      [thm_Z3p_v4]),

    (* A native binary_ieee comparison is rewritten through the proved
       transfer kit and then replays over the SMT FloatingPoint sort.  This
       is the evidence for the support record's checked-replay claim. *)
    (``float_less_than (x : (4,3) binary_ieee$float) y ==>
       ~float_less_than y x``, [thm_Z3p_v4, thm_CVCp]),

    (* Native symbolic rounding modes are translated to conditionals.
       Subtracting equal finite values may change the sign of zero. *)
    (``!m n x y : (3,3) binary_ieee$float.
         float_is_finite x /\ float_is_finite y /\ float_equal x y ==>
         float_equal (SND (float_sub m x y)) (SND (float_sub n x y))``,
      [thm_Z3p_v4, thm_CVCp]),

    (* Each proved expansion/transfer family reaches a checked
       solver verdict through the public native-float preprocessing path. *)
    (``float_is_finite (x : (4,3) binary_ieee$float) <=>
       ~float_is_nan x /\ ~float_is_infinite x``, [thm_Z3p_v4, thm_CVCp]),
    (``float_unordered (x : (4,3) binary_ieee$float) y <=>
       float_is_nan x \/ float_is_nan y``, [thm_Z3p_v4, thm_CVCp]),
    (``~float_is_signalling
         (canon (x : (4,3) binary_ieee$float))``, [thm_Z3p_v4, thm_CVCp]),
    (``float_is_integral (x : (4,3) binary_ieee$float) <=>
       ((~smtfp_is_nan (smtfp_intro x) /\
         ~smtfp_is_infinite (smtfp_intro x)) /\
        smtfp_round_to_integral RTZ (smtfp_intro x) = smtfp_intro x)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``~float_is_zero
         (float_round_to_integral roundTowardZero
           (x : (4,3) binary_ieee$float)) ==>
       smtfp_intro (float_round_to_integral roundTowardZero x) =
       smtfp_round_to_integral RTZ (smtfp_intro x)``, [thm_Z3p_v4]),
    (``float_is_finite (x : (4,3) binary_ieee$float) ==>
       float_to_real x = smtfp_to_real (smtfp_intro x)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(toneg <=> (r : real) < 0) ==>
       (smtfp_intro
          (float_round roundTowardZero toneg r) : (4,3) smtfp) =
       smtfp_from_real RTZ r``, [thm_Z3p_v4, thm_CVCp]),
    (``((roundTowardZero = roundTowardNegative) <=> (r : real) < 0) ==>
       (smtfp_intro (real_to_float roundTowardZero r) : (4,3) smtfp) =
       smtfp_from_real RTZ r``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_intro
          (float_round roundTowardZero T (3r / 2) :
            (3,5) binary_ieee$float)) =
       (smtfp_from_real RTZ (3r / 2) : (3,5) smtfp)``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_intro
          (float_round roundTowardZero F (-3r / 2) :
            (3,5) binary_ieee$float)) =
       (smtfp_from_real RTZ (-3r / 2) : (3,5) smtfp)``, [thm_Z3p_v4]),
    (``(smtfp_intro
          (real_to_float roundTowardNegative (3r / 2) :
            (3,5) binary_ieee$float)) =
       (smtfp_from_real RTN (3r / 2) : (3,5) smtfp)``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_intro
          (real_to_float roundTowardZero (-3r / 2) :
            (3,5) binary_ieee$float)) =
       (smtfp_from_real RTZ (-3r / 2) : (3,5) smtfp)``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_intro (float_min x y) : (4,3) smtfp) =
         smtfp_min (smtfp_intro x) (smtfp_intro y) /\
       smtfp_intro (float_max x y) =
         smtfp_max (smtfp_intro x) (smtfp_intro y) /\
       smtfp_intro (float_rem x y) =
         smtfp_rem (smtfp_intro x) (smtfp_intro y)``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_intro
          (float_from_ieee_bv (v : (1 + (3 + 4)) word)) : (4,3) smtfp) =
         smtfp_from_ieee_bv v /\
       float_pack_ieee_bv (canon (x : (4,3) binary_ieee$float)) =
         smtfp_pack_ieee_bv (smtfp_intro x)``, [thm_Z3p_v4, thm_CVCp]),
    (``(smtfp_to_fp RNE (x : (2,2) smtfp) : (4,3) smtfp) =
       smtfp_to_fp RTZ x``, [thm_CVCp]),
    (``(smtfp_from_ubv RNE (v : word2) : (4,3) smtfp) =
       smtfp_from_ubv RTZ v``, [thm_Z3p_v4]),
    (``smtfp_is_negative (smtfp_from_sbv RNE (v : word4) : (10,5) smtfp) <=>
       word_msb v``, [thm_CVCp]),
    (``smtfp_is_positive (smtfp_from_real RNE (1 / 3) : (4,3) smtfp)``,
      [thm_CVCp]),
    (``smtfp_is_negative (smtfp_from_sbv RNE (v : word1) : (4,3) smtfp) <=>
       word_msb v``, [thm_Z3p_v4]),
    (``smtfp_is_zero (smtfp_from_ubv RNE (v : word1) : (4,3) smtfp) <=>
       v = 0w``, [thm_Z3p_v4]),
    (``smtfp_is_negative (smtfp_from_real RNE (-1 / 500) : (4,3) smtfp) /\
       smtfp_is_zero (smtfp_from_real RNE (-1 / 500) : (4,3) smtfp)``,
      [thm_Z3p_v4]),
    (``smtfp_is_zero (smtfp_from_real RNE (smtfp_to_real
         (if T then smtfp_pzero else smtfp_pinf : (4,3) smtfp)) :
       (4,3) smtfp)``,
      [thm_Z3p_v4]),
    (let
       val guarded = ``smtfp_from_real RNE
         (if p then 0 else smtfp_to_real
           (smtfp_div RNE (x : (4,3) smtfp) y)) : (4,3) smtfp``
     in ``p ==> ~smtfp_lt (smtfp_abs ^guarded) ^guarded`` end,
     [thm_Z3p_v4]),
    (``((float_to_ubv RTZ (x : (4,3) binary_ieee$float) : word8) =
          smtfp_to_ubv RTZ (smtfp_intro x)) /\
       ((float_to_sbv RTZ x : word8) =
          smtfp_to_sbv RTZ (smtfp_intro x))``, [thm_Z3p_v4]),


    (* Native comparison plus arithmetic is first rewritten by the proved
       transfer kit, then answered by Z3 over the SMT FloatingPoint sort. *)
    (``float_less_than
         (SND (float_add roundTiesToEven
           (x:(4,3) binary_ieee$float) y)) z ==>
       ~float_less_equal z
         (SND (float_add roundTiesToEven x y))``, [thm_Z3_v4]),

    (* prove that `ediv` and `emod` match Boute's Euclidean definition, i.e.
       that they match SMT-LIB's `Ints` theory's definition of integer div and
       mod *)
    (``!m n. n <> 0 ==>
         let q = ediv m n
         and r = emod m n
         in
           (m = n * q + r /\ 0 <= r /\ r <= (ABS n) - 1)``,
      [(*thm_AUTO,*) thm_CVC, thm_CVCp, thm_Z3_v4, thm_Z3p_v4]),

    (* regression tests *)

    (* Z3 bv1-blast may visit fresh bits before their concat definition. *)
    (``(w:word8) <> 0w /\ ~word_bit 0 w ==> w >>> 1 <> 0w``,
      [thm_Z3p_v4, thm_CVCp]),
    (``(w:256 word) <> 0w /\ ~word_bit 0 w ==> w >>> 1 <> 0w``,
      [thm_Z3p_v4, thm_CVCp]),

    (* Z3 names the bits of a word only in a later mkbv rewrite. *)
    (``(x:word32) <=+ y /\ y <=+ x ==> x = y``, [thm_Z3p_v4]),
    (``(x:word16) <> 65535w ==> x <+ x + 1w``, [thm_Z3p_v4]),
    (* Z3 gives no definition of its Boolean names for the bits of a
       word. *)
    (``(x:13 word) <+ y /\ y <+ z ==> x <+ z``, [thm_Z3p_v4]),
    (``(x:word32) <= y \/ y <= x``, [thm_Z3p_v4]),
    (``((x:word16) && 1w = 0w) \/ (x && 1w = 1w)``, [thm_Z3p_v4]),

    (* Both sides of a word rewrite can be Boolean. *)
    (``(x:word8) >>> 7 = 1w <=> x < 0w``, [thm_Z3p_v4]),

    (``!(n:num) z y a.
         (3 * n + 1) * z <= y * a ==> 3 * (n * z) <= 2 * (y * a)``,
      [thm_AUTO, (*thm_CVC,*) thm_Z3(*, thm_Z3p*)]),

    (``Abbrev ((x:num) = 5) ==> x = 5``, thm_no_yices_v4),

    (``!(x:real). 2 <= x /\ x <= 3 ==>
      0 < x - (x pow 3) / 6 + (x pow 5) / 120 - (x pow 7) / 5040``,
        [thm_Z3_v4, thm_CVCp]),

    (* Nested CPC applications in congruence sources. *)
    (``(if c then (f:int->int) else g) a = 1 ==> c ==> f a = 1``,
      [thm_CVCp_ho, thm_Z3p]),
    (``(r:smt_fun_rec).smt_fun a b = 1 ==> r = q ==>
       (q:smt_fun_rec).smt_fun a b = 1``, [thm_CVCp_ho, thm_Z3p_v4]),

    (* CPC congruence under a binder block: the kernel's binder lift. *)
    (``!(a:'a) b s. a <> b /\ b IN s ==>
       (s DELETE a) DIFF (s DELETE b) = {b}``, [thm_CVCp]),

    (* Checked cvc5 on small arithmetic, record, datatype and word goals. *)
    (``(cpc_x : int) = cpc_x``, [thm_CVCp]),
    (``((x : person) with age := 7).age = 7``, [thm_Z3p, thm_CVCp]),
    (``(r:smt_rec) = s <=>
        r.smt_count = s.smt_count /\ (r.smt_flag <=> s.smt_flag)``,
      [thm_Z3p, thm_CVCp]),
    (``(case light of
          SmtRed => (0:int)
        | SmtAmber => 1
        | SmtGreen => 2) <= 2``, [thm_Z3p, thm_CVCp]),
    (``(option_CASE (value:int option) n s <=> n) ==>
        value = NONE \/ ?x. value = SOME x``, [thm_CVCp]),
    (``((x : word32) || y) || z = x || y || z``, [thm_CVCp]),
    (* CPC bit-blasting under quantifiers. Check mixed bitwise gates and
       the ordering of the bits across unequal slices. *)
    (``!x y z : word16. x && (y ?? z) = (x && y) ?? (x && z)``,
      [thm_CVCp]),
    (``!x : bool[13]. (x && 31w = 0w) <=> ((x >>> 5) << 5 = x)``,
      [thm_Z3p, thm_CVCp]),
    (``((p : bool) ==> q) /\ (q ==> p) ==> (p = q)``, [thm_CVCp]),
    (``MAX (x : num) y >= y``, [thm_CVCp]),

    (``(H:(int -> int) -> bool) (\x. x + 1) /\ p ==> H (\y. y + 1)``,
      [thm_Z3p]),

    (* SMT-LIB scripts, parsed as the drivers parse them, then given to
       Z3: unsatisfiable assertions are proved, satisfiable ones are SAT. *)
    (smtlib_goal
      "(set-option :produce-proofs true)(set-logic QF_BV)\
      \(declare-const a (_ BitVec 8))\
      \(assert (and (= a a) (not (= a a))))(check-sat)(get-proof)",
      [thm_Z3p, thm_CVCp]),
    (smtlib_goal
      "(set-logic QF_BV)(declare-const a (_ BitVec 8))\
      \(declare-const b (_ BitVec 8))\
      \(assert (or (bvumulo a b) (not (bvumulo a b))))(check-sat)", [sat_Z3p]),
    (smtlib_goal
      "(set-option :produce-proofs true)(set-logic QF_LIA)\
      \(assert (not (= 1 1)))(check-sat)(get-proof)", [thm_Z3p, thm_CVCp]),
    (smtlib_goal "(set-logic QF_LIA)(assert (= (abs (- 7)) 7))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal "(set-logic QF_LIA)(assert (= (div 7 3) 2))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal "(set-logic QF_LIA)(assert (= (mod 7 3) 1))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal "(set-logic QF_LRA)(assert (= (/ 3.0 2.0) 1.5))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal
      "(set-logic QF_LRA)(assert (= (+ 1.0 2.0 3.0) 6.0))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal "(set-logic QF_NIRA)(assert (= (to_int 2.0) 2))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal
      "(set-logic QF_LIA)(declare-const x Int)(assert (= x 0))(check-sat)",
     [sat_Z3p]),
    (smtlib_goal
      "(set-logic QF_LRA)(declare-const x Real)(assert (= x 0.0))\
      \(check-sat)", [sat_Z3p]),
    (smtlib_goal
      "(set-logic QF_UF)(declare-const p Bool)(assert (or p (not p)))\
      \(check-sat)", [sat_Z3p]),
    (smtlib_goal
      "(set-option :produce-proofs true)(set-logic QF_LIA)\
      \(assert ((_ divisible 3) 7))(check-sat)(get-proof)", [thm_Z3p]),
    (smtlib_goal
      "(set-option :produce-proofs true)(set-logic QF_NIA)\
      \(assert (= (** 2 3) 9))(check-sat)(get-proof)", [thm_Z3p]),
    (smtlib_goal
      "(set-logic QF_SLIA)(declare-const s String)\
      \(assert (= s (str.replace_re \"ababa\" \
      \(re.union (str.to_re \"ab\") (str.to_re \"aba\")) \"X\")))\
      \(assert (not (= s \"Xaba\")))(check-sat)", [thm_Z3p, thm_CVCp]),
    (smtlib_goal
      "(set-logic QF_SLIA)(declare-const s String)\
      \(assert (= s (str.replace_re_all \"ababa\" \
      \(re.union (str.to_re \"ab\") (str.to_re \"aba\")) \"X\")))\
      \(assert (not (= s \"XXa\")))(check-sat)", [thm_Z3p, thm_CVCp]),
    (smtlib_goal
      "(set-logic ALL)(declare-const s (Seq Int))\
      \(assert (= s (str.replace_re_all \
      \(seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 1)) \
      \(seq.to.re (seq.unit 1)) (seq.unit 3))))\
      \(assert (not (= s (seq.++ (seq.unit 3) (seq.unit 2) \
      \(seq.unit 3)))))(check-sat)", [thm_Z3p]),
    (smtlib_goal
      "(set-logic ALL)(declare-const i Int)\
      \(assert (= i (seq.last_indexof \
      \(seq.++ (seq.unit 1) (seq.unit 2) (seq.unit 1)) (seq.unit 1))))\
      \(assert (not (= i 2)))(check-sat)", [thm_Z3p]),

    (``smtfp_mul m (x : (4,3) smtfp) y = smtfp_mul m y x``,
      [thm_Z3p, thm_CVCp]),
    (``smtfp_mul RTP (x : (23,8) smtfp) y = smtfp_mul RTP y x``,
      [thm_Z3p, thm_CVCp]),
    (``smtfp_fma RNE (x : (10,5) smtfp) y z = smtfp_fma RNE y x z``,
      [thm_Z3p, thm_CVCp]),
    (``(!a. smtfp_is_nan (smtfp_mul RTZ (a : (23,8) smtfp) m)) =
       (!z. smtfp_is_nan (smtfp_mul RTZ m z))``, [thm_Z3p, thm_CVCp]),

    (``(x:int list) ++ [1] ++ y = x ++ z /\ LENGTH z = 1 ==>
       (y = []) /\ (z = [1])``, [thm_Z3p]),
    (``w2n (x:word16) < w2n (y:word16) ==>
       (if b then &(w2n x) else (0:int)) <= &(w2n y)``, [thm_Z3p])
  ]  (* tests *)
end

(*****************************************************************************)
(* actually perform tests                                                    *)
(*****************************************************************************)

(* Optional sharding.  HOL4_SELFTEST_SHARD="k/N" runs only the k-th (0-based)
   slice of the tests; N fresh processes then cover the whole suite in
   parallel, each keeping its heap to one shard's working set.  Goals and
   the blocks below are each assigned round-robin by index (i mod N = k), so
   slow cases are spread across shards. *)
val (shard_k, shard_n) =
  case OS.Process.getEnv "HOL4_SELFTEST_SHARD" of
    NONE => (0, 1)
  | SOME s =>
    (case String.tokens (fn c => c = #"/") s of
       [ks, ns] =>
         (case (Int.fromString ks, Int.fromString ns) of
            (SOME k, SOME n) =>
              if n >= 1 andalso 0 <= k andalso k < n then (k, n)
              else die ("Invalid HOL4_SELFTEST_SHARD='" ^ s ^
                "' (need 0 <= k < N, N >= 1)")
          | _ => die ("Invalid HOL4_SELFTEST_SHARD='" ^ s ^ "'"))
     | _ => die ("Invalid HOL4_SELFTEST_SHARD='" ^ s ^ "'"))

fun keep_shard k n xs =
  let
    fun go _ [] = []
      | go i (x :: rest) =
          if i mod n = k then x :: go (i + 1) rest else go (i + 1) rest
  in
    go 0 xs
  end

val sharded_tests = keep_shard shard_k shard_n tests

val () =
  if shard_n = 1 then print "Running functional tests...\n"
  else print ("Running functional tests (shard " ^ Int.toString shard_k ^
    "/" ^ Int.toString shard_n ^ ", " ^
    Int.toString (length sharded_tests) ^ " cases)...\n")

(* Continue-on-failure.  With HOL4_SELFTEST_KEEP_GOING=1 the suite records
   every failing test and reports them all at the end, instead of aborting
   at the first failure.  `die` and testutils' `die` then raise rather than
   exit, and each test catches its own failure. *)
val keep_going = OS.Process.getEnv "HOL4_SELFTEST_KEEP_GOING" = SOME "1"
val () =
  if keep_going then
    (Globals.interactive := true;
     testutils.diemode := testutils.FailException)
  else ()

val failures = ref ([] : string list)

fun run_test test =
  if keep_going then
    (test ()
       handle e =>
         (* A failed `expect_sat` may have left `include_theorems` disabled;
            restore it so the failure does not cascade into later tests. *)
         (HolSmtLib.include_theorems := true;
          let val msg = exnMessage e in
            failures := msg :: !failures;
            (* Report each failure at once, so a shard later killed by a
               timeout still leaves its failures on disk. *)
            print ("\nFAILED: " ^ msg ^ "\n")
          end);
     TextIO.flushOut TextIO.stdOut)
  else
    test ()

val () =
  List.app
    (fn (term, test_funs) =>
       List.app (fn test_fun => run_test (fn () => test_fun term)) test_funs)
    sharded_tests

val () = print "\n"

(* The tests below are blocks; a shard runs every N-th one. *)
val block_count = ref 0
fun block action =
  let val index = !block_count in
    block_count := index + 1;
    if index mod shard_n = shard_k then run_test action else ()
  end

(* Goals with assumptions: a checked tactic proves the goal's conclusion
   from some of its assumptions, with no oracle tags. *)
val z3 = ("Z3_TAC", Z3.is_configured (), HolSmtLib.Z3_TAC)
val cvc = ("CVC_TAC", CVC.is_configured (), HolSmtLib.CVC_TAC)

fun prove_with prove (name, configured, tac) (goal as (asms, concl)) =
  if not configured then () else
  let
    val _ = testutils.tprint (name ^ " proves " ^ Hol_pp.term_to_string concl)
    val thm = prove (goal, tac)
  in
    if Thm.concl thm ~~ concl andalso
       List.all (fn h => List.exists (Term.aconv h) asms) (Thm.hyp thm)
    then (check_oracle_tags name thm; testutils.OK ())
    else die ("unexpected theorem: " ^ Hol_pp.thm_to_string thm)
  end

val proves = prove_with Tactical.TAC_PROOF

val _ = block (fn () =>
  List.app (fn goal => proves z3 ([], goal))
    [``(x:int list) <<= y /\ y <<= z ==> x <<= z``,
     ``IS_SUFFIX (x:int list) y /\ IS_SUFFIX y z ==> IS_SUFFIX x z``,
     ``(x:int list) <<= y /\ y <<= x ==> x = y``])

val _ = block (fn () =>
  List.app (fn goal => proves z3 ([], goal))
    [``string_lt x y /\ string_lt y z ==> string_lt x z``,
     ``string_le x y /\ string_le y x ==> x = y``])

val _ = block (fn () =>
  (proves z3 ([], ``smtstr_replace_all s (SmtStr []) u = s``);
   proves z3 ([], ``smtstr_replace_all s t t = s``);
   proves cvc ([], ``smtstr_replace_all s t t = s``)))

val _ = block (fn () =>
  proves z3 ([], ``(s:string) <<= t ==> STRLEN s <= STRLEN t``))

val _ = block (fn () =>
  List.app (fn goal => proves cvc ([], goal))
    [``(s = STRCAT s t) <=> (t = "")``,
     ``(s = STRCAT t s) <=> (t = "")``])

val _ = block (fn () =>
  let
    fun step (goal as (asms, target)) =
      ACCEPT_TAC (SmtStepProve.prove (map ASSUME asms) target) goal
    val checked = ("checked SMT step", true, step)
    val bounds =
      ``0 <= (i:int) /\ 0 <= (j:int) /\ 0 <= (m - j) - n``
    val nullable =
      ``(p:bool) /\ n <= smtstr_len s /\ smt_in_re (SmtStr []) r /\ -1 <= n``
  in
    List.app (fn goal => proves cvc ([], goal))
      [``~((x:'a) :: xs = [])``,
       ``STRCAT s t = "" ==> s = ""``,
       ``smtstr_contains (smtstr_replace s t r) r <=>
           smtstr_contains s t \/ smtstr_contains s r``];
    List.app (proves checked)
      [([bounds], ``smtstr_substr (smtstr_substr s i m) j n =
                    smtstr_substr s (i + j) n``),
       ([bounds], ``smt_seq_extract (smt_seq_extract (s:num list) i m) j n =
                    smt_seq_extract s (i + j) n``),
       ([nullable], ``smtstr_indexof_re s r n = n``),
       ([], ``smtstr_indexof_re s (reglan_union reglan_none reglan_none) n =
               -1``),
       ([], ``smtstr_replace_re s (reglan_union reglan_none reglan_none) u =
               s``),
       ([], ``smtstr_replace_re_all s
               (reglan_union reglan_none reglan_none) u = s``)]
  end)

val _ = new_constant ("eq_num_f", ``:num -> num``)
val _ = new_constant ("eq_num_g", ``:num -> num``)
val _ = new_constant ("eq_int_f", ``:int -> num``)
val _ = new_constant ("eq_int_g", ``:int -> num``)
val _ = new_constant ("eq_int_h", ``:int -> num``)
val _ = new_constant ("eq_int_set", ``:int -> bool``)
val _ = new_constant ("collection_function", Type.alpha)
val _ = new_constant ("test_raw_count", ``:num -> bool``)
val bag_string_index = SmtLib_String_Literal.mk_string_term "x"
val _ = new_constant ("eq_string_bag",
  Type.--> (Term.type_of bag_string_index, numSyntax.num))

fun check_cvc_bag_array_goals () =
  let
    fun prove (goal, tac) = Tactical.TAC_PROOF (goal,
      REPEAT (GEN_TAC ORELSE DISCH_TAC) THEN tac)
  in
    List.app (prove_with prove cvc o (fn goal => ([], goal)))
      [``eq_num_f = eq_num_g ==> !i j:int. i < j ==> i + 1 <= j``,
       ``eq_int_f = eq_int_g ==> !x.
           (if eq_int_f x = eq_int_g x then eq_int_f else eq_int_h) x =
           eq_int_g x``,
       ``eq_int_f = eq_int_g ==> !p x.
           (if p then eq_int_f else eq_int_h) x = eq_int_g x \/
           (if p then eq_int_f else eq_int_h) x = eq_int_h x``,
       ``!x:int. eq_int_f = eq_int_g /\ BAG_IN x eq_int_f ==>
           BAG_IN x eq_int_g``,
       ``!x:int. BAG_IN x eq_int_f ==> (0:int) < &(eq_int_f x)``,
       ``!P:(int -> num) -> bool. !x:int.
           eq_int_f = eq_int_g /\ BAG_IN x eq_int_f /\ P eq_int_f ==>
           P eq_int_g``,
       ``!x:int. BAG_IN x (BAG_UNION eq_int_f eq_int_g) ==>
           BAG_IN x (BAG_UNION eq_int_g eq_int_f)``,
       ``!x:int. (let b = eq_int_f in BAG_IN x (BAG_UNION b eq_int_g)) ==>
           BAG_IN x (BAG_UNION eq_int_g eq_int_f)``,
       ``BAG_UNION eq_int_f EMPTY_BAG = eq_int_f``,
       ``!x:int. (let b = eq_int_f in BAG_IN x (BAG_MERGE b eq_int_g)) ==>
           BAG_IN x (BAG_MERGE eq_int_g eq_int_f)``,
       ``!x:int. (let b = eq_int_f in BAG_IN x (BAG_INTER b eq_int_g)) ==>
           BAG_IN x eq_int_f``,
       ``!(f:int -> int) (s:int -> bool).
           (let h = f; b = eq_int_f in
              ((\k:int. BAG_IN (h k) (BAG_UNION b eq_int_g)) UNION
               eq_int_set) = s) ==>
           s = eq_int_set UNION
             (\k:int. BAG_IN (f k) (BAG_UNION eq_int_g eq_int_f))``,
       ``!(s:int -> bool).
           (let b = eq_string_bag in
              ((\k:int. BAG_IN ^bag_string_index b) UNION eq_int_set) = s) ==>
           s = eq_int_set UNION
             (\k:int. BAG_IN ^bag_string_index eq_string_bag)``,
       ``!(f:int -> int) (x:int). BAG_IN x (\k:int. Num (f k)) ==>
           (0:int) < ABS (f x)``,
       ``!x:int. BAG_IN x (\k. eq_int_f (k + 1)) ==>
           0i < &(eq_int_f (x + 1))``,
       ``!p (f:int -> int) (x:int).
           BAG_IN x (\k. if p then Num (f k) else eq_int_f (k + 1)) ==>
           (\k. if p then Num (f k) else eq_int_f (k + 1)) =
           (\k. if ~p then eq_int_f (k + 1) else Num (f k))``,
       ``!(h:int -> int -> num) i j x. i < j /\ j <= i + 1 ==>
           BAG_IN x (h (i + 1)) ==> BAG_IN x (h j)``,
       ``!(P:(int -> int) -> bool) x. P (\k. k + 1) ==>
           BAG_IN x eq_int_f ==> eq_int_f = eq_int_g ==>
           (collection_function:(int -> num) -> bool) eq_int_f ==>
           (collection_function:(int -> num) -> bool) eq_int_g``,
       ``!(P:(int -> int) -> bool) x i j. P (\k. k + 1) ==>
           i < j /\ j <= i + 1 ==>
           BAG_IN x ((collection_function:int -> int -> num) (i + 1)) ==>
           BAG_IN x ((collection_function:int -> int -> num) j)``,
       ``!(P:(int -> int) -> bool) x i j. P (\k. k + 1) ==>
           BAG_IN x eq_int_f ==> i < j /\ j <= i + 1 ==>
           (collection_function:(int -> num) -> int -> bool) eq_int_f (i+1) ==>
           (collection_function:(int -> num) -> int -> bool) eq_int_f j``,
       (* a partial application that the proof names and then applies *)
       ``!(P:(int -> int) -> bool) x i j a b. P (\k. k + 1) ==>
           i < j /\ j <= i + 1 ==> a < b /\ b <= a + 1 ==>
           BAG_IN x
             ((collection_function:int -> int -> int -> num) (i + 1)
                (a + 1)) /\
           BAG_IN x
             ((collection_function:int -> int -> int -> num) (i + 1) a) ==>
           BAG_IN x ((collection_function:int -> int -> int -> num) j b) /\
           BAG_IN x ((collection_function:int -> int -> int -> num) j a)``]
  end

local
  val dicts = SmtLib_Logics.parsedicts_of_logic "ALL"
  fun parse_proof dicts sources commands =
    Portable.bracket
      (fn () => TextIO.openString ("(" ^ commands ^ ")"))
      TextIO.closeIn
      (CPC_ProofParser.with_cpc_fp_private_source_terms sources
        (CPC_ProofParser.parse_stream_with_version dicts "1.3.4"))
  fun parse_located dicts sources definitions expression =
    let
      val proof = parse_proof dicts sources
        (definitions ^ "(assume @p " ^ expression ^ ")")
    in
      case CPC_Proof.proof_commands proof of
        [CPC_Proof.ASSUME (_, located)] => located
      | _ => die "unexpected CPC command sequence"
    end
  fun parse definitions expression =
    #term (parse_located dicts [] definitions expression)
  val abs = "(lambda (@list (@var \"a\" Int)) (+ (@var \"a\" Int) 1))"
  val cases = [
    ("", "(= " ^ abs ^ " (lambda ((x Int)) (+ x 1)))",
     ``(\x:int. x + 1) = (\x:int. x + 1)``),
    ("", "(= (_ " ^ abs ^ " 2) 3)", ``(\x:int. x + 1) 2 = 3``),
    ("", "(let ((f " ^ abs ^ ")) (= (_ f 2) 3))", ``(2:int) + 1 = 3``),
    ("", "(let ((z 2)) (= (_ (lambda (@list (@var \"a\" Int)) " ^
     "(+ (@var \"a\" Int) z)) 1) 3))", ``(\x:int. x + 2) 1 = 3``),
    ("(define @a () (@var \"a\" Int))",
     "(= (_ (lambda (@list @a) (+ @a 1)) 2) 3)",
     ``(\x:int. x + 1) 2 = 3``),
    ("(declare-fun |@var| (Int) Bool)", "(|@var| 2)",
     Term.mk_comb (Term.mk_var ("@var", ``:int -> bool``), ``2:int``)),
    ("", "(let ((x 2)) (= (lambda (@list (@var \"x\" Int)) " ^
     "(+ (@var \"x\" Int) x)) (lambda ((z Int)) (+ z 2))))",
     ``(\x:int. x + 2) = (\z:int. z + 2)``),
    ("", "(= (lambda (@list (@var \"x\" Int)) (let ((x 2)) " ^
     "(+ (@var \"x\" Int) x))) (lambda ((z Int)) (+ z 2)))",
     ``(\x:int. x + 2) = (\z:int. z + 2)``),
    ("(define @a () (@var \"x\" Int))",
     "(= (lambda (@list (@var \"x\" Int)) (let ((x 2)) @a)) " ^
     "(lambda ((z Int)) z))", ``(\x:int. x) = (\z:int. z)``),
    ("", "(= (lambda ((x Int)) (_ (lambda (@list (@var \"x\" Int)) " ^
     "(+ (@var \"x\" Int) x)) 2)) (lambda ((z Int)) (+ 2 z)))",
     ``(\x:int. (\y:int. y + x) 2) = (\z:int. 2 + z)``),
    ("(declare-const x Int)",
     "(= (lambda (@list (@var \"x\" Int)) (+ (@var \"x\" Int) x)) " ^
     "(lambda ((z Int)) (+ z x)))",
     ``(\y:int. y + x) = (\z:int. z + x)``)]
  fun check (definitions, expression, expected) = block (fn () =>
    let
      val _ = testutils.tprint ("CPC nested inline binder: " ^ expression)
      val actual = parse definitions expression
    in
      if Term.aconv actual expected then testutils.OK ()
      else die ("wrong parsed CPC term: " ^ term_with_types actual)
    end)
  fun reject (definitions, expression) =
    (ignore (parse definitions expression);
     die ("accepted malformed CPC binder " ^ expression))
    handle Feedback.HOL_ERR _ => ()
in
  val _ = List.app check cases
  val _ = block (fn () =>
    (testutils.tprint "CPC rejects malformed nested binders";
     List.app reject [
       ("", "(= (lambda (@list (@var \"a\" Int Bool)) 0) " ^
            "(lambda ((x Int)) 0))"),
       ("", "(= (lambda (@list (@var \"a\" MissingSort)) 0) " ^
            "(lambda ((x Int)) 0))"),
       ("", "(= (lambda (@list (@var 123 Int)) 0) " ^
            "(lambda ((x Int)) 0))"),
       ("", "(= (lambda (@list 1) 0) (lambda ((x Int)) 0))"),
       ("", "(= (lambda (@list) 0) 0)"),
       ("(define @empty () (@list))", "(= (lambda @empty 0) 0)")];
     ignore (parse_proof dicts []
       ("(define @a () (@var \"a\" Bool))(define @one () (@list @a))" ^
        "(step @p :rule exists-elim :args ((= (exists @one @a) true)))"));
     ((ignore (parse_proof dicts []
         ("(define @empty () (@list))" ^
          "(step @p :rule exists-elim :args ((= (exists @empty true) true)))"));
       die "accepted empty exists-elim binder list")
      handle Feedback.HOL_ERR _ => ());
     testutils.OK ()))
  val _ = block (fn () =>
    let
      val _ = testutils.tprint "CPC binder avoids free source variables"
      val free = ``b0:int``
      val free2 = ``b0':int``
      val (types, terms) = dicts
      val extended = (types, Redblackmap.insert
        (Redblackmap.insert
          (terms, "source", [SmtLib_Theories.K_zero_zero free]),
          "source2", [SmtLib_Theories.K_zero_zero free2]))
      val inline = "(lambda (@list (@var \"b0\" Int)) " ^
        "(+ (+ (@var \"b0\" Int) source) source2))"
      val alias = "(lambda (@list @a) (+ (+ @a source) source2))"
      val {term, ...} = parse_located extended [free, free2]
        "(define @a () (@var \"b0\" Int))"
        ("(= " ^ inline ^ " " ^ alias ^ ")")
      val expected = ``(\x:int. x + b0 + b0') = (\x:int. x + b0 + b0')``
    in
      if Term.aconv term expected then testutils.OK ()
      else die ("captured CPC free variable: " ^ term_with_types term)
    end)
  val bools = "(declare-const q Bool)(declare-const r Bool)"
  val _ = check (bools ^ "(define @a () (@var \"x\" Bool))",
    "(= (lambda (@list (@var \"x\" Bool)) (= (@var \"x\" Bool) (and q r))) " ^
    "(lambda (@list @a) (= @a (and q r))))",
    ``(\x:bool. x = (q /\ r)) = (\z:bool. z = (q /\ r))``)
  val defs = bools ^
    "(define @a () (@var \"x\" Int))(define @xs () (@list @a))"
  val inline = "(lambda (@list (@var \"x\" Int)) x)"
  val alias = "(lambda (@list @a) x)"
  val expected = ``(\x:int. q /\ r) = (\z:int. q /\ r)``
  val _ = List.app (fn left => check (defs,
    "(let ((x (and q r))) (= " ^ left ^ " " ^ alias ^ "))", expected))
    [inline, "(lambda @xs x)"]
  val _ = check (defs ^ "(define x () (and q r))",
    "(= " ^ inline ^ " " ^ alias ^ ")", expected)
  val _ = check (defs,
    "(let ((x (and q r))) (= (lambda ((x Bool)) x) (lambda ((z Bool)) z)))",
    ``(\x:bool. x) = (\z:bool. z)``)
end

local
  fun check name assumptions goal = block (fn () =>
    if not (CVC.is_configured ()) then () else
    let
      val _ = testutils.tprint name
      val thm = Tactical.TAC_PROOF
        ((assumptions, goal), HolSmtLib.CVC_TAC)
      val _ = check_oracle_tags name thm
    in
      if Term.aconv (Thm.concl thm) goal andalso
         HOLset.equal (Thm.hypset thm,
           HOLset.addList (Term.empty_tmset, assumptions))
      then testutils.OK () else die ("wrong hypotheses or conclusion: " ^
        String.concatWith ", " (List.map term_with_types (Thm.hyp thm)) ^
        " |- " ^ term_with_types (Thm.concl thm))
    end)
  fun check_fraction (label, divisor) =
    check ("CVC_TAC division by " ^ label)
      [``(a:real) / ^divisor < x``] ``(a:real) / ^divisor <= x``
in
  val _ = List.app check_fraction
    [("1/3", ``(1:real) / 3``), ("2/3", ``(2:real) / 3``),
     ("1/2", ``(1:real) / 2``), ("~(1/3)", ``~((1:real) / 3)``)]
  val _ = check "CVC_TAC nested inline lambda"
    [``(i:int) < j``, ``(f:(int -> int) -> int) (\b:int. i + 1) = y``]
    ``(i:int) <= j``
  val _ = check "CVC_TAC nested lambda with free source name"
    [``(f:(int -> int) -> int) (\b:int. b0 + 1) = y``]
    ``(f:(int -> int) -> int) (\b:int. b0 + 1) <= y``
  val _ = check "CVC_TAC real division with a symbolic divisor"
    [``(a:real) / b < x``] ``(a:real) / b <= x``
end

(* The oracle tactic reports the goal's negation satisfiable. *)
fun satisfiable (name, configured, tac) goal =
  if not configured then () else
  (testutils.tprint (name ^ " finds " ^ Hol_pp.term_to_string (#2 goal) ^
     " satisfiable");
   ignore (Tactical.TAC_PROOF (goal, tac));
   die "proved")
  handle Feedback.HOL_ERR e =>
    if String.isSubstring "'satisfiable'" (Feedback.message_of e)
    then testutils.OK ()
    else die (Feedback.message_of e)

val z3o = ("Z3_ORACLE_TAC", Z3.is_configured (), HolSmtLib.Z3_ORACLE_TAC)
val cvco = ("CVC_ORACLE_TAC", CVC.is_configured (), HolSmtLib.CVC_ORACLE_TAC)

val _ = bossLib.Hol_datatype
  `smt_keyed_store = SmtKeyedStore of (smt_light -> int)`
val _ = bossLib.Hol_datatype
  `smt_nested = SmtTip of bool |
                SmtBranch of ((string # smt_nested) list)`
val _ = bossLib.Hol_datatype `smt_tree = SmtLeaf | SmtNode of smt_tree list`
val _ = bossLib.Hol_datatype
  `smt_tri = SmtTriA | SmtTriB of int | SmtTriC of bool`
val _ = new_constant ("smtlib_native_dt_uf", ``:smt_tri -> int``)
val _ = bossLib.Hol_datatype
  `smt_cyc = SmtCycLeaf | SmtCycNode of smt_cyc => 'a => smt_cyc`
val _ = bossLib.Hol_datatype
  `smt_seven = SmtS1 | SmtS2 | SmtS3 | SmtS4 | SmtS5 | SmtS6 | SmtS7`
val _ = bossLib.Hol_datatype
  `smt_wrapped_bool = SmtWrappedBool of bool`
val _ = bossLib.Hol_datatype
  `smt_outer_bool = SmtOuterBool of smt_wrapped_bool`

val proved_goals = [
  ([z3, cvc], ([``(s:num set) = {CHOICE s}``],
    ``x IN (s:num set) <=> (x = CHOICE s)``)),
  ([z3, cvc], ([``{CHOICE s} = (s:num set)``],
    ``x + 2 IN (s:num set) <=> (x + 2 = CHOICE s)``)),
  ([z3], ([``SING (s:num set)``, ``P ((IN) (s:num set)):bool``,
    ``(s:num set) = t``], ``P ((IN) (t:num set)):bool``)),
  ([z3, cvc], ([``SING (s:int set)``], ``(s:int set) = {CHOICE s}``)),
  (* A definition that mentions no num goes to Z3 as an assertion; held_f
     is uninterpreted, so the proof must cite it. *)
  ([z3], ([``!x:int. held_f x = x + 7``], ``(held_f:int->int) 2 = 9``)),
  (* A function variable's num arguments are lifted to int with its num
     binders, so arithmetic on them reaches the solver. *)
  ([z3, cvc], ([``(n:num) + 0 = n``],
     ``a < b /\ b < a + 2 ==> ((P:num -> bool) (a + 1) <=> P b)``)),
  ([z3, cvc], ([``(n:num) + 0 = n``],
     ``a < b /\ b < c /\ c < a + 3 ==> ((f:num -> num) (a + 1) = f b)``)),
  ([z3, cvc], ([``(n:num) + 0 = n``],
     ``3 * a + 2 * b = 12 /\ b = a + 1 ==> ((f:num -> num) a = f 2)``)),
  ([z3, cvc], ([``!x:num. x IN (s:num -> bool) ==> x IN (t:num -> bool)``,
     ``(s:num -> bool) (b:num)``], ``(t:num -> bool) (b:num)``)),
  ([z3], ([concl (INST_TYPE [alpha |-> ``:num -> num``]
                  numeralTheory.bit_initiality)], ``(x:int) < x + 1``)),
  ([z3], ([``(\i:int. Num (h i)) =
      (if p then (\i. if i = k then (1:num) else 0)
       else (\i. if i = j then 1 else 0))``], ``(x:int) < x + 1``)),
  (* Natural casts of LET variables and record projections. *)
  ([z3, cvc], ([``(r:num option) =
        (let n = Num i in if &n <= (k:int) then NONE else SOME n)``,
      ``r = (NONE:num option)``, ``(i:int) < 0``], ``-i <= (k:int)``)),
  ([z3, cvc], ([``(p:person) = q with age := (if b then Num i else n)``,
      ``b:bool``, ``(i:int) < 0``], ``-(i:int) = &((p:person).age)``)),
  (* Datatypes in function domains, nested and recursive datatypes. *)
  ([z3, cvc], ([``(f:smt_keyed_store -> int) x < f y``],
     ``(x:smt_keyed_store) <> y``)),
  ([z3, cvc], ([``(f:smt_nested -> int) x < f y``], ``(x:smt_nested) <> y``)),
  ([z3, cvc], ([``(f:smt_tree -> int) x < f y``, ``(P:int list -> bool) []``,
     ``(Q:smt_tree list -> bool) [x]``], ``(x:smt_tree) <> y``)),
  ([z3], ([``(f:smt_tree -> int) x < f y``,
     ``(R:smt_tree list -> bool) (REVERSE ts)``], ``(x:smt_tree) <> y``)),
  ([z3], ([``(P:int list -> bool) []``, ``(f:smt_tree -> int) x < f y``,
     ``(R:smt_tree list -> bool) (REVERSE ts)``], ``(x:smt_tree) <> y``)),
  ([z3, cvc], ([``smtlib_native_dt_uf d < smtlib_native_dt_uf e``],
     ``(d:smt_tri) <> e``)),
  (* Partial destructors. *)
  ([z3, cvc], ([``s = INR T : int + bool``],
     ``OUTL (s:int + bool) = OUTL (INR T : int + bool)``)),
  ([z3, cvc], ([``p:bool``],
     ``OUTL (INR p : int + bool) = OUTL (INR T : int + bool)``)),
  ([cvc], ([``~word_bit 0 (x : word8)``], ``(x : word8) <> 1w``)),
  (* Constructor cycles. *)
  ([z3, cvc], ([],
     ``~((x:num smt_cyc) = SmtCycNode y n z /\ y = SmtCycNode z m x)``)),
  ([z3, cvc], ([],
     ``~((x:num smt_cyc) = SmtCycNode y n z /\ y = SmtCycNode w m z /\
         w = SmtCycNode z k x)``)),
  ([z3, cvc], ([],
     ``~((x:'a smt_cyc) = SmtCycNode y n z /\ y = SmtCycNode z m x)``)),
  ([z3, cvc], ([], ``~((x:num list) = a::y /\ y = b::x)``)),
  ([z3, cvc], ([],
     ``~((case (x:num smt_cyc) of
            SmtCycLeaf => SmtCycLeaf | SmtCycNode l _ _ => l) = x /\
          x = SmtCycNode y n z)``)),
  ([z3, cvc], ([], ``~((x:smt_outer_bool) <> y /\ y <> z /\ x <> z)``)),
  (* Eight variables over seven values. *)
  ([z3, cvc], ([],
     ``~ALL_DISTINCT [x1:smt_seven; x2; x3; x4; x5; x6; x7; x8]``))]

val _ = List.app (fn (solvers, goal) =>
    block (fn () => List.app (fn solver => proves solver goal) solvers))
  proved_goals

(* Natural-valued constants may remain opaque after semantic transfer. *)
val _ = new_constant ("smt_range_num", ``:num -> num``)
val _ = new_constant ("smt_range_peer", ``:num -> num``)
val _ = new_constant ("smt_range_int", ``:int -> num``)
val _ = new_constant ("smt_range_cast_user", ``:(num -> int) -> int``)
val _ = new_constant ("smt_range_bag_array", ``:int -> num``)
val _ = bossLib.Hol_datatype `smt_range_string_box = SmtRangeString of smtstr`
val _ = bossLib.Hol_datatype
  `smt_range_float_box = SmtRangeFloat of (4,3) smtfp`
val _ = bossLib.Hol_datatype
  `smt_range_outer_box = SmtRangeOuter of smt_range_string_box`

local
  fun introduce tac = Tactical.THEN
    (Tactical.REPEAT (Tactical.ORELSE (Tactic.GEN_TAC, Tactic.DISCH_TAC)),
     tac)
  fun introduced (name, configured, tac) =
    (name, configured, introduce tac)
  val opaque = ``!n:num. !k:int. k = 1 + &(smt_range_num n) ==> 0 < k``
  val bare_cast = ``smt_range_cast_user integer$int_of_num =
      &(smt_range_num 0) ==> 0 <= smt_range_cast_user integer$int_of_num``
  val mixed : goal =
    ([``!i:int. (g:int -> int) i = &(smt_range_int i)``],
     ``(0:int) <= (g:int -> int) j + &(smt_range_num n) + &(smt_range_num m)``)
  fun range_of term = Thm.concl (Thm.SPEC term integerTheory.INT_POS)
  fun has terms term = List.exists (Term.aconv term) terms
  val universal = Thm.concl integerTheory.INT_POS
  val goals =
    [opaque, bare_cast,
     ``!n m:num. m <= m + smt_range_num n``,
     ``smt_range_num = smt_range_peer ==> !n:num.
       (0:int) < 1 + &(smt_range_num n)``,
     ``~(?i:int. (1:int) + &(smt_range_int i) < 1)``,
     ``~(?i:int. i = 1 + &(smt_range_num n) /\ i < 1)``,
     ``!(g:int->int) j n.
       (!i:int. g i = &(smt_range_int i)) ==>
       0 <= g j + &(smt_range_num n)``,
     ``!n:num. !x:int option.
       0 < (case x of NONE => 1 + &(smt_range_num n)
             | SOME j => 1 + &(smt_range_num n) + j * j)``,
     ``!n:num. !j:int.
       0 < (let x = j * j in x + 1 + &(smt_range_num n))``,
     ``!n:num. (0:int) < 1 + &(smt_range_num (Num (&(smt_range_num n))))``]
  fun run_oracle (name, configured, tac) =
    if not configured then () else
      expect_thm false name (introduce tac) opaque
  fun run_disabled (name, configured, tac) =
    if not configured then () else
      expect_sat name (introduce tac) opaque
in
  val _ = List.app (fn goal => block (fn () =>
    List.app (fn solver => proves (introduced solver) ([], goal)) [z3, cvc]))
    goals
  val _ = block (fn () =>
    let
      val ((asms, _), _) = SolverSpec.simplify
        (introduce (SmtLib.CVC_SIMP_TAC true)) ([], bare_cast)
    in
      if List.exists (Term.aconv (Thm.concl integerTheory.INT_POS)) asms
      then testutils.OK ()
      else die "Missing universal range fact for unapplied natural cast"
    end)
  val _ = block (fn () =>
    let
      val goal : goal =
        ([], ``(j:int) < &(smt_range_int k) + &(smt_range_int l) +
                         &(smt_range_int k)``)
      val k_range = range_of ``smt_range_int (k:int)``
      val l_range = range_of ``smt_range_int (l:int)``
      fun check simp_tac =
        let
          val ((asms,_),_) = SolverSpec.simplify simp_tac goal
          val ((with_range,_),_) = SolverSpec.simplify simp_tac
            ([k_range], #2 goal)
          fun exact ranges =
            not (has ranges universal) andalso
            length (List.filter (Term.aconv k_range) ranges) = 1 andalso
            length (List.filter (Term.aconv l_range) ranges) = 1
        in
          if exact asms andalso exact with_range then ()
          else die "Free range facts should be specialized without duplicates"
        end
    in
      check (SmtLib.SIMP_TAC true);
      check (SmtLib.CVC_SIMP_TAC true);
      testutils.OK ()
    end)
  val _ = block (fn () =>
    let
      fun check simp_tac =
        let val ((asms, _), _) = SolverSpec.simplify simp_tac mixed
        in
          if has asms universal andalso
             not (has asms (range_of ``smt_range_num (n:num)``) orelse
                  has asms (range_of ``smt_range_num (m:num)``))
          then ()
          else die "Ordinary range instances duplicated a universal fact"
        end
    in
      check (SmtLib.SIMP_TAC true);
      check (SmtLib.CVC_SIMP_TAC true);
      List.app (fn solver => proves solver mixed) [z3, cvc]
    end)
  val _ = block (fn () =>
    let
      val arithmetic : goal =
        (#1 mixed,
         ``0i <= (g:int -> int) j +
             &(smt_range_num (smt_range_int k + smt_range_int l))``)
      val k_range = range_of ``smt_range_int (k:int)``
      val l_range = range_of ``smt_range_int (l:int)``
      val image =
        ``smt_range_int k + smt_range_int l =
            Num (&(smt_range_int k) + &(smt_range_int l))``
      fun check simp_tac =
        let
          val ((asms,_),_) = SolverSpec.simplify simp_tac arithmetic
          val ((original,_),_) = SolverSpec.simplify simp_tac
            (k_range :: #1 arithmetic, #2 arithmetic)
          val () =
            if has asms universal andalso
               not (has asms k_range orelse has asms l_range) andalso
               has asms image andalso
               has original (hd (#1 arithmetic)) andalso
               not (has original l_range)
            then ()
            else die "Incorrect range facts from residual arithmetic"
        in () end
      val quantified : goal =
        ([``!i:int. (g:int -> int) i =
              &(smt_range_num (smt_range_int i + 1))``],
         ``0i <= (g:int -> int) j``)
      val ((asms,_),_) = SolverSpec.simplify
        (SmtLib.SIMP_TAC true) quantified
    in
      check (SmtLib.SIMP_TAC true);
      check (SmtLib.CVC_SIMP_TAC true);
      if has asms universal andalso
         not (has asms ``!i:int. 0i <= &(smt_range_int i)``)
      then ()
      else die "Quantified arithmetic range duplicated universal fact";
      List.app (fn solver =>
        (proves solver arithmetic;
         proves solver (k_range :: #1 arithmetic, #2 arithmetic))) [z3, cvc];
      proves z3 quantified
    end)
  val _ = block (fn () =>
    let
      val cmp = ``(j:int) < &(smt_range_int k)``
      val finite = ``FINITE (s:int -> bool)``
      val complement = ``(x:int) IN COMPL (s:int -> bool)``
      val bag = ``BAG_IN (x:int) smt_range_bag_array``
      val hidden = ``smt_range_num (smt_range_bag_array (x:int))``
      val string_image = ``str_inj (if (i:int) < &^hidden then a else b)``
      val float_image =
        ``smtfp_intro (if (i:int) < &^hidden then a else b) : (4,3) smtfp``
      val folded = ``!i:int. str_inj
        (if i < j /\ FINITE ((&^hidden:int) INSERT s) then a else b) =
        (u:smtstr)``
      val string_box = ``(x:smt_range_string_box) = y``
      val float_box = ``(x:smt_range_float_box) = y``
      val outer_box = ``(x:smt_range_outer_box) = y``
      val controls =
        [([string_box], [string_box]),
         ([float_box], [float_box]),
         ([outer_box], [outer_box]),
         ([finite], [finite]),
         ([bag], [bag]),
         ([``(xs:int list) = ys``], [``(xs:int list) = ys``]),
         ([``^string_image = (u:smtstr)``], [``^string_image = (u:smtstr)``]),
         ([``smtfp_is_nan ^float_image``], [``smtfp_is_nan ^float_image``]),
         ([bag, finite, folded], [folded, bag, finite])]
      fun check (configured, simp, translate, expected_membership) =
        if not configured then () else
        let
          fun excluded (assumptions, expected) =
            let val (prepared as (asms, concl), _) =
              SolverSpec.simplify simp (assumptions, cmp)
            in
              if Term.aconv concl cmp andalso
                 ListPair.allEq (fn (a,b) => Term.aconv a b) (asms, expected)
              then ignore (translate prepared)
              else die "Range stage changed excluded goal"
            end
          val word = ``(j:int) < &(w2n (w:word8))``
          val (prepared as (asms, concl), _) =
            SolverSpec.simplify simp ([], word)
          val () = List.app excluded
            (([complement], [expected_membership]) :: controls)
        in
          if Term.aconv concl word andalso
             Library.term_entangles_num_and_word concl andalso
             length (List.filter (Term.aconv universal) asms) = 1
          then ignore (translate prepared)
          else die "Range stage changed mixed-word goal"
        end
    in
      check (Z3.is_configured (), SmtLib.SIMP_TAC true,
             Z3.goal_to_SmtLib_translation_for_version
               (Z3.configured_version ()), complement);
      check (CVC.is_configured (), SmtLib.CVC_SIMP_TAC true,
             CVC.goal_to_SmtLib_translation,
             ``~((x:int) IN (s:int -> bool))``);
      testutils.OK ()
    end)
  val _ = block (fn () => List.app run_oracle [z3o, cvco])
  val _ = block (fn () => List.app run_disabled [z3, cvc])
end


val _ = block (fn () =>
  List.app (fn goal => List.app (fn solver => satisfiable solver goal)
      [z3o, cvco])
    [([], ``(x:smt_keyed_store) = y``), ([], ``(x:smt_nested) = y``),
     ([], ``(xs:smt_nested list) = ys``),
     ([], ``(p:string # smt_nested) = q``),
     ([``(P:int list -> bool) []``, ``(Q:smt_tree list -> bool) [x]``],
      ``(x:smt_tree) = y``)])

(* Under SmtLib.drop_untranslatable_assumptions, the checked tactics prove
   a goal past an assumption the translation left out (Z3 has no seq.rev;
   cvc5's array sets have no card); over num, the dropped assumption is one
   the num-to-int transfer handled. *)
val _ = block (fn () =>
  let
    val dropping = prove_with
      (Thread_Data.setmp SmtLib.drop_untranslatable_assumptions (SOME true)
         Tactical.TAC_PROOF)
    fun past (solver, dropped, needed, conclusion) =
      dropping solver ([boolSyntax.mk_conj (needed, dropped), needed],
        conclusion)
  in
    List.app past
      [(z3, ``REVERSE (xs:int list) = ys``, ``(x:int) < y``, ``(x:int) <= y``),
       (cvc, ``CARD (s:int set) = 3``, ``(x:int) < y``, ``(x:int) <= y``),
       (z3, ``REVERSE (xs:num list) = ys``, ``(x:num) < y``,
        ``(x:num) <= y``)]
  end)

(* Failures report what went wrong. *)
val _ = block (fn () =>
  let
    fun fails (label, configured, tac, goal, expected) =
      if not configured then () else
      (testutils.tprint label;
       ignore (Tactical.TAC_PROOF (([], goal), tac));
       die "succeeded")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring expected (Feedback.message_of e)
        then testutils.OK ()
        else die (Feedback.message_of e)
    val generic = HolSmtLib.GENERIC_SMT_TAC
  in
    List.app fails [
      ("YICES_TAC has no proof reconstruction", true, HolSmtLib.YICES_TAC,
       ``T``, "checked Yices proof reconstruction is not implemented"),
      ("Checked tactic refuses UNSAT without a theorem", true,
       generic (fn _ => SolverSpec.UNSAT NONE), ``T``,
       "without a checked theorem"),
      ("Checked tactic reports SAT", true,
       generic (fn _ => SolverSpec.SAT NONE), ``T``, "satisfiable"),
      ("Checked tactic reports UNKNOWN", true,
       generic (fn _ => SolverSpec.UNKNOWN (SOME "audit")), ``T``,
       "unknown"),
      (* false: a raw binary_ieee carrier has many NaN payloads *)
      ("Z3 oracle refuses NaN-uniqueness over raw floats",
       Z3.is_configured (), HolSmtLib.Z3_ORACLE_TAC,
       ``!x : (2,3) binary_ieee$float. binary_ieee$float_is_nan x ==>
           x = (smtfloat$float_canon_qnan : (2,3) binary_ieee$float)``, "")]
  end)

(* Checked calls on three threads at once, each in its own order, end as
   the same calls run one at a time do, and leave HOL's global flags as
   they found them.  Metis's limit and Grobner's verbosity start away from
   the values HolSmt sets for a call, so a setting left in place shows. *)
val _ = block
  (Lib.with_flag (metisTools.limit, {time = NONE, infs = SOME 1000000})
  (Lib.with_flag (Grobner.verbose, true) (fn () =>
  let
    val solvers =
      (if Z3.is_v4_configured () then [HolSmtLib.Z3_TAC] else []) @
      (if CVC.is_configured () then [HolSmtLib.CVC_TAC] else [])
    val goals = [
      ``(p ==> q) /\ (q ==> p) <=> (p = q)``,
      ``(x:int) + y = y + x``,
      ``((x:int) + y = 0) = (x = ~y)``,
      ``(x:real) <= 0 ==> (abs x = ~x)``,
      ``LENGTH ((xs : int list) ++ ys) = LENGTH xs + LENGTH ys``,
      ``(x : bool) IN (s UNION t) <=> x IN (t UNION s)``]
    val calls = Vector.fromList (List.concat
      (List.map (fn t => List.map (fn tac => (tac, t)) solvers) goals))
    val n = Vector.length calls
    fun outcome i =
      let
        val (tac, t) = Vector.sub (calls, i)
        val th = Tactical.TAC_PROOF (([], t), tac)
      in
        if null (Thm.hyp th) andalso Thm.concl th ~~ t then "proved"
        else "proved " ^ Hol_pp.thm_to_string th
      end
      handle e => "raised " ^ Feedback.exn_to_string e
    fun flags () =
      (!Feedback.emit_MESG, !Feedback.emit_WARNING,
       !Globals.max_print_depth, !Grobner.verbose,
       mlibMeter.limit_to_string (!metisTools.limit))
    val flags_before = flags ()
    val sequential = List.tabulate (n, outcome)
    val _ = List.app (fn out => if out = "proved" then () else
      raise Fail ("one at a time: " ^ out)) sequential
    val context = Context.snapshot ()
    val threads = 3
    (* thread k starts at its own call and goes round *)
    fun order k = List.tabulate (n, fn i => (i + k * n div threads) mod n)
    val finished = Synchronized.var "concurrent-checked-calls" []
    (* every thread waits here until all have started, so their calls
       overlap *)
    val started = Synchronized.var "concurrent-checked-calls start" 0
    fun all_started () =
      (Synchronized.change started (fn m => m + 1);
       Synchronized.guarded_access started
         (fn m => if m = threads then SOME ((), m) else NONE))
    fun run k () =
      let
        val () = all_started ()
        val result = Exn.capture (Context.with_context context (fn () =>
          List.map (fn i => (i, outcome i)) (order k))) ()
      in
        Synchronized.change finished (fn done => (k, result) :: done)
      end
    val _ = List.tabulate (threads, fn k => Thread.fork (run k, []))
    val results = Synchronized.guarded_access finished
      (fn done => if length done = threads then SOME (done, done) else NONE)
    fun check (k, result) =
      let
        val outcomes = Exn.release result
        fun same (i, out) =
          out = List.nth (sequential, i) orelse
          raise Fail ("thread " ^ Int.toString k ^ ", call " ^
            Int.toString i ^ ": " ^ out ^ "; one at a time: " ^
            List.nth (sequential, i))
      in
        List.app (ignore o same) outcomes
      end
  in
    testutils.tprint "Concurrent checked calls match sequential ones";
    List.app check results;
    if flags () = flags_before then testutils.OK ()
    else raise Fail "a global flag differs after the concurrent calls"
  end)))

(* SMT-LIB scripts through the drivers' typechecking entry point: accepted
   with a number of assertions, or declined with a diagnostic. *)
datatype parse_outcome = Parses of int | Declines of string

(* As in the drivers: loading SmtLib_Datatypes enables elaboration. *)
val _ = SmtLib_Datatypes.empty_name_map
val plain = SmtLib_Parser.default_typecheck_options
val elaborating =
  {dict_logic = NONE, solver = NONE, elaborate_datatypes = true}

val _ = block (fn () =>
  let
    val _ = testutils.tprint "Z3 keeps a free function distinct from a let bag"
    val bag_let = ``let (f:int -> num) = (\i. if i = k then (1:num) else 0)
                    in f a = f b``
    val (binding, _) = boolSyntax.dest_let bag_let
    val free_let = boolSyntax.mk_let (binding, ``f:int -> num``)
    val goal = ([bag_let, free_let, ``(P:(int -> num) -> bool) f``],
                ``(x:int) < x + 1``)
    val (_, script) = Z3.goal_to_SmtLib_translation_for_version
      (SOME "4.15.3") goal
    val {assertions, ...} = parse_script plain (String.concat script)
  in
    if length assertions = 4 then testutils.OK ()
    else die "expected all assumptions and the negated goal"
  end
  handle Feedback.HOL_ERR e => die (Feedback.message_of e))

val _ = block (fn () =>
  let
    val _ = testutils.tprint "A RegEx sort alone requires sequence support"
    val (_, script) = Z3.goal_to_SmtLib_translation_for_version
      (SOME "4.15.3") ([], ``(r : int smtseq_reglan) = s``)
    val text = String.concat script
  in
    if String.isSubstring "(set-logic ALL)" text andalso
       String.isSubstring "(RegEx (Seq Int))" text then testutils.OK ()
    else die text
  end)

val parser_rows = [
  (* commands and scopes *)
  ("unterminated command reports its location", plain,
   "(set-logic QF_UF",
   Declines "line 1, column 12"),
  ("echo needs a string literal", plain,
   "(echo hello)",
   Declines "echo:"),
  ("empty application of a built-in", plain,
   "(set-logic QF_UF)(assert (true))",
   Declines "requires at least one argument"),
  ("unknown logic", plain,
   "(set-logic NO_SUCH_LOGIC)",
   Declines "unknown logic"),
  ("set-logic twice", plain,
   "(set-logic QF_UF)(set-logic QF_UF)",
   Declines "set-logic issued more than once"),
  ("wrong arity for a declared function", plain,
   "(set-logic QF_UF)(declare-fun f (Bool) Bool)(assert (f true true))",
   Declines "wrong number of arguments for 'f'"),
  ("function sort without a range", plain,
   "(set-logic QF_UF)(declare-const bad (-> Bool))",
   Declines "function sort '->' expects at least one domain sort and one \
            \range sort"),
  ("duplicate declare-const", plain,
   "(set-logic QF_UF)(declare-const p Bool)(declare-const p Bool)",
   Declines "duplicate declaration for symbol 'p'"),
  ("get-value of an undeclared symbol", plain,
   "(set-logic QF_UF)(get-value (missing))",
   Declines "could not resolve symbol 'missing'"),
  ("pop below the base scope", plain,
   "(set-logic QF_UF)(pop 1)",
   Declines "cannot pop the base assertion scope"),
  ("push/pop scopes assertions", plain,
   "(set-logic QF_UF)(declare-const a Bool)(assert a)(push 1)\
   \(declare-const b Bool)(assert b)(pop 1)(assert true)",
   Parses 2),
  ("popped declaration is out of scope", plain,
   "(set-logic QF_UF)(push 1)(declare-const b Bool)(pop 1)(assert b)",
   Declines ""),
  ("reset-assertions keeps declarations", plain,
   "(set-logic QF_UF)(declare-const a Bool)(declare-const b Bool)\
   \(assert a)(push 1)(assert false)(reset-assertions)(pop 1)(assert b)",
   Parses 1),
  ("reset clears assertions and declarations", plain,
   "(set-logic QF_UF)(declare-const a Bool)(assert a)(reset)\
   \(set-logic QF_UF)(declare-const b Bool)(assert b)",
   Parses 1),
  ("query commands leave assertions alone", plain,
   "(set-logic QF_UF)(declare-const a Bool)(assert (! a :named A))\
   \(get-info :version)(get-option :print-success)(check-sat)\
   \(check-sat-assuming (a))(get-model)(get-value (a true))\
   \(get-assignment)(get-assertions)(get-unsat-assumptions)\
   \(get-unsat-core)(get-proof)",
   Parses 1),
  ("non-Bool assertion", plain,
   "(set-logic QF_LIA)\n(assert 1)\n",
   Declines "expected sort :bool"),
  ("ill-sorted declared-function argument", plain,
   "(set-logic ALL)(declare-fun f (Bool) Bool)(assert (f 0))",
   Declines "actual sort :int"),
  ("compound term in an as ascription", plain,
   "(set-logic QF_LIA)(assert (= (as (+ 1 2) Int) 3))",
   Declines "expected '_', found '+'"),
  ("qualified function result", plain,
   "(set-logic QF_UF)(declare-fun f (Bool) Bool)(assert ((as f Bool) true))",
   Parses 1),
  ("qualified result has the wrong element sort", plain,
   "(set-logic ALL)(assert (seq.in.re (seq.unit 1) \
   \((as seq.to.re (RegEx (Seq Bool))) (seq.unit 1))))",
   Declines "qualified identifier sort ascription mismatch"),
  ("@-prefixed user function", plain,
   "(set-logic ALL) (declare-const Bool Bool) \
   \(declare-fun @const (Int Bool) Bool) (assert (@const 0 Bool))",
   Parses 1),
  (* definitions *)
  ("define-fun is not an assertion", plain,
   "(set-logic QF_UF)(define-fun id ((p Bool)) Bool p)(assert (id true))\
   \(check-sat)",
   Parses 1),
  ("definitions over String add no assertions", plain,
   "(set-logic ALL)(define-const c String \"x\")\
   \(define-fun f ((s String)) Int (str.len s))\
   \(define-fun g ((i Int)) String (str.from_int i))\
   \(define-fun-rec r ((s String)) Int (str.len s))\
   \(define-funs-rec ((h ((s String)) Int) (k ((i Int)) String))\
   \ ((str.len s) (str.from_int i)))",
   Parses 0),
  ("recursive definitions need no termination", plain,
   "(set-logic QF_UF)(define-fun-rec f ((p Bool)) Bool (f p))\
   \(define-funs-rec ((g ((p Bool)) Bool) (h ((p Bool)) Bool)) \
   \((h p) (g p)))(assert (not (f true)))(check-sat)",
   Parses 1),
  ("define-funs-rec without bodies", plain,
   "(set-logic QF_LIA)(define-funs-rec ((f ((x Int)) Int)) ())",
   Declines "malformed recursive definition block"),
  ("binders, let, quoted symbols and division", plain,
   "(set-logic ALL)(declare-const |quoted symbol| Bool)\
   \(declare-const x Int)(define-const c Bool |quoted symbol|)\
   \(define-fun same ((x Bool)) Bool x)\
   \(assert (and (and (forall ((x Bool)) x) (let ((x true)) x)) \
   \(and (same |quoted symbol|) (= (div 7 0) (div 7 0)))))",
   Parses 1),
  (* sorts *)
  ("parametric declare-sort", plain,
   "(set-logic QF_UF)(declare-sort A 0)(declare-sort B 0)\
   \(declare-sort Box 1)(declare-sort Pair 2)(declare-const x1 (Box A))\
   \(declare-const x2 (Box A))(declare-const y (Box B))\
   \(declare-const p (Pair A B))(declare-const q (Pair B A))\
   \(assert (= x1 x2))(assert (= y y))(assert (= p p))(assert (= q q))",
   Parses 4),
  ("declared sort used with too few arguments", plain,
   "(set-logic QF_UF)(declare-sort A 0)(declare-sort Box 1)\
   \(declare-const bad Box)",
   Declines "declare-sort arity mismatch for 'Box': expected 1, actual 0"),
  ("FloatingPoint exponent width below 2", plain,
   "(set-logic QF_FP)(declare-const bad (_ FloatingPoint 1 24))\
   \(assert (= bad bad))",
   Declines "exponent width eb must be at least 2"),
  ("RegLan over a non-String sort", plain,
   "(set-logic QF_SLIA)(declare-const r (RegLan Bool))\
   \(assert (str.in_re \"a\" r))(check-sat)",
   Declines "RegLan sort argument must be String"),
  (* arithmetic and signatures *)
  ("Int argument to a Real operator", plain,
   "(set-logic QF_LIRA)(declare-const x Int)(declare-const y Real)\
   \(assert (= (+ x y) 3.0))",
   Parses 1),
  ("divisible and exponent with arrays", plain,
   "(set-logic QF_ALIA)(declare-const x Int)\
   \(declare-const a (Array Int Int))\
   \(assert (and ((_ divisible 3) (** x 2)) \
   \(= (select (store a x 7) x) 7)))",
   Parses 1),
  ("overloaded and indexed constants", plain,
   "(set-logic ALL)(assert (and (= 1 1) (= true true) \
   \(= ((_ extract 1 0) #b101) #b01) (= (as RNE RoundingMode) RNE) \
   \(= (as (_ +zero 3 5) (_ FloatingPoint 3 5)) (_ +zero 3 5))))",
   Parses 1),
  ("bit-vector signatures", plain,
   "(set-logic QF_BV)(declare-const a (_ BitVec 8))\
   \(declare-const b (_ BitVec 8))\
   \(assert (and (= (_ bv3 8) #x03) (= (concat #b1010 #b0101) a) \
   \(= ((_ extract 3 0) a) #b0011) (= (bvnot a) b) (= (bvneg a) b) \
   \(= (bvand a b) a) (= (bvor a b) a) (= (bvxor a b) a) \
   \(= (bvxnor a b) a) (= (bvadd a b) a) (= (bvmul a b) a) \
   \(= (bvudiv a b) a) (= (bvurem a b) a) (= (bvsub a b) a) \
   \(= (bvnand a b) a) (= (bvnor a b) a) (= (bvcomp a b) #b1) \
   \(= (bvsdiv a b) a) (= (bvsrem a b) a) (= (bvsmod a b) a) \
   \(= (bvshl a b) a) (= (bvlshr a b) a) (= (bvashr a b) a) \
   \(= ((_ repeat 2) #b10) #b1010) (= ((_ zero_extend 2) #b10) #b0010) \
   \(= ((_ sign_extend 2) #b10) #b1110) (= ((_ rotate_left 1) a) b) \
   \(= ((_ rotate_right 1) a) b) ((_ @bit_of 3) a) \
   \(= (@bbterm ((_ @bit_of 0) a) ((_ @bit_of 1) a) \
   \((_ @bit_of 2) a) ((_ @bit_of 3) a) ((_ @bit_of 4) a) \
   \((_ @bit_of 5) a) ((_ @bit_of 6) a) ((_ @bit_of 7) a)) a) \
   \(bvult a b) (bvule a b) (bvugt a b) (bvuge a b) \
   \(bvslt a b) (bvsle a b) (bvsgt a b) (bvsge a b) \
   \(= (ubv_to_int a) 0) (= (sbv_to_int a) 0) \
   \(= ((_ int_to_bv 8) 3) a) (bvnego a) (bvuaddo a b) (bvsaddo a b) \
   \(bvumulo a b) (bvsmulo a b) (bvusubo a b) (bvssubo a b) \
   \(bvsdivo a b)))",
   Parses 1),
  ("floating-point signatures", plain,
   "(set-logic QF_FP)(declare-const h Float16)(declare-const x Float32)\
   \(declare-const y Float32)(declare-const z Float32)\
   \(declare-const d Float64)(declare-const q Float128)\
   \(declare-const tiny (_ FloatingPoint 3 5))\
   \(declare-const rm RoundingMode)\
   \(assert (and (= roundNearestTiesToEven RNE) \
   \(= roundNearestTiesToAway RNA) (= roundTowardPositive RTP) \
   \(= roundTowardNegative RTN) (= roundTowardZero RTZ) (= rm RNA) \
   \(= h h) (= x x) (= d d) (= q q) (= tiny tiny) \
   \(= (_ +zero 8 24) (_ -zero 8 24)) (= (_ +oo 8 24) (_ -oo 8 24)) \
   \(= (_ NaN 8 24) (_ NaN 8 24)) \
   \(= (fp #b0 #x7f #b00000000000000000000000) x) \
   \(= (fp #b1 #xff #b00000000000000000000001) (_ NaN 8 24)) \
   \(= (fp.add RNA x y) x) (= (fp.sub RTZ x y) y) \
   \(= (fp.mul RNE x y) z) (= (fp.div RTP x y) z) \
   \(= (fp.fma RTN x y z) x) (= (fp.sqrt RNA x) y) \
   \(= (fp.roundToIntegral RNA x) x) (= (fp.rem x y) z) \
   \(= (fp.min x y) x) (= (fp.max x y) y) \
   \(= (fp.abs x) y) (= (fp.neg x) y) \
   \(fp.leq x y z) (fp.lt x y z) (fp.geq z y x) \
   \(fp.gt z y x) (fp.eq x y) \
   \(fp.isNormal x) (fp.isSubnormal x) (fp.isZero x) \
   \(fp.isInfinite x) (fp.isNaN x) (fp.isNegative x) \
   \(fp.isPositive x) \
   \(= ((_ to_fp 8 24) #x3f800000) x) \
   \(= ((_ to_fp 11 53) RNA x) d) \
   \(= ((_ to_fp 15 113) RNA d) q) \
   \(= ((_ to_fp 8 24) RTP 1.0) x) \
   \(= ((_ to_fp 8 24) RTN #xff) x) \
   \(= ((_ to_fp_unsigned 8 24) RNA #xff) x) \
   \(= ((_ fp.to_ubv 8) RNA x) #x00) \
   \(= ((_ fp.to_sbv 8) RNA x) #x00) \
   \(= (fp.to_real x) 0.0)))",
   Parses 1),
  ("string and regex signatures", plain,
   "(set-logic QF_SLIA)(declare-const s String)(declare-const t String)\
   \(declare-const u String)\
   \(assert (and (= (str.++ s t) s) (= (str.len s) 0) \
   \(str.< s t) (str.<= s t) (= (str.at s 0) t) \
   \(= (str.substr s 0 1) t) \
   \(str.prefixof s t) (str.suffixof s t) (str.contains s t) \
   \(= (str.indexof s t 0) 0) (= (str.replace s t u) s) \
   \(= (str.replace_all s t u) s) (str.is_digit s) \
   \(= (str.to_code s) 0) (= (str.from_code 65) s) \
   \(= (str.to_int s) 0) (= (str.from_int 65) s) \
   \(= (str.replace_re s (str.to_re t) u) s) \
   \(= (str.replace_re_all s (str.to_re t) u) s) \
   \(= (_ char #x41) s) (str.in_re s re.none) (str.in_re s re.all) \
   \(str.in_re s re.allchar) \
   \(str.in_re s (re.++ (str.to_re s) (str.to_re t))) \
   \(str.in_re s (re.union (str.to_re s) (str.to_re t))) \
   \(str.in_re s (re.inter (str.to_re s) (str.to_re t))) \
   \(str.in_re s (re.diff (str.to_re s) (str.to_re t))) \
   \(str.in_re s (re.comp (str.to_re t))) \
   \(str.in_re s (re.* (str.to_re t))) \
   \(str.in_re s (re.+ (str.to_re t))) \
   \(str.in_re s (re.opt (str.to_re t))) \
   \(str.in_re s (re.range s t)) \
   \(str.in_re s ((_ re.^ 2) (str.to_re t))) \
   \(str.in_re s ((_ re.loop 1 3) (str.to_re t)))))",
   Parses 1),
  ("sequence, set and bag signatures", plain,
   "(set-logic ALL)(declare-const xs (Seq Int))(declare-const ys (Seq Int))\
   \(declare-const s (Set Int))(declare-const b (Bag Int))\
   \(assert (and (= (seq.++ xs ys) xs) (= (seq.len xs) 0) \
   \(seq.contains xs ys) (set.member 1 (set.insert 1 s)) \
   \(set.subset (set.union s s) (set.inter s s)) \
   \(= (bag.count 1 (bag.union_disjoint b b)) 0)))",
   Parses 1),
  (* strings *)
  ("unicode escapes in string literals", plain,
   "(set-logic QF_UF)\
   \(assert (= \"A\\u0042\\u{1f642}\" \"A\\u{42}\\u{1F642}\"))",
   Parses 1),
  ("out-of-range braced escape stays verbatim", plain,
   "(set-logic QF_SLIA)(assert (= \"\\u{30000}\" \"\\u005Cu{30000}\"))",
   Parses 1),
  ("out-of-range indexed char", plain,
   "(set-logic ALL)(assert (= (_ char #x30000) \"\"))",
   Declines "could not resolve indexed symbol 'char'"),
  ("String declarations", plain,
   "(set-logic ALL)(declare-const s String)(declare-fun t () String)\
   \(declare-fun f (String Int) String)(declare-fun g (String) Int)\
   \(assert (distinct s t))(check-sat)",
   Parses 1),
  ("Z3 proof-internal Char sort", plain,
   "(set-logic QF_S)(declare-const x String)(declare-const ch Char)\
   \(assert (= ch ch))",
   Declines "failed to parse 'Char'"),
  (* lambda and higher-order application *)
  ("lambda abstraction", plain,
   "(set-logic ALL)(assert (= (lambda ((x Int)) (+ x 1)) \
   \(lambda ((renamed Int)) (+ renamed 1))))",
   Parses 1),
  ("ill-sorted lambda body", plain,
   "(set-logic ALL)(assert (= (lambda ((x Int)) (+ x true)) \
   \(lambda ((y Int)) y)))",
   Declines "could not resolve symbol '+'"),
  ("quoted lambda is an ordinary symbol", plain,
   "(set-logic QF_LIA)(declare-fun |lambda| (Int) Int)\
   \(assert (= (|lambda| 1) 1))",
   Parses 1),
  ("empty lambda binder list", plain,
   "(set-logic ALL)(assert (= (lambda () true) true))",
   Declines "lambda requires at least one sorted variable"),
  ("apply operators _ and @", plain,
   "(set-logic ALL)(declare-const f (-> Int Int Int))\
   \(assert (= (_ f 1 2) (@ f 1 2)))\
   \(assert (= (_ (lambda ((x Int)) (+ x 1)) 2) \
   \(@ (lambda ((renamed Int)) (+ renamed 1)) 2)))",
   Parses 2),
  ("apply through selects, definitions and selectors", plain,
   "(set-logic ALL)(declare-const a (Array Int (-> Int Bool)))\
   \(assert (_ (select a 0) 1))\
   \(define-fun use ((g (-> Int Bool))) Bool (_ g 0))\
   \(assert (use (lambda ((x Int)) true)))\
   \(declare-const real_indices (Array Real Bool))\
   \(assert (select real_indices 1))(assert (= (ite true 1 2.0) 1.0))\
   \(declare-datatype D ((mkD (getF (-> Int Bool)))))\
   \(declare-const d D)(assert (_ (getF d) 1))\
   \(declare-datatype Box (par (T) ((box (value T)))))\
   \(declare-const b (Box (-> Int Bool)))(assert (_ (value b) 1))\
   \(declare-const mixed (-> Int Real Bool))\
   \(assert (= (_ mixed 1 2) (@ mixed 1 2)))",
   Parses 7),
  ("apply to a wrong-sorted argument", plain,
   "(set-logic ALL)(declare-const f (-> Int Bool))(assert (_ f true))",
   Declines "apply operator '_' argument 1 sort mismatch"),
  ("array cannot define a map-sorted value", plain,
   "(set-logic ALL)(declare-const a (Array Int Bool))\
   \(define-const f (-> Int Bool) a)",
   Declines "surface sort mismatch"),
  ("indexed family wins over a declared map", plain,
   "(set-logic ALL)(declare-const extract (-> Int Int Int))\
   \(assert (= (_ extract 3 0) 0))",
   Declines "could not resolve indexed symbol 'extract'"),
  ("apply operator outside a higher-order theory", plain,
   "(set-logic QF_UF)(declare-const f (-> Bool Bool))\
   \(declare-fun |@| ((-> Bool Bool) Bool) Bool)(assert (@ f true))",
   Declines "is unavailable in the selected theory"),
  ("partial application of map-sorted constants", plain,
   "(set-logic ALL)(declare-const f (-> Int Bool Real))\
   \(declare-const residual (-> Bool Real))\
   \(assert (= (f 1) residual))(assert (= (f 1 true) (_ f 1 true)))\
   \(assert (= ((f 1) true) (f 1 true)))",
   Parses 3),
  ("ranked function partially applied", plain,
   "(set-logic ALL)(declare-fun g (Int Bool) Real)\
   \(assert (= (g 0) (lambda ((b Bool)) 0.0)))",
   Declines "function symbol 'g' of rank 2 cannot be partially applied"),
  ("higher-order logic accepts lambda", plain,
   "(set-logic HO_QF_UF)\
   \(assert (= (lambda ((x Bool)) x) (lambda ((y Bool)) y)))",
   Parses 1),
  ("extract with reversed indices", plain,
   "(set-logic QF_BV)(declare-const w (_ BitVec 8))\
   \(assert (= ((_ extract 3 5) w) w))",
   Declines "could not resolve indexed symbol 'extract'"),
  (* arrays *)
  ("Array sort with one argument", plain,
   "(set-logic QF_AX)(declare-sort I 0)(declare-const bad (Array I))",
   Declines "ArraysEx Array sort arity mismatch"),
  ("select with a wrong index sort", plain,
   "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)\
   \(declare-const a (Array I E))(declare-const e E)\
   \(assert (= (select a e) e))",
   Declines "ArraysEx select index sort mismatch"),
  ("store with a wrong value sort", plain,
   "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)\
   \(declare-const a (Array I E))(declare-const i I)\
   \(assert (= (store a i i) a))",
   Declines "ArraysEx store value sort mismatch"),
  ("read over write", plain,
   "(set-logic QF_AX)(declare-sort I 0)(declare-sort E 0)\
   \(declare-const a (Array I E))(declare-const i I)(declare-const e E)\
   \(assert (= (select (store a i e) i) e))",
   Parses 1),
  ("Z3 array map with ranked operators",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const a (Array Int Int))\
   \(declare-const b (Array Int Int))(declare-fun f (Int) Int)\
   \(assert (= (select ((_ map (+ (Int Int) Int)) a b) 5) \
   \(+ (select a 5) (select b 5))))\
   \(assert (= (select ((_ map (f (Int) Int)) a) 5) (f (select a 5))))\
   \(assert (= (select ((_ map f) a) 5) (f (select a 5))))",
   Parses 3),
  ("Z3 array map with a wrong result sort",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const a (Array Int Int))\
   \(assert (= (select ((_ map (- (Int) Bool)) a) 5) 0))",
   Declines "function result sort does not match rank"),
  ("Z3 store coerces Int to Real",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const a (Array Real Real))(declare-const i Int)\
   \(declare-const v Int)\
   \(assert (= (store a i v) (store a (to_real i) (to_real v))))",
   Parses 1),
  ("Z3 lambda as array",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const f (Array Int Int))\
   \(declare-fun consume ((Array Int Int)) Bool)(declare-const c Bool)\
   \(assert (= f (lambda ((x Int)) (+ x 1))))\
   \(assert (= (select (lambda ((x Int)) (+ x 1)) 2) 3))\
   \(assert (= (store (lambda ((x Int)) (+ x 1)) 0 5) f))\
   \(assert (= (ite c f (lambda ((x Int)) (+ x 1))) f))\
   \(assert (consume (lambda ((x Int)) x)))",
   Parses 5),
  ("cvc5 keeps arrays and lambdas apart",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const f (Array Int Int))\
   \(declare-fun consume ((Array Int Int)) Bool)(declare-const c Bool)\
   \(assert (= f (lambda ((x Int)) (+ x 1))))",
   Declines ""),
  ("finite-set logic excludes arrays", plain,
   "(set-logic QF_UFLIAFS)(declare-const a (Array Int Int))\
   \(assert (= (select a 0) 0))(check-sat)",
   Declines "Array"),
  (* solver dialects of sequences, sets and bags *)
  ("seq.mapi over nested arrays", plain,
   "(set-logic ALL)(declare-const cb (Array Int (Array Int Bool)))\
   \(assert (= (seq.mapi cb 0 (seq.unit 1)) (seq.unit true)))",
   Parses 1),
  ("Z3 seq.mapi over nested arrays",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const cb (Array Int (Array Int Bool)))\
   \(assert (= (seq.mapi cb 0 (seq.unit 1)) (seq.unit true)))",
   Declines "seq.mapi callback sort mismatch"),
  ("Z3 has no seq.update",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const xs (Seq Int))\
   \(assert (= (seq.update xs 0 xs) xs))",
   Declines ""),
  ("Z3 has no set.member",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const s (Set Int))(assert (set.member 0 s))",
   Declines ""),
  ("cvc5 has no Z3 union",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const s (Set Int))(assert (= (union s s) s))",
   Declines ""),
  ("Z3 has no Bag",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const b (Bag Int))(assert (= b b))",
   Declines ""),
  (* the solvers' own conventions *)
  ("cvc5 lexes a signed numeral",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false},
   "(set-logic QF_LIA)(declare-const x Int)(assert (= x -1))",
   Parses 1),
  ("Z3 starts in logic ALL without set-logic",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(declare-const s (Array Int Bool))(assert (select s 0))\
   \(assert (> (* 2.5 (to_real 2)) 1.0))",
   Parses 2),
  ("cvc5 starts in logic ALL without set-logic",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false},
   "(declare-const s (Set Int))(assert (set.member 0 s))",
   Parses 1),
  ("plain parsing needs set-logic", plain,
   "(declare-const x Int)(assert (= x 0))",
   Declines "before set-logic"),
  ("Z3 multi-index arrays",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(define-sort A () (Array Int Bool Real))\
   \(declare-const a A)(declare-const i Int)\
   \(assert (= (select (store a i true 1) i true) 1.0))\
   \(assert (= ((as const A) 2.5) (lambda ((x Int) (y Bool)) 2.5)))\
   \(assert (= (select ((_ map (+ (Real Real) Real)) a a) 0 false) 0.0))",
   Parses 3),
  ("Z3 multi-index select takes every index",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const a (Array Int Int Int))\
   \(assert (= (select a 0) a))",
   Declines "ArraysEx select arity mismatch: expected 3"),
  ("Array sort with three arguments", plain,
   "(set-logic QF_AX)(declare-sort I 0)(declare-const bad (Array I I I))",
   Declines "ArraysEx Array sort arity mismatch"),
  ("cvc5 complement and universe over an infinite sort",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = false},
   "(set-logic ALL)(declare-const s (Set Int))\
   \(assert (= (set.complement s) (as set.universe (Set Int))))",
   Parses 1),
  (* datatypes *)
  ("recursive datatype declaration", plain,
   "(set-logic ALL)\
   \(declare-datatype List ((nil) (cons (head Int) (tail List))))\
   \(check-sat)",
   Parses 0),
  ("datatype selector and tester", plain,
   "(set-logic ALL)\
   \(declare-datatype Pair ((mk-pair (left Int) (right Bool))))\
   \(declare-const p Pair)(assert (and ((_ is mk-pair) p) \
   \(= (left (mk-pair 3 true)) 3) (right p)))",
   Parses 1),
  ("mutual datatypes", plain,
   "(set-logic ALL)(declare-datatypes ((Tree 0) (Forest 0)) \
   \(((leaf) (node (children Forest))) \
   \((nilF) (consF (head Tree) (tail Forest)))))\
   \(assert (and ((_ is node) (node nilF)) \
   \(= (head (consF leaf nilF)) leaf)))",
   Parses 1),
  ("elaborated parametric datatype", elaborating,
   "(set-logic ALL)\
   \(declare-datatype BoxA2_09 (par (T) ((boxA2_09 (valueA2_09 T)))))\
   \(declare-const biA2_09 (BoxA2_09 Int))\
   \(declare-const bbA2_09 (BoxA2_09 Bool))\
   \(assert (and (= (valueA2_09 (boxA2_09 1)) 1) \
   \((_ is boxA2_09) biA2_09)))\
   \(assert (and (= (valueA2_09 (boxA2_09 true)) true) \
   \((_ is boxA2_09) bbA2_09)))",
   Parses 2),
  ("elaborated nested match", elaborating,
   "(set-logic ALL)(declare-datatype MatchTreeA2_16 \
   \((leafA2_16 (valueA2_16 Int)) (nodeA2_16 (leftA2_16 MatchTreeA2_16) \
   \(rightA2_16 MatchTreeA2_16)) (emptyA2_16)))\
   \(declare-const tA2_16 MatchTreeA2_16)(declare-const xA2_16 Bool)\
   \(assert (= (match tA2_16 (((leafA2_16 xA2_16) xA2_16) \
   \((nodeA2_16 lA2_16 rA2_16) (match lA2_16 \
   \(((leafA2_16 yA2_16) yA2_16) (fallbackA2_16 0)))) \
   \(emptyA2_16 2))) 0))\
   \(assert (= (match tA2_16 ((emptyA2_16 0) (defaultA2_16 1))) 1))",
   Parses 2),
  ("non-exhaustive elaborated match", elaborating,
   "(set-logic ALL)\
   \(declare-datatype MatchColorA2_16 ((redA2_16) (greenA2_16)))\
   \(declare-const cA2_16 MatchColorA2_16)\
   \(assert (= (match cA2_16 ((redA2_16 0))) 0))",
   Declines "non-exhaustive match"),
  ("unknown match constructor", elaborating,
   "(set-logic ALL)\
   \(declare-datatype MatchColorA2_16 ((redA2_16) (greenA2_16)))\
   \(declare-const cA2_16 MatchColorA2_16)\
   \(assert (= (match cA2_16 (((blueA2_16 xA2_16) 0) \
   \(fallbackA2_16 1))) 1))",
   Declines "unknown match constructor 'blueA2_16'"),
  ("non-exhaustive placeholder match", plain,
   "(set-logic ALL)(declare-datatype MatchPlaceholderBox \
   \(par (T) ((mkMatchPlaceholderBox (valueMatchPlaceholderBox T)) \
   \(emptyMatchPlaceholderBox))))\
   \(declare-const pMatchPlaceholder (MatchPlaceholderBox Int))\
   \(assert (= (match pMatchPlaceholder \
   \(((mkMatchPlaceholderBox xMatchPlaceholder) xMatchPlaceholder))) 0))",
   Declines "non-exhaustive match"),
  ("selector result against a different surface sort", elaborating,
   "(set-logic ALL)(declare-datatype D ((mk (field (Array Int Bool)))))\
   \(define-fun bad ((d D)) (Set Int) (field d))",
   Declines "surface sort mismatch"),
  ("unknown datatype field sort", elaborating,
   "(set-logic ALL)\
   \(declare-datatype InvalidBox ((invalid (bad MissingSort))))",
   Declines "unknown datatype selector sort 'MissingSort'"),
  ("select on a map-valued datatype field", elaborating,
   "(set-logic ALL)\
   \(declare-datatype ArrayBox ((wrap (value (Array Int Bool)))))\
   \(declare-const f (-> Int Bool))(declare-const s (Set Int))\
   \(assert (select (value (wrap f)) 1))",
   Declines "ArraysEx select requires an Array sort"),
  ("select on a placeholder datatype field", plain,
   "(set-logic ALL)\
   \(declare-datatype FieldBox (par (A) ((box (field A)))))\
   \(declare-const a (FieldBox (Array Int Bool)))\
   \(assert (match a (((box x) (select x 1)))))",
   Declines "ArraysEx select requires an Array sort"),
  ("cvc5 indexed map over a constructor",
   {dict_logic = NONE, solver = SOME "cvc5", elaborate_datatypes = true},
   "(set-logic ALL)\
   \(declare-datatype ArrayBox ((wrap (value (Array Int Bool)))))\
   \(declare-const f (-> Int Bool))(declare-const s (Set Int))\
   \(declare-const a (Array Int (-> Int Bool)))\
   \(assert (= ((_ map wrap) a) ((_ map wrap) a)))",
   Declines "could not resolve indexed symbol 'map'"),
  ("selector name shared across mutual datatypes", elaborating,
   "(set-logic ALL)(declare-datatypes ((D 0) (E 0)) \
   \(((mkD (v Int) (e E))) ((stopE) (mkE (v Bool) (d D)))))\
   \(declare-const x E)(assert (v x))",
   Declines "attempt to match different tyops"),
  ("Z3 selector name shared across mutual datatypes",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = true},
   "(set-logic ALL)(declare-datatypes ((D 0) (E 0)) \
   \(((mkD (v Int) (e E))) ((stopE) (mkE (v Bool) (d D)))))\
   \(declare-const x E)(assert (v x))",
   Parses 1),
  ("Z3 map of a constructor with the wrong rank",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = true},
   "(set-logic ALL)\
   \(declare-datatype Ranked ((mk (field (-> Int Int Bool)))))\
   \(declare-const a (Array Int (Array Int (Array Int Bool))))\
   \(assert (= ((_ map mk) a) ((_ map mk) a)))",
   Declines "ArraysEx map no matching rank for function 'mk'"),
  ("selector named like a built-in",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = true},
   "(set-logic ALL)\
   \(declare-datatype SelectBox ((selectBox (select Int))))\
   \(declare-const a (Array Int Bool))(assert (select a 0))\
   \(assert (= (select (selectBox 1)) 1))\
   \(assert (select (lambda ((i Int) (j Int)) true) 0 0))\
   \(assert (let ((select (lambda ((i Int)) (= i 0)))) (select 0)))",
   Parses 4),
  ("selector named select does not enable arrays",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = true},
   "(set-logic QF_DT)\
   \(declare-datatype BoolBox ((boolBox (select Bool))))\
   \(assert (select (lambda ((i Bool) (j Bool)) true) false false))",
   Declines "select is unavailable"),
  ("declaration clashing with a selector",
   {dict_logic = NONE, solver = SOME "Z3", elaborate_datatypes = true},
   "(set-logic ALL)(declare-const v Bool)\
   \(declare-datatype D ((mk (v Int))))(declare-fun v (Bool Bool) Bool)",
   Declines "duplicate declaration")
]

(* The checked driver's cvc5 script translation uses relative universes
   and retains finiteness only where the query can use it. *)
val _ = block (fn () =>
  let
    datatype expectation = Sat | Unsat | Unknown | RefusesCardinality
    fun queries text =
      case SmtLib_Parser.typecheck_script_for_checked_driver
             "cvc5" (SmtLib_Parser.parse_script_string text) of
        (state, NONE) => #queries state
      | (_, SOME e) => raise Feedback.HOL_ERR e
    fun query text =
      case queries text of
        [SmtLib_Parser.QueryCheckSat
          {assertions, local_definitions, transfer_hypotheses, ...}] =>
          (transfer_hypotheses,
           boolSyntax.mk_neg
             (boolSyntax.list_mk_conj (local_definitions @ assertions)))
      | _ => die "expected one check-sat query"
    fun check (label, text, hypotheses, expected) =
      let
        val _ = testutils.tprint ("cvc5 Set script: " ^ label)
        val goal = query text
        val _ = if length (#1 goal) = hypotheses then () else
          die (Int.toString (length (#1 goal)) ^ " hypotheses")
        val matches =
          if not (CVC.is_configured ()) then true
          else
            (case (expected, CVC.CVC_SMT_CPC_Prover goal) of
               (Sat, SolverSpec.SAT _) => true
             | (Unknown, SolverSpec.UNKNOWN _) => true
             | (Unsat, SolverSpec.UNSAT (SOME thm)) =>
                 (Library.check_oracle_tags "selftest" label thm; true)
             | _ => false)
            handle Feedback.HOL_ERR e =>
              case expected of
                RefusesCardinality =>
                  String.isSubstring "requires a finiteness-entailing cvc5 goal"
                    (Feedback.message_of e)
              | _ => raise Feedback.HOL_ERR e
      in
        if matches then testutils.OK () else die "unexpected solver result"
      end
    fun has_finite term =
      Lib.can (HolKernel.find_term pred_setSyntax.is_finite) term

    val () = List.app check [
      ("relative Int universe",
       "(set-logic ALL)\
       \(assert (not (set.member 0 (as set.universe (Set Int)))))\
       \(check-sat)",
       1, Sat),
      ("relative Bool universe",
       "(set-logic ALL)\
       \(assert (not (set.member true (as set.universe (Set Bool)))))\
       \(check-sat)",
       1, Sat),
      ("literal need not be in the universe",
       "(set-logic ALL)(declare-const s (Set Int))\
       \(assert (not (set.subset (set.singleton 7)\
       \(as set.universe (Set Int)))))\
       \(check-sat)",
       3, Sat),
      ("declared function results are in the universe",
       "(set-logic ALL)\
       \(declare-fun f (Int) (Set Bool))\
       \(assert (not (set.subset (f 0) (as set.universe (Set Bool)))))\
       \(check-sat)",
       3, Unsat),
      ("a complement can omit unmentioned elements",
       "(set-logic ALL)\
       \(declare-const cs (Set Int))\
       \(assert (= cs (set.complement (set.singleton 7))))\
       \(assert (not (set.member 8 cs)))(check-sat)",
       3, Sat),
      ("unconstrained self-complements",
       "(set-logic ALL)(declare-const a (Set Int))\
       \(declare-const b (Set Real))\
       \(assert (and (= a (set.complement a)) (= b (set.complement b))))\
       \(check-sat)",
       6, Sat),
      ("self-complements with a member",
       "(set-logic ALL)\
       \(declare-const a (Set Int))\
       \(declare-const b (Set Real))\
       \(assert (and (= a (set.complement a)) (= b (set.complement b))))\
       \(assert (set.member 0 a))(check-sat)",
       6, Unsat),
      ("no cardinality of a set that may be infinite",
       "(set-logic HO_ALL)\
       \(declare-const cs (Set Int))\
       \(assert (= cs (set.comprehension ((x Int)) true x)))\
       \(assert (= (set.card cs) 1))(check-sat)",
       0, RefusesCardinality),
      ("cardinality of a declared finite set",
       "(set-logic ALL)(declare-const cs (Set Int))\
       \(assert (= (set.card cs) 2))(check-sat)",
       1, Sat),
      ("quantified membership does not establish finiteness",
       "(set-logic ALL)\
       \(declare-const s (Set Int))\
       \(declare-const t (Set Int))\
       \(assert (forall ((x Int)) (=> (set.member x s) (set.member x t))))\
       \(assert (not (forall ((x Int)) (set.member x t))))\
       \(assert (forall ((x Int)) (exists ((x Int)) (set.member x t))))\
       \(assert (> (set.card s) (set.card t)))(check-sat)",
       0, RefusesCardinality),
      ("finite-sort cardinality in a quantified query",
       "(set-logic ALL)(declare-const s (Set Bool))\
       \(assert (forall ((x Int)) (= x x)))\
       \(assert (= (set.card s) 2))(check-sat)",
       1, Sat),
      ("quantified Set witnesses belong to the universe",
       "(set-logic ALL)(assert (exists ((s (Set Bool)))\
       \  (not (set.subset s (as set.universe (Set Bool))))))(check-sat)",
       1, Unsat),
      ("an Array binder shadows a Set Bool binder",
       "(set-logic ALL)\
       \(assert (not (set.member true (as set.universe (Set Bool)))))\
       \(assert (not (set.member false (as set.universe (Set Bool)))))\
       \(assert (exists ((s (Set Bool)) (s (Array Bool Bool)))\
       \  (select s true)))(check-sat)",
       1, Sat),
      ("negated existential membership",
       "(set-logic ALL)(assert (not (exists ((x Int))\
       \  (not (set.member x (as set.universe (Set Int)))))))(check-sat)",
       0, Unknown),
      ("guarded universal membership",
       "(set-logic ALL)(declare-const s (Set Int))\
       \(assert (forall ((x Int)) (=> (>= x 0) (set.member x s))))\
       \(check-sat)",
       0, Unknown),
      ("negated existential with an arithmetic guard",
       "(set-logic ALL)(declare-const s (Set Int))\
       \(assert (not (exists ((x Int)) (and (>= x 0)\
       \  (not (set.member x s))))))(check-sat)",
       0, Unknown),
      ("finite-result comprehension with an infinite input sort",
       "(set-logic HO_ALL)(declare-const s (Set Int))\
       \(assert (not (set.member true (set.comprehension ((x Int))\
       \  (not (set.member x s)) true))))(check-sat)",
       0, Unknown),
      ("comprehension with a cross-sort predicate",
       "(set-logic HO_ALL)(declare-const s (Set Real))\
       \(assert (= (set.comprehension ((x Int))\
       \  (not (set.member (to_real x) s)) 0) (as set.empty (Set Int))))\
       \(check-sat)",
       0, Unknown),
      ("comprehension Set witnesses belong to the universe",
       "(set-logic HO_ALL)(assert (set.member 0\
       \  (set.comprehension ((s (Set Bool)))\
       \    (not (set.subset s (as set.universe (Set Bool)))) 0)))\
       \(check-sat)",
       1, Unsat)
    ]

    val () = testutils.tprint "cvc5 Set script: unqualified universe"
    val (hypotheses, assertion) = query
      "(set-logic ALL)\
      \(assert (= set.universe (as set.universe (Set Bool))))(check-sat)"
    val (lhs, rhs) = boolSyntax.dest_eq (boolSyntax.dest_neg assertion)
    val () = if Term.is_var lhs andalso Term.aconv lhs rhs andalso
                length hypotheses = 1
      then testutils.OK () else die "expected the same relative universe"

    val () = testutils.tprint "cvc5 Set script: distinct surface sorts"
    val () = case queries
      "(set-logic HO_ALL)(declare-const a (Array Int Bool))\
      \(declare-const s (Set (Array Int Bool)))(assert (set.member a s))\
      \(assert (= (as set.universe (Set (Array Int Bool))) s))\
      \(assert (= (as set.universe (Set (-> Int Bool)))\
      \          (as set.empty (Set (-> Int Bool)))))(check-sat)" of
      [SmtLib_Parser.QueryCheckSat
        {assertions = [_, array_eq, function_eq], transfer_hypotheses, ...}] =>
        let
          val (array_universe, s) = boolSyntax.dest_eq array_eq
          val (function_universe, _) = boolSyntax.dest_eq function_eq
          val subsets = List.filter pred_setSyntax.is_subset transfer_hypotheses
        in
          if not (Term.aconv array_universe function_universe) andalso
             ListPair.allEq (Lib.uncurry Term.aconv)
               (subsets, [pred_setSyntax.mk_subset (s, array_universe)])
          then testutils.OK () else die "distinct surface sorts share a universe"
        end
    | _ => die "expected one check-sat with three assertions"

    val () = testutils.tprint "cvc5 Set script: existential comprehension"
    val (hypotheses, assertion) = query
      "(set-logic HO_ALL)\
      \(assert (exists ((s (Set Int)))\
      \(= s (set.comprehension ((x Int)) true x))))(check-sat)"
    val () = if null hypotheses andalso not (has_finite assertion)
      then testutils.OK () else die "unexpected finiteness constraint"

    val () = testutils.tprint "cvc5 Set script: universal membership"
    val () = List.app (fn text =>
      let val (hypotheses, _) = query text in
        if null hypotheses then () else die "unexpected finiteness assumption"
      end)
      ["(set-logic ALL)\
       \(assert (forall ((x Int)) (set.member x\
       \  (as set.universe (Set Int)))))(check-sat)",
       "(set-logic ALL)(declare-const s (Set Int))\
       \(assert (forall ((x Int)) (set.member (* 2 x) s)))(check-sat)",
       "(set-logic ALL)(assert (forall ((x Int) (b (Set Bool)))\
       \  (and (set.member x (as set.universe (Set Int)))\
       \       (or (set.member true b) (not (set.member true b))))))\
       \(check-sat)",
       "(set-logic ALL)(assert (forall ((x Int))\
       \  (let ((u (as set.universe (Set Int))) (y x)) (set.member y u))))\
       \(check-sat)",
       "(set-logic ALL)\
       \(define-fun covers () Bool (forall ((x Int))\
       \  (set.member x (as set.universe (Set Int)))))\
       \(assert covers)(check-sat)",
       "(set-logic HO_ALL)(assert (forall ((x Int))\
       \  (let ((f (lambda ((n Int)) (+ x n))))\
       \    (set.member (@ f 0) (as set.universe (Set Int))))))\
       \(check-sat)"]
    val () = testutils.OK ()

    val () = testutils.tprint "Set script: neutral comprehension guard"
    val text = "(set-logic HO_ALL)\
      \(assert (set.member 0 (set.comprehension ((s (Set Int)))\
      \  (= s (as set.universe (Set Int))) 0)))(check-sat)"
    val neutral = SmtLib_Parser.typecheck_script_with_options
      SmtLib_Parser.default_typecheck_options
      (SmtLib_Parser.parse_script_string text)
    val (_, assertion) = query text
    val () =
      if List.exists has_finite (#assertions neutral) andalso
         not (has_finite assertion)
      then testutils.OK () else die "unexpected comprehension guard"

    val () = testutils.tprint "cvc5 Set script: infinite mapped alias"
    val (hypotheses, _) = query
      "(set-logic HO_ALL)\
      \(declare-const b (Set Real))\
      \(declare-const a (Set Int))\
      \(declare-const bs (Set Bool))\
      \(define-fun alias () (Set Int) a)\
      \(assert (= b (set.map (lambda ((x Int)) (to_real x)) alias)))\
      \(assert (= a (set.comprehension ((x Int)) true x)))\
      \(assert (set.member true bs))(check-sat)"
    val () = case hypotheses of
      [hyp] =>
        if Term.aconv hyp (pred_setSyntax.mk_finite
          (Term.mk_var ("bs", Type.--> (Type.bool, Type.bool))))
        then testutils.OK () else die "unexpected finiteness assumption"
    | _ => die "unexpected number of finiteness assumptions"

    val () = testutils.tprint "cvc5 Set script: quantified universes in scope"
    val checks = queries
      "(set-logic HO_ALL)\
      \(assert (forall ((a (Set (Array Int Bool)))\
      \                 (f (Set (-> Int Bool)))) (= a a)))\
      \(check-sat)(push 1)\
      \(assert (= (as set.universe (Set (Array Int Bool)))\
      \           (as set.empty (Set (Array Int Bool)))))\
      \(check-sat)(push 1)\
      \(assert (= (as set.universe (Set (-> Int Bool)))\
      \           (as set.empty (Set (-> Int Bool)))))\
      \(check-sat)(pop 2)(check-sat)"
    fun correct_guards (count, SmtLib_Parser.QueryCheckSat
          {assertions = quantifier :: universe_eqs, ...}) =
          let
            val (vars, body) = boolSyntax.strip_forall quantifier
            val (guards, _) = boolSyntax.strip_imp body
            val expected = ListPair.map
              (fn (var, eq) => pred_setSyntax.mk_subset
                (var, boolSyntax.lhs eq)) (vars, universe_eqs)
          in
            length universe_eqs = count andalso
            ListPair.allEq (Lib.uncurry Term.aconv) (guards, expected)
          end
      | correct_guards _ = false
    val () =
      if ListPair.allEq correct_guards ([0, 1, 2, 0], checks) then
        testutils.OK ()
      else die "unexpected quantified universe guard"

    val () = testutils.tprint "cvc5 Set script: lambda guards follow scope"
    val checks = queries
      "(set-logic HO_ALL)\
      \(declare-const a (Set Int))\
      \(assert (forall ((p Bool)) (= p p)))\
      \(assert (@ (lambda ((s (Set Int))) (set.member 0 s)) a))\
      \(check-sat)(push 1)\
      \(assert (= a (set.comprehension ((x Int)) true x)))(check-sat)\
      \(pop 1)(check-sat)"
    fun guarded (SmtLib_Parser.QueryCheckSat {assertions, ...}) =
          List.exists has_finite assertions
      | guarded _ = die "expected check-sat query"
  in
    if List.map guarded checks = [true, false, true] then testutils.OK ()
    else die "lambda finiteness guards did not follow scope"
  end)

(* The checked drivers report a standard construct that the solver's
   dialect lacks as a logic fragment violation, not as a parse error. *)
val _ = block (fn () =>
  let
    val _ = testutils.tprint
      "Z3 driver dialect: HO-Core application outside QF_AUFLIA"
    val script = SmtLib_Parser.parse_script_string
      "(set-logic QF_AUFLIA)(declare-const f (-> Int Bool))\
      \(assert (_ f 0))(check-sat)"
    val (state, error) =
      SmtLib_Parser.typecheck_script_for_checked_driver "Z3" script
    val diagnostic =
      SmtLib_Logics.fragment_violation_diagnostic (#logic state)
        (#surface_flags state)
        (SmtLib_Parser.query_fragment_terms (#queries state))
  in
    case (diagnostic, error) of
      (SOME text, SOME _) =>
        if String.isSubstring
             "higher-order construct (apply operator) is outside logic \
             \fragment QF_AUFLIA" text
        then testutils.OK ()
        else die text
    | (NONE, _) => die "no fragment violation"
    | (_, NONE) => die "accepted under QF_AUFLIA"
  end
  handle Feedback.HOL_ERR e => die (Feedback.message_of e))

val _ = block (fn () =>
  let
    fun check (label, options, script, expected) =
      let
        val _ = testutils.tprint ("SMT-LIB parser: " ^ label)
        val outcome = Parses (length (#assertions (parse_script options
            script)))
          handle Feedback.HOL_ERR e => Declines (Feedback.message_of e)
      in
        case (expected, outcome) of
          (Parses n, Parses m) =>
            if n = m then testutils.OK ()
            else die (Int.toString m ^ " assertions")
        | (Declines text, Declines message) =>
            if String.isSubstring text message then testutils.OK ()
            else die message
        | (Parses _, Declines message) => die message
        | (Declines _, Parses _) => die "accepted"
      end
  in
    List.app check parser_rows
  end)

val _ = block (fn () =>
  let
    open SmtLib_Parser
    val _ = testutils.tprint "SMT-LIB file tokens and spans across blocks"
    val prefix = "(declare-const "
    fun check path stop =
      let
        val name = CharVector.tabulate (stop - size prefix, fn _ => #"x")
        val text = prefix ^ name ^ ";comment\n Bool)\n(echo \"a\"\"b\")"
        val _ = Portable.bracket (fn () => TextIO.openOut path)
          TextIO.closeOut (fn out => TextIO.output (out, text))
        val script = parse_script_file path
      in
        if script <> parse_script_string text then die "file spans differ"
        else case script of
          [Located {node = CmdDeclareConst (Located {node = id,
             loc = SourceSpan {start, stop = last}}, _), ...},
           Located {node = CmdEcho (Located {node = msg, ...}), ...}] =>
            if id = name andalso msg = "a\"b" andalso
               start = {line = 1, column = size prefix + 1,
                        offset = size prefix} andalso
               last = {line = 1, column = stop + 1, offset = stop}
            then () else die "wrong token or source span"
        | _ => die "wrong commands"
      end
  in
    Portable.bracket OS.FileSys.tmpName OS.FileSys.remove
      (fn path => List.app (check path) [65535, 65536, 131073]);
    testutils.OK ()
  end)

(* Replay a single solver inference against the negated goal. *)
fun replay_z3_step version (asms, goal) inference =
  let
    open Z3_Proof
    val proof = empty_proof version
    val root = UNIT_RESOLUTION
      ([inference, ASSERTED (boolSyntax.mk_neg goal)], boolSyntax.F)
    val steps = Redblackmap.insert (proof_steps proof, 0, root)
  in
    Z3_ProofReplay.check_proof (asms, goal, update_proof_steps proof steps)
  end

(* Replay each polarity even if the installed Z3 selects only one. *)
val _ = block (fn () =>
  let
    fun check (label, goal) = run_test (fn () =>
      let
        val _ = testutils.tprint label
        val th = Thm.CCONTR goal
          (replay_z3_step "4.15.3" ([], goal) (Z3_Proof.REWRITE goal))
      in
        if Thm.concl th ~~ goal andalso null (Thm.hyp th) then
          (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end)
  in
    List.app check
      [("Z3 nth boundary with out-of-range guard",
        ``smt_seq_nth (xs:int list) i =
          if i < 0 \/ &LENGTH xs <= i then smt_seq_nth xs i
          else EL (Num i) xs``),
       ("Z3 nth boundary with in-range guard",
        ``smt_seq_nth (xs:int list) i =
          if 0 <= i /\ ~(&LENGTH xs <= i) then EL (Num i) xs
          else smt_seq_nth xs i``)]
  end)

(* Exercise regrouped echoes independently of the installed solver. *)
val _ = block (fn () =>
  let
    open Z3_Proof
    val _ = testutils.tprint "Replaying regrouped implication premises"
    val input = ``!x:bool. P x ==> Q x ==> R x``
    val echo = ``!x:bool. P x /\ Q x ==> R x``
    (* A rule with a disjunctive guard entails the conjunctive case. *)
    val disjunctive = ``!x:bool. P x \/ Q x ==> R x``
    fun replay assumption echo =
      replay_z3_step "4.13.0" ([assumption], echo) (ASSERTED echo)
    fun check (input, echo) =
      let
        val th = replay input echo
          handle Feedback.HOL_ERR e => die (Feedback.message_of e)
        val _ = check_oracle_tags "regrouped implication" th
        val hyps = Thm.hyp th
      in
        if Term.aconv (Thm.concl th) boolSyntax.F andalso
           length hyps = 2 andalso
           List.all (fn h => List.exists (Term.aconv h) hyps)
             [input, boolSyntax.mk_neg echo]
        then () else die "wrong regrouped implication sequent"
      end
    val _ = List.app check
      [(input, echo), (disjunctive, echo),
       (``!x:bool. P x ==> Q x ==> R x ==> conclusion x``,
        ``!x:bool. P x /\ (Q x /\ R x) ==> conclusion x``),
       (``!x:bool. T ==> Q x ==> R x``,
        ``!x:bool. T /\ Q x ==> R x``),
       (``!x:bool. P x ==> T ==> Q x ==> R x``,
        ``!x:bool. P x /\ (T /\ Q x) ==> R x``)]
  in
    (ignore (replay echo disjunctive);
     die "accepted wrong premise")
    handle Feedback.HOL_ERR e =>
      if String.isSubstring "HOLSMT_TRANSLATION_ASSERTED_MEMBERSHIP"
           (Feedback.message_of e)
      then testutils.OK () else die (Feedback.message_of e)
  end)

val _ = block (fn () =>
  let
    open Z3_Proof
    val _ = testutils.tprint "Z3 arithmetic lemma dispatch"
    fun replay step goal =
      Thm.CCONTR goal (replay_z3_step "4.15.3" ([], goal) (step goal))
    fun arith goal =
      TH_LEMMA_ARITH (mk_th_lemma_metadata ("arith", NONE, []), [], goal)
    fun check step goal =
      let val theorem = replay step goal
          val _ = check_oracle_tags "Z3 arithmetic" theorem
      in
        if Term.aconv goal (Thm.concl theorem) andalso null (Thm.hyp theorem)
        then () else die "wrong arithmetic sequent"
      end
    val _ = List.app (check arith)
      [``(x:int) < y ==> x + 1 <= y``,
       ``(if p then (x:int) else x) + 1 = x + 1``,
       ``HolSmt$smt_rdiv (x:real) 2 * 2 = x``]
    (* Some Z3 versions leave the absolute divisor in the certificate. *)
    val _ = List.app (check REWRITE)
      [``emod a (if b < 0 then -b else b) = emod a b``,
       ``emod a (if b < 0 then -b else b) =
         emod a (if 0 <= b then b else -1 * b)``]
    val _ = (ignore (replay arith ``(x:int) < x``);
             die "accepted false arithmetic lemma")
      handle Feedback.HOL_ERR _ => ()
  in testutils.OK () end)

fun replay_cpc_fixture (assumptions, goal) make_steps =
  CPC_ProofParser.with_cpc_checked_post_scope (fn () =>
    let
      val (translation, _) =
        CVC.goal_to_SmtLib_translation (assumptions, goal)
      val dicts = SmtLib.parser_dicts_for_solver_translation
        "cvc5" translation
      val steps = make_steps translation
      val proof = Portable.bracket
        (fn () => TextIO.openString ("(" ^ steps ^ ")"))
        TextIO.closeIn
        (CPC_ProofParser.with_cpc_fp_private_source_terms
          (goal :: assumptions)
          (CPC_ProofParser.parse_stream_with_version dicts "1.3.4"))
      val contradiction = CPC_ProofReplay.check_proof_with_definitions
        (SmtLib.translation_definitions translation)
        (assumptions, goal, proof)
    in Thm.CCONTR goal contradiction end) ()

val _ = block (fn () =>
  let
    val premises = [``(p \/ p) \/ (p \/ p)``]
    val goal = ``p:bool``
    fun replay first second =
      replay_cpc_fixture (premises, goal) (Lib.K
        ("(declare-const p Bool)" ^
         "(assume @a (or (or p p) (or p p)))(assume @neg (not p))" ^
         "(step @first" ^ first ^ " :rule factoring :premises (@a))" ^
         "(step @second" ^ second ^ " :rule factoring :premises (@first))" ^
         "(step @end :rule resolution :premises (@second @neg) " ^
         ":args (true p))"))
    fun check (label, first, second) =
      let
        val _ = testutils.tprint label
        val theorem = replay first second
        val _ = check_oracle_tags label theorem
      in
        if Thm.concl theorem ~~ goal andalso
           HOLset.equal (Thm.hypset theorem,
             HOLset.addList (Term.empty_tmset, premises))
        then testutils.OK () else die "unexpected factoring sequent"
      end
    val _ = check ("Consecutive CPC factoring without conclusions", "", "")
    val _ = check
      ("Consecutive CPC factoring with conclusions", " (or p p)", " p")
    val _ = testutils.tprint "CPC factoring rejects a wrong conclusion"
  in
    (ignore (replay " (or p p)" " (or p p)");
     die "accepted wrong conclusion")
    handle Feedback.HOL_ERR err =>
      if String.isSubstring "printed conclusion mismatch"
          (Feedback.message_of err)
      then testutils.OK () else raise Feedback.HOL_ERR err
  end)

val _ = block (fn () =>
  let
    fun check (label, (premises, goal), pivot, make_steps) printed =
      let
        val label = label ^ (if printed then " with conclusions"
                             else " without conclusions")
        val _ = testutils.tprint label
        fun target expression = if printed then " " ^ expression else ""
        val steps = "(declare-const p Bool)(declare-const q Bool)" ^
          "(declare-const r Bool)(assume @neg (not " ^ pivot ^ "))" ^
          make_steps target ^
          "(step @end :rule resolution :premises (@factor @neg) " ^
          ":args (true " ^ pivot ^ "))"
        val theorem = replay_cpc_fixture (premises, goal) (Lib.K steps)
        val _ = check_oracle_tags label theorem
      in
        if Thm.concl theorem ~~ goal andalso
           HOLset.equal (Thm.hypset theorem,
             HOLset.addList (Term.empty_tmset, premises))
        then testutils.OK () else die "unexpected factoring sequent"
      end
    val mp =
      ("CPC factoring after modus ponens",
       ([``r:bool``, ``r ==> ((p \/ p) \/ (p \/ p))``], ``p \/ p``),
       "(or p p)",
       fn target => "(assume @r r)" ^
         "(assume @imp (=> r (or (or p p) (or p p))))" ^
         "(step @source" ^ target "(or (or p p) (or p p))" ^
         " :rule modus_ponens :premises (@r @imp))" ^
         "(step @factor" ^ target "(or p p)" ^
         " :rule factoring :premises (@source))")
    val disj = "(or p p (or q q))"
    val outer = "(or " ^ disj ^ " " ^ disj ^ ")"
    val contracted = "(or p (or q q))"
    val cnf =
      ("CPC factoring after resolving a CNF clause",
       ([``(p \/ p \/ (q \/ q)) \/ (p \/ p \/ (q \/ q))``],
        ``p \/ (q \/ q)``), contracted,
       fn target => "(assume @a " ^ outer ^ ")" ^
         "(step @cnf" ^ target ("(or (not " ^ outer ^ ") " ^
           disj ^ " " ^ disj ^ ")") ^ " :rule cnf_or_pos :args (" ^
           outer ^ "))" ^
         "(step @source" ^ target outer ^
         " :rule resolution :premises (@a @cnf) :args (true " ^ outer ^ "))" ^
         "(step @first" ^ target disj ^
         " :rule factoring :premises (@source))" ^
         "(step @factor" ^ target contracted ^
         " :rule factoring :premises (@first))")
  in
    List.app (fn fixture => List.app (check fixture) [false, true]) [mp, cnf]
  end)

val _ = block (fn () =>
  let
    val repeated = "(or (or p p) (or p p))"
    fun step id result rule premises =
      "(step @" ^ id ^ result ^ " :rule " ^ rule ^
      " :premises (" ^ premises ^ "))"
    fun assume id formula = "(assume @" ^ id ^ " " ^ formula ^ ")"
    fun resolve id premises sign pivot =
      "(step @" ^ id ^ " :rule resolution :premises (" ^ premises ^
      ") :args (" ^ sign ^ " " ^ pivot ^ "))"
    fun declarations translation =
      let
        val (_, names) = SmtLib.translation_dicts translation
        fun declare symbol =
          case Redblackmap.peek
            (names, (Term.mk_var (symbol, Type.bool), 0)) of
            NONE => "(declare-const " ^ symbol ^ " Bool)"
          | SOME emitted =>
              if emitted = symbol then ""
              else "(define " ^ symbol ^ " () " ^ emitted ^ ")"
      in String.concat (List.map declare ["p", "q", "r", "s"]) end
    fun replay printed_factor (premises, (goal, pivot), proof) printed =
      let
        fun target rhs = if printed then " " ^ rhs else ""
        fun input translation = declarations translation ^
          assume "neg" ("(not " ^ pivot ^ ")") ^ proof target ^
          step "factor" (if printed_factor then " " ^ pivot else target pivot)
            "factoring" "@source" ^
          (if printed_factor then step "end" " false" "contra" "@factor @neg"
           else resolve "end" "@factor @neg" "true" pivot)
      in replay_cpc_fixture (premises, goal) input end
    fun check printed_factor (rule, premises, result as (goal, _), proof)
        printed =
      let
        val label = "CPC factoring after " ^ rule ^
          (if printed then " with conclusions" else " without conclusions")
        val _ = testutils.tprint label
        val theorem = replay printed_factor (premises, result, proof) printed
        val _ = check_oracle_tags label theorem
      in
        if Thm.concl theorem ~~ goal andalso
           HOLset.isSubset (Thm.hypset theorem,
             HOLset.addList (Term.empty_tmset, premises))
        then testutils.OK () else die "unexpected factoring sequent"
      end
    val carry = (``p \/ p``, "(or p p)")
    fun scope process =
      (if process then "process_scope" else "scope",
       [``r:bool``, ``(p \/ p) \/ (p \/ p)``], carry,
       fn target => assume "r" "r" ^ assume "body" repeated ^
         "(assume-push @local r)" ^
         "(step-pop @discharged :rule scope :premises (@body))" ^
         (if process then "(step @processed :rule process_scope :premises " ^
           "(@discharged) :args (" ^ repeated ^ "))" else "") ^
         step "source" (target repeated) "modus_ponens"
           (if process then "@r @processed" else "@r @discharged"))
    fun implication rule chain =
      ("n-ary implication and " ^ rule,
       [``r:bool``, ``s:bool``, ``r ==> s ==> ((p \/ p) \/ (p \/ p))``],
       carry, fn target => assume "r" "r" ^ assume "s" "s" ^
         assume "imp" ("(=> r s " ^ repeated ^ ")") ^ chain target)
    val mp = implication "modus_ponens" (fn target =>
      step "inner" (target ("(=> s " ^ repeated ^ ")"))
        "modus_ponens" "@r @imp" ^
      step "source" (target repeated) "modus_ponens" "@s @inner")
    val implies = implication "implies_elim" (fn _ =>
      step "outer" "" "implies_elim" "@imp" ^
      resolve "inner_imp" "@outer @r" "false" "r" ^
      step "inner" "" "implies_elim" "@inner_imp" ^
      resolve "source" "@inner @s" "false" "s")
    val xor =
      let
        val x = "(xor r s (or p p (or q q)))"
        val left = "(xor r s)"
      in
        ("n-ary CNF XOR",
         [``~(HolSmt$xor (HolSmt$xor r s) (p \/ p \/ (q \/ q)))``,
          ``HolSmt$xor r s``], (``p \/ (q \/ q)``, "(or p (or q q))"),
         fn _ => assume "nx" ("(not " ^ x ^ ")") ^ assume "left" left ^
           "(step @cnf :rule cnf_xor_neg1 :args (" ^ x ^ "))" ^
           resolve "right" "@cnf @nx" "true" x ^
           resolve "source" "@right @left" "false" left)
      end
    val inequivalence =
      ("not_equiv_elim1",
       [``~(r <=> ((p \/ p) \/ (p \/ p)))``, boolSyntax.mk_neg ``r:bool``],
       carry, fn _ => assume "nr" "(not r)" ^
         assume "neq" ("(not (= r " ^ repeated ^ "))") ^
         step "clause" "" "not_equiv_elim1" "@neq" ^
         resolve "source" "@clause @nr" "true" "r")
    val instantiate =
      ("partial instantiation", [``!x y:bool. y \/ y``], carry,
       fn target => assume "quant" "(forall ((x Bool) (y Bool)) (or y y))" ^
         "(step @partial :rule instantiate :premises (@quant) :args (q))" ^
         "(step @source" ^ target repeated ^
         " :rule instantiate :premises (@partial) :args ((or p p)))")
    fun disj (left, right) = "(or " ^ left ^ " " ^ right ^ ")"
    val nested_term = ``(p \/ p) \/ (p \/ p)``
    fun from_true target id form =
      assume "a" form ^
      step "intro" (target ("(= " ^ form ^ " true)")) "true_intro" "@a" ^
      step id (target form) "true_elim" "@intro"
    val opaque = ("true_elim", [nested_term], carry,
      fn target => from_true target "source" repeated)
    val mixed =
      ("an omitted factoring result", [nested_term], (``p:bool``, "p"),
      fn target => from_true target "first" repeated ^
        step "source" "" "factoring" "@first")
    fun substitute target id body argument result =
      assume "quant" ("(forall ((x Bool)) " ^ body ^ ")") ^
      "(step @" ^ id ^ target result ^ " :rule instantiate " ^
      ":premises (@quant) :args (" ^ argument ^ "))"
    val packed =
      let val arg = "(or p p (or q q))" in
        ("list-packed instantiation", [``!x:bool. x \/ x``],
         (``p \/ (q \/ q)``, "(or p (or q q))"),
         fn target => substitute target "first" "(or x x)"
           ("(@list " ^ arg ^ ")") (disj (arg, arg)) ^
           step "source" (" " ^ arg) "factoring" "@first")
      end
    val reglan =
      let
        val r = "(= re.none re.all)"
        val term =
          ``smtstring$reglan_equiv smtstring$reglan_none smtstring$reglan_all``
        fun pair f left right =
          let val item = f (left, right) in f (item, item) end
        val x = ``x:bool``
        val quant = boolSyntax.mk_forall (x, pair boolSyntax.mk_disj term x)
      in
        ("RegLan instantiation", [quant],
         (boolSyntax.mk_disj (term, ``p:bool``), disj (r, "p")),
         fn target => substitute target "source" (pair disj r "x") "p"
           (pair disj r "p"))
      end
    val compact =
      let
        fun dup f 0 x = x
          | dup f n x = let val t = dup f (n - 1) x in f (t, t) end
        val x = ``x:bool``
        val quant = boolSyntax.mk_forall (x, dup boolSyntax.mk_disj 5 x)
      in
        ("compact instantiation", [quant],
         (dup boolSyntax.mk_disj 4 ``p:bool``, dup disj 4 "p"),
         fn target => substitute target "source" (dup disj 5 "x") "p"
           (dup disj 5 "p"))
      end
    val resolved =
      ("resolving an opaque clause",
       [``r \/ ((p \/ p) \/ (p \/ p))``, ``~r \/ s \/ s``],
       (boolSyntax.mk_disj (nested_term, ``s:bool``), disj (repeated, "s")),
       fn target => from_true target "left" (disj ("r", repeated)) ^
         assume "right" "(or (not r) s s)" ^
         "(step @source" ^ target ("(or " ^ repeated ^ " s s)") ^
         " :rule resolution :premises (@left @right) :args (true r))")
    fun reject label result proof =
      let
        val _ = testutils.tprint label
        val refused = (replay true ([nested_term], result, proof) false; false)
          handle Feedback.HOL_ERR e =>
            String.isSubstring "printed conclusion mismatch"
              (Feedback.message_of e)
      in
        if refused then testutils.OK () else die "accepted wrong conclusion"
      end
  in
    List.app (fn fixture => List.app (check false fixture) [false, true])
      [scope false, scope true, mp, implies, xor, inequivalence, instantiate];
    List.app (fn fixture => List.app (check true fixture) [false, true])
      [opaque, mixed, packed, reglan, compact, resolved];
    reject "CPC factoring must keep an exact nested literal" (``p:bool``, "p")
      (fn _ => assume "source" repeated);
    reject "CPC factoring must preserve the inexact clause's disjuncts"
      (``p \/ q``, "(or p q)")
      (fn target => from_true target "source" repeated)
  end)

val _ = block (fn () =>
  let
    fun check (label, quantifier, rule, (source, target)) =
      let
        val _ = testutils.tprint label
        val steps =
          "(assume-push @p0 (" ^ quantifier ^
          " ((b (Bag Int))) " ^ source ^ "))" ^
          "(step @p1 (" ^ quantifier ^
          " ((c (Bag Int))) " ^ target ^ ") :rule " ^ rule ^
          " :premises (@p0))(step-pop @p2 :rule scope :premises (@p1))" ^
          "(assume @p3 (not true))" ^
          "(step @p4 false :rule generic :premises (@p2 @p3))"
        val premises =
          [``FINITE_BAG (bb:int -> num)``, ``BAG_IN (2:int) (bb:int -> num)``]
        val theorem = replay_cpc_fixture (premises, boolSyntax.T) (Lib.K steps)
        val _ = check_oracle_tags label theorem
      in
        if null (Thm.hyp theorem) andalso Thm.concl theorem ~~ T
        then testutils.OK () else die "unexpected quantified count theorem"
      end
    val single = ("(bag.member 2 b)", "(< 0 (bag.count 2 c))")
    val compound =
      ("(and (bag.member 2 b) (bag.member 3 b))",
       "(and (< 0 (bag.count (+ 1 1) c)) (< 0 (bag.count 3 c)))")
  in
    List.app check
      [("Scoped CPC existential count", "exists", "generic", single),
       ("Scoped CPC universal count", "forall", "generic", single),
       ("Scoped CPC existential count with trust", "exists", "trust", single),
       ("Scoped CPC universal count with trust", "forall", "trust", single),
       ("Scoped CPC compound existential count", "exists", "generic", compound),
       ("Scoped CPC compound universal count", "forall", "trust", compound)]
  end)

val _ = block (fn () =>
  let
    val irrational = ["(<= 1.0 x)", "(<= x 2.0)", "(<= (* x x) 2.0)",
                      "(<= 2.0 (* x x))"]
    val contradiction = ["(<= 2.0 y)", "(<= y 3.0)", "(<= (* y y) 1.0)"]
    val consistent = ["(<= 1.0 x)", "(<= x 2.0)", "(<= (* x x) 4.0)",
                      "(<= 1.0 (* x x))"]
    val root = "(@indexed_root_predicate 1 (< x 0.0) (- x 3.0))"
    fun replay assumptions =
      let
        val scope = root :: assumptions
        fun push (i,t) =
          "(assume-push @a" ^ Int.toString i ^ " " ^ t ^ ")"
        fun pop 0 premise steps = (premise, String.concat (List.rev steps))
          | pop i premise steps =
              let
                val id = "@s" ^ Int.toString i
                val step = "(step-pop " ^ id ^ " :rule scope :premises (" ^
                           premise ^ "))"
              in pop (i-1) id (step :: steps) end
        val (last, pops) = pop (length scope) "@trust" []
        val text = "(declare-const x Real)(declare-const y Real)" ^
          String.concat (List.map push (Lib.enumerate 0 scope)) ^
          "(step @trust false :rule trust)" ^ pops ^
          "(assume @neg (not true))(step @done false :rule generic :premises (" ^
          last ^ " @neg))"
      in Timeout.apply (Time.fromSeconds 5)
           (replay_cpc_fixture ([], T)) (Lib.K text) end
    fun succeed label assumptions =
      let
        val _ = testutils.tprint label
        val theorem = replay assumptions
        val _ = check_oracle_tags label theorem
      in
        if null (Thm.hyp theorem) andalso Thm.concl theorem ~~ T
        then testutils.OK () else die "unexpected scoped root theorem"
      end
    val _ = succeed "Scoped CPC root with feasible group pushed first"
      (irrational @ contradiction)
    val _ = succeed "Scoped CPC root with feasible group pushed last"
      (contradiction @ irrational)
    val _ = testutils.tprint "Scoped CPC root with consistent bounds"
  in
    (ignore (replay consistent); die "accepted consistent scoped root bounds")
    handle Feedback.HOL_ERR error =>
      if String.isSubstring "CPC step @trust" (Feedback.message_of error)
      then testutils.OK () else raise Feedback.HOL_ERR error
  end)

val _ = block (fn () =>
  let
    val equality = "(= (@div_by_zero x) (/_total x 0.0))"
    fun proof argument_only valid =
      let
        val assumptions = "(assume-push @p0 (or " ^ equality ^ " q))" ^
          (if valid then "(assume-push @p1 (or " ^ equality ^ " (not q)))"
           else "(assume-push @p1 q)")
        val trust =
          if argument_only then " :rule trust :args (" ^ equality ^ ")"
          else " " ^ equality ^ " :rule trust"
      in
        "(declare-const x Real)(declare-const q Bool)" ^ assumptions ^
        "(step @p2" ^ trust ^ " :premises (@p0 @p1))" ^
        "(step-pop @p3 :rule scope :premises (@p2))" ^
        "(step-pop @p4 :rule scope :premises (@p3))" ^
        "(assume @p5 (not true))" ^
        "(step @p6 false :rule generic :premises (@p4 @p5))"
      end
    fun replay argument_only valid =
      replay_cpc_fixture ([], boolSyntax.T)
        (Lib.K (proof argument_only valid))
    fun check (label, argument_only) =
      let
        val _ = testutils.tprint label
        val theorem = replay argument_only true
        val _ = check_oracle_tags label theorem
        val _ = if null (Thm.hyp theorem) andalso Thm.concl theorem ~~ T
          then () else die "unexpected trust theorem"
        val _ = (ignore (replay argument_only false);
                 die "proved an unsupported division equality")
          handle Feedback.HOL_ERR error =>
            if String.isSubstring "CPC step @p2" (message_of error) then ()
            else raise Feedback.HOL_ERR error
      in testutils.OK () end
  in
    List.app check
      [("Scoped CPC trust with printed target", false),
       ("Scoped CPC trust with argument target", true)]
  end)

val _ = block (fn () =>
  let
    val proposition = ``p:bool``
    val sources = [proposition, boolSyntax.mk_neg proposition]
    fun check (label, declaration, definition) =
      let
        val _ = testutils.tprint label
        fun steps translation =
          let
            val (_, names) = SmtLib.translation_dicts translation
            val p = Redblackmap.find (names, (proposition, 0))
          in
            declaration ^
            "(assume @p0 " ^ p ^ ")" ^
            "(assume @p1 (not " ^ p ^ "))" ^
            "(assume @p2 " ^ definition ^ ")" ^
            "(step @p3 (and " ^ p ^ " " ^ definition ^
              ") :rule and_intro :premises (@p0 @p2))" ^
            "(step @p4 " ^ p ^
              " :rule and_elim :premises (@p3) :args (0))" ^
            "(step @p5 false :rule contra :premises (@p4 @p1))"
          end
        val theorem = replay_cpc_fixture (sources, boolSyntax.F) steps
        val _ = check_oracle_tags label theorem
      in
        if Thm.concl theorem ~~ boolSyntax.F andalso
           HOLset.equal (Thm.hypset theorem,
             HOLset.addList (Term.empty_tmset, sources))
        then testutils.OK () else die "unexpected CPC definition sequent"
      end
  in
    List.app check
      [("CPC isolated value definition",
        "(declare-const fresh_value Int)", "(= fresh_value 7)"),
       ("CPC isolated function definition",
        "(declare-fun fresh_function (Int Int) Int)",
        "(forall ((x Int)) (forall ((y Int))" ^
        " (= (fresh_function x y) (+ x y))))")]
  end)

val _ = block (fn () =>
  let
    fun check (rule, goal, expression, args) =
      let
        val _ = testutils.tprint ("CPC " ^ rule)
        fun replay declared =
          let
            val steps = "(assume @p1 (not " ^ expression ^ "))" ^
              "(step @p2 " ^ declared ^ " :rule " ^ rule ^
              " :args (" ^ args ^ "))" ^
              "(step @p3 false :rule contra :premises (@p2 @p1))"
            val th = replay_cpc_fixture ([], goal) (Lib.K steps)
            val _ = check_oracle_tags rule th
          in
            if Term.aconv goal (Thm.concl th) andalso null (Thm.hyp th)
            then () else die ("unexpected CPC sequent for " ^ rule)
          end
      in
        replay "";
        replay expression;
        testutils.OK ()
      end
  in
    List.app check
      [("ite-true-cond", ``(if T then (x:int) else y) = x``,
        "(= (ite true v0 v1) v0)", "v0 v1"),
       ("ite-false-cond", ``(if F then (x:int) else y) = y``,
        "(= (ite false v0 v1) v1)", "v0 v1"),
       ("ite-not-cond", ``(if ~p then (x:int) else y) = (if p then y else x)``,
        "(= (ite (not v0) v1 v2) (ite v0 v2 v1))", "v0 v1 v2"),
       ("ite-eq-branch", ``(if p then (x:word8) else x) = x``,
        "(= (ite v0 v1 v1) v1)", "v0 v1"),
       ("ite-then-lookahead",
        ``(if p then (if p then (x:int) else y) else z) =
          (if p then x else z)``,
        "(= (ite v0 (ite v0 v1 v2) v3) (ite v0 v1 v3))", "v0 v1 v2 v3"),
       ("ite-else-lookahead",
        ``(if p then (x:int) else (if p then y else z)) =
          (if p then x else z)``,
        "(= (ite v0 v1 (ite v0 v2 v3)) (ite v0 v1 v3))", "v0 v1 v2 v3"),
       ("ite-then-neg-lookahead",
        ``(if p then (if ~p then (x:int) else y) else z) =
          (if p then y else z)``,
        "(= (ite v0 (ite (not v0) v1 v2) v3) (ite v0 v2 v3))",
        "v0 v1 v2 v3"),
       ("ite-else-neg-lookahead",
        ``(if p then (x:int) else (if ~p then y else z)) =
          (if p then x else y)``,
        "(= (ite v0 v1 (ite (not v0) v2 v3)) (ite v0 v1 v2))",
        "v0 v1 v2 v3"),
       ("ite-then-true", ``(if p then T else x) <=> (p \/ x)``,
        "(= (ite v0 true v1) (or v0 v1))", "v0 v1"),
       ("ite-then-false", ``(if p then F else x) <=> (~p /\ x)``,
        "(= (ite v0 false v1) (and (not v0) v1))", "v0 v1"),
       ("ite-else-false", ``(if p then x else F) <=> (p /\ x)``,
        "(= (ite v0 v1 false) (and v0 v1))", "v0 v1"),
       ("ite-else-true", ``(if p then x else T) <=> (~p \/ x)``,
        "(= (ite v0 v1 true) (or (not v0) v1))", "v0 v1"),
       ("ite-then-lookahead-self",
        ``(if p then p else x) <=> (if p then T else x)``,
        "(= (ite v0 v0 v1) (ite v0 true v1))", "v0 v1"),
       ("ite-else-lookahead-self",
        ``(if p then x else p) <=> (if p then x else F)``,
        "(= (ite v0 v1 v0) (ite v0 v1 false))", "v0 v1"),
       ("ite-then-lookahead-not-self",
        ``(if p then ~p else x) <=> (if p then F else x)``,
        "(= (ite v0 (not v0) v1) (ite v0 false v1))", "v0 v1"),
       ("ite-else-lookahead-not-self",
        ``(if p then x else ~p) <=> (if p then x else T)``,
        "(= (ite v0 v1 (not v0)) (ite v0 v1 true))", "v0 v1"),
       ("ite-expand", ``(if p then x else y) <=> ((~p \/ x) /\ (p \/ y))``,
        "(= (ite v0 v1 v2) (and (or (not v0) v1) (or v0 v2)))", "v0 v1 v2")]
  end)

val _ = block (fn () =>
  let
    fun check label assumptions middle =
      let
        val _ = testutils.tprint label
        fun steps translation =
          let
            val (_, names) = SmtLib.translation_dicts translation
            fun name term = Redblackmap.find (names, (term, 0))
          in
            String.concat
              (["(define @q () (forall ((x Int)) (= x x)))",
                "(define @n () (not @q))"] @ middle name @
               ["(step @sk :rule skolemize :premises (@negated))",
                "(step @refl :rule refl :args ((@quantifiers_skolemize @q 0)))",
                "(step @contra false :rule contra :premises (@sk @refl))"])
          end
        val goal = boolSyntax.F
        val th = replay_cpc_fixture (assumptions, goal) steps
        val _ = check_oracle_tags label th
      in
        if Term.aconv goal (Thm.concl th) andalso
           HOLset.equal (Thm.hypset th,
             HOLset.addList (Term.empty_tmset, assumptions))
        then testutils.OK () else die ("unexpected CPC sequent for " ^ label)
      end
    val c = ``c:bool``
    val d = ``d:bool``
    val inner = ``if c then ~(!x:int. x = x) else (!x:int. x = x)``
  in
    check "CPC omitted conditional rewrites retain FORALL provenance"
      [``if T then
          (if p then ~(!x:int. x = x) else ~(!x:int. x = x))
        else F``]
      (Lib.K
        ["(define @r () (ite v0 @n @n))",
         "(assume @a (ite true @r false))",
         "(step @p1 :rule ite-true-cond :args (@r false))",
         "(step @p2 :rule ite-eq-branch :args (v0 @n))",
         "(step @p3 :rule trans :premises (@p1 @p2))",
         "(step @negated :rule eq_resolve :premises (@a @p3))"]);
    check "CPC omitted ite-neg-branch retains FORALL provenance"
      [boolSyntax.mk_cond (d, inner, inner), c]
      (fn name =>
        ["(define @r () (ite " ^ name c ^ " @n @q))",
         "(assume @a (ite " ^ name d ^ " @r @r))",
         "(assume @c " ^ name c ^ ")",
         "(step @p1 :rule ite-eq-branch :args (" ^ name d ^ " @r))",
         "(step @p2 :rule refl :args (@n))",
         "(step @p3 :rule ite-neg-branch :premises (@p2) :args (" ^
           name c ^ " @n @q))",
         "(step @p4 :rule trans :premises (@p1 @p3))",
         "(step @p5 :rule eq_resolve :premises (@a @p4))",
         "(step @negated :rule eq_resolve :premises (@c @p5))"])
  end)

val _ = block (fn () =>
  let
    val label = "CPC conditional RegLan rewrite composes by transitivity"
    val _ = testutils.tprint label
    val goal = ``smtstring$smt_in_re s
        (if T then smtstring$reglan_star
          (smtstring$reglan_star (smtstring$reglan_to_re s))
         else smtstring$reglan_none) <=>
      smtstring$smt_in_re s (smtstring$reglan_star (smtstring$reglan_to_re s))``
    fun check declared =
      let
        val steps = String.concat
          ["(define @r () (str.to_re v0))",
           "(define @s () (re.* @r))",
           "(define @ss () (re.* @s))",
           "(define @i () (ite true @ss re.none))",
           "(define @left () (str.in_re v0 @i))",
           "(define @right () (str.in_re v0 @s))",
           "(assume @a (not (= @left @right)))",
           "(step @p1 ", declared, " :rule ite-true-cond :args (@ss re.none))",
           "(step @p2 :rule re-star-star :args (@r))",
           "(step @p3 (= @i @s) :rule trans :premises (@p1 @p2))",
           "(step @p4 (= @left @right) :rule cong :premises (@p3))",
           "(step @p5 false :rule contra :premises (@a @p4))"]
        val th = replay_cpc_fixture ([], goal) (Lib.K steps)
        val _ = check_oracle_tags label th
      in
        if Term.aconv goal (Thm.concl th) andalso null (Thm.hyp th)
        then () else die "unexpected conditional RegLan sequent"
      end
  in
    check "";
    check "(= @i @ss)";
    testutils.OK ()
  end)

val _ = block (fn () =>
  let
    val label = "CPC cong places the operands of a parameterized operator"
    val _ = testutils.tprint label
    fun check assumptions goal steps =
      let
        val th = replay_cpc_fixture (assumptions, goal) steps
        val _ = check_oracle_tags label th
      in
        if Term.aconv goal (Thm.concl th) andalso
           List.all (fn hyp => List.exists (Term.aconv hyp) assumptions)
             (Thm.hyp th)
        then () else die (Hol_pp.thm_to_string th)
      end
    (* The index equals the operand that is rewritten. *)
    val _ = check [] ``3 int_divides 3 <=> 3 int_divides (2 + 1)`` (Lib.K
      ("(assume @a (not (= (divisible 3 3) (divisible 3 (+ 2 1)))))" ^
       "(step @p1 :rule evaluate :args ((+ 2 1)))" ^
       "(step @p2 :rule symm :premises (@p1))" ^
       "(step @p3 :rule cong :premises (@p2) :args ((divisible 3 3)))" ^
       "(step @p4 false :rule contra :premises (@p3 @a))"))
    (* Two operands. *)
    val r = ``r:smt_rounding``
    val s = ``s:smt_rounding``
    val x = ``x:(4,3) smtfp``
    val y = ``y:(4,3) smtfp``
    val _ = check [mk_eq (r, s), mk_eq (x, y)]
      ``(smtfp_to_ubv r (x:(4,3) smtfp) : word8) =
        smtfp_to_ubv s (y:(4,3) smtfp)``
      (fn translation =>
        let
          fun symbol tm = Redblackmap.find (#tmdict translation, (tm, 0))
          fun to_ubv rm value =
            "(fp.to_ubv 8 " ^ symbol rm ^ " " ^ symbol value ^ ")"
          fun equal a b = "(= " ^ symbol a ^ " " ^ symbol b ^ ")"
        in
          "(assume @a " ^ equal r s ^ ")(assume @b " ^ equal x y ^ ")" ^
          "(assume @c (not (= " ^ to_ubv r x ^ " " ^ to_ubv s y ^ ")))" ^
          "(step @p1 :rule cong :premises (@a @b) :args (" ^
          to_ubv r x ^ "))(step @p2 false :rule contra :premises (@p1 @c))"
        end)
  in
    testutils.OK ()
  end)

val _ = block (fn () =>
  let
    val _ = testutils.tprint "CPC aci_norm arithmetic endpoints"
    fun check assumptions goal steps =
      let
        val theorem = replay_cpc_fixture (assumptions, goal) (Lib.K steps)
        val _ = check_oracle_tags "CPC arithmetic endpoints" theorem
      in
        if Term.aconv goal (Thm.concl theorem) andalso
           HOLset.equal (Thm.hypset theorem,
             HOLset.addList (Term.empty_tmset, assumptions))
        then () else die "wrong arithmetic endpoint sequent"
      end
    fun evaluation argument value =
      let val equation = "(= " ^ argument ^ " " ^ value ^ ")" in
        "(assume @p1 (not " ^ equation ^ "))" ^
        "(step @p2 " ^ equation ^ " :rule evaluate :args (" ^ argument ^ "))" ^
        "(step @p3 false :rule contra :premises (@p2 @p1))"
      end
    val _ = check []
      ``HolSmt$smt_rdiv (real_of_int 1)
         (HolSmt$smt_rdiv (real_of_int 1) (real_of_int 3)) = 3``
      (evaluation "(/ (to_real 1) (/ (to_real 1) (to_real 3)))" "3/1")
    val _ =
      (check [] ``HolSmt$smt_rdiv (real_of_int 1) (real_of_int 0) = 0``
         (evaluation "(/ (to_real 1) (to_real 0))" "0/1");
       die "accepted a declared value for SMT real division by zero")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring "(rule evaluate)" (Feedback.message_of e) then ()
        else raise Feedback.HOL_ERR e
    fun aci goal expression =
      check [] goal
        ("(assume @p1 (not " ^ expression ^ "))" ^
         "(step @p2 :rule aci_norm :args (" ^ expression ^ "))" ^
         "(step @p3 false :rule contra :premises (@p2 @p1))")
    val _ = aci ``(x:int) + 0 = x`` "(= (+ v0 0) v0)"
    val _ = aci ``(p /\ T) = p`` "(= (and v0 true) v0)"
    val _ = aci ``(x:word8) && x = x`` "(= (bvand v0 v0) v0)"
    val _ = (aci ``(x:int) + 1 = x`` "(= (+ v0 1) v0)";
             die "accepted false arithmetic equality")
      handle Feedback.HOL_ERR _ => ()
  in testutils.OK () end)

(* The CPC signature also admits tightening directly from a comparison
   between a coerced integer and a real literal. *)
val _ = block (fn () =>
  let
    val label = "CPC int_tight_ub and int_tight_lb of real premises"
    val _ = testutils.tprint label
    val x = ``x:int``
    fun check (premise, negated_bound, rule, texts) =
      let
        fun steps translation =
          let
            val (_, names) = SmtLib.translation_dicts translation
            val name = Redblackmap.find (names, (x, 0))
            val (premise_text, bound_text) = texts name
          in
            "(assume @a " ^ premise_text ^ ")" ^
            "(assume @b (not " ^ bound_text ^ "))" ^
            "(step @p1 :rule " ^ rule ^ " :premises (@a))" ^
            "(step @p2 false :rule contra :premises (@p1 @b))"
          end
        val assumptions = [premise, negated_bound]
        val theorem = replay_cpc_fixture (assumptions, boolSyntax.F) steps
        val _ = check_oracle_tags label theorem
      in
        if Term.aconv boolSyntax.F (Thm.concl theorem) then ()
        else die ("unexpected CPC sequent for " ^ rule)
      end
    val _ = List.app check
      [(``real_of_int x < 5 / 2``, ``~(x <= 2:int)``, "int_tight_ub",
        fn v => ("(< " ^ v ^ " 5/2)", "(<= " ^ v ^ " 2)")),
       (``real_of_int x > 5 / 2``, ``~(x >= 3:int)``, "int_tight_lb",
        fn v => ("(> " ^ v ^ " 5/2)", "(>= " ^ v ^ " 3)"))]
  in testutils.OK () end)

val _ = block (fn () =>
  let
    val _ = testutils.tprint "CPC conditional arithmetic branch bounds"
    fun arith goal expression =
      let
        fun steps translation =
          let
            val (_, names) = SmtLib.translation_dicts translation
            val text = expression (fn v => Redblackmap.find (names, (v,0)))
          in
            "(assume @p1 (not " ^ text ^ "))" ^
            "(step @p2 " ^ text ^ " :rule generic_arithmetic)" ^
            "(step @p3 false :rule contra :premises (@p2 @p1))"
          end
        val theorem = replay_cpc_fixture ([], goal) steps
        val _ = check_oracle_tags "branch bounds" theorem
      in
        if Term.aconv goal (Thm.concl theorem) andalso null (Thm.hyp theorem)
        then () else die "wrong conditional arithmetic sequent"
      end
    fun sum ty zero add leq less =
      let
        val pairs = List.tabulate (6, fn i =>
          (Term.mk_var ("x" ^ Int.toString i, ty),
           Term.mk_var ("p" ^ Int.toString i, Type.bool)))
        val ants = List.map (fn (x,_) => leq (zero,x)) pairs
        val terms = List.map (fn (x,p) =>
          boolSyntax.mk_cond (p,x,zero)) pairs
        val goal = boolSyntax.list_mk_imp (ants,
          boolSyntax.mk_neg (less (List.foldl add zero terms,zero)))
        fun expression name =
          let
            val zero = if ty = realSyntax.real_ty then "0.0" else "0"
            val total = List.foldl (fn ((x,p),t) =>
              "(+ (ite " ^ name p ^ " " ^ name x ^ " " ^ zero ^ ") " ^ t ^ ")")
              zero pairs
          in List.foldr (fn ((x,_),t) =>
               "(=> (<= " ^ zero ^ " " ^ name x ^ ") " ^ t ^ ")")
               ("(not (< " ^ total ^ " " ^ zero ^ "))") pairs end
      in arith goal expression end
    val _ = sum intSyntax.int_ty intSyntax.zero_tm intSyntax.mk_plus
      intSyntax.mk_leq intSyntax.mk_less
    val _ = sum realSyntax.real_ty realSyntax.zero_tm realSyntax.mk_plus
      realSyntax.mk_leq realSyntax.mk_less
    val p = ``p:bool``
    val _ = arith ``(if p then (1:int) else 0) +
                    (if ~p then 1 else 0) = 1``
      (fn name => "(= (+ (ite " ^ name p ^ " 1 0) (ite (not " ^
                  name p ^ ") 1 0)) 1)")
  in
    testutils.OK ();
    proves cvc ([],
      ``0 < (ARB:int) ==> 0 <= (if p then (ARB:int) else 0) +
        (if q then (ARB:int) else 0)``);
    proves cvc ([],
      ``0 < (ARB:real) ==> 0 <= (if p then (ARB:real) else 0) +
        (if q then (ARB:real) else 0)``)
  end)

val _ = block (fn () =>
  let
    val _ = testutils.tprint "CPC str-contains-refl conclusion and premises"
    val goal = ``smtstring$smtstr_contains s s <=> T``
    val result = "(= (str.contains v0 v0) true)"
    fun replay declared premises next =
      replay_cpc_fixture ([], goal) (Lib.K
        ("(assume @p1 (not " ^ result ^ "))" ^
         "(step @refl :rule refl :args (v0))" ^
         "(step @p2 " ^ declared ^ " :rule str-contains-refl " ^
           premises ^ " :args (v0))" ^ next))
    fun check declared premises =
      let val th = replay declared premises
        "(step @p3 false :rule contra :premises (@p2 @p1))" in
        check_oracle_tags "str-contains-refl" th;
        if Term.aconv goal (Thm.concl th) andalso null (Thm.hyp th)
        then () else die "unexpected str-contains-refl theorem"
      end
    fun reject premises =
      (ignore (replay "false" premises "");
       die "accepted false CPC conclusion")
      handle Feedback.HOL_ERR error =>
        if String.isSubstring "CPC step @p2" (Feedback.message_of error)
        then () else raise Feedback.HOL_ERR error
    val _ = check "" ""
    val _ = check result ""
    val _ = check "" ":premises (@p1)"
    val _ = List.app reject ["", ":premises (@refl)"]
  in testutils.OK () end)

(* A split preserves the compound pivot as one clause literal. *)
val _ = block (fn () =>
  let
    fun replay goal steps = replay_cpc_fixture ([], goal) (Lib.K steps)
    val atom = ``p \/ ~p``
    val assumed = "(assume @p1 (not (or v0 (not v0))))"
    val contra = "(step @p3 false :rule contra :premises (@p2 @p1))"
    fun check (label, goal, steps) =
      let
        val _ = testutils.tprint ("CPC split: " ^ label)
        val theorem = replay goal steps
        val _ = check_oracle_tags label theorem
      in
        if Term.aconv goal (Thm.concl theorem) andalso null (Thm.hyp theorem)
        then testutils.OK () else die "unexpected split theorem"
      end
    fun atomic step = assumed ^ step ^ contra
    val _ = check ("declared conclusion", atom, atomic
      "(step @p2 (or v0 (not v0)) :rule split :args (v0))")
    val _ = check ("omitted conclusion", atom, atomic
      "(step @p2 :rule split :args (v0))")
    val _ = check ("uses the reconstructed pivot order", atom, atomic
      "(step @p2 (or (not v0) v0) :rule split :args (v0))")
    val compound = ``~(a \/ b) ==> ~(a \/ b)``
    fun compound_steps declared pivot =
      "(assume @a0 (not (=> (not (or v0 v1)) (not (or v0 v1)))))" ^
      "(step @u1 (not (or v0 v1)) :rule not_implies_elim1 " ^
        ":premises (@a0))" ^
      "(step @u2 (not (not (or v0 v1))) :rule not_implies_elim2 " ^
        ":premises (@a0))" ^
      "(step @s " ^ declared ^ ":rule split :args ((or v0 v1)))" ^
      "(step @r :rule resolution :premises (@s @u1) " ^
        ":args (true " ^ pivot ^ "))" ^
      "(step @c false :rule contra :premises (@r @u2))"
    fun check_compound (label, declared) =
      check (label, compound, compound_steps declared "(or v0 v1)")
    val _ = check_compound ("compound occurrence", "")
    val _ = check_compound ("annotated compound occurrence",
      "(! (or (or v0 v1) (not (or v0 v1))) :named s) ")
    fun reject (label, goal, steps, expected) =
      let
        val _ = testutils.tprint ("CPC split rejects: " ^ label)
        val _ = (ignore (replay goal steps); die "accepted malformed split")
          handle Feedback.HOL_ERR e =>
            if String.isSubstring expected (Feedback.message_of e) then ()
            else die (Feedback.message_of e)
      in testutils.OK () end
    val shape_error = "split expects no premises and one Boolean argument"
    val _ = List.app reject [
      ("zero arguments", atom,
       atomic "(step @p2 :rule split :args ())", shape_error),
      ("two arguments", atom,
       atomic "(step @p2 :rule split :args (v0 v0))", shape_error),
      ("list as extra argument", atom,
       atomic "(step @p2 :rule split :args (v0 (@list)))", shape_error),
      ("list as single argument", atom,
       atomic "(step @p2 :rule split :args ((@list v0)))", shape_error),
      ("repeated false conclusion from a failed handler", atom,
       atomic ("(step @first false :rule split :args (v0))" ^
               "(step @p2 false :rule split :args ())"),
       shape_error ^ "; general step prover:"),
      ("premise", atom,
       atomic "(step @p2 :rule split :args (v0) :premises (@p1))",
       shape_error),
      ("integer argument", ``(i:int) = i``,
       "(assume @p1 (not (= v0 v0)))" ^
       "(step @p2 :rule split :args (v0))" ^ contra, shape_error),
      ("false displayed result cannot finish the proof", atom,
       "(step @p2 false :rule split :args (v0))",
       "final CPC conclusion is not F"),
      ("flattened pivot", compound,
       compound_steps "(or v0 v1 (not (or v0 v1))) " "v0",
       "annotated pivot is absent from its clause")]
  in
    proves cvc ([], ``a <= 5 ==> a * b <= 5 * (b:num)``)
  end)

val _ = block check_cvc_bag_array_goals

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    fun check label assertion expected forbidden =
      let
        val _ = testutils.tprint label
        val script = "(set-logic HO_ALL)(declare-const b (Bag Int))" ^
          "(declare-const p Bool)(declare-fun test ((Bag Int)) Bool)" ^
          "(assert " ^ assertion ^ ")(check-sat)"
        val asms = #assertions
          (parse_script SmtLib_Parser.default_typecheck_options script)
        val (_, query) = CVC.goal_to_SmtLib_translation (asms, boolSyntax.F)
        val text = String.concat query
      in
        if String.isSubstring expected text andalso
           not (String.isSubstring forbidden text)
        then testutils.OK () else die text
      end
  in
    check "Bag literal supplied by an enclosing let"
      "(let ((a (bag 1 2))) (let ((alias a)) (= b (ite p alias b))))"
      "(store ((as const (Array Int Int)) 0)" "(lambda";
    check "Bag literal supplied by a let inside an equality operand"
      "(= b (let ((a (bag 1 2))) (let ((alias a)) (ite p alias b))))"
      "(store ((as const (Array Int Int)) 0)" "(lambda";
    check "Bag literal in a shadowed binding"
      "(let ((a (bag 1 2))) (let ((a b)) (= b a)))"
      "(lambda" "(Array Int Int)";
    check "Bag literal passed directly to an opaque function"
      "(test (bag 1 2))" "(lambda" "(Array Int Int)";
    check "Bag literal used as the element of another bag"
      "(let ((a (bag 1 2))) (= (bag a 3) (bag a 4)))"
      "(store ((as const (Array (-> Int " "(Array Int Int)"
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    fun reject label reason action =
      (testutils.tprint label;
       action ();
       die "unexpected acceptance")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring reason (Feedback.message_of e) then
          testutils.OK ()
        else die (Feedback.message_of e)
    val x = ``x:int``
    val asm = ``BAG_IN (x:int) eq_int_f``
    val goal = ``BAG_IN (y:int) eq_int_f``
    val (translation, _) = CVC.goal_to_SmtLib_translation ([asm], goal)
    fun symbol tm = Redblackmap.find (#tmdict translation, (tm, 0))
    val bag = symbol ``eq_int_f:int -> num``
    val decl = "(declare-const " ^ bag ^ " (Array Int Int))"
    val dicts =
      SmtLib.parser_dicts_for_solver_translation "cvc5" translation
    fun parse steps =
      Portable.bracket (fn () => TextIO.openString ("(" ^ steps ^ ")"))
        TextIO.closeIn
        (CPC_ProofParser.parse_stream_with_version dicts "1.3.4")
    val member = "(< 0 (select " ^ bag ^ " " ^ symbol x ^ "))"
    val assumed = "(assume @p1 " ^ member ^ ")"
    val alleged = "(assume @p2 (not " ^ member ^ "))"
    val contra = "(step @p3 false :rule contra :premises (@p1 @p2))"
    val _ = reject "CPC bag array: wrong count sort"
      "incompatible redeclaration" (fn () => ignore
        (parse ("(declare-const " ^ bag ^ " (Array Int Bool))")))
    val _ = reject "CPC bag array: wrong index sort"
      "operand sort does not match" (fn () => ignore (parse
        (decl ^ "(assume @p1 (< 0 (select " ^ bag ^ " false)))")))
    val _ = reject "CPC bag array: unjustified membership echo"
      "extra hypothesis" (fn () => ignore
        (CPC_ProofReplay.check_proof_for_translation translation dicts
          ([asm], goal, parse (decl ^ assumed ^ alleged ^ contra))))
  in
    reject "cvc5 bag array: opaque natural count"
      "bag count requires an Int coercion" (fn () => ignore
        (CVC.goal_to_SmtLib_translation
          ([asm], ``test_raw_count (eq_int_f (x:int))``)))
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val quantified = ``!h:int -> int -> num. BAG_IN x (h i)``
    val higher_order = ``(P:(int -> int) -> bool) (\k. k + 1)``
    val computed = ``!h:int -> int -> num.
      BAG_IN x ((if p then h else h') i)``
    val redex = ``!h:int -> int -> num. BAG_IN x ((\k. h k) i)``
    val let_bound = ``let h = h' : int -> int -> num in BAG_IN x (h i)``
    val free_bag = ``BAG_IN (x:int) ((h:int -> int -> num) i)``
    val shadow = ``!h:int -> int -> num. (0:int) <= &(h j x)``
    val ordinary = ``!q:int -> int -> num. (0:int) <= &(q j x)``
    fun reject (label, asms) =
      (testutils.tprint label;
       ignore (CVC.goal_to_SmtLib_translation (asms, boolSyntax.F));
       die "unexpected bound application")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring "higher-order cvc5 functions over Sets or Bags"
             (Feedback.message_of e) then testutils.OK ()
        else die (Feedback.message_of e)
    val _ = List.app reject
      [("First-order bound function with bag result", [quantified]),
       ("Higher-order bound function with bag result",
        [higher_order, quantified]),
       ("LET-bound function with bag result", [higher_order, let_bound]),
       ("Computed bound function with bag result", [higher_order, computed]),
       ("Lambda application with bound bag-valued result", [redex])]
    val raw = CVC.goal_to_SmtLib_translation
    val dropping = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    val guard = ``(i:int) < j``
    val conclusion = ``(i:int) <= j``
    fun check_sent translate asms expected =
      let
        val goal = (asms, conclusion)
        val (translation, query) = translate goal
        val (sent, _) = SmtLib.sent_goal translation goal
      in
        if ListPair.allEq (fn (a,b) => Term.identical a b) (sent, expected)
        then String.concat query else die "wrong premises kept"
      end
    fun check_ordinary (label, context) =
      (testutils.tprint label;
       List.app (fn translate =>
         let
           val actual = context @ [free_bag, shadow, ordinary, guard]
           val control = context @ [free_bag, ordinary, ordinary, guard]
         in
           if check_sent translate actual actual =
              check_sent translate control control then ()
           else die "ordinary bound function changed representation"
         end) [raw,dropping];
       testutils.OK ())
    val _ = List.app check_ordinary
      [("First-order independent bound function and free bag", []),
       ("Higher-order independent bound function and free bag",
        [higher_order])]
  in
    testutils.tprint "cvc5 drops unsupported bound bag-valued premise";
    ignore (check_sent dropping [computed, guard] [guard]);
    testutils.OK ()
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val higher_order = ``(P:(int -> int) -> bool) (\k. k + 1)``
    val goal = ``(i:int) <= j``
    val bag = ``BAG_IN (x:int) eq_int_f``
    val set = ``(x:int) IN eq_int_set``
    val unary = ``(collection_function:(int -> num) -> bool) eq_int_f``
    val curried =
      ``(collection_function:(int -> num) -> int -> bool) eq_int_f (x:int)``
    val set_call = ``(collection_function:(int -> bool) -> bool) eq_int_set``
    val bare = ``(collection_function:(int -> num) -> bool) = f``
    val bag_domain = [higher_order, bag]
    val raw = CVC.goal_to_SmtLib_translation
    val drop = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    val contextual = "SMT sort mismatch"
    fun reject (label, reason, trans, input) =
      (testutils.tprint label;
       ignore (trans input);
       die "unexpected translation")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring reason (Feedback.message_of e) then
          testutils.OK ()
        else die (Feedback.message_of e)
    fun check (label, trans, kept, omitted, regime, fragment) =
      let
        val _ = testutils.tprint label
        val input = (omitted @ kept, goal)
        val (translation, query) = trans input
        val script = String.concat query
        val _ = parse_script SmtLib_Parser.default_typecheck_options script
        val (sent, conclusion) = SmtLib.sent_goal translation input
      in
        if #regime translation = regime andalso
           ListPair.allEq (fn (a,b) => Term.aconv a b) (sent, kept) andalso
           Term.aconv conclusion goal andalso
           String.isSubstring fragment script
        then testutils.OK () else die script
      end
    val ho = SmtLib.HigherOrder SmtLib.Standard27
    fun check_escape (label, premise, kept) =
      (reject (label ^ " in a strict premise", contextual, raw,
         (premise :: kept, goal));
       reject (label ^ " in the conclusion", contextual, drop, (kept,premise));
       check (label ^ " dropped", drop, kept, [premise], ho, ""))
    val _ = List.app check_escape
      [("Bare collection consumer equality", bare, unary :: bag_domain),
       ("Bare set consumer equality",
        ``(collection_function:(int -> bool) -> bool) = f``,
        [set_call, set, higher_order]),
       ("Conditional collection consumer",
        ``(if p then (collection_function:(int -> num) -> bool) else f) = g``,
        unary :: bag_domain),
       ("LET collection consumer",
        ``let f = (collection_function:(int -> num) -> bool) in f = g``,
        unary :: bag_domain),
       ("Collection consumer used as argument",
        ``(Q:((int -> num) -> bool) -> bool)
             (collection_function:(int -> num) -> bool)``,
        unary :: bag_domain),
       ("Marked partial collection consumer",
        ``(collection_function:(int -> num) -> (int -> num) -> bool)
            eq_int_f = f``,
        ``(collection_function:(int -> num) -> (int -> num) -> bool)
            eq_int_f eq_int_f`` :: bag_domain),
       ("Computed collection consumer",
        ``(if p then (collection_function:(int -> num) -> bool) else f)
            eq_int_f``,
        unary :: bag_domain)]
    val partial = ``(Q:(int -> bool) -> bool)
      ((collection_function:(int -> num) -> int -> bool) eq_int_f)``
    val _ = check ("CVC well-sorted partial collection consumer", raw,
      partial :: curried :: bag_domain, [], ho, "(-> (Array Int Int)")
    val shadow = ``!(f:(int -> num) -> bool). f = g ==> f = g``
    val shadowed = shadow :: ``(f:(int -> num) -> bool) eq_int_f`` ::
      bag_domain
    val numeric_application =
      ``(collection_function:(int -> num) -> num) eq_int_f = n``
    val numeric_cast =
      ``0i < &((collection_function:(int -> num) -> num) eq_int_f)``
    val numeric_bag =
      ``BAG_IN eq_int_f (collection_function:(int -> num) -> num)``
    val finite_bag = ``FINITE_BAG (b:int -> num)``
    val member = ``BAG_IN (x:int) b``
    val native = [higher_order, finite_bag, member]
    val literal =
      ``(f:(int -> num) -> int -> bool)
        (\k:int. if k = 1 then 2:num else 0) 0``
    val _ = check_escape ("Native bag literal signature",
      ``(f:(int -> num) -> int -> bool) ordinary 0``, literal :: native)
    val _ = check ("CVC set function domain", raw,
      [higher_order, set, set_call], [], ho, "(-> (Array Int Bool) Bool)")
    val _ = check ("CVC keeps free collection use beside bound equality",
      raw, shadowed, [], ho, "(-> (Array Int Int) Bool)")
    val _ = check ("CVC permissive bound equality keeps free collection use",
      drop, shadowed, [], ho, "(-> (Array Int Int) Bool)")
    val _ = check ("CVC drops the bag observation and keeps numeric calls",
      drop, numeric_application :: numeric_cast :: bag_domain, [numeric_bag],
      ho, "")
    val _ = check ("CVC chooses the regime after dropping its only HO premise",
      drop, [``BAG_IN (x:int) ((collection_function:int -> int -> num) 0)``],
      [``!h:int -> int -> num. BAG_IN x ((\k. h k) i)``],
      SmtLib.FirstOrder, "")
    val _ = check ("CVC selects from a set result of a native bag function",
      raw, native @
        [``(x:int) IN ((f:(int -> num) -> int -> bool) b)``,
         ``(f:(int -> num) -> int -> bool) b (y:int)``], [],
      ho, "(-> (Bag Int) (Array Int Bool))")
    val _ = check ("CVC membership of a native set", raw,
      [higher_order, ``FINITE (s:int -> bool)``, ``(x:int) IN s``,
       ``(s:int -> bool) y``], [], ho, "(Set Int)")
  in
    reject ("CVC native bag raw count", "bag.count requires an Int coercion",
      raw, (native @ [``(b:int -> num) y = n``], goal))
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val goal = ``(f:int -> bool) (x:int)``
    val asms = [``(P:(int -> int) -> bool) (\k. k + 1)``, goal]
    val (translation, _) = CVC.goal_to_SmtLib_translation (asms, goal)
    fun symbol tm = Redblackmap.find (#tmdict translation, (tm, 0))
    val f = symbol ``f:int -> bool``
    val x = symbol ``x:int``
    val dicts =
      SmtLib.parser_dicts_for_solver_translation "cvc5" translation
    fun parse steps =
      Portable.bracket (fn () => TextIO.openString ("(" ^ steps ^ ")"))
        TextIO.closeIn
        (CPC_ProofParser.parse_stream_with_version dicts "1.3.4")
    val member = "(@purify " ^ f ^ " " ^ x ^ ")"
    val steps = "(assume @a " ^ member ^ ")(assume @b (not " ^ member ^ "))" ^
      "(step @c false :rule contra :premises (@a @b))"
    val _ = testutils.tprint "CPC checks applied inline purification"
    val contradiction = CPC_ProofReplay.check_proof_for_translation
      translation dicts (asms, goal, parse steps)
    val theorem = Thm.CCONTR goal contradiction
    val _ = if Term.aconv (Thm.concl theorem) goal andalso
               List.all (Term.aconv goal) (Thm.hyp theorem) then
        (check_oracle_tags "CPC checks applied inline purification" theorem;
         testutils.OK ())
      else die "unexpected purification theorem"
    fun reject (label, rhs, expected) =
      (testutils.tprint label;
       ignore (parse ("(define @t () " ^ rhs ^ ")(assume @used @t)"));
       die "unexpected proof alias")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring expected (Feedback.message_of e) then
          testutils.OK () else die (Feedback.message_of e)
  in
    List.app reject
      [("CPC rejects empty purification", "(@purify)", "explicit argument"),
       ("CPC rejects ill-typed purification", "(@purify " ^ f ^ " false)",
        "attempt to match different tyops"),
       ("CPC rejects over-applied purification",
        "(@purify " ^ f ^ " " ^ x ^ " " ^ x ^ ")", "not a function type")]
  end)

(* Congruence across arithmetic, word and string solver steps. *)
val _ = block (fn () =>
  let
    fun check solver = List.app (fn goal => proves solver ([], goal))
  in
    check cvc
      [``(x:int) <= y /\ y <= x ==> (f:int->int) x = f y``,
       ``(x:int) <= y ==> y <= x ==>
          ((f:int->bool) x = f y) \/ ((g:int->bool) a = g b)``,
       ``(x:int) <= y ==> y <= x ==>
          ((g:int->bool) x = g y) \/ ((f:int->bool) a = f b)``,
       ``(x:int) < y \/ y < x \/ (f:int->int) x = f y``,
       ``(x:int) <= y /\ y <= x ==>
          (x =+ (a:int)) (f:int->int) = (y =+ a) f``,
       ``1 <= (x:int) /\ x <= 2 /\ (f:int->int) 1 = a /\ f 2 = a ==>
          f x = a``,
       ``(p ==> (x:int) <= y /\ y <= x) ==> (~p ==> x + 1 = z + 1) ==>
          (f:int->int) y = a /\ f z = a ==> f x = a``,
       ``~((x:word32) <+ y) /\ ~(y <+ x) ==> (f:word32->int) x = f y``,
       ``(a:smtstr) = SmtStr [97] ==> a = SmtStr [98] ==> F``];
    check z3
      [``(p ==> (x:word8) <=+ y /\ y <=+ x) ==> (~p ==> x + 1w = z + 1w) ==>
          (f:word8->int) y = a /\ f z = a ==> f x = a``,
       ``(x:word32) <=+ y /\ y <=+ x ==> word_log2 x = word_log2 y``]
  end)

fun replay_z3_translation label input (translation, query) =
  let
    fun post () path = Portable.bracket (fn () => TextIO.openIn path)
      TextIO.closeIn (fn stream =>
        case Z3.is_sat_stream stream of
          SolverSpec.UNSAT NONE =>
            let
              val (asms, goal) = SmtLib.sent_goal translation input
              val proof = Z3_ProofParser.parse_stream_with_version
                (SmtLib.parser_dicts_for_solver_translation "Z3" translation)
                (Z3.version_string ()) stream
              val th = Z3_ProofReplay.check_proof_with_definitions
                (SmtLib.translation_definitions translation)
                (asms, goal, proof)
            in SolverSpec.UNSAT (SOME (Thm.CCONTR goal th)) end
        | verdict => verdict)
    val solve = Z3.mk_Z3_fun label (fn _ => ((), query))
      Z3.proof_cmd_stem post
  in
    case solve input of
      SolverSpec.UNSAT (SOME th) => th
    | _ => die "expected checked Z3 proof"
  end

fun replay_cvc_translation label input (translation, query) =
  let
    fun prepare _ =
      (((SmtLib.sent_goal translation input, hd, []),
        (translation, CVC.arrays_exp query)), query)
    val solver = CVC.mk_CVC_CPC_fun label prepare CVC.cpc_command
      (fn data => CPC_ProofParser.with_cpc_checked_post_scope
        (CVC.checked_post label CVC.cpc_command
          (fn dicts => CPC_ProofParser.parse_stream_with_version dicts
            (CVC.version_string ()))
          CPC_ProofReplay.check_proof_for_translation data))
  in
    case solver input of
      SolverSpec.UNSAT (SOME th) => th
    | _ => die "expected checked cvc5 proof"
  end

val _ = block (fn () =>
  let
    val paired = ([``let (a,v) = (x:int,1:int) in 0 < a``],
      ``let (c,w) = (x:int,2:int) in 0 < c``)
    val computed =
      ([``case (p:int # (int # int)) of (a,q) =>
           case q of (b,c) => a + b < c``],
       ``let (a,(b,c)) = (p:int # (int # int)) in a + b < c``)
    val parallel = ([``(a:int) < x``],
      ``let (a,v) = (x:int,1:int) and c = a in c < a``)
    val parallel_lambda =
      ([``(P:(int -> int) -> bool)
          (let (a,b) = (x:int,y:int) and c = 1:int
           in \z:int. a + b + c + z)``],
       ``(P:(int -> int) -> bool) (\z:int. x + y + 1 + z)``)
    val projected =
      ([``let (a,b) = (x:int,y:int)
          in (P:int -> int -> bool) (FST (a,b)) (SND (a,b))``],
       ``(P:int -> int -> bool) (FST (x:int,y:int)) (SND (x,y))``)
    val guard = ``(i:int) < j``
    val goal = ``(i:int) <= j``
    val member = ``BAG_IN (x:int) (b:int -> num)``
    val native = [``FINITE_BAG (b:int -> num)``,member]
    val lexical = ``(let (k,v) = (b:int -> num, 1:num)
                     in if k = f then 3:num else 0) = n``
    val independent =
      [``let (a,v) = (b:int -> num, 1:num) in BAG_IN (x:int) a``,
       ``let (a,v) = (f:int -> num, 2:num) in a = g``,
       ``(g:int -> num) (y:int) = (n:num)``]
    val case_context =
      [guard, ``(P:(int -> int) -> bool) (\k. k + 1)``,
       ``BAG_IN (x:int) ((h:int -> int -> num) i)``]
    val bound = ``?h:int -> int -> num. case (u:int option) of NONE => T
      | SOME y => h y (x:int) = h y z``
    val renamed = ``?r:int -> int -> num. case (u:int option) of NONE => T
      | SOME y => r y (x:int) = r y z``
    val index = Term.mk_var ("a", ``:int``)
    val function = Term.mk_var ("h", ``:int -> num``)
    val same_named_index = Term.mk_var ("h", ``:int``)
    val prefix_body = ``case (u:int option) of NONE => (a:int) < a + 1
      | SOME y => (h:int -> num) (x:int) = h y``
    val prefix_context =
      [guard, ``(P:(int -> int) -> bool) (\k. k + 1)``,
       ``BAG_IN (x:int) (h':int -> num)``]
    fun check_sent input (translation,_) =
      let val (sent, conclusion) = SmtLib.sent_goal translation input in
        if ListPair.allEq (fn (a,b) => Term.identical a b)
             (sent,#1 input) andalso conclusion ~~ #2 input then ()
        else die "wrong sent sequent"
      end
    fun compare_prefix translate control input =
      let
        val result as (_,query) = translate input
        val expected as (_,control_query) = translate control
        val _ = check_sent control expected
      in
        if String.concat query = String.concat control_query then result
        else die "primed binder changed the representation of the count"
      end
    fun check_proof label th input hyps =
      if Thm.concl th ~~ #2 input andalso HOLset.equal
           (Thm.hypset th,HOLset.addList (Term.empty_tmset,hyps))
      then (check_oracle_tags label th; testutils.OK ())
      else die (Hol_pp.thm_to_string th)
    fun in_both_modes solver translate check tests =
      List.app (fn (mode,trans) =>
        List.app (fn (name,input,hyps) => run_test (fn () =>
          let
            val label = solver ^ " " ^ name ^ " " ^ mode
            val _ = testutils.tprint label
            val result = trans input
            val _ = check_sent input result
          in check label input hyps result end)) tests)
        [("strict",translate),("permissive",
          Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
            (SOME true) translate)]
    fun check_prefixes solver translate check =
      List.app (fn (quantifier,bind) =>
        let
          val actual = bind ([function,same_named_index],
            Term.subst [index |-> same_named_index] prefix_body)
          val expected = bind ([function,index],prefix_body)
          fun with_prefix body = (prefix_context @ [body], goal)
        in
          in_both_modes solver
            (compare_prefix translate (with_prefix expected)) check
            [(quantifier ^ " primed quantified and free heads",
              with_prefix actual, [guard])]
        end)
        [("forall",boolSyntax.list_mk_forall),
         ("exists",boolSyntax.list_mk_exists)]
    val collision_index = Term.mk_var ("h", ``:int``)
    val renamed_function = Term.mk_var ("r", ``:int -> num``)
    val count = ``n:num``
    val collision_bag = ``BAG_IN (x:int) (h:int -> num)``
    fun equation f = boolSyntax.mk_eq (Term.mk_comb (f,collision_index),count)
    fun paired_scope f = boolSyntax.mk_let
      (pairSyntax.mk_pabs (pairSyntax.mk_pair (collision_index,``w:int``),
        boolSyntax.mk_exists (f,equation f)), ``(y:int,1:int)``)
    fun prefix bind f = bind ([f,collision_index],equation f)
    val selector =
      ``case (h:int option) of NONE => T | SOME y =>
          ?h:int -> num. h y = (n:num)``
    val selector_control =
      ``case (h:int option) of NONE => T | SOME y =>
          ?r:int -> num. r y = (n:num)``
    fun nested_prefix (i,b,f,n) =
      boolSyntax.list_mk_forall ([i,b],boolSyntax.mk_disj (b,
        boolSyntax.list_mk_exists ([f,n],
          boolSyntax.mk_eq (Term.mk_comb (f,i),n))))
    val collisions =
      [("nested scalar and function prefixes", collision_bag,
        nested_prefix (collision_index,Term.mk_var ("h", ``:bool``),
          function,Term.mk_var ("h", ``:num``)),
        nested_prefix (index,``p:bool``,renamed_function,count)),
       ("outer paired LET and inner function", collision_bag,
        paired_scope function, paired_scope renamed_function),
       ("case-free mixed-type forall", collision_bag,
        prefix boolSyntax.list_mk_forall function,
        prefix boolSyntax.list_mk_forall renamed_function),
       ("case-free mixed-type exists", collision_bag,
        prefix boolSyntax.list_mk_exists function,
        prefix boolSyntax.list_mk_exists renamed_function),
       ("selector primes branch binder", ``BAG_IN (x:int) (h':int -> num)``,
        selector, selector_control)]
    fun compare_cases solver translate check cases =
      List.app (fn (label,bag,actual,control) =>
        let
          fun input premise =
            ([guard, ``(P:(int -> int) -> bool) (\k. k + 1)``,bag,premise],
             goal)
        in
          in_both_modes solver (compare_prefix translate (input control))
            check [(label, input actual, [guard])]
        end) cases
    fun shared_let_cases (shared, first, second) =
      let
        val bag = ``bag:int -> num``
        val ordinary = ``ordinary:int -> num``
        val outer = ``outer:int -> num``
        val placeholder = ``shared_function:(int -> num) -> bool``
        fun nested abstraction value =
          Term.subst [placeholder |-> abstraction]
            (boolSyntax.mk_let (Term.mk_abs (outer,
              boolSyntax.mk_let (placeholder,outer)),value))
        fun make name bind =
          let fun body (a,b) = boolSyntax.mk_conj
                (bind a bag,bind b ordinary)
          in (name,``BAG_IN (x:int) (bag:int -> num)``,
              body (shared,shared),body (first,second)) end
      in
        [make "shared LET function representations"
           (fn abstraction => fn value =>
              boolSyntax.mk_let (abstraction,value)),
         make "shared abstraction in separate lexical scopes" nested]
      end
    val cvc_shared = shared_let_cases
      (``\(k:int -> num). 0i < &(k (x:int))``,
       ``\(r:int -> num). 0i < &(r (x:int))``,
       ``\(s:int -> num). 0i < &(s (x:int))``)
    val z3_shared = shared_let_cases
      (``\(k:int -> num). k (x:int) = k (y:int)``,
       ``\(r:int -> num). r (x:int) = r (y:int)``,
       ``\(s:int -> num). s (x:int) = s (y:int)``)
    fun check_fragments fragments check label input hyps
        (result as (_,query)) =
      if List.all (fn fragment => String.isSubstring fragment
        (String.concat query)) fragments then check label input hyps result
      else die "wrong scoped collection representation"
    fun check_shared_sorts ordinary_sort check label input hyps
        (result as (translation,_)) =
      let
        val (types, _) = SmtLib.translation_dicts translation
        val num_sort = Redblackmap.find (types, numSyntax.num)
        val records = SmtLib.translation_records translation
        fun has_sort (term,sort) =
          List.exists (fn SmtLib.TermDeclaration
              {hol_term,arity,range_sort,...} =>
                arity = 0 andalso hol_term ~~ term andalso range_sort = sort
              | _ => false) records
      in
        if has_sort (``bag:int -> num``,"(Array Int Int)") andalso
           has_sort (``ordinary:int -> num``,ordinary_sort num_sort)
        then check label input hyps result
        else die "wrong shared LET operand sorts"
      end
    fun rename_callback names premise =
      let
        fun rename [] tm = tm
          | rename (name::rest) tm =
              let val (v,body) = Term.dest_abs tm in
                Term.rename_bvar name (Term.mk_abs (v,rename rest body))
              end
        val (lhs,rhs) = boolSyntax.dest_eq premise
      in
        case boolSyntax.strip_comb lhs of
          (head,callback::args) => boolSyntax.mk_eq
            (Term.list_mk_comb (head,rename names callback :: args),rhs)
        | _ => die "expected a sequence callback application"
      end
    val foldl = ``FOLDL (\(f:int -> num) (y:int).
      if f y = (n:num) then f else (k:int -> num))
      (init:int -> num) (xs:int list) = result``
    val foldli = ``smt_seq_foldli (\i:int. \(f:int -> num) (y:int).
      if f y = (n:num) then f else (k:int -> num))
      0 (init:int -> num) (xs:int list) = result``
    val mapi = ``smt_seq_mapi (\(i:int) (f:int -> num). f i = (n:num))
      0 (xs:(int -> num) list) = result``
    val genuine = ``smt_seq_mapi (\(i:int) (f:int -> num). BAG_IN i f)
      0 [BAG_INSERT (x:int) EMPTY_BAG] = result``
    val primed_bag = ``BAG_IN (x:int) (h':int -> num)``
    val callbacks =
      [("FOLDL callback", primed_bag, rename_callback ["h","h"] foldl, foldl),
       ("foldli callback", primed_bag,
        rename_callback ["i","h","h"] foldli, foldli),
       ("mapi callback", collision_bag, rename_callback ["h","h"] mapi, mapi)]
    val genuine_callback = ("mapi genuine bound bag", boolSyntax.T,
      rename_callback ["h","h"] genuine, genuine)
    fun cvc_check label input hyps result =
      check_proof label (replay_cvc_translation label input result) input hyps
    fun z3_check label input hyps result =
      check_proof label (replay_z3_translation label input result) input hyps
  in
    List.app (fn input => List.app (fn solver => proves solver input) [z3,cvc])
      [([``let (a,b) = (x:int,y:int)
           in (R:int -> int -> bool) a b``],
        ``(R:int -> int -> bool) x y``),
       ([``let (a,b) = (p:int#int) in a < b``],
        ``case (p:int#int) of (a,b) => a < b``),
       parallel,
       ([``(x:int) + y < z``],
        ``let (a,(b,c)) = (x:int,(y:int,z:int)) in a+b <= c``),
       ([``(\(a,b). a < b) (p:int#int)``],
        ``let (a,b) = (p:int#int) in a < b``),
       ([],``(let (a,b) = (p:int#int) in a+b) = (\(a,b). a+b) p``),
       ([],``let (a,b) = (p:num#num) in 0 <= a /\ 0 <= b``),
       ([],``let (a,b) = (p:real#real) in a <= b \/ b <= a``),
       ([],``let (l,m) = (p:int list#int list) in LENGTH l = LENGTH l``),
       ([``(x:num) < y``],
        ``(let (q,r) = (f:num -> num#num) x in 0 <= r) /\ x <= y``),
       ([``let (a,b) = (x:int,y:int)
           in !i:int. (R:int -> int -> bool) a i``],
        ``(R:int -> int -> bool) x y``)];
    proves cvc ([``UNCURRY (R:int -> int -> bool) (p:int#int)``],
      ``let (a,b) = (p:int#int) in (R:int -> int -> bool) a b``);
    if not (CVC.is_configured ()) then () else
      in_both_modes "cvc5" CVC.goal_to_SmtLib_with_get_proof_translation
        cvc_check
        [("literal paired LET", paired, #1 paired),
         ("computed nested paired LET", computed, #1 computed),
         ("parallel paired LET", parallel, #1 parallel),
         ("parallel paired LET returning a lambda",
          parallel_lambda, #1 parallel_lambda),
         ("paired LET with tuple projections", projected, #1 projected),
         ("paired LET with a bag",
          (native @ [lexical], ``let (k,v) = (b:int -> num, 1:num)
                                  in BAG_IN (x:int) k``), [member]),
         ("independent paired LET binders",
          (guard :: independent, goal), [guard]),
         ("independent quantified and free heads",
          (case_context @ [bound], goal), [guard]),
         ("renamed quantified head",
          (case_context @ [renamed], goal), [guard])];
    if not (Z3.is_configured ()) then () else
      in_both_modes "Z3"
        (Z3.goal_to_SmtLib_with_get_proof_translation_for_version
          (SOME (Z3.version_string ()))) z3_check
        [("parallel paired LET", parallel, #1 parallel),
         ("paired LET with tuple projections", projected, #1 projected)];
    if not (CVC.is_configured ()) then () else
      check_prefixes "cvc5" CVC.goal_to_SmtLib_with_get_proof_translation
        cvc_check;
    if not (Z3.is_configured ()) then () else
      check_prefixes "Z3"
        (Z3.goal_to_SmtLib_with_get_proof_translation_for_version
          (SOME (Z3.version_string ()))) z3_check;
    if not (CVC.is_configured ()) then () else
      let val translate = CVC.goal_to_SmtLib_with_get_proof_translation in
        compare_cases "cvc5" translate cvc_check collisions;
        compare_cases "cvc5" translate
          (check_shared_sorts (fn ty => "(-> Int " ^ ty ^ ")") cvc_check)
          cvc_shared
      end;
    if not (Z3.is_configured ()) then () else
      let
        val translate =
          Z3.goal_to_SmtLib_with_get_proof_translation_for_version
            (SOME (Z3.version_string ()))
      in
        compare_cases "Z3" translate z3_check (collisions @ callbacks);
        compare_cases "Z3" translate
          (check_shared_sorts (fn ty => "(Array Int " ^ ty ^ ")") z3_check)
          z3_shared;
        compare_cases "Z3" translate
          (check_fragments
            ["(seq.mapi (lambda ((b0 Int) (b1 (Array Int Int)))"]
            z3_check) [genuine_callback]
      end;
    List.app (fn (solver,simp) =>
      List.app (fn (name,premise) => run_test (fn () =>
        let
          val _ = testutils.tprint (solver ^ " scoped residual counts " ^ name)
          val asms = [``let (k,v) = (eq_int_f,x:int) in BAG_IN v k``,
            premise,``0i <= &(eq_int_g (x:int))``]
          val conclusion = ``0i < &(smt_range_num (eq_int_g (x:int) + 1))``
          val ((sent,_),_) = SolverSpec.simplify simp (asms,conclusion)
          val fact = ``eq_int_g (x:int) = Num (&(eq_int_g x))``
        in
          if List.exists (fn tm => tm ~~ fact) sent then testutils.OK ()
          else die "missing ordinary residual number round-trip fact"
        end))
        [("same names",``let (k,v) = (eq_int_g,y:int) in 0i < &(k v)``),
         ("renamed",``let (q,w) = (eq_int_g,y:int) in 0i < &(q w)``)])
      [("Z3",SmtLib.SIMP_TAC false),
       ("cvc5",SmtLib.CVC_SIMP_TAC false)]
  end)

val _ = new_constant ("test_collection_predicate", ``:(int -> num) -> bool``)
val _ = new_constant ("test_count_property", ``:int -> bool``)
val _ = new_constant ("test_bag_indexed_set", ``:(int -> num) -> bool``)
val _ = new_constant ("test_constructor_bag_at", ``:int -> int -> num``)

val _ = block (fn () =>
  if not (Z3.is_configured ()) then () else
  let
    val guard = ``(i:int) < j``
    val order = ``(i:int) <= j``
    val member = ``BAG_IN (x:int) (b:int -> num)``
    val sum = ``sum_CASE (u:int + int) Num Num``
    val shared = ``option_CASE (u:int option)
      ((\k:int. sum_CASE (v:int+int) Num Num) j)
      (\y. Num y) = (EMPTY_BAG:int->num) x``
    val equal_cases = ``sum_CASE (v:int+int) Num Num =
      sum_CASE (w:int+int) Num Num``
    val redex = ``option_CASE (u:int option)
      ((\z:bool. T) (BAG_IN (x:int) (\k:int. Num i))) (\y. T)``
    val equal_nums = [``Num (i:int) = (n:num)``,``Num (j:int) = n``]
    val equal_lambdas = ``(\k:int. Num i) = (\k:int. Num j)``
    val left_member = ``(\k:int. Num i) IN (s:(int->num)->bool)``
    val right_member = ``(\k:int. Num j) IN (s:(int->num)->bool)``
    val cast_independent = ``(&(case (u:int option) of NONE => Num i
      | SOME (y:int) => Num j):int) = k``
    val cast_selector = ``(&(case (u:int option) of NONE => Num i
      | SOME y => Num y):int) = k``
    fun contains parts script =
      List.all (fn part => String.isSubstring part script) parts
    fun any_wire _ = true
    val fixtures =
      [("independent case casts", [cast_independent],
        contains ["(ite ((_ is ctor_Option_Int_NONE) v3)",
                  "(v4 v0) (v4 v1))"]),
       ("selector case cast", [cast_selector],
        contains ["(ite ((_ is ctor_Option_Int_NONE) v3)",
                  "(v4 v0) (v4 (abs (sel_Option_Int_"]),
       ("direct case equality", [``case (u:int option) of NONE => T
           | SOME y => Num y = Num 1``], any_wire),
       ("nullary case branch", [``option_CASE (u:int option)
          ((\k:int. Num (-1)) j) (\y. Num y) = Num 1``], any_wire),
       ("shared pre-applied case", [shared,equal_cases], any_wire),
       ("shared pre-applied case reversed", [equal_cases,shared], any_wire),
       ("shared conditional case", [shared,``(if p then
          sum_CASE (v:int+int) Num Num else sum_CASE (w:int+int) Num Num) =
          sum_CASE (w:int+int) Num Num``], any_wire),
       ("mixed conditional count", [member,``case (u:int option) of
          NONE => T | SOME y => (if y < 0 then b y else (b:int->num) x) =
          Num y``], any_wire),
       ("case beside conditional count", [member,``^sum =
          (if p then (b:int->num) x else b y)``], any_wire),
       ("mixed case arms", [``option_CASE (u:int option) ((EMPTY_BAG:int->num) x)
          Num = option_CASE (v:int option) ((EMPTY_BAG:int->num) x) Num``],
          any_wire),
       ("LET binding Num", [member,``case (u:int option) of NONE => T
          | SOME y => let q = Num y in q = (b:int->num) y``], any_wire),
       ("LET binding a count", [member,``case (u:int option) of NONE => T
          | SOME y => let q = (b:int->num) y in q = Num y``], any_wire),
       ("case compared with LET alias", [member,
          ``let n = (b:int->num) x in ^sum = n``], any_wire),
       ("declared bag argument", [member,
          ``test_collection_predicate (b:int->num)``,
          ``case (u:int option) of NONE => T | SOME y =>
            test_collection_predicate (\k. Num (k+y))``], any_wire),
       ("eta-expanded Num branch", [``option_CASE (u:int option)
          Num (\y k. Num (k+y)) = Num``], any_wire),
       ("function domain", [``(f:num->bool) ^sum``], any_wire),
       ("constructor domain", [member,``SOME ^sum = SOME ((b:int->num) x)``],
          any_wire),
       ("SET DELETE element", [``(s:num set) DELETE ^sum = t``], any_wire),
       ("update index", [``((^sum =+ (i:int)) (f:num->int)) = f``],
          any_wire),
       ("update value", [``(((i:int) =+ ^sum) (f:int->num)) = f``],
          any_wire),
       ("parsed bag element", [``BAG_IN (x:num) (\k:num.
          if k = ^sum then 1 else 0)``], any_wire),
       ("sequence result application",
          [``smt_seq_nth [f:num->bool] 0 ^sum``], any_wire)]
    val trans = Z3.goal_to_SmtLib_with_get_proof_translation_for_version
      (SOME (Z3.version_string ()))
    fun check translate mode (name,premises,conclusion,wire) =
      run_test (fn () =>
        let
          val label = "Z3 numeric case " ^ name ^ " " ^ mode
          val _ = testutils.tprint label
          val input = (premises,conclusion)
          val result as (translation,query) = translate input
          val (sent,goal) = SmtLib.sent_goal translation input
          val _ = if ListPair.allEq (fn (a,b) => Term.identical a b)
              (sent,premises) andalso
              goal ~~ conclusion andalso wire (String.concat query)
            then () else die (String.concat query)
          val th = replay_z3_translation label input result
        in
          if Thm.concl th ~~ conclusion andalso
             List.all (fn h => List.exists (Term.aconv h) premises)
               (Thm.hyp th) then
            (check_oracle_tags label th; testutils.OK ())
          else die (Hol_pp.thm_to_string th)
        end)
    val inputs = List.map (fn (name,premises,wire) =>
      (name,guard::premises,order,wire)) fixtures @
      [("equally opaque lambdas",redex::equal_nums,equal_lambdas,any_wire),
       ("opaque lambda set membership",
        redex::equal_nums @ [equal_lambdas,right_member],left_member,any_wire),
       ("opaque lambda direct application",
        redex::equal_nums,
        ``(\k:int. Num i) x = (n:num)``,any_wire)]
    val _ = List.app (fn (mode,translate) =>
      List.app (check translate mode) inputs)
      [("strict",trans),("permissive",Thread_Data.setmp
        SmtLib.drop_untranslatable_assumptions (SOME true) trans)]
    (* Exercise the public path in which a bag is rewritten to Num of an
       integer count, and the proof needs an assumption using the case. *)
    val claim = ``SOME ^sum = SOME ((b:int->num) x)``
    val q = Term.mk_var ("case_result",Type.bool)
    val input = ([guard,member,claim,boolSyntax.mk_imp (claim,q)],q)
    val _ = run_test (fn () =>
      let
        val label = "Z3 numeric case constructor and bag count checked proof"
        val _ = testutils.tprint label
        val th = Tactical.TAC_PROOF (input,HolSmtLib.Z3_TAC)
      in
        if Thm.concl th ~~ q andalso
           List.exists (Term.aconv claim) (Thm.hyp th) then
          (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end)
  in () end)

val _ = block (fn () =>
  if not (Z3.is_configured ()) then () else
  let
    val selected = ``(if p then a else b) T:word8 bag``
    val shared = Term.subst [``b:word8 bag`` |-> selected]
      ``BAG_MERGE (b:word8 bag) b``
    val instantiate = Term.subst [``m:word8 bag`` |-> shared]
    val premise = instantiate ``BAG_IN (x:word8) m``
    val same = instantiate ``BAG_IN (x:word8) (BAG_MERGE m m)``
    val other = instantiate ``BAG_IN (y:word8) (BAG_MERGE m m)``
    val bridge = boolSyntax.mk_imp (premise,other)
    fun check (label,asms,goal,required) = run_test (fn () =>
      let
        val _ = testutils.tprint label
        val theorem = Tactical.TAC_PROOF ((asms,goal),HolSmtLib.Z3_TAC)
        val hyps = Thm.hyp theorem
      in
        if Thm.concl theorem ~~ goal
           andalso List.all (fn h => List.exists (Term.aconv h) hyps) required
           andalso List.all (fn h => List.exists (Term.aconv h) asms) hyps then
          (check_oracle_tags label theorem; testutils.OK ())
        else die (Hol_pp.thm_to_string theorem)
      end)
  in
    List.app check
      [("Z3 keeps membership of a shared conditional bag",
        [premise,``q:bool``],same,[premise]),
       ("Z3 shares bag terms across a premise and an implication",
        [premise,bridge],other,[premise,bridge]),
       ("Z3 shares bag terms across an implication and a premise",
        [bridge,premise],other,[premise,bridge])];
    run_test (fn () =>
      let
        val _ = testutils.tprint "Z3 leaves a shared conditional bag open"
        val leaf = ``(if p then a else b) T:bool bag``
        val shared = Term.subst [``c:bool bag`` |-> leaf]
          ``BAG_MERGE (c:bool bag) c``
        val goal = Term.subst [``m:bool bag`` |-> shared]
          ``BAG_MERGE (m:bool bag) m = EMPTY_BAG``
      in expect_sat "Z3 (proofs)" HolSmtLib.Z3_TAC goal; testutils.OK () end)
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val shadow = ``!h:int -> int -> num. test_count_property (&(h j x))``
    val kept = ``!q:int -> int -> num. test_count_property (&(q j x))``
    val bag = ``BAG_IN (x:int) ((h:int -> int -> num) i)``
    val ho = ``(P:(int -> int) -> bool) (\k. k + 1)``
    val goal = ``test_count_property (&((g:int -> int -> num) j x))``
    val unsupported = ``!h:int -> int -> num.
      BAG_IN (x:int) ((if p then h else h') i)``
    val raw = CVC.goal_to_SmtLib_with_get_proof_translation
    val drop = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    fun check (label, translate, premises, expected) =
      let
        val _ = testutils.tprint label
        val input = (ho :: bag :: premises, goal)
        val (translation, query) = translate input
        val (sent, conclusion) = SmtLib.sent_goal translation input
        val _ = if ListPair.allEq (fn (a,b) => Term.identical a b)
            (sent, ho :: bag :: expected) andalso Term.aconv conclusion goal
          then () else die "wrong assumption occurrence retained"
        val th = replay_cvc_translation label input (translation, query)
      in
        if Thm.concl th ~~ goal andalso
           ListPair.allEq (fn (a,b) => Term.aconv a b)
             (Thm.hyp th, [kept]) then
          (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end
  in
    List.app (fn input => run_test (fn () => check input))
      [("cvc5 retains both independently bound premises", raw,
        [shadow, kept], [shadow, kept]),
       ("cvc5 retains both premises in reverse order", drop,
        [kept, shadow], [kept, shadow]),
       ("cvc5 drops first unsupported bound bag premise", drop,
        [unsupported, kept], [kept]),
       ("cvc5 drops last unsupported bound bag premise", drop,
        [kept, unsupported], [kept])]
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val finite_bag = ``FINITE_BAG (b:int -> num)``
    val member = ``BAG_IN (x:int) (b:int -> num)``
    val finite_set = ``FINITE (s:int -> bool)``
    val set_member = ``(x:int) IN s``
    val guard = ``(i:int) < j``
    val goal = ``(i:int) <= j``
    val raw = CVC.goal_to_SmtLib_translation
    val drop = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    val native = [finite_bag, member, guard]
    fun reject (label, reason, translation, input) =
      (testutils.tprint label;
       ignore (translation input);
       die "unexpected acceptance")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring reason (Feedback.message_of e)
        then testutils.OK ()
        else die (Feedback.message_of e)
    fun check_drop (label, reason, context, premise) =
      let
        val _ = reject (label ^ " strict premise", reason, raw,
          (context @ [premise], goal))
        val _ = reject (label ^ " conclusion", reason, drop,
          (context, premise))
        val _ = testutils.tprint (label ^ " dropped")
        val input = (context @ [premise], goal)
        val (translation, _) = drop input
        val (sent, conclusion) = SmtLib.sent_goal translation input
      in
        if ListPair.allEq (fn (a,b) => Term.identical a b) (sent, context)
           andalso conclusion ~~ goal then testutils.OK ()
        else die "wrong premises kept"
      end
    val raw_error = "native cvc5 bag.count requires an Int coercion"
    val native_literal = ``(\k:int. if k = 1 then 2:num else 0) x = n``
    val compound = ``BAG_UNION (b:int -> num) b (x:int) = (n:num)``
    val bound = ``!(h:(int -> num) -> bool).
      h (\k:int. if k = 1 then 2:num else 0)``
    val mixed =
      ``test_collection_predicate (\k:int. if k = 1 then 2:num else 0)``
    val unmarked = ``test_collection_predicate ordinary``
    val _ = List.app (fn input => run_test (fn () => check_drop input))
      [("Native bag literal raw count", raw_error, native, native_literal),
       ("Compound native bag raw count", raw_error, native, compound),
       ("Native compound count after finite-bag rewrite", raw_error, native,
        ``BAG_UNION (b:int -> num) b (if FINITE_BAG b then x else y) = n``),
       ("Native direct count after finite-bag rewrite", raw_error, native,
        ``(b:int -> num) (if FINITE_BAG b then x else y) = n``),
       ("Native count after finite-set rewrite", raw_error,
        finite_set :: set_member :: native,
        ``BAG_UNION (b:int -> num) b (if FINITE (s:int -> bool) then x else y) = n``),
       ("Native raw count through literal alias", raw_error, native,
        ``let a = (\k:int. if k = 1 then 2:num else 0) in a x = n``),
       ("Native literal alias passed to bound function",
        "higher-order cvc5 functions over Sets or Bags", native,
        ``!h:(int -> num) -> bool.
           let a = (\k:int. if k = 1 then 2:num else 0) in h a``),
       ("Native literal alias chain passed to bound function",
        "higher-order cvc5 functions over Sets or Bags", native,
        ``!h:(int -> num) -> bool.
           let a = (\k:int. if k = 1 then 2:num else 0) in
           let c = a in h c``),
       ("Native literal passed to bound function",
        "higher-order cvc5 functions over Sets or Bags", native, bound)]
    val _ = run_test (fn () =>
      check_drop ("Ranked native collection argument with mixed sort",
        "SMT sort mismatch", native @ [mixed], unmarked))
    val _ = run_test (fn () =>
      check_drop ("Ranked native literal alias with mixed sort",
        "SMT sort mismatch", native @
          [``let a = (\k:int. if k = 1 then 2:num else 0) in
              test_collection_predicate a``], unmarked))
    val _ = run_test (fn () =>
      let
        val donor = ``!h:int -> int -> num.
          BAG_IN (x:int) ((if p then h else g) i)``
        val consumer = ``!h:int -> int -> num.
          0i <= &((if p then h else g) i x)``
        val ordinary = ``!u:int -> int -> num.
          0i <= &((if p then u else g) i x)``
        val context = [``(P:(int -> int) -> bool) (\k. k + 1)``, guard]
        val _ = reject ("Computed bound result prefix strict",
          "higher-order cvc5 functions over Sets or Bags", raw,
          (context @ [donor, consumer], goal))
        val _ = testutils.tprint "Computed bound result prefix dropping"
        val input = (context @ [donor, consumer, ordinary], goal)
        val (translation, query) = drop input
        val _ = parse_script SmtLib_Parser.default_typecheck_options
          (String.concat query)
        val (sent, conclusion) = SmtLib.sent_goal translation input
      in
        if ListPair.allEq (fn (a,b) => Term.identical a b)
            (sent, context @ [consumer, ordinary]) andalso conclusion ~~ goal
        then testutils.OK () else die "wrong computed-prefix premises kept"
      end)
    val _ = run_test (fn () =>
      let
        val _ = testutils.tprint "Native literal alias and rewritten cast"
        val (_, alias_query) = raw (native,
          ``let a = (\k:int. if k = 1 then 2:num else 0) in 0i < &(a 1)``)
        val (_, finite_query) = raw (native,
          ``0i < &((b:int -> num) (if FINITE_BAG b then x else y))``)
        val scripts = List.map String.concat [alias_query, finite_query]
        val _ = List.app (ignore o
          parse_script SmtLib_Parser.default_typecheck_options) scripts
      in
        if List.all (String.isSubstring "bag.count") scripts then
          testutils.OK () else die (String.concat scripts)
      end)
    val _ = run_test (fn () =>
      let
        val label = "Ordinary literal binder beside same-named free bag"
        val _ = testutils.tprint label
        val asms =
          [``BAG_IN (x:int) (k:int -> num)``,
           ``(P:((int -> num) -> num) -> bool)
             (\k:int -> num. if k = u then 3:num else 0)``, guard]
        val input = (asms, goal)
        val (translation, query) =
          CVC.goal_to_SmtLib_with_get_proof_translation input
        val _ = parse_script SmtLib_Parser.default_typecheck_options
          (String.concat query)
        val (sent, conclusion) = SmtLib.sent_goal translation input
        val _ = if ListPair.allEq (fn (a,b) => Term.identical a b)
            (sent, asms) andalso conclusion ~~ goal
          then () else die "wrong assumptions retained"
        val th = replay_cvc_translation label input (translation, query)
      in
        if Thm.concl th ~~ goal andalso
           ListPair.allEq (fn (a,b) => Term.aconv a b)
             (Thm.hyp th, [guard])
        then (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end)
    fun check_sent input expected translation =
      let val (sent, conclusion) = SmtLib.sent_goal translation input in
        if ListPair.allEq (fn (a,b) => Term.identical a b) (sent, expected)
           andalso conclusion ~~ #2 input then () else die "wrong sent goal"
      end
    fun checked label trans input expected hyps =
      let
        val _ = testutils.tprint label
        val result as (translation, _) = trans input
        val _ = check_sent input expected translation
        val th = replay_cvc_translation label input result
      in
        if Thm.concl th ~~ #2 input andalso
           length (Thm.hyp th) = length hyps andalso
           List.all (fn h => List.exists (Term.aconv h) hyps) (Thm.hyp th)
        then (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end
    val raw_proof = CVC.goal_to_SmtLib_with_get_proof_translation
    (* cvc5 echoes each bag membership as a comparison on array counts.
       Require the checked proof to recover the original let-bound premise. *)
    val _ = List.app (fn (label, term) => run_test (fn () =>
      checked label raw_proof ([term], term) [term] [term]))
      [("Array bag difference under let",
        ``let b = f:int -> num in BAG_IN (x:int) (BAG_DIFF b g)``),
       ("Array bag insertion under let",
        ``let b = f:int -> num in BAG_IN (x:int) (BAG_INSERT y b)``)]
    val drop_proof = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw_proof
    val _ = run_test (fn () =>
      let
        val donor = ``!h:int -> int -> num.
          BAG_IN (x:int) ((if p then h else g)
            (if FINITE (s:int -> bool) then i else j))``
        val consumer = ``!h:int -> int -> num.
          0i <= &((if p then h else g)
            (if FINITE (t:int -> bool) then i else j) x)``
        val context = [finite_set, ``FINITE (t:int -> bool)``, guard]
        val reason = "higher-order cvc5 functions over Sets or Bags"
        val _ = reject ("Finite distinct bound prefixes strict", reason, raw,
          (context @ [donor, consumer], goal))
        val expected = context @ [consumer]
      in
        checked "Finite distinct bound prefixes dropping" drop_proof
          (context @ [donor, consumer], goal) expected [guard];
        checked "Finite distinct bound prefixes reverse order" drop_proof
          (context @ [consumer, donor], goal) expected [guard]
      end)
    fun valid_query (label, trans, input, expected) =
      let
        val _ = testutils.tprint label
        val (translation, query) = trans input
        val _ = check_sent input expected translation
        val _ = parse_script SmtLib_Parser.default_typecheck_options
          (String.concat query)
        (* Exercise the actual solver input without requesting a certificate. *)
        val solver = CVC.mk_CVC_fun label
          (fn _ => (CVC.arrays_exp query, query))
          (fn arrays => " --quiet --fp-exp --sets-exp " ^
            CVC.arrays_exp_option arrays ^ "--lang smt ")
          (Lib.K CVC.is_sat_file)
      in
        case solver input of
          SolverSpec.UNSAT NONE => testutils.OK ()
        | _ => die "expected unsat cvc5 query"
      end
    val result_context = [guard,
      ``BAG_IN (x:int) ((p:int -> int -> num) j)``,
      ``BAG_IN (x:int) ((q:int -> int -> num) j)``]
    val argument_context = [guard, member,
      ``(p:(int -> num) -> bool) b``, ``(q:(int -> num) -> bool) b``]
    val prefix_context = [guard, member,
      ``0i <= (p:(int -> num) -> int -> int) b (x:int)``,
      ``0i <= (q:(int -> num) -> int -> int) b (x:int)``]
    val _ = List.app (fn (label, context, premise) =>
      List.app (fn (mode, trans) => run_test (fn () =>
        let val asms = context @ [premise]
        in checked (label ^ mode) trans (asms, goal) asms [guard] end))
        [(" strict", raw_proof), (" permissive", drop_proof)])
      [("Bound variable only in collection-result guard", result_context,
        ``!h:int -> int -> num.
           BAG_IN (x:int) ((if h i y = n then p else q) (j:int))``),
       ("Nested conditional collection-result guard", result_context,
        ``!h:int -> int -> num.
           BAG_IN (x:int) ((if h i y = n then (if r then p else q)
                            else p) (j:int))``),
       ("Bound variable only in collection-argument guard", argument_context,
        ``!h:(int -> num) -> bool. (if h u then p else q) (b:int -> num)``),
       ("Bound variable only in lambda bag-insertion guard", [guard, member],
        ``!h:int -> int -> num. BAG_IN (x:int)
           ((\i:int. BAG_INSERT (if h i i = n then i else 0) b) (j:int))``)]
    val _ = List.app (fn (label, context, premise) => run_test (fn () =>
      let
        val reason = "higher-order cvc5 functions over Sets or Bags"
        val input = (context @ [premise], goal)
        val _ = reject (label ^ " strict", reason, raw, input)
        val _ = reject (label ^ " conclusion", reason, drop, (context, premise))
      in checked (label ^ " dropped") drop_proof input context [guard] end))
      [("Bound collection result branch", result_context,
        ``!h:int -> int -> num. BAG_IN (x:int)
           ((if r then h else p) (j:int))``),
       ("Bound collection argument branch", argument_context,
        ``!h:(int -> num) -> bool. (if r then h else p) (b:int -> num)``),
       ("Bound collection argument inside guard", argument_context,
        ``!h:(int -> num) -> bool. (if h (b:int -> num) then p else q) b``),
       ("Bound bag argument before final argument", prefix_context,
        ``let h = (p:(int -> num) -> int -> int) in
            0i <= (if r then h else q) b x``),
       ("Bound bag argument prefix inside guard", prefix_context,
        ``let h = (p:(int -> num) -> int -> int) in
            (if (if r then h else q) b x = 0i then p else q) b = p b``),
       ("Bound set argument prefix inside guard", [guard, set_member],
        ``let h = (p:(int -> bool) -> int -> int) in
            (if (if r then h else q) s x = 0i then p else q) s = p s``)]
    val _ = run_test (fn () =>
      let
        val context = [guard, member]
        val premise = ``!h:(int -> num) -> num.
          ((\a:int -> num. if h a = 0 then 1:num else 0) b) = n``
        val input = (context @ [premise], goal)
        val reason = "SMT sort mismatch"
        val _ = reject ("Marked argument through lambda guard strict",
          reason, raw, input)
        val _ = reject ("Marked argument through lambda guard conclusion",
          reason, drop, (context, premise))
      in checked "Marked argument through lambda guard dropped"
        drop_proof input context [guard] end)
    val array_context = [finite_set, ``FINITE (t:int -> bool)``,
      ``BAG_IN (x:int) (\k:int. if FINITE (s:int -> bool) then 1:num else 0)``,
      guard]
    val _ = List.app (fn (label, premise) => run_test (fn () =>
      let val asms = array_context @ [premise] in
        valid_query (label ^ " strict", raw, (asms, goal), asms);
        valid_query (label ^ " permissive", drop, (asms, goal), asms)
      end))
      [("Raw count with distinct finite test",
        ``(\k:int. if FINITE (t:int -> bool) then 1:num else 0) x = n``),
       ("Ordinary LET alias with distinct finite test",
        ``let a = (\k:int. if FINITE (t:int -> bool) then 1:num else 0)
           in 0i < &(a x)``)]
    val _ = List.app (fn (label, premise) => run_test (fn () =>
      let val asms = native @ [premise] in
        checked (label ^ " strict") raw_proof (asms, goal) asms [guard];
        checked (label ^ " permissive") drop_proof (asms, goal) asms [guard]
      end))
      [("Native literal and ordinary LET bindings",
        ``(let c = (\k:int. if k = 1 then 2:num else 0) in (&(c 1):int)) <
           (let d = f:int -> num in &(d 1))``),
       ("Native literal alias and ordinary LET bindings",
        ``let a = (\k:int. if k = 1 then 2:num else 0) in
           (let c = a in (&(c 1):int)) < (let d = f:int -> num in &(d 1))``)]
    val _ = run_test (fn () =>
      let val asms = native @
        [``FINITE (s:bool -> bool)``,
         ``FINITE (test_collection_predicate
           (\k:int. if k = 1 then 2:num else 0) INSERT s) ==> (i:int) < j``,
         unmarked]
      in
        valid_query ("Finite-only native collection application", raw,
          (asms, goal), asms)
      end)
    val _ = run_test (fn () =>
      let
        val kept = native @
          [``(P:(int -> int) -> bool) (\k. k + 1)``,
           ``LET (p:(int -> num) -> bool) b``]
        val asms = kept @ [``LET (q:(int -> num) -> bool) (f:int -> num)``]
      in
        reject ("Mixed nonlexical LET strict", "SMT sort mismatch", raw,
          (asms, goal));
        valid_query ("Mixed nonlexical LET permissive", drop, (asms, goal), kept)
      end)
    val _ = run_test (fn () =>
      let
        val asms = [finite_set, guard,
          ``!k:int. smtfp_is_nan
            (smtfp_intro (if FINITE (k INSERT s) then a else b) : (4,3) smtfp)``]
      in
        checked "Finite-only float dependency strict" raw_proof
          (asms, goal) asms [guard];
        checked "Finite-only float dependency permissive" drop_proof
          (asms, goal) asms [guard]
      end)
    val _ = List.app (fn (label, conclusion) => run_test (fn () =>
      valid_query (label, raw, ([finite_set], conclusion), [finite_set])))
      [("Finite float image equality",
        ``!k:int. smtfp_is_nan
          (smtfp_intro (if FINITE (k INSERT s) then a else b) : (4,3) smtfp) =
          smtfp_is_nan (smtfp_intro (if T then a else b) : (4,3) smtfp)``),
       ("Finite string image equality",
        ``!k:int. str_inj (if FINITE (k INSERT s) then a else b) =
          str_inj (if T then a else b)``)]
    val _ = run_test (fn () =>
      let
        val asms = [finite_set, guard,
          ``!k:int. str_inj (if FINITE (k INSERT s) then a else b) = u``]
      in
        checked "Finite-only string dependency strict" raw_proof
          (asms, goal) asms [guard];
        checked "Finite-only string dependency permissive" drop_proof
          (asms, goal) asms [guard]
      end)
    val _ = run_test (fn () =>
      let val asms = [finite_set, guard,
        ``!k:int. smtfp_is_nan
          (smtfp_intro (if k = 0 then a else b) : (4,3) smtfp)``]
      in valid_query ("Bound-dependent float image", raw, (asms, goal), asms)
      end)
    val set_cond = ``if FINITE (s:int -> bool) then (i:int) < j else p``
    val bag_cond = ``if FINITE_BAG (b:int -> num) then (i:int) < j else p``
    val array_member =
      ``BAG_IN (x:int) (\k:int. if FINITE (s:int -> bool) then 1:num else 0)``
    val _ = List.app (fn (label, asms, conclusion, hyps) => run_test (fn () =>
      checked label raw_proof (asms, conclusion) asms hyps))
      [("Finite insert proof", [finite_set],
        ``FINITE ((x:int) INSERT s)``, [finite_set]),
       ("Finite set under conditional proof", [finite_set, set_cond],
        goal, [finite_set, set_cond]),
       ("Finite bag under conditional proof", [finite_bag, member, bag_cond],
        goal, [finite_bag, member, bag_cond]),
       ("Finite guarded fallback count proof", [finite_set, array_member],
        ``0i < &((\k:int. if FINITE (s:int -> bool) then 1:num else 0) x)``,
        [finite_set])]
    val _ = run_test (fn () =>
      let
        val label = "Finite guard in generated case body"
        val _ = testutils.tprint label
        val input = ([finite_set],
          ``(case v:int option of NONE => 0i
            | SOME y => if FINITE (y INSERT s) then 1i else 0i) <= 1i``)
        val query = String.concat (#2 (raw input))
        val _ = parse_script SmtLib_Parser.default_typecheck_options query
      in
        if String.isSubstring "(ite true" query
        then testutils.OK () else die query
      end)
    val _ = List.app (fn (label, asms, conclusion) => run_test (fn () =>
      let
        val _ = testutils.tprint label
        val query = String.concat (#2 (raw (asms, conclusion)))
        val _ = parse_script SmtLib_Parser.default_typecheck_options query
      in
        if String.isSubstring "(=> true" query andalso
           not (List.exists (fn token => String.isSubstring token query)
             ["(set-logic HO_", "(Array ", "(_ BitVec ", "(div "])
        then testutils.OK () else die query
      end))
      [("Finite-only word set features",
        [``FINITE (s:word8 -> bool)``],
        ``FINITE (s:word8 -> bool) ==> (i:int) <= j``),
       ("Finite-only bag literal regime", [finite_bag],
        ``FINITE_BAG (\k:int. if k = 1 then 2:num else 0) ==> (i:int) <= j``),
       ("Finite-only division encoding", [finite_set],
        ``FINITE (((a:int) / b) INSERT s) ==> (i:int) <= j``)]
    val _ = testutils.tprint "Native finiteness hypotheses retained for replay"
    val native_assumptions = finite_set :: set_member :: native
    val (translation, _) = raw (native_assumptions, goal)
    val _ = if ListPair.allEq (fn (a,b) => Term.identical a b)
        (#1 (SmtLib.sent_goal translation (native_assumptions, goal)),
         native_assumptions)
      then testutils.OK () else die "finiteness hints lost"
    fun count_control (label, asms, conclusion, fragment) =
      let
        val _ = testutils.tprint label
        val (_, query) = raw (asms, conclusion)
        val (_, _, tac) = cvc
        val theorem = Tactical.TAC_PROOF ((asms, conclusion), tac)
      in
        if String.isSubstring fragment (String.concat query) andalso
           Thm.concl theorem ~~ conclusion andalso
           length (Thm.hyp theorem) = length asms andalso
           List.all (fn h => List.exists (Term.aconv h) asms) (Thm.hyp theorem)
        then (check_oracle_tags label theorem; testutils.OK ())
        else die (Hol_pp.thm_to_string theorem)
      end
  in
    count_control ("Native compound count control", [finite_bag, member],
      ``0i < &(BAG_UNION (b:int -> num) b (x:int))``, "bag.count");
    count_control ("Array ordinary count control", [member],
      ``0i < &((b:int -> num) (x:int))``, "select")
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val raw = CVC.goal_to_SmtLib_translation
    val drop = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    val ho = ``(P:(int -> int) -> bool) (\k. k + 1)``
    val guard = ``(i:int) < j``
    val goal = ``(i:int) <= j``
    val bag = ``BAG_IN (x:int) (a:int -> num)``
    val bag_index = ``(q:int -> num) IN (s:(int -> num) -> bool)``
    val set = ``(x:int) IN (p:int -> bool)``
    val set_index = ``(q:int -> bool) IN (s:(int -> bool) -> bool)``
    val native_bag = [``FINITE_BAG (b:int -> num)``,
      ``BAG_IN (x:int) b``, guard]
    val native_set = [``FINITE (s:int -> bool)``, ``(x:int) IN s``]
    val index_error = "cvc5 collection-valued index"
    val contextual_error = "SMT sort mismatch"
    fun reject (label, reason, translation, input) =
      (testutils.tprint label;
       ignore (translation input);
       die "unexpected collection index")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring reason (Feedback.message_of e)
        then testutils.OK ()
        else die (Feedback.message_of e)
    fun check_with (label, reason, context, premise, fragments, retained) =
      let
        val _ = reject (label ^ " strict premise", reason, raw,
          (context @ [premise], goal))
        val _ = reject (label ^ " conclusion", reason, drop,
          (context, premise))
        val _ = testutils.tprint (label ^ " dropped")
        val input = (context @ [premise], goal)
        val (translation, query) = drop input
        val (sent, conclusion) = SmtLib.sent_goal translation input
      in
        if ListPair.allEq (fn (a,b) => Term.identical a b) (sent, retained)
           andalso conclusion ~~ goal andalso
           List.all (fn fragment => String.isSubstring fragment
             (String.concat query)) fragments then
          let val solver = CVC.mk_CVC_fun label
              (fn _ => (CVC.arrays_exp query, query))
              (fn arrays => " --quiet --fp-exp --sets-exp " ^
                CVC.arrays_exp_option arrays ^ "--lang smt ")
              (Lib.K CVC.is_sat_file)
          in case solver input of
               SolverSpec.UNSAT NONE => testutils.OK ()
             | _ => die "expected unsat cvc5 query"
          end
        else die (String.concat query)
      end
    fun check (label, context, premise) =
      check_with (label, index_error, context, premise, [], context)
    fun check_declaration (label, context, premise, retained) =
      check_with (label, "cvc5", context, premise, [], retained)
    val constructor_bag = ``BAG_IN (x:int) (b:int -> num)``
    val constructor_finite_bag = ``FINITE_BAG (b:int -> num)``
    val constructor_finite_set = ``FINITE (s:int set)``
    val constructor_direct = ``SOME (b:int -> num) = q``
    fun constructor_check (label, witnesses, premise) =
      let val context = witnesses @ [guard] in
        check_with ("Datatype field " ^ label, contextual_error,
                    context, premise, [], context)
      end
    fun constructor_control (label, premises) =
      let
        val _ = testutils.tprint ("Datatype field " ^ label)
        val assumptions = premises @ [guard]
        val thm = Tactical.TAC_PROOF
          ((assumptions, goal), HolSmtLib.CVC_TAC)
        val _ = check_oracle_tags label thm
      in
        if Thm.concl thm ~~ goal andalso
           HOLset.equal (Thm.hypset thm, HOLset.addList
             (Term.empty_tmset, assumptions))
        then testutils.OK ()
        else die (Hol_pp.thm_to_string thm)
      end
    val bag_read = ``(s:(int -> num) -> bool) (a:int -> num)``
    val bag_update = ``((a =+ T) (s:(int -> num) -> bool)) = t``
    val set_update = ``((p =+ T) (s:(int -> bool) -> bool)) = t``
    val bag_context = [bag, bag_index, guard]
    val set_context = [set, set_index, guard]
    val ranked_index = ``(q:int -> num) IN test_bag_indexed_set``
    val ranked_read = ``test_bag_indexed_set (a:int -> num)``
    val nested_bag = ``(P:((int -> num) -> num) -> bool)
      (\k:int -> num. if k = b then 3:num else 0)``
    val nested_set = ``(P:((int -> bool) -> num) -> bool)
      (\k:int -> bool. if k = s then 3:num else 0)``
    val bag_equality = [``FINITE_BAG (b2:int -> num)``,
      ``(b:int -> num) = b2``]
    val set_equality = [``FINITE (s2:int -> bool)``, ``(s:int -> bool) = s2``]
    fun ordinary_literal () =
      let
        val _ = testutils.tprint
          "Native literal with ordinary function element"
        val context = native_set @ set_equality @ native_bag @
          [``(P:((int -> bool) -> num) -> bool)
                (\k:int -> bool. if k = u then 3:num else 0)``]
        val (_, query) = raw (context, goal)
        val script = String.concat query
      in
        if List.all (fn fragment => String.isSubstring fragment script)
            ["(Bag Int)", "(Set Int)", "(bag "] then testutils.OK ()
        else die script
      end
    fun contextual_read () =
      let
        val context = [ho, bag, guard]
        val input = (ho :: bag_context @ [bag_read], goal)
        val _ = reject ("HigherOrder contextual collection read",
          contextual_error, raw, input)
        val _ = testutils.tprint "HigherOrder contextual read retains the call"
        val (translation, query) = drop input
        val (sent, conclusion) = SmtLib.sent_goal translation input
        val (ct, cq) = drop (ho :: bag_context, bag_read)
        val (cs, cc) = SmtLib.sent_goal ct (ho :: bag_context, bag_read)
      in
        if ListPair.allEq (fn (a,b) => Term.identical a b)
             (sent, context @ [bag_read]) andalso conclusion ~~ goal andalso
           ListPair.allEq (fn (a,b) => Term.identical a b) (cs, context)
           andalso cc ~~ bag_read andalso
           List.all (String.isSubstring "(-> (Array Int Int) Bool)")
             [String.concat query, String.concat cq]
        then testutils.OK () else die (String.concat query)
      end
  in
    List.app (fn input => run_test (fn () => check input))
      [("HigherOrder UPDATE with set index", ho :: set_context, set_update),
       ("HigherOrder UPDATE with bag index", ho :: bag_context, bag_update),
       ("UPDATE with unmarked outer function", [ho, bag, guard],
        ``((a =+ (1:int)) (u:(int -> num) -> int)) = v``),
       ("HigherOrder direct read at marked bag",
        [ho, bag, ranked_index, guard], ranked_read),
       ("Set deletion with marked set", ho :: set_context,
        ``((s:(int -> bool) -> bool) DELETE p) = t``),
       ("Bag membership with marked bag", [bag, guard],
        ``BAG_IN (a:int -> num) (s:(int -> num) -> num)``),
       ("Bag insertion with marked set", [set, guard],
        ``BAG_INSERT (p:int -> bool) (s:(int -> bool) -> num) = t``)];
    List.app (fn input => run_test (fn () => check_declaration input))
      [("FirstOrder UPDATE with set index", set_context, set_update, [set, guard]),
       ("FirstOrder UPDATE with bag index", bag_context, bag_update, [bag, guard]),
       ("FirstOrder direct read at marked bag", bag_context, bag_read, [bag, guard]),
       ("Set membership with marked set", set_context,
        ``(p:int -> bool) IN (s:(int -> bool) -> bool)``, [set, guard]),
       ("Set insertion with marked bag", bag_context,
        ``((a:int -> num) INSERT s) = t``, [bag, guard]),
       ("Compound bag count at marked bag", native_bag @
          [``BAG_IN (q:int -> num) (g:(int -> num) -> num)``],
        ``0i < &(BAG_UNION g g (b:int -> num))``, native_bag)];
    run_test contextual_read;
    List.app (fn (label,reason,context,premise,fragments) =>
        run_test (fn () => check_with
          (label,reason,context,premise,fragments,context)))
      [("Native literal holding marked bag", index_error, native_bag,
        nested_bag, ["(Bag Int)"]),
       ("Native literal holding marked set", index_error,
        native_set @ native_bag, nested_set, ["(Bag Int)", "(Set Int)"]),
       ("Array-backend literal holding native set", index_error,
        guard :: native_set, nested_set, ["(Set Int)"]),
       ("Array-backend literal holding marked bag", index_error,
        [``BAG_IN (x:int) (b:int -> num)``, guard], nested_bag,
        ["(Array Int Int)"]),
       ("Native literal holding bag beside equality", index_error,
        native_bag @ bag_equality, nested_bag, ["(Bag Int)"]),
       ("Native literal count at marked bag", index_error, native_bag,
        ``0i < &((\k:int -> num. if k = q then 3:num else 0) b)``,
        ["(Bag Int)"])];
    run_test ordinary_literal;
    List.app (fn input => run_test (fn () => constructor_check input))
      [("direct-array-bag", [constructor_finite_bag,constructor_bag,
          ``BAG_IN (x:int) (a:int -> num)``], constructor_direct),
       ("direct-native-bag", [constructor_finite_bag,constructor_bag],
         constructor_direct),
       ("bag-case", [constructor_bag],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME (BAG_INSERT x (b:int -> num))) = q``),
       ("set-finite", [constructor_finite_set],
         ``SOME ((if FINITE (s:int set) then (x:int) else y) INSERT s) = q``),
       ("bag-finite", [constructor_finite_bag,constructor_bag],
         ``SOME (BAG_INSERT (if FINITE_BAG (b:int -> num)
            then (x:int) else y) b) = q``),
       ("set-nested", [constructor_finite_set,``(z:int) IN (s:int set)``],
         ``SOME (if FINITE (s:int set) then (x:int) INSERT s else s) = q``),
       ("bag-case-conditional", [constructor_bag],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME (if x = 0 then BAG_INSERT x (b:int -> num)
                           else BAG_INSERT (x+1) b)) = q``),
       ("bag-case-let", [constructor_bag],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME
              (let z = x + 1 in BAG_INSERT z (b:int -> num))) = q``),
       ("bag-case-branch", [constructor_bag],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME (case (r:int option) of
              NONE => BAG_INSERT x (b:int -> num)
            | SOME z => BAG_INSERT z b)) = q``),
       ("bag-case-alias", [constructor_bag],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME (let f = BAG_INSERT x (b:int -> num) in f)) = q``),
       ("case-shared-head", [``BAG_IN (y:int) (test_constructor_bag_at 0)``],
         ``(case (p:int option) of NONE => NONE |
            SOME x => SOME (test_constructor_bag_at x)) = q``),
       ("finite-shared-head", [constructor_finite_set,
          ``BAG_IN (y:int) (test_constructor_bag_at 0)``],
         ``SOME (test_constructor_bag_at
           (if FINITE (s:int set) then (x:int) else y)) = q``),
       ("let-native-alias", [constructor_finite_bag,constructor_bag],
         ``SOME (let f = (\z:int. if z = x then 1:num else 0) in f) = q``)];
    List.app (fn input => run_test (fn () => constructor_control input))
      [("ordinary-tuple", [``(f:int -> num, 1:num) = p``]),
       ("first-order-array-set",
         [``(x:int) IN (s:int set)``, ``SOME (s:int set) = q``]),
       ("pair-selector", [``BAG_IN (x:int)
          (case (p:(int -> num) # num) of (k,v) => k)``]),
       ("option-selector", [``FINITE_BAG
          (case (p:(int -> num) option) of NONE => ARB | SOME k => k)``,
          ``BAG_IN (x:int)
          (case (p:(int -> num) option) of NONE => ARB | SOME k => k)``])];
    if not (Z3.is_configured ()) then () else
      let
        val _ = testutils.tprint "Z3 permits collection index"
        val (_, query) = Z3.goal_to_SmtLib_translation_for_version
          (SOME (Z3.version_string ())) (set_context @ [set_update], goal)
      in
        if String.isSubstring "store" (String.concat query) then
          testutils.OK () else die (String.concat query)
      end
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then () else
  let
    val guard = ``(i:int) < j``
    val goal = ``(i:int) <= j``
    val native = [``FINITE_BAG (b:int -> num)``, ``BAG_IN (x:int) b``, guard]
    val array_bag = [``BAG_IN (x:int) (b:int -> num)``, guard]
    val native_set = [``(x:bool) IN (s:bool -> bool)``, guard]
    val array_set = [``(x:int) IN (s:int -> bool)``, guard]
    val ordinary = ``(f:int -> num) = g``
    val sequence_context = [guard, ``BAG_IN (x:int) (a:int -> num)``]
    val raw = CVC.goal_to_SmtLib_with_get_proof_translation
    val drop = Thread_Data.setmp SmtLib.drop_untranslatable_assumptions
      (SOME true) raw
    fun checked label translate input expected =
      let
        val _ = testutils.tprint label
        val (translation,query) = translate input
        val (sent,conclusion) = SmtLib.sent_goal translation input
        val _ = if conclusion ~~ goal andalso
            ListPair.allEq (fn (a,b) => Term.identical a b) (sent,expected)
          then () else die "wrong retained premises"
        val th = replay_cvc_translation label input (translation,query)
      in
        if Thm.concl th ~~ goal andalso
           ListPair.allEq (fn (a,b) => Term.aconv a b) (Thm.hyp th,[guard])
        then (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end
    fun reject label translate input =
      (testutils.tprint label; ignore (translate input);
       die "unexpected ill-sorted translation")
      handle Feedback.HOL_ERR e =>
        if String.isSubstring "SMT sort mismatch" (Feedback.message_of e)
        then testutils.OK () else die (Feedback.message_of e)
    fun mismatch (label,context,premise) =
      (reject (label ^ " strict") raw (context @ [premise],goal);
       reject (label ^ " conclusion") drop (context,premise);
       checked (label ^ " dropped") drop (context @ [premise],goal) context)
    fun homogeneous (label,context) =
      (checked (label ^ " strict") raw (context,goal) context;
       checked (label ^ " permissive") drop (context,goal) context)
  in
    List.app (fn input => run_test (fn () => homogeneous input))
      [("Parallel LET declaration order", [guard,
          ``let a = (f:int -> num) and c = (g:int -> num) in a = c``]),
       ("Native bag and ordinary function equality",
        native @ [``FINITE_BAG (c:int -> num)``, ``(b:int -> num) = c``,ordinary]),
       ("Captured bag sequence in generated definition",
        sequence_context @
          [``let xs = [BAG_INSERT (x:int) EMPTY_BAG;
                       BAG_INSERT y EMPTY_BAG] in
              !b:int -> num. BAG_IN (z:int)
                (BAG_UNION b (BAG_UNION (smt_seq_nth xs 0)
                                        (smt_seq_nth xs 1)))``]),
       ("Captured nested bag sequence in generated definition",
        sequence_context @
          [``let xs = [[BAG_INSERT (x:int) EMPTY_BAG;
                        BAG_INSERT y EMPTY_BAG]] in
              !b:int -> num. BAG_IN (z:int)
                (BAG_UNION b
                  (BAG_UNION (smt_seq_nth (smt_seq_nth xs 0) 0)
                             (smt_seq_nth (smt_seq_nth xs 0) 1)))``]),
       ("Ordinary free bag-typed sequence", sequence_context @
          [``0i <= &(LENGTH (xs:(int -> num) list))``]),
       ("Singleton bag sequences", [guard,
          ``[BAG_INSERT (x:int) EMPTY_BAG] =
             [BAG_INSERT (y:int) EMPTY_BAG]``]),
       ("Homogeneous bag sequence operations", [guard,
          ``[BAG_INSERT (x:int) EMPTY_BAG; BAG_INSERT y EMPTY_BAG] =
             [BAG_INSERT x EMPTY_BAG] ++ [BAG_INSERT y EMPTY_BAG]``,
          ``&(LENGTH [BAG_INSERT (x:int) EMPTY_BAG]) = (1:int)``,
          ``REVERSE [BAG_INSERT (x:int) EMPTY_BAG] =
             [BAG_INSERT x EMPTY_BAG]``]),
       ("Bag literal equality seeds lexical LET", [guard,
          ``FINITE_BAG (b:bool -> num)``, ``BAG_IN (x:bool) b``,
          ``(let k = (f:bool -> num) in
               if k = (\z. if z = x then 2:num else 0)
               then 3:num else 0) = n``]),
       ("Separate homogeneous conditional sorts",
        native @ [ordinary,
          ``(P:(int -> num) -> bool)
              (if p then (\k:int. if k = 1 then 2:num else 0)
               else (\k:int. if k = 2 then 3:num else 0))``,
          ``(Q:(int -> num) -> bool) (if p then f else g)``]),
       ("Genuine equality in lexical bag LET body",
        array_bag @ [``(let k = b:int -> num in if k = f then 3:num else 0) = n``]),
       ("Genuine equality in nested lexical bag LET body",
        array_bag @ [``(let k = b:int -> num in let c = k in
                        if c = f then 3:num else 0) = n``]),
       ("Genuine equality in lexical native set LET body",
        native_set @ [``(let k = s:bool -> bool in if k = f then 3:num else 0) = n``]),
       ("Genuine equality in lexical array set LET body",
        array_set @ [``(let k = s:int -> bool in if k = f then 3:num else 0) = n``]),
       ("Nested lambda returning native bag", native @ [ordinary,
          ``(P:(int -> int -> num) -> bool)
            (\i:int. \k:int. if k = 1 then 2:num else 0)``]),
       ("Well-sorted partial collection consumer",
        array_bag @
          [``(P:(int -> int) -> bool) (\k. k + 1)``,
           ``(collection_function:(int -> num) -> int -> bool) b x``,
           ``(Q:(int -> bool) -> bool)
               ((collection_function:(int -> num) -> int -> bool) b)``])];
    List.app (fn input => run_test (fn () => mismatch input))
      [("Free sequence with incompatible bag count sort", sequence_context,
        ``!b:int -> num. BAG_IN (z:int)
            (BAG_UNION b (BAG_UNION
              (smt_seq_nth (xs:(int -> num) list) 0)
              (smt_seq_nth xs 1)))``),
       ("Mixed bag and ordinary sequence elements", [guard],
        ``[BAG_INSERT (1:int) EMPTY_BAG; (f:int -> num)] =
           [BAG_INSERT 2 EMPTY_BAG; g]``),
       ("Mixed bag and ordinary sequence append", [guard],
        ``[BAG_INSERT (1:int) EMPTY_BAG] ++ [(f:int -> num)] =
           [BAG_INSERT 2 EMPTY_BAG] ++ [g]``),
       ("Native bag literal in mixed conditional", native @ [ordinary],
        ``(P:(int -> num) -> bool)
          (if p then (\k:int. if k = 1 then 2:num else 0) else f)``),
       ("Native bag literal in mixed datatype case", native @ [ordinary],
        ``(P:(int -> num) -> bool)
          (case v:int option of NONE => (\k:int. if k = 1 then 2:num else 0)
           | SOME y => f)``),
       ("Partial native bag equality", native,
        ``(P:((int -> num) -> bool) -> bool) ($= (b:int -> num))``),
       ("Partial native set equality", native_set,
        ``(P:((bool -> bool) -> bool) -> bool) ($= (s:bool -> bool))``),
       ("Native bag-valued UPDATE", native,
        ``(P:(int -> int -> num) -> bool)
          (((i:int) =+ (\k:int. if k = 1 then 2:num else 0)) (f:int -> int -> num))``),
       ("Native bag literal in constructor field", native,
        ``(P:((int -> num) # int) -> bool)
          ((\k:int. if k = 1 then 2:num else 0),1i)``)]
  end)

val _ = block (fn () =>
  if not (Z3.is_configured ()) then () else
  let
    val guard = ``(i:int) < j``
    val goal = ``(i:int) <= j``
    fun check (label, premises, fragments) =
      let
        val _ = testutils.tprint label
        val asms = premises @ [guard]
        val input = (asms, goal)
        val (translation, query) = Z3.goal_to_SmtLib_translation_for_version
          (SOME "4.15.3") input
        val (sent, conclusion) = SmtLib.sent_goal translation input
        val solver = Z3.mk_Z3_fun label (fn _ => ((), query))
          " -smt2 -file:" (Lib.K Z3.is_sat_file)
        val _ = if ListPair.allEq (fn (a,b) => Term.identical a b) (sent, asms) andalso
          conclusion ~~ goal andalso List.all (fn fragment =>
            String.isSubstring fragment (String.concat query)) fragments
          then () else die (String.concat query)
        val _ = case solver input of SolverSpec.UNSAT NONE => ()
          | _ => die "expected unsat Z3 query"
        val thm = Tactical.TAC_PROOF (input, HolSmtLib.Z3_TAC)
      in
        if Thm.concl thm ~~ goal andalso HOLset.equal
          (Thm.hypset thm, HOLset.addList (Term.empty_tmset, asms))
        then (check_oracle_tags label thm; testutils.OK ())
        else die (Hol_pp.thm_to_string thm)
      end
    val {assertions,...} = parse_script
      {dict_logic=NONE,solver=SOME "Z3",elaborate_datatypes=false}
      "(set-logic ALL)(declare-const s String)(declare-const t String)\
      \(assert (= (seq.nth s 0) (seq.nth t 0)))"
    val _ = run_test (fn () => check ("Z3 String nth with native sequence",
      ``APPEND (a:int list) b = c`` :: assertions, ["seq.nth","seq.++"]))
  in
    check ("Z3 mapping and folding sequence sorts",
      [``MAP (\v:int. v+1) (a:int list) = m``,
       ``FOLDL (\k:int. \v:int. k+v) (0:int) a = z``,
       ``smt_seq_mapi (\i:int. \v:int. i+v) 0 a = m``,
       ``smt_seq_foldli (\i:int. \k:int. \v:int. k+v+i) 0 0 a = z``],
      ["seq.map","seq.foldl","seq.mapi","seq.foldli"])
  end)

val _ = block (fn () =>
  if not (CVC.is_configured ()) then ()
  else
    let
      val finite = ``FINITE (s : int -> bool)``
      val finite_bag = ``FINITE_BAG (m : int -> num)``
      val finite_sets = finite ::
        [``FINITE (t1 : int -> bool)``, ``FINITE (t2 : int -> bool)``,
         ``FINITE (t3 : int -> bool)``, ``FINITE (t4 : int -> bool)``,
         ``FINITE (t5 : int -> bool)``, ``FINITE (t6 : int -> bool)``,
         ``FINITE (t7 : int -> bool)``]
      fun check (label, asms, goal) =
        let
          val _ = testutils.tprint ("CPC opaque image: " ^ label)
          val th = Tactical.TAC_PROOF ((asms, goal), HolSmtLib.CVC_TAC)
          val _ = check_oracle_tags label th
        in
          if Term.aconv (Thm.concl th) goal andalso
             HOLset.equal
               (Thm.hypset th, HOLset.addList (Term.empty_tmset, asms))
          then testutils.OK () else die "unexpected sequent"
        end
      val cases =
        [("finite set in a float image", [finite],
          ``!k : int.
             smtfp_is_nan
               (smtfp_intro (if FINITE (k INSERT s) then a else b) :
                (4,3) smtfp)
             ==>
             ~smtfp_is_infinite
               (smtfp_intro (if FINITE (k INSERT s) then a else b) :
                (4,3) smtfp)``),
         ("finite set inside and outside a string image", [finite],
          ``!k : int. FINITE (k INSERT s) /\
             (smtstr_concat (str_inj (if FINITE (k INSERT s) then a else b))
               (SmtStr []) = str_inj (if FINITE (k INSERT s) then a else b))``),
         ("finite bag in a string image", [finite_bag],
          ``!k j : int.
             str_inj (if FINITE_BAG (BAG_INSERT k m) then a else b) = z ==>
             str_inj (if FINITE_BAG (BAG_INSERT j m) then a else b) = z``),
         ("nested set differences in a string image", finite_sets,
          ``!k : int.
             (smtstr_concat
               (str_inj
                 (if FINITE (k INSERT (s DIFF t1 DIFF t2 DIFF t3 DIFF
                                       t4 DIFF t5 DIFF t6 DIFF t7))
                  then a else b))
               (SmtStr []) =
              str_inj
                (if FINITE (k INSERT (s DIFF t1 DIFF t2 DIFF t3 DIFF
                                      t4 DIFF t5 DIFF t6 DIFF t7))
                 then a else b))``),
         ("finite conditional set in a string image",
          [finite, ``FINITE (r : int -> bool)``, ``FINITE (t : int -> bool)``,
           ``FINITE (if FINITE (r : int -> bool)
                     then (s : int -> bool) else t)``],
          ``!k : int. smtstr_concat
             (str_inj (if FINITE (k INSERT
                                    (if FINITE (r : int -> bool) then s else t))
                       then a else b))
             (SmtStr []) =
             str_inj (if FINITE (k INSERT
                                    (if FINITE (r : int -> bool) then s else t))
                      then a else b)``),
         ("native bag inside an array-set finiteness test",
          [``FINITE ((f : bool -> int -> bool) (FINITE_BAG (m : int -> num)))``,
           finite_bag],
          ``smtstr_concat
             (str_inj ((h : bool -> string)
               (FINITE ((f : bool -> int -> bool)
                 (FINITE_BAG (m : int -> num))))))
             (SmtStr []) =
             str_inj (h (FINITE (f (FINITE_BAG m))))``),
         ("native set inside an array-bag finiteness test",
          [``FINITE_BAG ((f : bool -> int -> num) (FINITE (s : int -> bool)))``,
           finite],
          ``smtstr_concat
             (str_inj ((h : bool -> string)
               (FINITE_BAG ((f : bool -> int -> num)
                 (FINITE (s : int -> bool))))))
             (SmtStr []) =
             str_inj (h (FINITE_BAG (f (FINITE s))))``),
         ("native bag and array-set insertion in one hypothesis", [finite_bag],
          ``((j : int) INSERT s = u) \/
            (smtstr_concat (str_inj ((h : bool -> string)
               (FINITE_BAG (BAG_INSERT (i : int) (m : int -> num)))))
             (SmtStr []) =
             str_inj (h (FINITE_BAG (BAG_INSERT i m))))``),
         ("symbolic string condition", [],
          ``smtstr_concat (str_inj (if p then a else b)) (SmtStr []) =
            str_inj (if p then a else b)``)]
    in List.app (fn test => run_test (fn () => check test)) cases end)

local
  fun expect_sent (asms, goal) translation input =
    let val (sent, concl) = SmtLib.sent_goal translation input in
      if ListPair.allEq (fn (a, b) => Term.identical a b) (sent, asms) andalso
         Term.identical concl goal then ()
      else die "wrong sent goal"
    end

  fun translate_dropping translate =
    Thread_Data.setmp SmtLib.drop_untranslatable_assumptions (SOME true)
      translate

  fun check_queries translate label input fragments check =
    let
      val _ = testutils.tprint label
      fun run trans =
        let
          val result as (info, query) = trans input
          val text = String.concat query
          val _ = expect_sent input info input
          val _ = if List.all (fn f => String.isSubstring f text) fragments
                  then () else die text
        in check result end
    in
      List.app run [translate, translate_dropping translate];
      testutils.OK ()
    end

  fun expect_theorem label goal used th =
    if Thm.concl th ~~ goal andalso HOLset.equal
        (Thm.hypset th, HOLset.addList (Term.empty_tmset, used))
    then check_oracle_tags label th
    else die (Hol_pp.thm_to_string th)

  fun check_replay translate replay label (input as (_, goal)) used fragments =
    check_queries translate label input fragments (fn result =>
      expect_theorem label goal used (replay label input result))


  val ordinary_nth =
    ``smt_seq_nth (xs:(int -> int) list) 0 x = y``
  val curried_nth = ``smt_seq_nth [f:int -> int -> int] 0 x y = z``
  val higher_order = ``(P:(int -> int) -> bool) (\k. k + 1)``
  fun string_cases solver =
    [(solver ^ " partially applies a sequence element to a string",
      [``smt_seq_nth [f:string -> int -> int] 0 s = g``],
      ``(f:string -> int -> int) s = g``, "(select (seq.nth "),
     (solver ^ " applies a sequence element returning a string",
      [``smt_seq_nth [f:int -> string] 0 x = s``],
      ``(f:int -> string) x = s``, "(select (seq.nth ")]
  val recursive_nth =
    ([``smt_seq_nth (xs:(smt_tree list -> int) list) 0 =
        smt_seq_nth ys 0``],
     ``smt_seq_nth (xs:(smt_tree list -> int) list) 0 ts =
       smt_seq_nth ys 0 ts``)
  val empty_bag_seq = "(as seq.empty (Seq (Array Int Int)))"
in
  val _ = block (fn () =>
    if not (Z3.is_configured ()) then () else
    let
      val translate = Z3.goal_to_SmtLib_with_get_proof_translation_for_version
        (Z3.configured_version ())
      fun check (label, asms, goal, fragment) =
        run_test (fn () => check_replay translate replay_z3_translation
          label (asms, goal) asms [fragment])
    in
      List.app check
        ([("Z3 selects from a sequence element",
          [``smt_seq_nth [f:int -> int] 0 x = y``],
          ``(f:int -> int) x = y``, "(select (seq.nth "),
         ("Z3 applies a curried sequence element",
          [curried_nth], ``(f:int -> int -> int) x y = z``,
          "(select (select (seq.nth "),
         ("Z3 selects from a sequence of sets",
          [``(x:int) IN s ==> p``, ``smt_seq_nth [s:int -> bool] 0 x``],
          ``p:bool``, "(select (seq.nth ")] @ string_cases "Z3");
      run_test (fn () => check_replay translate replay_z3_translation
        "Z3 applies an indexed function to a recursive list" recursive_nth
        (#1 recursive_nth) ["(Seq (Array List_Smt_tree Int))",
                            "(select (seq.nth "]);
      List.app check
        [("Z3 rewrites an argument of a curried indexed function",
          [``smt_seq_nth (xs:(int -> int -> int) list) 0 =
             smt_seq_nth ys 0``],
          ``smt_seq_nth (xs:(int -> int -> int) list) 0 (x+x) y =
            smt_seq_nth ys 0 (2*x) y``, "(select (select (seq.nth "),
         ("Z3 rewrites symbolic list indices",
          [``smt_seq_nth (xs:int list) i = a``],
          ``(f:int -> int) (smt_seq_nth (xs:int list) i) = f a``,
          "(seq.nth "),
         ("Z3 rewrites concrete list indices",
          [``smt_seq_nth (xs:int list) 0 = a``],
          ``(f:int -> int) (smt_seq_nth (xs:int list) 0) = f a``,
          "(seq.nth ")];
      run_test (fn () =>
        let
          val label = "Z3 refuses a seq.nth residual index of the wrong sort"
          val _ = testutils.tprint label
          val guard = ``(i:int) < j``
          val goal = ``(i:int) <= j``
          val bad = ``smt_seq_nth (xs:((int -> num) -> int) list) 0
                        (BAG_INSERT (x:int) EMPTY_BAG) = y``
          val input = ([guard, bad], goal)
          val _ = (ignore (translate input); die "unexpected translation")
            handle Feedback.HOL_ERR e =>
              if String.isSubstring "incompatible array index sort"
                (Feedback.message_of e) then ()
              else die (Feedback.message_of e)
          val result as (info, _) = translate_dropping translate input
          val _ = expect_sent ([guard], goal) info input
          val _ = expect_theorem label goal [guard]
            (replay_z3_translation label input result)
        in testutils.OK () end)
    end)

  val _ = block (fn () =>
    if not (CVC.is_configured ()) then () else
    let
      val translate = CVC.goal_to_SmtLib_with_get_proof_translation
      val set_nth = ``smt_seq_nth [(s:int -> bool) INTER t] 0 x``
      val conditional = ``case u:int option of NONE => T | SOME y =>
        BAG_IN (x:int) (if y = 0 then b else c) ==>
        0i < &((if y = 0 then b else c) x)``
      val outside = ``case u:int option of NONE => T | SOME y =>
        1i < &((if y = 0 then b else c) (x:int))``
      val literal = ``case u:int option of NONE => T | SOME y =>
        1i < &((if y = 0 then (\k:int. if k = 1 then 2:num else 0)
                else (\k:int. if k = 3 then 2:num else 0)) (x:int))``
      fun check (label, asms, goal, fragment) =
        run_test (fn () => check_replay translate replay_cvc_translation
          label (asms, goal) asms [fragment])
      fun check_premise (label, evidence, premise, fragments) =
        let val needed = [premise, ``^premise ==> p``] in
          run_test (fn () => check_replay translate replay_cvc_translation
            label (evidence @ needed, ``p:bool``) needed fragments)
        end
    in
      List.app check
        ([("cvc5 selects from a FirstOrder sequence element",
          [ordinary_nth], ``y = smt_seq_nth (xs:(int -> int) list) 0 x``,
          "(select (seq.nth "),
         ("cvc5 applies a curried sequence element",
          [curried_nth], ``z = smt_seq_nth [f:int -> int -> int] 0 x y``,
          "(select (select (seq.nth "),
         ("cvc5 selects from an array set in a sequence",
          [set_nth], ``^set_nth \/ q``, "(select (seq.nth "),
         ("cvc5 applies a Standard27 sequence element",
          [higher_order, ordinary_nth],
          ``(y = smt_seq_nth (xs:(int -> int) list) 0 x) /\ ^higher_order``,
          "(@ (seq.nth ")] @ string_cases "cvc5");
      check ("cvc5 applies an indexed function to a recursive list",
        #1 recursive_nth, #2 recursive_nth, "(select (seq.nth ");
      List.app check_premise
        [("cvc5 casts a conditional count under an option case",
          [], conditional, ["(select (ite "]),
         ("cvc5 uses bag evidence outside the option case",
          [``BAG_IN (x:int) b``, ``BAG_IN (x:int) c``], outside,
          ["(select (ite "]),
         ("cvc5 casts a conditional count of native bag literals",
          [``FINITE_BAG (m:int -> num)``, ``BAG_IN (x:int) m``], literal,
          ["(bag.count ", "(ite ", "(bag "]),
         ("cvc5 types an initial empty sequence from concatenated bags",
          [], ``APPEND [] [BAG_INSERT (x:int) EMPTY_BAG] =
                 [BAG_INSERT (y:int) EMPTY_BAG]``,
          ["(seq.++ " ^ empty_bag_seq ^ " (seq.unit "]),
         ("cvc5 types a final empty sequence from concatenated bags",
          [], ``APPEND [BAG_INSERT (x:int) EMPTY_BAG] [] =
                 [BAG_INSERT (y:int) EMPTY_BAG]``,
          ["(seq.++ (seq.unit ", " " ^ empty_bag_seq ^ ")"]),
         ("cvc5 types an empty left operand from its bag sequence peer",
          [], ``[] = [BAG_INSERT (x:int) EMPTY_BAG]``,
          ["(= " ^ empty_bag_seq ^ " (seq.unit "]),
         ("cvc5 types an empty right operand from its bag sequence peer",
          [], ``[BAG_INSERT (x:int) EMPTY_BAG] = []``,
          ["(= (seq.unit ", " " ^ empty_bag_seq ^ ")"])]
    end)

  val _ = block (fn () =>
    if not (CVC.is_configured ()) then () else
    let
      val translate = CVC.goal_to_SmtLib_translation
      val goal = ``p:bool``
      fun reject (label, context, premise, reason) =
        let
          val _ = testutils.tprint label
          val input = (context @ [premise], goal)
          val _ = (ignore (translate input); die "unexpected translation")
            handle Feedback.HOL_ERR error =>
              if String.isSubstring reason (Feedback.message_of error) then ()
              else die (Feedback.message_of error)
          val (info, _) = translate_dropping translate input
          val _ = expect_sent (context, goal) info input
        in testutils.OK () end
      fun control (label, premise, fragments) =
        check_queries translate label ([premise], goal) fragments (Lib.K ())
    in
      List.app (fn test => run_test (fn () => reject test))
        [("cvc5 refuses an uncast conditional count", [],
          ``case u:int option of NONE => T | SOME y =>
            BAG_IN (x:int) (if y = 0 then b else c) ==>
            (P:num -> bool) ((if y = 0 then b else c) x)``,
          "application of non-function sort"),
         ("cvc5 refuses a raw count of a bag sequence element", [],
          ``(P:num -> bool)
            (smt_seq_nth [BAG_INSERT (x:int) EMPTY_BAG] 0 x)``,
          "array bag count requires an Int coercion"),
         ("cvc5 refuses a bag-valued sequence element index",
          [``BAG_IN (x:int) b``],
          ``smt_seq_nth (xs:((int -> num) -> int) list) 0 b = y``,
          "array-valued array indices"),
         ("cvc5 refuses a bare seq.nth in FirstOrder", [],
          ``f = (smt_seq_nth : int list -> int -> int)``,
          "incompatible application arity"),
         ("cvc5 refuses a bare seq.nth in Standard27", [higher_order],
          ``(Q:(int list -> int -> int) -> bool) smt_seq_nth``,
          "incompatible application arity"),
         ("cvc5 refuses a short seq.nth prefix", [higher_order],
          ``(P:(int -> int) -> bool) (smt_seq_nth (xs:int list))``,
          "incompatible application arity"),
         ("cvc5 refuses different nonempty sequence sorts", [],
          ``[f:int -> num] = [BAG_INSERT (x:int) EMPTY_BAG]``,
          "incompatible = operands")];
      List.app (fn test => run_test (fn () => control test))
        [("cvc5 retains an ordinary conditional numerical function",
          ``case u:int option of NONE => T | SOME y =>
            0i < &((if y = 0 then f else g) (x:int))``, ["(@ (ite "]),
         ("cvc5 retains two empty sequence operands",
          ``([]:int list) = []``,
          ["(= (as seq.empty (Seq Int)) (as seq.empty (Seq Int)))"]),
         ("cvc5 types an empty sequence beside a function sequence",
          ``APPEND [] [f:int -> int] = [g:int -> int]``, [empty_bag_seq]),
         ("cvc5 types an empty sequence beside a datatype sequence",
          ``[] = [SOME (x:int)]``,
          ["(= (as seq.empty (Seq Option_Int)) " ^
           "(seq.unit (ctor_Option_Int_SOME "])]
    end)
end

val _ = block (fn () =>
  CPC_ProofParser.with_cpc_checked_post_scope (fn () =>
    let
      val goal = ``(?x:int. f x) = ~(!x:int. ~f x)``
      val input = ([], goal)
      val (translation, _) = SmtLib.goal_to_SmtLib_translation_for_solver
        {policy = CVC.cvc_logic_policy, dialect = SmtLib.Standard27,
         apply_operator = SmtLib.ApplyAt, get_proof = true,
         target = SOME {solver = "cvc5", version = SOME "1.3.4"}} input
      (* cvc5 1.3.4: CPC, dsl-rewrite, on the negated duality goal above. *)
      fun recording replacement = String.concatWith "\n"
        ["unsat",
         "(",
         "(declare-const v0 (-> Int Bool))",
         "(define @t1 () (@var \"x\" Int))",
         "(define @t2 () (v0 @t1))",
         "(define @t3 () (@list @t1))",
         "(define @t4 () (not (forall @t3 (not @t2))))",
         "(define @t5 () (= (exists @t3 @t2) @t4))",
         "(define @t6 () (not @t5))",
         "(assume @p1 @t6)",
         "(step @p2 :rule evaluate :args ((not true)))",
         "(step @p3 :rule eq-refl :args (@t4))",
         "(step @p4 :rule refl :args (@t4))",
         replacement,
         "(step @p6 :rule cong :premises (@p5 @p4) :args (@t5))",
         "(step @p7 :rule trans :premises (@p6 @p3))",
         "(step @p8 :rule cong :premises (@p7) :args (@t6))",
         "(step @p9 :rule trans :premises (@p8 @p2))",
         "(step @p10 false :rule eq_resolve :premises (@p1 @p9))",
         ")",
         ""]
      val dicts =
        SmtLib.parser_dicts_for_solver_translation "cvc5" translation
      fun parse replacement =
        Portable.bracket (fn () => TextIO.openString (recording replacement))
          TextIO.closeIn
          (fn stream => case CVC.is_sat_stream stream of
            SolverSpec.UNSAT NONE => CPC_ProofParser.parse_stream_with_version
              dicts "1.3.4" stream
          | _ => die "expected unsat recording")
      fun step binders argument =
        "(step @p5 :rule exists-elim :args ((= (exists " ^ binders ^
        " (@purify v0 " ^ argument ^
        ")) (not (forall @t3 (not (@purify v0 @t1)))))))"
      val label = "CPC checks inline applied purification in exists-elim"
      val _ = testutils.tprint label
      val proof = parse (step "@t3" "@t1")
      val th = Thm.CCONTR goal
        (CPC_ProofReplay.check_proof_for_translation translation dicts
          ([], goal, proof))
      val _ = if Thm.concl th ~~ goal andalso List.null (Thm.hyp th) then
                (check_oracle_tags label th; testutils.OK ())
              else die (Hol_pp.thm_to_string th)
      fun reject (label, replacement, reason) =
        (testutils.tprint label; ignore (parse replacement);
         die "unexpected parse of malformed exists-elim argument")
        handle Feedback.HOL_ERR error =>
          if String.isSubstring reason (Feedback.message_of error)
          then testutils.OK () else die (Feedback.message_of error)
    in
      List.app (fn test => run_test (fn () => reject test))
        [("CPC rejects an empty exists-elim binder alias",
          "(define @empty () (@list))\n" ^ step "@empty" "@t1",
          "CPC binder list must be nonempty"),
         ("CPC rejects ill-typed inline purification in exists-elim",
          step "@t3" "false", "attempt to match different tyops")]
    end) ())

val _ = block (fn () =>
  let
    fun check (name, configured, tac) divisor = run_test (fn () =>
      if not configured then () else
      let
        val replace_divisor = Term.subst [``d:real`` |-> divisor]
        val premise = replace_divisor ``(a:real) / d < x``
        val conclusion = replace_divisor ``(a:real) / d <= x``
        val label = name ^ " checks division by " ^ term_with_types divisor
        val _ = testutils.tprint label
        val th = Tactical.TAC_PROOF (([premise], conclusion), tac)
      in
        if Term.aconv (Thm.concl th) conclusion andalso
           ListPair.allEq (fn (a,b) => Term.aconv a b) (Thm.hyp th, [premise])
        then (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end)
    val negative = ``~(1/3):real``
  in
    List.app (check z3) [``1/3:real``, negative, ``2/3:real``, ``1/2:real``];
    check cvc negative
  end)

val _ = block (fn () =>
  (proves cvc ([], ``(?x:int. f x) = ~(!x:int. ~f x)``);
   proves cvc ([], ``(x:word16) // 4w = x // 2w // 2w``)))

val _ = block (fn () =>
  let
    val goal = ([],
      ``(i:int) = j + 1 ==> k <= j ==> j <= k ==>
         (((i =+ a) (f:int -> int -> int)) k) n = f j n``)
  in
    List.app (fn solver => run_test (fn () => proves solver goal)) [z3, cvc]
  end)

val _ = block (fn () =>
  let
    val goal = ([``?s:int set. SING s /\ 0 IN s``],
      ``?s:int set. 0 IN s /\ s = {CHOICE s}``)
  in
    List.app (fn solver => run_test (fn () => proves solver goal)) [z3, cvc]
  end)

val _ = block (fn () =>
  let
    val goal = ``p /\ q ==> p``
    val dicts = SmtLib_Logics.parsedicts_of_solver_logic "Z3" "QF_UF"
    (* Z3 4.15.8's proof of projection, with its input declarations. *)
    fun recording (root, nested) = String.concatWith "\n"
      ["((set-logic QF_UF)",
       "(declare-fun p () Bool)",
       "(declare-fun q () Bool)",
       "(proof",
       "(let (($x25 (and p q)))",
       "(let (($x33 (not (or p (not $x25)))))",
       "(let ((@x31 (mp (asserted (not (=> $x25 p)))",
       "  (" ^ nested ^ " (= (not (=> $x25 p)) $x33)) $x33)))",
       "(let ((@x37 (not-or-elim @x31 $x25)))",
       "(let ((@x38 (and-elim @x37 p)))",
       "(let (($x32 (not p)))",
       "(let ((@x35 (not-or-elim @x31 $x32)))",
       "(" ^ root ^ " @x35 @x38 false))))))))))"]
    fun check (label, rules) = run_test (fn () =>
      let
        val _ = testutils.tprint label
        val proof = Portable.bracket
          (fn () => TextIO.openString (recording rules)) TextIO.closeIn
          (Z3_ProofParser.parse_stream_with_version dicts "4.15.8")
        val th = Thm.CCONTR goal (Z3_ProofReplay.check_proof ([], goal, proof))
      in
        if Thm.concl th ~~ goal andalso List.null (Thm.hyp th) then
          (check_oracle_tags label th; testutils.OK ())
        else die (Hol_pp.thm_to_string th)
      end)
  in
    List.app check
      [("Z3 replays a renamed rule at the root", ("new-rule", "rewrite")),
       ("Z3 replays a renamed rule inside a let",
        ("unit-resolution", "new-rule"))]
  end)

val _ = block (fn () =>
  List.app (fn goal => proves cvc ([], goal))
    [``intreal$is_int x <=> (x = real_of_int (intreal$INT_FLOOR x))``,
     ``abs (x:real) = if x < 0 then -x else x``,
     ``(?x:'a. P x /\ Q x) ==> (?x. P x) /\ ?x. Q x``,
     ``s SUBSET t /\ t SUBSET u ==> s SUBSET (u:'a set)``])

val _ = block (fn () =>
  List.app (fn goal => proves cvc ([], goal))
    [``smtstring$smt_in_re (smtstring$SmtStr [97; 97])
         (smtstring$reglan_loop
           (smtstring$reglan_to_re (smtstring$SmtStr [97])) 1 3)``,
     ``~smtstring$smt_in_re s
         (smtstring$reglan_loop
           (smtstring$reglan_to_re (smtstring$SmtStr [97])) 3 1)``])

val () =
  case List.rev (!failures) of
    [] => print "\n done, all tests successful.\n"
  | fs =>
    (print ("\n\n==== " ^ Int.toString (length fs) ^
      " SELFTEST FAILURE(S) (shard " ^ Int.toString shard_k ^ "/" ^
      Int.toString shard_n ^ ") ====\n");
     OS.Process.exit OS.Process.failure)

val _ = TextIO.flushOut TextIO.stdOut
val _ = OS.Process.exit OS.Process.success
