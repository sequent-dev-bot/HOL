(* Command-line cvc5 driver for SMT-LIB replay matrices and conformance:
   checked CPC replay by default; with --oracle, the verdict of
   CVC_ORACLE_TAC's solver call on HolSmt's translation. *)

fun cvc_cpc_args () = SmtLib_Driver.arguments ["--oracle"]

val cvc_cpc_oracle =
  case cvc_cpc_args () of [_, _, "--oracle"] => true | _ => false

(* Outcomes are PASS, FAIL or UNSUPPORTED. *)
fun cvc_cpc_emit outcome fields =
  print (String.concatWith "\n"
    ((if cvc_cpc_oracle then "CVC_ORACLE_" else "CVC_CPC_TAC_") ^ outcome ::
     fields) ^ "\n")

fun cvc_cpc_die outcome fields =
  (cvc_cpc_emit outcome fields; OS.Process.exit OS.Process.failure)

val _ = SmtLib_Datatypes.empty_name_map

val _ = SmtLib_Driver.ensure_theory ()

fun cvc_cpc_goal queries =
  case queries of
    [SmtLib_Parser.QueryCheckSat _] => SmtLib_Driver.query_goal queries
  | [SmtLib_Parser.QueryCheckSat _, SmtLib_Parser.QueryGetProof] =>
      SmtLib_Driver.query_goal queries
  | _ => raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_goal"
      "only check-sat followed optionally by get-proof is supported"

fun cvc_cpc_run path expected_logic =
  let
    val _ = HOLFlags.set_flag (Library.trace_flag, 0)
    val script = SmtLib_Parser.parse_script_file path
    val (state, scoped_parse_error) =
      SmtLib_Parser.typecheck_script_for_checked_driver "cvc5" script
    val observed_logic = #logic state
    val fragment_diagnostic =
      SmtLib_Logics.fragment_violation_diagnostic observed_logic
        (#surface_flags state)
        (SmtLib_Parser.query_fragment_terms (#queries state))
    val _ =
      if observed_logic <> expected_logic then
        raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_run"
          ("set-logic " ^ observed_logic ^ " does not match requested logic " ^
           expected_logic)
      else
        case fragment_diagnostic of
          SOME diagnostic =>
            raise Feedback.mk_HOL_ERR "CVC_CPC_TAC_Driver" "cvc_cpc_run"
              ("logic fragment violations are rejected before the " ^
               "solver runs: " ^ diagnostic)
        | NONE =>
            (case scoped_parse_error of
               SOME holerr => raise Feedback.HOL_ERR holerr
             | NONE => ())
    val goal = cvc_cpc_goal (#queries state)
    val fields = ["logic=" ^ observed_logic,
                  "cvc5_version=" ^ CVC.version_string ()]
    fun pass fields =
      (cvc_cpc_emit "PASS" fields; OS.Process.exit OS.Process.success)
    fun unknown message =
      cvc_cpc_die "UNSUPPORTED"
        (fields @ ["result=unknown", "diagnostic=" ^
           Option.getOpt (message, "cvc5 returned unknown")])
  in
    if cvc_cpc_oracle then
      case CVC.CVC_SMT_Oracle goal of
        SolverSpec.SAT _ => pass (fields @ ["result=sat"])
      | SolverSpec.UNSAT _ => pass (fields @ ["result=unsat"])
      | SolverSpec.UNKNOWN message => unknown message
    else
    case CVC.CVC_SMT_CPC_Prover goal of
      SolverSpec.UNSAT (SOME thm) =>
        let val () = Library.check_oracle_tags "HolSmtLib" "CPC conformance driver" thm
        in pass (fields @
             ["result=unsat", "theorem=" ^ Library.thm_to_string thm])
        end
    | SolverSpec.SAT _ =>
        cvc_cpc_die "FAIL"
          (fields @ ["result=sat", "diagnostic=expected unsat"])
    | SolverSpec.UNKNOWN message => unknown message
    | SolverSpec.UNSAT NONE =>
        cvc_cpc_die "FAIL"
          (fields @ ["diagnostic=UNSAT result omitted checked theorem"])
  end
  handle Feedback.HOL_ERR holerr =>
    cvc_cpc_die "FAIL"
      ["logic=" ^ expected_logic,
       "diagnostic=" ^ Feedback.message_of holerr]
    | exn => cvc_cpc_die "FAIL"
      ["logic=" ^ expected_logic, "diagnostic=" ^ General.exnMessage exn]

val () =
  case cvc_cpc_args () of
    [path, logic] => cvc_cpc_run path logic
  | [path, logic, "--oracle"] => cvc_cpc_run path logic
  | _ => cvc_cpc_die "FAIL"
      ["diagnostic=Usage: <input.smt2> <logic> [--oracle]"]
