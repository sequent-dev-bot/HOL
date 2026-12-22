(* Copyright (c) 2026 The HOL4 contributors. *)

(* Solver-independent support for the command-line SMT-LIB drivers. *)

structure SmtLib_Driver :> SmtLib_Driver =
struct

  structure P = SmtLib_Parser

  fun arguments flags =
    let
      fun extra () =
        case !BuildHeap_CLINE.buildheap_extra_data of
          SOME payload => String.fields (fn c => c = #"\n") payload
        | NONE => []
    in
      case CommandLine.arguments () of
        args as [_, _] => args
      | args as [_, _, flag] =>
          if List.exists (fn f => f = flag) flags then args else extra ()
      | _ => extra ()
    end

  fun ensure_theory () =
    case Thm.getCT () of
      NONE => Feedback.quiet_messages Theory.new_theory "HolSmtDriver"
    | SOME _ => ()

  fun conjunction [] = boolSyntax.T
    | conjunction (tm :: tms) =
        List.foldl (fn (next, acc) => boolSyntax.mk_conj (acc, next)) tm tms

  type query = P.query_command
  type script = P.script_ast

  fun query_name query =
    case query of
      P.QueryCheckSat {assumptions = [], ...} => "check-sat"
    | P.QueryCheckSat _ => "check-sat-assuming"
    | P.QueryGetProof => "get-proof"
    | P.QueryGetUnsatAssumptions => "get-unsat-assumptions"
    | P.QueryGetUnsatCore => "get-unsat-core"
    | P.QueryGetModel => "get-model"
    | P.QueryGetValue _ => "get-value"
    | P.QueryGetAssignment => "get-assignment"
    | P.QueryGetAssertions => "get-assertions"
    | P.QueryGetInfo _ => "get-info"
    | P.QueryGetOption _ => "get-option"

  fun supported_responses name responses =
    case responses of
      [] => true
    | [query] => Lib.mem (name query)
        ["get-proof", "get-unsat-assumptions", "get-unsat-core"]
    | [first, second] =>
        (case (name first, name second) of
           ("get-unsat-core", "get-unsat-assumptions") => true
         | ("get-unsat-assumptions", "get-unsat-core") => true
         | _ => false)
    | _ => false

  val no_check_sat =
    SOME "no check-sat query in raw SMT-LIB script for checked Z3_TAC"

  fun unsupported_query name =
    SOME ("raw SMT-LIB query " ^ name ^
          " is outside checked Z3_TAC command-line entry point")

  fun query_diagnostic [] = no_check_sat
    | query_diagnostic [P.QueryCheckSat _] = NONE
    | query_diagnostic (P.QueryCheckSat _ :: (rest as query :: _)) =
        if supported_responses query_name rest then NONE
        else unsupported_query (query_name query)
    | query_diagnostic (query :: _) = unsupported_query (query_name query)

  fun query_assumptions queries =
    case queries of
      P.QueryCheckSat {assumptions, ...} :: _ => assumptions
    | _ => []

  (* The checked Z3 driver inspects just the first query. *)
  fun query_fragment_terms [] = []
    | query_fragment_terms (query :: _) = P.query_fragment_terms [query]

  fun hypothesis_goal_required queries =
    case queries of
      P.QueryCheckSat {assumptions = _ :: _, ...} :: _ => true
    | P.QueryGetUnsatAssumptions :: _ => true
    | P.QueryGetUnsatCore :: _ => true
    | _ :: rest => hypothesis_goal_required rest
    | [] => false

  fun query_goal queries =
    let
      val (transfer_hypotheses, assertions) =
        case queries of
          P.QueryCheckSat {assumptions, assertions, local_definitions,
                           transfer_hypotheses} :: _ =>
            let val facts = if null assumptions then assertions
                            else assertions @ assumptions
            in (transfer_hypotheses, local_definitions @ facts) end
        | _ => ([], [])
    in
      if hypothesis_goal_required queries then
        (transfer_hypotheses @ assertions, boolSyntax.F)
      else
        (transfer_hypotheses, boolSyntax.mk_neg (conjunction assertions))
    end

  fun ho_preprocess goal =
    let
      val conv = Conv.TOP_DEPTH_CONV (Conv.FIRST_CONV
        [Conv.REWR_CONV boolTheory.LET_THM, Thm.BETA_CONV, Drule.ETA_CONV])
      val tactic = Tactical.THEN
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE conv), Tactic.CONV_TAC conv)
    in
      SolverSpec.simplify tactic goal
    end

  fun parenthesized_list items = "(" ^ String.concatWith " " items ^ ")"

  fun unsat_response_fields thm queries assumptions named_assertions =
    let
      val hyps = Thm.hypset thm
      fun used term = HOLset.member (hyps, term)
      val assumption_list = parenthesized_list
        (List.map Library.term_to_string (List.filter used assumptions))
      val core_list = parenthesized_list
        (List.map Lib.fst (List.filter (used o Lib.snd) named_assertions))
      fun field P.QueryGetUnsatAssumptions =
            SOME ("unsat_assumptions=" ^ assumption_list)
        | field P.QueryGetUnsatCore = SOME ("unsat_core=" ^ core_list)
        | field _ = NONE
    in
      List.mapPartial field queries
    end

  (* Echo does not affect the checked query. Put its responses in separate
     fields so arbitrary echoed text cannot be read as a solver verdict. *)
  fun echo_fields commands =
    let
      fun collect [] fields = List.rev fields
        | collect (command :: rest) fields =
            case P.node_of command of
              P.CmdEcho message =>
                collect rest
                  (("echo=\"" ^ String.toString (P.node_of message) ^ "\"") ::
                   fields)
            | P.CmdExit => List.rev fields
            | _ => collect rest fields
    in
      collect commands []
    end

  fun command_query_name command =
    case P.node_of command of
      P.CmdCheckSat => SOME "check-sat"
    | P.CmdCheckSatAssuming _ => SOME "check-sat-assuming"
    | P.CmdGetProof => SOME "get-proof"
    | P.CmdGetUnsatAssumptions => SOME "get-unsat-assumptions"
    | P.CmdGetUnsatCore => SOME "get-unsat-core"
    | P.CmdGetModel => SOME "get-model"
    | P.CmdGetValue _ => SOME "get-value"
    | P.CmdGetAssignment => SOME "get-assignment"
    | P.CmdGetAssertions => SOME "get-assertions"
    | P.CmdGetInfo _ => SOME "get-info"
    | P.CmdGetOption _ => SOME "get-option"
    | _ => NONE

  fun script_query_diagnostic [] = no_check_sat
    | script_query_diagnostic (check :: rest) =
        if (check = "check-sat" orelse check = "check-sat-assuming") andalso
           supported_responses Lib.I rest then NONE
        else
          case (check, rest) of
            ("check-sat", query :: _) => unsupported_query query
          | _ => unsupported_query check

  fun term_uses_fold_left alias term =
    let
      fun sexp_uses_fold_left sexp =
        case P.node_of sexp of
          P.SexpAtom _ => false
        | P.SexpList sexps =>
            (case sexps of
               head :: tail =>
                 (case P.node_of head of
                    P.SexpAtom name =>
                      name = alias orelse List.exists sexp_uses_fold_left tail
                  | _ => List.exists sexp_uses_fold_left sexps)
             | [] => false)
      fun any terms = List.exists scan terms
      and scan term =
        case P.node_of term of
          P.TermIdentifier name => name = alias
        | P.TermString _ => false
        | P.TermIndexed (_, args) => any args
        | P.TermApply (head, args) => scan head orelse any args
        | P.TermApplyOperator (_, head, args) => scan head orelse any args
        | P.TermAscribed (body, _) => scan body
        | P.TermLet (bindings, body) =>
            List.exists (fn (_, value) => scan value) bindings orelse scan body
        | P.TermMatch (scrutinee, cases) =>
            scan scrutinee orelse List.exists (fn case_ast =>
              case P.node_of case_ast of
                P.MatchCase (_, body) => scan body) cases
        | P.TermForall (_, body) => scan body
        | P.TermExists (_, body) => scan body
        | P.TermLambda (_, body) => scan body
        | P.TermAnnotated (body, attributes) =>
            scan body orelse List.exists sexp_uses_fold_left attributes
    in
      scan term
    end

  fun command_uses_fold_left alias command =
    let
      val uses_alias = term_uses_fold_left alias
      fun any terms = List.exists uses_alias terms
    in
      case P.node_of command of
        P.CmdDefineConst (_, _, body) => uses_alias body
      | P.CmdDefineFun (_, _, _, body) => uses_alias body
      | P.CmdDefineFunRec (_, _, _, body) => uses_alias body
      | P.CmdDefineFunsRec (_, bodies) => any bodies
      | P.CmdAssert body => uses_alias body
      | P.CmdCheckSatAssuming terms => any terms
      | P.CmdGetValue terms => any terms
      | _ => false
    end

  fun script_diagnostic {oracle, fold_left} script =
    let
      fun unavailable_alias command =
        if fold_left then NONE
        else
          List.find (fn alias => command_uses_fold_left alias command)
            ["seq.fold_left", "seq.fold_lefti"]
      fun scan [] query_names =
            if oracle then NONE
            else script_query_diagnostic (List.rev query_names)
        | scan (command :: rest) query_names =
            (case P.node_of command of
               P.CmdExit => NONE
             | P.CmdReset => scan rest []
             | _ =>
               case unavailable_alias command of
                 SOME alias => SOME (alias ^ " requires Z3 4.12.4 or later")
               | NONE =>
                   scan rest
                     (case command_query_name command of
                        SOME name => name :: query_names
                      | NONE => query_names))
    in
      scan script []
    end

  (* Raw status checking needs only the result of check-sat.  In particular,
     never ask the unbounded raw invocation to materialise a proof: that is
     done only by the size-gated checked invocation. *)
  fun write_status_script (text, commands) stream =
    let
      fun response command =
        case P.node_of command of
          P.CmdGetProof => true
        | P.CmdGetUnsatAssumptions => true
        | P.CmdGetUnsatCore => true
        | P.CmdEcho _ => true
        | _ => false
      fun span command =
        case P.loc_of command of
          P.SourceSpan
            {start = {offset = start, ...}, stop = {offset = stop, ...}} =>
            (start, stop)
      fun final_session commands =
        let
          fun loop [] session = List.rev session
            | loop (command :: rest) session =
                case P.node_of command of
                  P.CmdReset => loop rest []
                | P.CmdExit => List.rev session
                | _ => loop rest (command :: session)
        in
          loop commands []
        end
      fun copy command =
        if response command then ()
        else
          let val (start, stop) = span command in
            TextIO.outputSubstr
              (stream, Substring.substring (text, start, stop - start));
            TextIO.output1 (stream, #"\n")
          end
    in
      List.app copy (final_session commands)
    end

  (* A nonzero exit still carries a verdict when the solver reported it
     before failing.  Return that verdict together with whether an
     [(error ...)] line preceded it; [Z3.is_sat_stream] cannot say, because
     it stops at the first error. *)
  fun scan_raw_result path =
    let
      val stream = TextIO.openIn path
      fun verdict "sat" = SOME (SolverSpec.SAT NONE)
        | verdict "unsat" = SOME (SolverSpec.UNSAT NONE)
        | verdict "unknown" = SOME (SolverSpec.UNKNOWN NONE)
        | verdict _ = NONE
      fun scan saw_error =
        case TextIO.inputLine stream of
          NONE => NONE
        | SOME line =>
            (case String.tokens Char.isSpace line of
               [] => scan saw_error
             | word :: rest =>
                 case (if List.null rest then verdict word else NONE) of
                   SOME result => SOME (saw_error, result)
                 | NONE =>
                     scan (saw_error orelse String.isPrefix "(error" word))
    in
      Portable.finally (fn () => TextIO.closeIn stream) scan false
    end

  datatype raw_observation =
      RawResult of SolverSpec.result
    | RawUnavailable

  type checked_query = {
    higher_order : bool,
    goal : Term.term list * Term.term,
    queries : query list,
    named_assertions : (string * Term.term) list,
    common_fields : string list
  }

  datatype checked_result =
      CheckedUnsat of Thm.thm
    | CheckedSat
    | CheckedUnknown of string option

  fun checked_result prover higher_order goal =
    let
      val (solver_goal, validate) =
        if higher_order then ho_preprocess goal else (goal, List.hd)
    in
      case prover solver_goal of
        SolverSpec.UNSAT (SOME solver_thm) =>
          let
            val thm = validate [solver_thm]
            val () = Library.check_oracle_tags "HolSmtLib"
              "Z3_TAC conformance driver" thm
          in CheckedUnsat thm end
      | SolverSpec.UNSAT NONE =>
          raise Feedback.mk_HOL_ERR "Z3_TAC_Driver" "z3_tac_checked_prove"
            "Z3_TAC prover returned UNSAT without a checked theorem"
      | SolverSpec.SAT _ => CheckedSat
      | SolverSpec.UNKNOWN message => CheckedUnknown message
    end

  fun checked_outcome prover
      ({higher_order, goal, queries, named_assertions, common_fields}
       : checked_query) raw =
    let
      val result = checked_result prover higher_order goal
      val common_fields =
        common_fields @
        (case raw of
           RawResult _ => []
         | RawUnavailable => ["raw_result=unavailable"])
      (* A pass reports the same payload whether or not the raw solver
         observation was available; only 'common_fields' records that. *)
      fun pass_unsat thm =
        ("PASS",
         common_fields @
         ["result=unsat", "theorem=" ^ Library.thm_to_string thm] @
         unsat_response_fields thm queries (query_assumptions queries)
           named_assertions)
      val pass_sat = ("PASS", common_fields @ ["result=sat"])
      fun unknown message =
        case message of NONE => "" | SOME text => ": " ^ text
    in
      case (raw, result) of
        (RawResult (SolverSpec.UNSAT _), CheckedUnsat thm) => pass_unsat thm
      | (RawResult (SolverSpec.SAT _), CheckedSat) => pass_sat
      | (RawUnavailable, CheckedUnsat thm) => pass_unsat thm
      | (RawUnavailable, CheckedSat) => pass_sat
      | (RawResult (SolverSpec.UNKNOWN _), CheckedUnsat thm) => pass_unsat thm
      | (RawResult (SolverSpec.UNKNOWN message), _) =>
          if (case result of
                CheckedSat => Option.isSome
                  (SmtSeqProve.ground_seq_regex_satisfiable goal)
              | _ => false)
          then pass_sat
          else
            ("UNSUPPORTED",
             common_fields @
             ["expected=unknown",
              "diagnostic=raw Z3 result is UNKNOWN" ^ unknown message])
      | (RawUnavailable, CheckedUnknown message) =>
          ("UNSUPPORTED",
           common_fields @
           ["result=unknown",
            "diagnostic=checked lowering produced UNKNOWN" ^ unknown message])
      | (RawResult (SolverSpec.UNSAT _), CheckedSat) =>
          ("FAIL",
           common_fields @
           ["expected=unsat", "result=sat",
            "diagnostic=translated query lost native Z3 unsatisfiability"])
      | (RawResult (SolverSpec.SAT _), CheckedUnsat _) =>
          ("FAIL",
           common_fields @
           ["expected=sat", "result=unsat",
            "diagnostic=translated query changed the native Z3 result"])
      | (RawResult (SolverSpec.UNSAT _), CheckedUnknown message) =>
          ("UNSUPPORTED",
           common_fields @
           ["expected=unsat", "result=unknown",
            "diagnostic=UNSAT result has no HOL theorem to reconstruct" ^
              unknown message])
      | (RawResult (SolverSpec.SAT _), CheckedUnknown message) =>
          ("UNSUPPORTED",
           common_fields @
           ["expected=sat", "result=unknown",
            "diagnostic=SAT result was not reproduced" ^ unknown message])
    end

  (* Queries that report on the result of an earlier check-sat. *)
  fun reports_check_sat query =
    case query of
      P.QueryCheckSat _ => false
    | P.QueryGetInfo _ => false
    | P.QueryGetOption _ => false
    | P.QueryGetAssertions => false
    | _ => true

  (* The oracle exposes no models, proofs or cores, so the queries that
     report on a check-sat only need one to precede them. *)
  fun oracle_outcome oracle {logic, higher_order, queries, common_fields} =
    let
      fun fail diagnostic =
        ("FAIL", ["logic=" ^ logic, "diagnostic=" ^ diagnostic])
      fun verdict (query as P.QueryCheckSat _) =
            let
              val goal = query_goal [query]
              val goal =
                if higher_order then Lib.fst (ho_preprocess goal) else goal
            in
              SOME (oracle goal)
            end
        | verdict _ = NONE
      fun result (SolverSpec.SAT _) = "result=sat"
        | result (SolverSpec.UNSAT _) = "result=unsat"
        | result (SolverSpec.UNKNOWN _) = "result=unknown"
    in
      case List.find (fn P.QueryCheckSat _ => true
                       | query => reports_check_sat query) queries of
        NONE => fail "no check-sat query in raw SMT-LIB script"
      | SOME (P.QueryCheckSat _) =>
          let
            val verdicts = List.mapPartial verdict queries
            val fields = common_fields @ List.map result verdicts
          in
            case List.find (fn SolverSpec.UNKNOWN _ => true | _ => false)
                   verdicts of
              SOME (SolverSpec.UNKNOWN message) =>
                ("UNSUPPORTED",
                 fields @
                 ["diagnostic=Z3 oracle returned unknown" ^
                  (case message of NONE => "" | SOME text => ": " ^ text)])
            | _ => ("PASS", fields)
          end
      | SOME query =>
          fail ("raw SMT-LIB query " ^ query_name query ^
                " has no preceding check-sat")
    end

end
