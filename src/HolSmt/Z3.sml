(* Copyright (c) 2009-2012 Tjark Weber. All rights reserved. *)

(* Functions to invoke the Z3 SMT solver *)

structure Z3 = struct

  (* returns SAT if Z3 reported "sat", UNSAT if Z3 reported "unsat"; the
     stream is left positioned after the status line *)
  fun is_sat_stream instream =
    case TextIO.inputLine instream of
      NONE => SolverSpec.UNKNOWN NONE
    | SOME line =>
        let
          val trimmed = Substring.string
            (Substring.dropl Char.isSpace (Substring.full line))
        in
          if String.isPrefix "(error" trimmed then
            SolverSpec.UNKNOWN (SOME line)
          else
            case String.tokens Char.isSpace line of
              ["sat"] => SolverSpec.SAT NONE
            | ["unsat"] => SolverSpec.UNSAT NONE
            | ["unknown"] => SolverSpec.UNKNOWN NONE
            | _ => is_sat_stream instream
        end

  fun is_sat_file path =
    SolverSpec.with_input_file path is_sat_stream

  fun configured_executable () =
    case OS.Process.getEnv "HOL4_Z3_EXECUTABLE" of
      SOME "" => NONE
    | SOME file => SOME file
    | NONE =>
        (case SolverSpec.get_nonempty_env "Z3" of
          SOME file => SOME file
        | NONE =>
            if SolverSpec.solver_command_available "z3" then SOME "z3"
            else NONE)

  fun is_configured () = Option.isSome (configured_executable ());

  val error_msg =
    "Z3 not configured: install z3 on PATH or set the " ^
    "HOL4_Z3_EXECUTABLE environment variable to point to the Z3 executable.";

  fun executable_string () =
    case configured_executable () of
      SOME file => file
    | NONE => "<unconfigured>"

  fun timeout_option () =
    " -t:" ^ Int.toString (SolverSpec.configured_timeout_milliseconds ())

  fun with_timeout_option cmd_stem =
    timeout_option () ^ cmd_stem

  val max_capture_file_bytes = 64 * 1024 * 1024
  val max_capture_invocation_bytes = 96 * 1024 * 1024
  val max_capture_time = Time.fromSeconds 15

  fun capture_file_bytes source =
    Position.toInt (OS.FileSys.fileSize source)
    handle Overflow => max_capture_file_bytes + 1

  val copy_file_bounded_memory = SolverSpec.copy_file_bounded_memory

  (* HOL4_Z3_PROOF_CAPTURE_DIR enables exact solver artifact capture.
     Streaming the copy avoids allocating a proof-sized ML string.  A single
     invocation-local closure selects unique, non-overwriting targets and
     bounds file bytes, aggregate bytes, and copy time.  Refused or failed
     observation is diagnostic only and cannot replace a solver result. *)
  fun z3_capture_for_directory directory =
    let
      val targets = ref ([] : (string * string) list)
      val captured_bytes = ref 0
      fun path stem extension =
        OS.Path.concat (directory, stem ^ extension)
      fun occupied stem = List.exists
        (fn extension => OS.FileSys.access (path stem extension, []))
        [".smt2", ".out", ".meta"]
      fun unique_stem base =
        let
          fun choose 0 =
                if occupied base then choose 1 else base
            | choose suffix =
                let val candidate = base ^ "-" ^ Int.toString suffix
                in
                  if occupied candidate then choose (suffix + 1)
                  else candidate
                end
        in
          choose 0
        end
      fun target_for key =
        case List.find (fn (saved_key, _) => saved_key = key) (!targets) of
          SOME (_, stem) => stem
        | NONE =>
            let
              val stem = unique_stem ("z3-" ^ OS.Path.file key)
              val _ = targets := (key, stem) :: !targets
            in
              stem
            end
      fun capture cmd_stem key stage source =
        let
          val _ = OS.FileSys.mkDir directory
            handle SysErr _ =>
              if OS.FileSys.isDir directory then ()
              else raise Fail "capture directory is unavailable"
          val stem = target_for key
          val extension = if stage = "input" then ".smt2" else ".out"
          val target = path stem extension
          val metadata = path stem ".meta"
          val bytes = capture_file_bytes source
          val _ =
            if bytes > max_capture_file_bytes then
              raise Fail ("file exceeds " ^
                Int.toString max_capture_file_bytes ^ " bytes")
            else if !captured_bytes > max_capture_invocation_bytes - bytes then
              raise Fail ("invocation exceeds " ^
                Int.toString max_capture_invocation_bytes ^ " bytes")
            else if OS.FileSys.access (target, []) then
              raise Fail "capture target already exists"
            else ()
          fun remove_partial () =
            OS.FileSys.remove target handle SysErr _ => ()
          val _ =
            (Timeout.apply max_capture_time
               (fn () => copy_file_bounded_memory source target) ()
             handle exn =>
               SmtResource.resolve_diagnostic_exception exn remove_partial
                 (fn original => raise original))
          val _ = captured_bytes := !captured_bytes + bytes
          val _ =
            if stage <> "input" orelse OS.FileSys.access (metadata, []) then ()
            else
              Library.write_strings_to_file metadata
                ["command=", cmd_stem, "<input-file> > <output-file>\n",
                 "capture_key=", key, "\n",
                 "max_file_bytes=", Int.toString max_capture_file_bytes,
                 "\nmax_invocation_bytes=",
                 Int.toString max_capture_invocation_bytes,
                 "\nmax_copy_seconds=",
                 LargeInt.toString (Time.toSeconds max_capture_time), "\n"]
        in
          ()
        end handle exn =>
          if SmtResource.terminal_diagnostic_exception exn then raise exn
          else ()
    in
      capture
    end

  fun z3_capture_for_invocation () =
    case SolverSpec.get_nonempty_env "HOL4_Z3_PROOF_CAPTURE_DIR" of
      NONE => NONE
    | SOME directory => SOME (z3_capture_for_directory directory)

  fun mk_Z3_fun name pre cmd_stem post goal =
    case configured_executable () of
      SOME file =>
        SolverSpec.make_solver_with_capture_command_using false NONE
          (z3_capture_for_invocation ()) pre
          (fn _ => file ^ with_timeout_option cmd_stem) post goal
    | NONE =>
        raise Feedback.mk_HOL_ERR "Z3" name error_msg

  (* e.g. "Z3 version 4.5.0 - 64 bit" *)
  fun parse_Z3_version fname =
    let
      val s = SolverSpec.with_input_file fname TextIO.inputAll
      val tokens = String.tokens Char.isSpace s
    in
      case tokens of
        "Z3" :: "version" :: version :: _ => version
      | _ => "0"
    end
    handle exn =>
      if SolverSpec.terminal_capture_exception exn then raise exn else "0"

  val Z3version =
      case configured_executable () of
          NONE => "0"
        | SOME p =>
          let
            val outfile = OS.FileSys.tmpName()
            fun work () = let
              val _ = SatProcess.system
                (SolverSpec.with_wall_timeout (p ^ " -version > " ^ outfile))
            in
              parse_Z3_version outfile
            end
            fun finish () =
                OS.FileSys.remove outfile handle SysErr _ => ()
          in
            SolverSpec.complete_owned finish work ()
          end

  fun configured_version () =
    if Z3version = "0" then NONE else SOME Z3version

  fun version_string () =
    case configured_version () of
      SOME version => version
    | NONE => "<undiscoverable>"

  fun major_version version =
    case String.tokens (fn c => c = #".") version of
      major :: _ => SOME major
    | [] => NONE

  val z3_414_affected_array_logics = [
    "ALIRA", "ANIA", "ANIRA",
    "AUFDTLIA", "AUFDTLIRA", "AUFDTNIRA", "AUFBVDT"
  ]

  fun decimal_component s =
    s <> "" andalso List.all Char.isDigit (String.explode s)

  fun is_z3_414_version version =
    case String.tokens (fn c => c = #".") version of
      [major, minor, patch] =>
        major = "4" andalso minor = "14" andalso decimal_component patch
    | _ => false

  (* Z3 4.14.1 rejects Array under these seven non-QF logic names with
     "unknown sort 'Array'".  ALL is a sound superset and the unchanged
     queries passed direct probes on every supported Z3 anchor.  This policy
     belongs at the Z3 boundary: the inferred logics remain valid SMT-LIB and
     are accepted by the other supported solvers and Z3 minor versions. *)
  fun z3_414_logic_policy version
      ({features = SmtLib.LogicFeatures {arrays, ...}, inferred_logic,
        reason} : {features : SmtLib.logic_features,
                   inferred_logic : string, reason : string}) =
    if (case version of SOME v => is_z3_414_version v | NONE => false) andalso
       arrays andalso
       List.exists (fn logic => logic = inferred_logic)
         z3_414_affected_array_logics
    then
      SOME {logic = "ALL",
        reason = reason ^
          "; Z3 4.14.x array-logic compatibility widening to ALL"}
    else
      NONE

  fun z3_translation_with_policy translate policy get_proof version =
    translate
      {policy = policy, dialect = SmtLib.Z3LambdaArray,
       apply_operator = SmtLib.ApplyUnderscore, get_proof = get_proof,
       target = SOME {solver = "Z3", version = version}}

  fun goal_to_SmtLib_translation_for_version version =
    z3_translation_with_policy SmtLib.goal_to_SmtLib_translation_for_solver
      (z3_414_logic_policy version) false version

  val plain_check_sat_command = "(check-sat)\n"
  val quantified_proof_check_sat_command = "(check-sat-using smt)\n"

  (* This policy is intentionally a function of translation metadata, not of
     rendered SMT-LIB text.  LogicFeatures combines a structural scan of the
     translated HOL terms with exact provenance from generated-forall emitters,
     without inspecting comments, symbols, or String literals. *)
  fun proof_check_sat_command quantifiers =
    if quantifiers then
      quantified_proof_check_sat_command
    else
      plain_check_sat_command

  fun proof_translation_for_version translate version goal =
    let
      val has_quantifiers = ref false
      fun policy (selection as
          {features = SmtLib.LogicFeatures {quantifiers, ...}, ...}) =
        (has_quantifiers := quantifiers; z3_414_logic_policy version selection)
      val (translation, strings) =
        z3_translation_with_policy translate policy true version goal
      val selected_check_sat = proof_check_sat_command (!has_quantifiers)
      fun select_check_sat command =
        if command = plain_check_sat_command then selected_check_sat
        else command
    in
      (translation, List.map select_check_sat strings)
    end

  val goal_to_SmtLib_with_get_proof_translation_for_version =
    proof_translation_for_version SmtLib.goal_to_SmtLib_translation_for_solver

  (* Z3 (Linux/Unix), SMT-LIB file format, no proofs *)
  fun z3_smt_oracle_with simp_tac =
    mk_Z3_fun "Z3_SMT_Oracle"
      (fn goal =>
        let
          val (goal, _) = SolverSpec.simplify simp_tac goal
          val version = configured_version ()
          val (_, strings) = z3_translation_with_policy (SmtLib.solver_query false)
            (z3_414_logic_policy version) false version goal
        in
          ((), strings)
        end)
      " -smt2 -file:"
      (Lib.K is_sat_file)

  val z3_smt_oracle =
    SmtLib.with_native_int_bv z3_smt_oracle_with SmtLib.Z3_SIMP_TAC

  (* Only Z3 4.x is supported: legacy 2.x/3.x proof support (PROOF_MODE) has
     been removed, and those binaries reject the 4.x command line outright.
     Callers use this to skip tests rather than fail them, so a version that
     cannot be discovered counts as unsupported. *)
  fun is_v4 () =
    case configured_version () of
      SOME version => major_version version = SOME "4"
    | NONE => false

  fun is_v4_configured () = is_configured () andalso is_v4 ()

  (* disable `pp.simplify_implies` so that Z3's AST pretty-printer doesn't
     mangle `asserted` proof rules, which would cause a mismatch against the
     goal's assumption list *)
  val proof_option = " proof=true pp.simplify_implies=false"

  val proof_cmd_stem = proof_option ^ " -smt2 -file:"

  fun current_proof_cmd_stem () = with_timeout_option proof_cmd_stem

  fun command_string cmd_stem =
    executable_string () ^ cmd_stem ^ "<input-file> > <output-file>"

  fun hol_err_string holerr =
    Feedback.top_structure_of holerr ^ "." ^
    Feedback.top_function_of holerr ^ ": " ^
    Feedback.message_of holerr
    handle Feedback.HOL_ERR _ => Feedback.message_of holerr

  fun raise_with_context function phase cmd_stem holerr =
    raise Feedback.mk_HOL_ERR "Z3" function
      ("Z3 " ^ phase ^ " failed\n" ^
       "Z3 version: " ^ version_string () ^ "\n" ^
       "Z3 command: " ^ command_string cmd_stem ^ "\n" ^
       "underlying HOL_ERR: " ^ hol_err_string holerr)

  fun quiet f =
    HOLFlags.with_flags [(metisTools.metis_trace, 0)]
      (fn () =>
        SmtSharedFlag.with_setting SmtSharedFlag.quiet_messages
          (SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings f) ()) ()

  val unsupported_proof_symbol_diagnostic =
    "Z3_PROOF_SYMBOL_UNSUPPORTED"

  fun is_unknown_proof_symbol_error holerr =
    Feedback.top_structure_of holerr = "SmtLib_Parser" andalso
    Feedback.top_function_of holerr =
      SmtLib_Parser.unknown_symbol_origin
    handle Feedback.HOL_ERR _ => false

  (* Classify only the parser's exact no-dictionary-entry boundary.  Builder
     errors for registered proof symbols and every other parser failure
     retain their original classification and context. *)
  fun classify_proof_parse_error holerr =
    if is_unknown_proof_symbol_error holerr then
      raise Feedback.mk_HOL_ERR "Z3" "classify_proof_parse_error"
        (unsupported_proof_symbol_diagnostic ^ ": " ^
         Feedback.message_of holerr)
    else
      raise Feedback.HOL_ERR holerr

  (* Z3 (Linux/Unix), SMT-LIB file format, with proofs *)
  val z3_smt_prover =
    mk_Z3_fun "Z3_SMT_Prover"
      (fn goal =>
        let
          val (goal, validation) = SolverSpec.simplify
            (SmtLib.Z3_CHECKED_SIMP_TAC SmtSeqProve.ground_last_indexof_conv)
            goal
          val (translation, strings) =
            proof_translation_for_version (SmtLib.solver_query false)
              (configured_version ()) goal
          val goal = SmtLib.sent_goal translation goal
          val goal = (List.map Thm.concl
                    (#range_facts translation @ #residual_facts translation) @
                      Lib.fst goal, Lib.snd goal)
        in
          (((goal, validation), translation), strings)
        end)
      proof_cmd_stem
      (fn ((goal, validation), translation) =>
        fn outfile =>
          let
            val instream = TextIO.openIn outfile
            fun close () = TextIO.closeIn instream
            fun contextualize_parse exn =
              if SmtResource.terminal_diagnostic_exception exn then raise exn
              else
                case exn of
                  Feedback.HOL_ERR holerr =>
                    (classify_proof_parse_error holerr
                     handle Feedback.HOL_ERR classified =>
                       raise_with_context "Z3_SMT_Prover" "proof parse"
                         (current_proof_cmd_stem ()) classified)
                | _ =>
                    raise Feedback.mk_HOL_ERR "Z3" "Z3_SMT_Prover"
                      ("Z3 proof parse failed\n" ^
                       "Z3 version: " ^ version_string () ^ "\n" ^
                       "Z3 command: " ^
                       command_string (current_proof_cmd_stem ()) ^ "\n" ^
                       "underlying exception: " ^ General.exnMessage exn)
            fun parse_proof () =
              Z3_ProofParser.parse_stream_with_version
                (SmtLib.parser_dicts_for_solver_translation "Z3" translation)
                (version_string ()) instream
              handle exn => contextualize_parse exn
            fun work () =
              let
                val result = is_sat_stream instream
              in
                case result of
                  SolverSpec.UNSAT NONE =>
                  let
                    val (As, g) = goal
                    val _ = if Library.trace () > 1 then
                        Feedback.HOL_MESG "HolSmtLib: parsing Z3 proof"
                      else ()
                    val proof = quiet parse_proof
                    val _ = if Library.trace () > 1 then
                        Feedback.HOL_MESG "HolSmtLib: checking Z3 proof"
                      else ()
                    val thm = quiet (fn () =>
                      (Z3_ProofReplay.check_proof_for_translation translation)
                        (As, g, proof))
                      handle Feedback.HOL_ERR holerr =>
                        raise_with_context "Z3_SMT_Prover" "proof replay"
                          (current_proof_cmd_stem ()) holerr
                    val thm = quiet (fn () =>
                      let val replayed =
                            SmtLib.discharge_generated_facts translation thm
                          val theorem = validation [Thm.CCONTR g replayed]
                          val _ = Library.check_oracle_tags
                            "HolSmtLib" "Z3_SMT_Prover" theorem
                      in theorem end)
                  in
                    SolverSpec.UNSAT (SOME thm)
                  end
                | _ => result
              end
          in
            SolverSpec.complete_owned close work ()
          end)

  (* Keep the ordinary query first. On UNKNOWN, reduce executable regex
     replacements and ask Z3 again about the resulting query: a checked
     prover's certificate, which SolverSpec.simplify transports to the
     original HOL goal, or an oracle's verdict. *)
  fun retry_ground_regex_replace prover goal original =
    let
      fun ground_replace tm =
        SmtStringProve.ground_regex_replace_conv tm
        handle Conv.UNCHANGED => SmtSeqProve.ground_regex_replace_conv tm
      val replace = Conv.DEPTH_CONV ground_replace
      val bounded = SmtStringProve.with_string_budget
        "z3-ground-regex-replace" replace
      val rewrite = Tactical.CHANGED_TAC (Tactical.THEN
        (Tactic.RULE_ASSUM_TAC (Conv.CONV_RULE bounded),
         Tactic.CONV_TAC bounded))
      val normalized =
        SOME (SolverSpec.simplify rewrite goal)
        handle Feedback.HOL_ERR _ => NONE
             | Conv.UNCHANGED => NONE
    in
      case normalized of
        NONE => original
      | SOME (query, validate) =>
          case (prover query handle Feedback.HOL_ERR _ => original) of
            SolverSpec.UNSAT (SOME theorem) =>
              SolverSpec.UNSAT (SOME (validate [theorem]))
          | result as SolverSpec.UNSAT NONE => result
          | result as SolverSpec.SAT _ =>
              (case SmtSeqProve.ground_seq_regex_satisfiable goal of
                 SOME _ => result
               | NONE => original)
          | _ => original
    end

  fun with_ground_regex_retry prover goal =
    case prover goal of
      original as SolverSpec.UNKNOWN _ =>
        retry_ground_regex_replace prover goal original
    | result => result

  val Z3_SMT_Oracle = with_ground_regex_retry z3_smt_oracle

  val Z3_SMT_Prover = with_ground_regex_retry z3_smt_prover

end
