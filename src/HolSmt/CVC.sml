(* Functions to invoke the cvc5 SMT solver *)

structure CVC = struct


  (* returns SAT if cvc5 reported "sat", UNSAT if cvc5 reported "unsat" *)
  (* cvc5 diagnoses some errors without giving up -- an unsupported command is
     reported and the verdict still follows -- so an `(error ...)` line must
     not abort the scan the way it does for Z3.  Remember the first one and
     use it as the reason when the stream ends with no verdict at all, rather
     than returning a bare UNKNOWN that discards what cvc5 said. *)
  fun is_sat_stream_with_error first_error instream =
    case TextIO.inputLine instream of
      NONE => SolverSpec.UNKNOWN first_error
    | SOME line =>
        let
          val trimmed = Substring.string
            (Substring.dropl Char.isSpace (Substring.full line))
        in
          if String.isPrefix "(error" trimmed then
            is_sat_stream_with_error
              (case first_error of NONE => SOME line | _ => first_error)
              instream
          else
            case String.tokens Char.isSpace line of
              ["sat"] => SolverSpec.SAT NONE
            | ["unsat"] => SolverSpec.UNSAT NONE
            | _ => is_sat_stream_with_error first_error instream
        end

  fun is_sat_stream instream = is_sat_stream_with_error NONE instream

  fun is_sat_file path =
    SolverSpec.with_input_file path is_sat_stream

  fun configured_executable () =
    case OS.Process.getEnv "HOL4_CVC_EXECUTABLE" of
      SOME "" => NONE
    | SOME file => SOME file
    | NONE =>
        (case SolverSpec.get_nonempty_env "CVC5" of
          SOME file => SOME file
        | NONE =>
            if SolverSpec.solver_command_available "cvc5" then SOME "cvc5"
            else NONE)

  fun is_configured () = Option.isSome (configured_executable ());

  fun executable_string () =
    case configured_executable () of
      SOME file => file
    | NONE => "<unconfigured>"

  val error_msg =
    "CVC not configured: install cvc5 on PATH or set the " ^
    "HOL4_CVC_EXECUTABLE environment variable to point to the cvc5 " ^
    "executable.";

  fun is_version_token token =
    token <> "" andalso Char.isDigit (String.sub (token, 0))

  (* cvc5 announces itself either as `cvc5 1.3.4 [git ...]` or, in older
     releases, as `This is cvc5 version 1.1.2`.  Anchoring at the first token
     recognizes only the former and reports every other build as
     `unknown_cvc_version`, which costs the version its say in which measured
     dialect `CPC_Proof.resolve_version` replays it under.  Look for the
     `cvc5` marker anywhere instead, and take the version-shaped token that
     follows it. *)
  fun parse_cvc_version fname =
    let
      val text = SolverSpec.with_input_file fname TextIO.inputAll
      fun version_after ("version" :: rest) = version_after rest
        | version_after (token :: _) =
            if is_version_token token then SOME token else NONE
        | version_after [] = NONE
      fun scan [] = NONE
        | scan ("cvc5" :: rest) =
            (case version_after rest of
               SOME version => SOME version
             | NONE => scan rest)
        | scan (_ :: rest) = scan rest
    in
      case scan (String.tokens Char.isSpace text) of
        SOME version => version
      | NONE => CPC_Proof.unknown_cvc_version
    end
    handle exn =>
      if SolverSpec.terminal_capture_exception exn then raise exn
      else CPC_Proof.unknown_cvc_version

  val CVCversion =
    case configured_executable () of
      NONE => CPC_Proof.unknown_cvc_version
    | SOME executable =>
        let
          val outfile = OS.FileSys.tmpName ()
          fun work () =
            let val _ = SatProcess.system (SolverSpec.with_wall_timeout
                  (executable ^ " --version > " ^ outfile))
            in parse_cvc_version outfile end
          fun finish () = OS.FileSys.remove outfile handle SysErr _ => ()
        in
          SolverSpec.complete_owned finish work ()
        end

  fun version_string () = CVCversion

  (* Ask cvc5 to limit itself, so that `SolverSpec`'s wall timeout stays a
     backstop rather than the only mechanism.  `--tlimit-per` bounds each
     query and still reports `unknown`; `--tlimit` aborts without printing a
     verdict, which is indistinguishable from a crash. *)
  fun timeout_option () =
    " --tlimit-per=" ^
    Int.toString (SolverSpec.configured_timeout_milliseconds ())

  fun with_timeout_option cmd_stem = timeout_option () ^ cmd_stem

  fun mk_CVC_fun name pre command_stem post goal =
    case configured_executable () of
      SOME file =>
        SolverSpec.make_solver_with_capture_and_command NONE pre
          (fn data => file ^ with_timeout_option (command_stem data)) post
          goal
    | NONE =>
      raise Feedback.mk_HOL_ERR "CVC" name error_msg

  (* cvc5 accepts constant arrays only with --arrays-exp, but that option
     also makes it answer unknown where its set and bag cardinality solver
     would otherwise answer sat.  Pass it only to queries that need it. *)
  fun arrays_exp strings =
    List.exists (String.isSubstring "(as const (Array") strings

  fun arrays_exp_option arrays_exp =
    if arrays_exp then "--arrays-exp " else ""

  fun copy_file source target =
    SolverSpec.with_input_file source (fn input =>
      let
        val prefix = TextIO.inputN (input, SolverSpec.copy_buffer_size)
        fun write_prefix output = TextIO.output (output, prefix)
      in
        (* Finish reading before opening a destination that may alias the
           source. Small artifacts fit in memory without a temporary file. *)
        if TextIO.endOfStream input then
          SolverSpec.with_output_file target write_prefix
        else
          let val spool = OS.FileSys.tmpName () in
            SolverSpec.complete_owned (fn () => SolverSpec.remove_temp spool)
              (fn () =>
                (SolverSpec.with_output_file spool (fn output =>
                   (write_prefix output; SolverSpec.copy_stream input output));
                 SolverSpec.copy_file_bounded_memory spool target)) ()
          end
      end)

  (* Keeping these exact temporary artifacts is deliberately opt-in.  It lets
     the CPC corpus runner consume precisely the post-preprocessing SMT-LIB
     query and its corresponding native proof without changing normal solver
     operation. *)
  fun cpc_capture cmd_stem key stage source =
    case SolverSpec.get_nonempty_env "HOL4_CVC_CPC_CAPTURE_DIR" of
      NONE => ()
    | SOME directory =>
        let
          val _ = OS.FileSys.mkDir directory handle SysErr _ => ()
          val stem = "cpc-" ^ OS.Path.file key
          val extension = if stage = "input" then ".smt2" else ".out"
          val target = OS.Path.concat (directory, stem ^ extension)
          val metadata = OS.Path.concat (directory, stem ^ ".meta")
          val _ = copy_file source target
          val _ = Library.write_strings_to_file metadata
            ["cvc5_version=", version_string (), "\n",
             "command=", cmd_stem, "<input-file>\n"]
        in () end

  fun hol_err_string holerr =
    Feedback.top_structure_of holerr ^ "." ^
    Feedback.top_function_of holerr ^ ": " ^
    Feedback.message_of holerr
    handle Feedback.HOL_ERR _ => Feedback.message_of holerr

  fun raise_with_context function phase cmd_stem holerr =
    raise Feedback.mk_HOL_ERR "CVC" function
      ("cvc5 " ^ phase ^ " failed\n" ^
       "cvc5 version: " ^ version_string () ^ "\n" ^
       "cvc5 command: " ^ executable_string () ^ with_timeout_option cmd_stem ^
       "<input-file> > <output-file>\n" ^
       "underlying HOL_ERR: " ^ hol_err_string holerr)

  (* cvc5 1.3.4 treats a lambda binder as a quantifier for logic checking,
     even though SMT-LIB's QF classification only excludes quantified terms.
     Keep the compatibility widening at the cvc5 boundary: the shared logic
     inference and every other solver continue to receive the precise
     HO_QF_* logic. *)
  fun cvc_logic_policy
      ({features = SmtLib.LogicFeatures {higher_order, ...}, inferred_logic,
        reason} : {features : SmtLib.logic_features,
                   inferred_logic : string, reason : string}) =
    if higher_order andalso String.isPrefix "HO_QF_" inferred_logic then
      SOME {logic = "HO_" ^
          String.extract (inferred_logic, String.size "HO_QF_", NONE),
        reason = reason ^
          "; cvc5 lambda/HO_QF compatibility widening"}
    else NONE

  fun cvc_translation translate get_proof goal =
    translate
      {policy = cvc_logic_policy, dialect = SmtLib.Standard27,
       apply_operator = SmtLib.ApplyAt, get_proof = get_proof,
       target = SOME {solver = "cvc5", version = SOME (version_string ())}}
      goal

  val goal_to_SmtLib_translation =
    cvc_translation SmtLib.goal_to_SmtLib_translation_for_solver false

  val goal_to_SmtLib_with_get_proof_translation =
    cvc_translation SmtLib.goal_to_SmtLib_translation_for_solver true

  (* cvc5, SMT-LIB file format, no proofs *)
  fun cvc_smt_oracle_with simp_tac =
    mk_CVC_fun "CVC_SMT_Oracle"
      (fn goal =>
        let
          val (goal, _) = SolverSpec.simplify simp_tac goal
          val (_, strings) = cvc_translation (SmtLib.solver_query true) false goal
        in
          (arrays_exp strings, strings)
        end)
      (* Some options were added due to:
         https://github.com/cvc5/cvc5/issues/10293 *)
      (fn arrays_exp =>
        " --quiet --macros-quant --macros-quant-mode=all " ^
        "--fp-exp --sets-exp " ^ arrays_exp_option arrays_exp ^
        "--lang smt ")
      (Lib.K is_sat_file)

  val CVC_SMT_Oracle =
    SmtLib.with_native_int_bv cvc_smt_oracle_with SmtLib.CVC_SIMP_TAC

  fun proof_pre goal =
    let
      val original_goal = goal
      (* CVC_SIMP_TAC removes these transfer assumptions before translation,
         but CPC's symbolic cardinality rules need them during reconstruction.
         They remain assumptions of the original goal, so retain them only as
         replay context. *)
      val finite_hyps = List.mapPartial (fn hyp =>
        if Lib.can pred_setSyntax.dest_finite hyp then SOME hyp else NONE)
        (Lib.fst original_goal)
      val (goal, validation) = SolverSpec.simplify (SmtLib.CVC_SIMP_TAC true) goal
      val (translation, strings) =
        cvc_translation (SmtLib.solver_query true) true goal
      val goal = SmtLib.sent_goal translation goal
      val goal = (List.map Thm.concl
                    (#range_facts translation @ #residual_facts translation) @
                  Lib.fst goal, Lib.snd goal)
    in
      (((goal, validation, finite_hyps),
        (translation, arrays_exp strings)), strings)
    end

  (* CPC replay calls Metis and Grobner internally.  Their default interactive
     output is useful when those tools are invoked directly, but it makes a
     routine CVC_TAC proof unnecessarily noisy.  Keep all backend chatter
     suppressed inside the checked solver boundary. *)
  val grobner_quiet =
    SmtSharedFlag.new "Grobner.verbose" (Grobner.verbose, false)
  fun quiet_replay replay input =
    SmtSharedFlag.with_setting grobner_quiet
      (HOLFlags.with_flags [(metisTools.metis_trace, 0)] replay) input

  fun quiet f =
    HOLFlags.with_flags [(metisTools.metis_trace, 0)]
      (fn () =>
        SmtSharedFlag.with_setting SmtSharedFlag.quiet_messages
          (SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings f) ()) ()

  fun mk_CVC_CPC_fun name pre command_stem post goal =
    case configured_executable () of
      SOME file =>
        SolverSpec.make_solver_with_capture_command_using false NONE
          (SOME cpc_capture) pre
          (fn data => file ^ with_timeout_option (command_stem data)) post goal
    | NONE =>
      raise Feedback.mk_HOL_ERR "CVC" name error_msg

  fun checked_post proof_name command_stem parse replay
      (data as ((goal, validation, finite_hyps),
        (translation, _))) outfile =
    let
      (* Scan, dictionary setup and every parser outcome share one owner.
         Release the descriptor before replay, as on the established path. *)
      fun read_proof instream =
        let val result = is_sat_stream instream
        in case result of
            SolverSpec.UNSAT NONE =>
              let
                val dicts = quiet (fn () =>
                  SmtLib.parser_dicts_for_solver_translation "cvc5" translation)
                val _ = if Library.trace () > 1 then
                    Feedback.HOL_MESG "HolSmtLib: parsing CVC proof"
                  else ()
                val proof = quiet (fn () =>
                  (CPC_ProofParser.with_cpc_fp_private_source_terms
                      (Lib.snd goal :: finite_hyps @ Lib.fst goal)
                      (parse dicts)) instream)
                  handle Feedback.HOL_ERR holerr =>
                    raise_with_context proof_name "proof parse"
                      (command_stem data) holerr
              in (result, SOME proof) end
          | _ => (result, NONE)
        end
      val (result, proof) = SolverSpec.with_input_file outfile read_proof
    in
      case proof of
        SOME proof =>
        let
          val (As, g) = goal
          val _ = if Library.trace () > 1 then
              Feedback.HOL_MESG "HolSmtLib: checking CVC proof"
            else ()
          val replay_checked = fn () =>
            quiet_replay (replay translation) (finite_hyps @ As, g, proof)
          val trace_replay = CPC_ProofReplay.cpc_trace_on ()
          val thm =
            if trace_replay then replay_checked ()
            else quiet replay_checked
            handle Feedback.HOL_ERR holerr =>
              raise_with_context proof_name "proof replay"
                (command_stem data) holerr
          val thm = quiet (fn () =>
            let val replayed = SmtLib.discharge_generated_facts translation thm
                val theorem = validation [Thm.CCONTR g replayed]
                val _ = Library.check_oracle_tags "HolSmtLib" proof_name theorem
            in theorem end)
        in SolverSpec.UNSAT (SOME thm) end
      | NONE => result
    end

  (* CPC is the sole checked cvc5 proof format. *)
  val cpc_proof_cmd =
    " --quiet --produce-proofs --proof-format-mode=cpc " ^
    "--proof-granularity=dsl-rewrite --fp-exp --sets-exp --lang smt "

  fun cpc_command (_, (_, arrays_exp)) =
    cpc_proof_cmd ^ arrays_exp_option arrays_exp

  val CVC_SMT_CPC_Prover =
    mk_CVC_CPC_fun "CVC_SMT_CPC_Prover" proof_pre cpc_command
      (fn data => CPC_ProofParser.with_cpc_checked_post_scope
        (checked_post "CVC_SMT_CPC_Prover" cpc_command
          (fn dicts => CPC_ProofParser.parse_stream_with_version dicts
            (version_string ()))
          CPC_ProofReplay.check_proof_for_translation data))

  (* cvc5, SMT-LIB file format, checked proofs. *)
  val CVC_SMT_Prover = CVC_SMT_CPC_Prover

end
