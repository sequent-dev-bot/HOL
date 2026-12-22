(* Copyright (c) 2009-2012 Tjark Weber. All rights reserved. *)

(* Definition of SMT solvers *)

structure SolverSpec = struct

  (* Solver translation runs a sizeable amount of ordinary HOL machinery.
     Its messages and warnings are implementation details of the SMT
     backend, not diagnostics for a tactic user.  Keep this helper local to
     the solver boundary so the public HOL feedback settings are restored on
     both success and failure. *)
  fun quiet f x =
    HOLFlags.with_flags [(metisTools.metis_trace, 0)]
      (fn () =>
        SmtSharedFlag.with_setting SmtSharedFlag.quiet_messages
          (SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings f) x) ()

  datatype result = SAT of string option  (* model, should perhaps be a thm *)
                  | UNSAT of Thm.thm option  (* assumptions |- conclusion *)
                  | UNKNOWN of string option  (* reason for failure *)

  val timeout_milliseconds = ref 30000

  fun configured_timeout_milliseconds () =
    let
      val ms = !timeout_milliseconds
    in
      if ms <= 0 then
        raise Feedback.mk_HOL_ERR "SolverSpec"
          "configured_timeout_milliseconds"
          "solver timeout must be a positive number of milliseconds"
      else
        ms
    end

  fun wall_timeout_seconds () =
    (configured_timeout_milliseconds () + 999) div 1000 + 1

  (* SatProcess owns the process group. Keep timeout inside that group so
     cancellation/normal cleanup also collects solver descendants.
     The wall timeout is only a backstop: each solver is additionally asked to
     limit itself via its own command-line option.  `timeout` is GNU coreutils
     and is absent on macOS/BSD, where a coreutils install provides `gtimeout`
     instead.  Probe once, and run the solver unwrapped when neither is
     available rather than failing every query with "command not found". *)
  val wall_timeout_command : string option option ref = ref NONE

  (* Ordinary capture observers remain best-effort, but terminal exceptions
     must also survive cold command discovery before any solver is run. *)
  val terminal_capture_exception = dimacsTools.is_terminal

  fun get_nonempty_env name =
    case OS.Process.getEnv name of
      SOME file => if file = "" then NONE else SOME file
    | NONE => NONE

  (* true if 'name' can be found on the current PATH *)
  fun command_available name =
    OS.Process.isSuccess
      (SatProcess.system ("command -v " ^ name ^ " >/dev/null 2>&1"))
    handle exn =>
      if terminal_capture_exception exn then raise exn else false

  fun executable_on_path name path =
    let
      fun executable directory =
        let val file =
          if directory = "" then name else OS.Path.concat (directory,name)
        in
          OS.FileSys.access (file,[OS.FileSys.A_EXEC]) andalso
          Posix.FileSys.ST.isReg (Posix.FileSys.stat file)
        end
        handle OS.SysErr _ => false
    in List.exists executable (String.fields (fn c => c = #":") path) end

  (* The solver names are fixed shell words. A positive Unix filesystem
     probe avoids starting a shell; let the shell resolve every miss. *)
  fun solver_command_available name =
    (Systeml.isUnix andalso
      (case OS.Process.getEnv "PATH" of
           SOME path => executable_on_path name path
         | NONE => false)) orelse command_available name

  (* An empty HOL4 override disables the solver. An empty fallback
     variable still permits command discovery on PATH. *)
  fun configured_executable {override, fallback, command} () =
    case OS.Process.getEnv override of
      SOME "" => NONE
    | SOME file => SOME file
    | NONE =>
        case get_nonempty_env fallback of
          SOME file => SOME file
        | NONE => if solver_command_available command then SOME command
                  else NONE

  fun find_wall_timeout_command () =
    case !wall_timeout_command of
      SOME cached => cached
    | NONE =>
      let
        val found = List.find command_available ["timeout", "gtimeout"]
        val () =
          if Option.isSome found orelse Library.trace () < 1 then
            ()
          else
            Feedback.HOL_WARNING "SolverSpec" "find_wall_timeout_command"
              ("neither 'timeout' nor 'gtimeout' found on PATH; SMT solvers " ^
               "will run without a wall-clock timeout")
      in
        wall_timeout_command := SOME found; found
      end

  (* Cleanup may fail, but never replaces the protected action's exception. *)
  val complete_owned = dimacsTools.with_cleanup

  fun with_input_file path action =
    let val stream = TextIO.openIn path
    in complete_owned (fn () => TextIO.closeIn stream) action stream end

  fun with_output_file path action =
    let val stream = TextIO.openOut path
    in complete_owned (fn () => TextIO.closeOut stream) action stream end

  val copy_buffer_size = 65536

  fun copy_stream input output =
    let
      fun copy () =
        case TextIO.inputN (input, copy_buffer_size) of
          "" => ()
        | chunk => (TextIO.output (output, chunk); copy ())
    in copy () end

  fun copy_file_bounded_memory source target =
    with_input_file source (fn input =>
      with_output_file target (copy_stream input))

  fun remove_temp path = OS.FileSys.remove path handle SysErr _ => ()

  fun with_wall_timeout cmd =
    case find_wall_timeout_command () of
      SOME command =>
        command ^ " --foreground --kill-after=1 " ^
          Int.toString (wall_timeout_seconds ()) ^ " " ^ cmd
    | NONE => cmd

  fun probe_version executable flag parse =
    let
      val outfile = OS.FileSys.tmpName ()
      fun work () =
        (SatProcess.system (with_wall_timeout
           (executable ^ " " ^ flag ^ " > " ^ outfile));
         parse outfile)
    in complete_owned (fn () => remove_temp outfile) work () end

  fun hol_err_string holerr =
    Feedback.top_structure_of holerr ^ "." ^
    Feedback.top_function_of holerr ^ ": " ^
    Feedback.message_of holerr
    handle Feedback.HOL_ERR _ => Feedback.message_of holerr

  (* Both checked solvers replay a refutation of the preprocessed goal. *)
  fun finish_refutation name validation g refutation =
    quiet (fn () =>
      let
        val theorem = validation [Thm.CCONTR g refutation]
        val _ = Library.check_oracle_tags "HolSmtLib" name theorem
      in UNSAT (SOME theorem) end) ()

  fun validate_goal (assumptions, goal) theorem =
    let
      val ERR = Feedback.mk_HOL_ERR "SolverSpec" "make_solver"
      val allowed = HOLset.fromList Term.compare assumptions
    in
      if not (HOLset.isSubset (Thm.hypset theorem, allowed)) then
        raise ERR "solver proof theorem contains additional hyp(s)"
      else if not (Term.aconv (Thm.concl theorem) goal) then
        raise ERR "solver proof theorem conclusion does not match goal"
      else ()
    end

  (* Capture observes the input before invocation and the output before
     parsing. Checked replay validates its own preprocessed goal. *)
  fun invoke {capture, validate}
      (pre : Abbrev.goal -> 'a * string list)
      (command_stem : 'a -> string)
      (post : 'a -> string -> result) : Abbrev.goal -> result =
  fn goal =>
  let
    val (x, inputs) = quiet pre goal
    val cmd_stem = command_stem x
    val infile = FileSys.tmpName ()
    val outfile = FileSys.tmpName () handle primary =>
      (ignore (Exn.capture remove_temp infile);raise primary)
    fun observe stage source =
      Option.app (fn record => record cmd_stem infile stage source) capture
      handle _ => ()
    fun work () = let
      val _ = with_output_file infile (fn stream =>
        List.app (fn fragment => TextIO.output (stream, fragment)) inputs)
      val _ = observe "input" infile
      val cmd = with_wall_timeout (cmd_stem ^ infile ^ " > " ^ outfile)
      val _ = if Library.trace() > 1 then
                Feedback.HOL_MESG ("HolSmtLib: calling external command '" ^
                                   cmd ^ "'")
              else ()
      val _ = SatProcess.system cmd
      val _ = observe "output" outfile
      val result = post x outfile
      (* if the SMT solver returned a theorem 'thm', then this should be of the
         form "A' |- g" with A' \subseteq A, where (A, g) is the input goal *)
      val _ =
        case result of
          UNSAT (SOME thm) =>
            Option.app (fn check => check goal thm) validate
        | _ => ()
      val _ =
          if Library.trace() > 1 then
            Feedback.HOL_MESG(
              "HolSmtLib: solver reports negated term to be '" ^
              (case result of
                   SAT NONE => "satisfiable' (no model given)"
                 | SAT (SOME _) => "satisfiable' (model given)"
                 | UNSAT NONE => "unsatisfiable' (no proof given)"
                 | UNSAT (SOME thm) =>
                   if Library.trace() > 2 then
                     "unsatisfiable' (theorem: " ^Hol_pp.thm_to_string thm ^ ")"
                   else
                     "unsatisfiable' (proof checked)"
                 | UNKNOWN NONE => "unknown' (no reason given)"
                 | UNKNOWN (SOME _) => "unknown' (reason given)"))
          else ()
    in
      result
    end
    fun finish () =
      if Library.trace () < 4 then
        complete_owned (fn () => remove_temp outfile) remove_temp infile
      else ()
  in
    complete_owned finish work ()
  end

  fun make_solver pre cmd_stem post =
    invoke {capture = NONE, validate = SOME validate_goal}
      pre (Lib.K cmd_stem) post

  (* simplifies the goal to eliminate (some) terms that are not supported by
     the respective SMT solver; simp_tac must produce at most one subgoal *)
  fun simplify simp_tac goal =
  let
    val context = SmtSharedFlag.with_setting SmtSharedFlag.quiet_warnings
      Context.snapshot ()
    val (new_goal, validation) = case simp_tac goal context of
        ([], validation) =>
        (* apply the SMT solver anyway, but to the trivial goal ``T`` *)
        (([], boolSyntax.T), fn _ => validation [])
      | ([new_goal], validation) =>
        (new_goal, validation)
      | _ =>
        raise Feedback.mk_HOL_ERR "SolverSpec" "simplify"
          "simplification produced more than one subgoal"
  in
    if Library.trace() > 2 then
      let
        fun goal_to_string (asl, g) =
          "[" ^ String.concatWith ", " (List.map Hol_pp.term_to_string asl) ^
            "] |- " ^ Hol_pp.term_to_string g
      in
        Feedback.HOL_MESG
          ("HolSmtLib: simplified goal is " ^ goal_to_string new_goal)
      end
    else ();
    (new_goal, validation)
  end


end
