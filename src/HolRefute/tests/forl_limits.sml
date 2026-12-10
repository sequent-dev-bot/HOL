(* Isolated processes let the transcript regressions override the launcher. *)
val _ = Thm.setCT "scratch"
open HolKernel Parse boolLib bossLib Refute_Forl
(* holdep records the theory the [cnf_paths] goal names. *)
local open itreeTauTheory in end
val mode = Option.getOpt (OS.Process.getEnv "FORL_LIMIT_CASE", "cnf")
(* Only the real solver's run reads the solver setting; a test launcher
   ignores the problem it is given. *)
val solver =
  if mode = "cnf" orelse mode = "tmpfiles" then
    #2 (Refute_ForlSat.sat_solver_spec (Time.fromSeconds 60) "MiniSat")
  else ["MiniSat"]
val problem : problem =
  {comment = "file limit regression",
   settings = [("solver", String.concatWith ", " (map Lib.quote solver)),
               ("symmetry_breaking", "0")],
   univ_card = 500, tuple_assigns = [],
   bounds = [([((2, 0), "")], [TupleSet [],
     TupleProduct (TupleAtomSeq (500, 0), TupleAtomSeq (500, 0))])],
   int_bounds = [], expr_assigns = [],
   formula = Function ((2, 0), Univ, Univ)}
(* The batch is a solver session, drained here:
   the results in the order they arrived, then how the solver ended. *)
fun session_for seconds limit problems =
  submit {debug = false, overlord = false,
          deadline = Time.now () + Time.fromSeconds seconds,
          max_threads = 1, max_file_size = limit, max_solutions = 1,
          problems = problems}
fun collect (session : session) =
  let
    fun loop events =
      case #next session () of
          Ended ended => (rev events, ended)
        | event => loop (event :: events)
  in loop [] end
fun solve_for seconds limit problems =
  let val session = session_for seconds limit problems
  in
    Portable.finally (fn () => ignore (#close session ()))
      (fn () => collect session) ()
  end
fun solve limit problems = solve_for 60 limit problems
fun check name condition =
  if condition then print (name ^ ": PASS\n") else raise Fail name
val pidfile = Option.getOpt (OS.Process.getEnv "FORL_PIDFILE", "")
fun alive () =
  let
    val stream = TextIO.openIn pidfile
    val pid = TextIO.inputLine stream
    val _ = TextIO.closeIn stream
  in
    OS.Process.isSuccess (OS.Process.system
      ("kill -0 " ^ String.translate
         (fn #"\n" => "" | c => String.str c) (Option.getOpt (pid, "0")) ^
       " 2>/dev/null"))
  end
(* A killed process may linger a moment until its parent or init reaps
   it. *)
fun gone tries =
  not (alive ()) orelse
  (tries > 0 andalso (OS.Process.sleep (Time.fromMilliseconds 100);
                      gone (tries - 1)))

val _ =
  if mode = "cnf" then
    let
      val limit = #max_file_size (#mf Refute_Core.default_config)
      (* Kodkodi 1.5.7 writes 24,862,426 bytes for this function relation.
         The model pins that the external solver actually ran. *)
      val accepted = case solve limit [problem] of
          ([Sat (_, [((2, 0), rows)])],
           {ending = Finished, message = "", ...}) => length rows = 500
        | _ => false
      val low = #max_file_size (#mf
        (Refute_Core.upd_max_file_size 16 Refute_Core.default_config))
      (* Same problem, same session: a cached success must not hide the
         smaller file limit. Kodkodi reports the write error with exit 0. *)
      val refused = case solve low [problem] of
          ([], {ending = Finished, message, ...}) =>
            String.isSubstring "File too large" message
        | ([], {ending = Failed message, ...}) =>
            String.isSubstring "File too large" message
        | _ => false
    in
      check "CNF above 16 MiB reaches external MiniSat" accepted;
      check "lower file limit is enforced after cached success" refused
    end
  else if mode = "cnf_paths" then
    let
      open Refute
      (* A codatatype's scopes each have a sound and a liberal problem that
         differ, and one batch holds both. *)
      val config = default_config |> upd_search (Only [ModelFinder])
        |> upd_quiet true |> upd_sequential true
        |> upd_sat_solver "CryptoMiniSat" |> upd_timeout 10.0
      val _ = refute config
        ``!t : (num, bool, num) itreeTau$itree. t <> itreeTau$Tau t``
      val stream =
        TextIO.openIn (Option.valOf (OS.Process.getEnv "FORL_BATCHFILE"))
      val batch = Portable.finally (fn () => TextIO.closeIn stream)
        TextIO.inputAll stream
      val lines = String.tokens (fn c => c = #"\n") batch
      fun count prefix = length (List.filter (String.isPrefix prefix) lines)
      val paths = List.filter (String.isSuffix ".cnf")
        (String.tokens (fn c => c = #"\"") batch)
    in
      check "each problem of a mixed batch has its own CNF path"
        (count "// sound" > 0 andalso count "// unsound" > 0 andalso
         length paths = count "// sound" + count "// unsound" andalso
         length (Lib.mk_set paths) = length paths)
    end
  else if mode = "inherited" then
    check "inherited hard limit returns a solver error"
      (case solve 256 [problem] of
           ([], {ending = Failed message, ...}) =>
             String.isSubstring "ulimit" message
         | _ => false)
  else if mode = "stream" orelse mode = "stubborn" then
    (* The first problem's result arrives while the solver still runs, and
       cancelling stops the solver, and a descendant of it that ignores
       TERM, without waiting out a grace: the fastest of three cancels, so
       that load slows one only, ends within half a second. *)
    let
      fun cancel_one () =
        let
          val session = session_for 60 256 [problem, problem]
          val first = #next session ()
          val running = alive ()
          val start = Time.now ()
          val _ = #cancel session ()
          val took = Time.toReal (Time.now () - start)
          val leftover = #close session ()
        in
          check "a finished problem is delivered while the solver still runs"
            (first = Unsat 0 andalso running);
          check "cancel stops the solver" (gone 30 andalso leftover = 0);
          print ("cancel took " ^ Real.toString took ^ " s\n");
          took
        end
      val timings = List.tabulate (3, fn _ => cancel_one ())
    in
      check "cancel ends without waiting out the grace"
        (List.exists (fn elapsed => elapsed < 0.5) timings)
    end
  else if mode = "tmpfiles" then
    let
      val small_unsat : problem =
        {comment = "small unsat problem", settings = #settings problem,
         univ_card = 2, tuple_assigns = [],
         bounds = [([((2, 0), "")], [TupleSet [],
           TupleProduct (TupleAtomSeq (2, 0), TupleAtomSeq (2, 0))])],
         int_bounds = [], expr_assigns = [],
         formula = And (Function ((2, 0), Univ, Univ), No (Rel (2, 0)))}
      (* Eleven pigeons in ten holes keeps MiniSat busy for minutes. *)
      val holes = AtomSeq (10, 11)
      val pigeonhole : problem =
        {comment = "pigeonhole", settings = #settings problem,
         univ_card = 21, tuple_assigns = [],
         bounds = [([((2, 0), "")], [TupleSet [],
           TupleProduct (TupleAtomSeq (11, 0), TupleAtomSeq (10, 11))])],
         int_bounds = [], expr_assigns = [],
         formula = And (Function ((2, 0), AtomSeq (11, 0), holes),
           All ([DeclOne ((1, 0), holes)],
                Lone (Join (Rel (2, 0), Var (1, 0)))))}
      val roots = "\"$TMPDIR\" \"$FORL_JAVA_TMPDIR\""
      fun shell command = OS.Process.isSuccess (OS.Process.system command)
      (* A MiniSat process runs on a CNF file under the roots. *)
      fun solving tries =
        shell ("for f in $(find " ^ roots ^ " -name '*cnf'); do " ^
               "ps -A -o comm= -o args= | awk -v f=\"$f\" " ^
               "'$1 == \"minisat\" && index($0, f) { found = 1 } " ^
               "END { exit !found }' && exit 0; done; exit 1") orelse
        (tries > 0 andalso (OS.Process.sleep (Time.fromMilliseconds 100);
                            solving (tries - 1)))
      fun empty () = shell ("test -z \"$(find " ^ roots ^ " -mindepth 1)\"")
      (* One solver thread: the pigeonhole problem starts once the small
         one's result is in. *)
      val session = session_for 120 256 [small_unsat, pigeonhole]
      val first = #next session ()
      val running = solving 600
      val _ = #cancel session ()
      val _ = #close session ()
    in
      check "MiniSat runs on the second problem's CNF"
        (first = Unsat 0 andalso running);
      check "a closed session leaves no file in either temporary directory"
        (empty ())
    end
  else if mode = "deadline" then
    let
      val (events, ended) = solve_for 4 256 [problem, problem]
    in
      check
        "everything finished before the deadline counts, then the batch is cut"
        (events = [Unsat 0] andalso #ending ended = Cut andalso
         #errors ended = [("before", 1)] andalso
         gone 30)
    end
  else if mode = "timer" then
    let val (events, ended) = solve 256 [problem, problem]
    in
      check "what the solver writes from its own timeout on is not counted"
        (events = [Unsat 0] andalso #ending ended = Cut andalso
         #errors ended = [("before", 1)])
    end
  else if mode = "timer_model" then
    let
      (* The second solve reaches the empty session only if the stopped
         batch was not cached. *)
      val requests = ref 0
      fun first_then_empty request =
        (requests := !requests + 1;
         if !requests = 1 then kodkodi_session request
         else static_session [Ended {ending = Finished, message = "",
                                     errors = []}])
      val (first, again) = with_backend first_then_empty (fn () =>
        let val first = solve 256 [problem, problem]
        in (first, solve 256 [problem, problem]) end)
    in
      check "a batch its own timer stopped after a model is not cached"
        (case first of
             ([Unsat 0, Sat (1, _)], {ending = Finished, errors = [], ...}) =>
               #1 again = []
           | _ => false)
    end
  else if mode = "errors" then
    let
      val (events, ended) = solve 256 [problem, problem, problem]
      (* Messages are quoted to 80 characters: their start and their end. *)
      val zeros = CharVector.tabulate (50, fn _ => #"0")
      fun long last =
        zeros ^ "..." ^ CharVector.tabulate (29, fn _ => #"0") ^ last
      val spawn = "SAT solver aborted: java.io.IOException: Cannot ru" ^
                  "...1, signal: 15, error: 0 (none)"
    in
      check "errors are counted by message and the batch ended by itself"
        (events = [Unsat 0] andalso #ending ended = Finished andalso
         #errors ended = [("boom", 2), ("other", 1),
                          ("standalone notice", 1), (spawn, 2),
                          ("java.lang.IllegalStateException: bad", 1),
                          (long "x", 1), (long "y", 1)])
    end
  else if mode = "malformed" then
    check "a result before an unreadable block is kept"
      (case solve 256 [problem, problem] of
           ([Unsat 0], {message, ...}) =>
             String.isSubstring "unknown outcome" message
         | _ => false)
  else if mode = "limit" then
    let
      val limitfile = valOf (OS.Process.getEnv "FORL_LIMITFILE")
      fun limit_of file =
        let val stream = TextIO.openIn file
            val text = TextIO.inputLine stream
            val _ = TextIO.closeIn stream
        in String.translate (fn #"\n" => "" | c => String.str c)
             (Option.getOpt (text, "")) end
      val _ = solve 77 [problem]
      val small = limit_of limitfile
      val _ = solve 256 [problem]
      val default = limit_of limitfile
    in
      check
        "the child's file-size limit is the option's value, in 512-byte blocks"
        (small = Int.toString (77 * 2048) andalso
         default = Int.toString (256 * 2048))
    end
  else if mode = "split" then
    check "a satisfiable block split across two reads is one model"
      (case solve 256 [problem, problem] of
           ([Unsat 0, Sat (1, [((2, 0), [[0, 0]])])],
            {ending = Finished, message = "", ...}) => true
         | _ => false)
  else
    let
      val expected = if mode = "stderr" then "stderr" else "output"
      val bounded = case solve 256 [problem, problem] of
          ([Unsat 0], {message, ...}) =>
            String.isSubstring ("Kodkodi " ^ expected ^ " was truncated")
              message andalso not (String.isSubstring "AFTER_LIMIT" message)
        | _ => false
    in
      check (mode ^ " keeps only complete outcomes within 16 MiB") bounded
    end
