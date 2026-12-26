open testutils

(* --retry-oos=<n>: a job that fails with Poly/ML's out-of-store message
   on stderr is handed back to the scheduler for up to n further
   attempts.  The recipes use ../oos.sh, which counts its invocations
   in .oos.count, so the tests can check how many attempts it took
   as well as the build's verdict.  All runs use -j2 because the retry
   needs the per-job log that only the parallel builder writes. *)

val op++ = OS.Path.concat
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"

val testdir = OS.FileSys.getDir()
val countfile = ".oos.count"

fun reset d files =
    List.app (fn f => OS.FileSys.remove (d ++ f) handle OS.SysErr _ => ())
             files

fun readfile p =
    let
      val strm = TextIO.openIn p
    in
      TextIO.inputAll strm before TextIO.closeIn strm
    end

fun attempts d =
    (case Int.fromString (readfile (d ++ countfile)) of
         SOME i => i
       | NONE => ~1)
    handle IO.Io _ => 0

(* Failing runs are expected here, and a failing Holmake prints its
   report; keep that out of the selftest's own output. *)
fun run_in dir args =
    let
      val tmp = OS.FileSys.tmpName()
      val cmd = String.concat
                  ["(cd ", dir, " && ", Holmake, " ",
                   String.concatWith " " args, ") > ", tmp, " 2>&1"]
      val r = Systeml.system_ps cmd
      val output = readfile tmp
      val _ = OS.FileSys.remove tmp handle OS.SysErr _ => ()
    in
      (r, output)
    end

fun check_run d {args, succeeds, tries, wants, file} =
    let
      val (result, output) = run_in d args
      val n = attempts d
      val contents_ok =
          case file of
              NONE => true
            | SOME (name, contents) =>
                (readfile (d ++ name) = contents handle IO.Io _ => false)
      val ok = OS.Process.isSuccess result = succeeds andalso n = tries andalso
               contents_ok andalso
               List.all (fn s => String.isSubstring s output) wants
    in
      if ok then ()
      else die ("FAILED: success=" ^
                Bool.toString (OS.Process.isSuccess result) ^
                " (wanted " ^ Bool.toString succeeds ^ "), attempts=" ^
                Int.toString n ^ " (wanted " ^ Int.toString tries ^
                "), contents match=" ^ Bool.toString contents_ok ^
                "\n--- output ---\n" ^ output ^ "---")
    end

fun check nm {dir, args, succeeds, tries, wants, file} =
    let
      val d = testdir ++ dir
      val files = countfile :: (case file of NONE => [] | SOME (f,_) => [f])
      val _ = tprint nm
      val _ = reset d files
      val _ = check_run d {args = args, succeeds = succeeds, tries = tries,
                           wants = wants, file = file}
      (* An ordinary up-to-date invocation must not re-run the recipe. *)
      val _ = if succeeds andalso Option.isSome file then
                check_run d {args = args, succeeds = true, tries = tries,
                             wants = [], file = file}
              else ()
      val _ = reset d files
    in
      OK()
    end

val _ = check "transient out-of-store failure is retried"
              {dir = "transient", args = ["-j2", "--retry-oos=2"],
               succeeds = true, tries = 3,
               wants = ["re-run after Poly/ML"], file = NONE}

val _ = check "no retry without the option"
              {dir = "transient", args = ["-j2"],
               succeeds = false, tries = 1, wants = [], file = NONE}

val _ = check "--retry-oos=0 is the same as not asking"
              {dir = "transient", args = ["-j2", "--retry-oos=0"],
               succeeds = false, tries = 1, wants = [], file = NONE}

val _ = check "retries are bounded by the count given"
              {dir = "persistent", args = ["-j2", "--retry-oos=2"],
               succeeds = false, tries = 3, wants = [], file = NONE}

val _ = check "a failure without the message is not retried"
              {dir = "otherfail", args = ["-j2", "--retry-oos=2"],
               succeeds = false, tries = 1, wants = [], file = NONE}

val _ = check "a later failed line restarts the recipe"
              {dir = "transient", args = ["-j2", "--retry-oos=1", "late-line"],
               succeeds = true, tries = 2, wants = [],
               file = SOME ("late-line", "first\npartial\ncomplete\n")}

val _ = check "two failing lines share one retry allowance"
              {dir = "transient",
               args = ["-j2", "--retry-oos=1", "two-failures"],
               succeeds = false, tries = 3, wants = [],
               file = SOME ("two-failures", "first\npartial\n")}

val _ = check "a partial file is rebuilt on retry"
              {dir = "transient", args = ["-j2", "--retry-oos=2", "one-line"],
               succeeds = true, tries = 3, wants = [],
               file = SOME ("one-line", "complete\n")}

val _ =
    let
      val d = testdir ++ "transient"
      val files = [countfile, "pair-a", "pair-b", "stage", "gate", "reader"]
      val _ = reset d files
      val out = TextIO.openOut (d ++ "pair-b")
      val _ = TextIO.closeOut out
      val _ = tprint "a reader waits for the shared generator to retry"
      val _ = check_run d
                {args = ["-j2", "--retry-oos=1", "pair-a", "reader"],
                 succeeds = true, tries = 2, wants = [],
                 file = SOME ("reader", "complete\n")}
    in
      reset d files;
      OK()
    end

val _ = check "a shared later command cannot restart the recipe"
              {dir = "transient",
               args = ["-j2", "--retry-oos=1", "shared-a"],
               succeeds = false, tries = 1,
               wants = ["Cannot safely retry"],
               file = SOME ("shared-a", "start\n")}
