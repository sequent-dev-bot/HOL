(* Test: --rebuild=cachekey skips script invocations when
   a theory target's inputs haven't changed (as measured by the
   recursive content hash recorded in a sibling .cachekey stamp file).
   --rebuild=mtime restores the traditional timestamp-based decision.

   The scripts under test are generated into a scratch directory at run
   time rather than kept under version control.  The test rewrites them
   as it goes (that is the whole point -- see the three baseScript
   versions below), so tracked copies get left modified in the working
   tree by every run, and an interrupted run leaves whichever version
   it had reached. *)

open testutils

val op++ = OS.Path.concat
val testRoot = OS.FileSys.getDir ()
val scratch = testRoot ++ "scratch"
val cacheDir = testRoot ++ ".cache-iso"
val Holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val holstate_args =
    if Systeml.ML_SYSNAME = "poly" then
      ["--holstate", Globals.HOLDIR ++ "bin" ++ "hol.state0"]
    else []

(* These scenarios exercise the cachekey-based rebuild decision, which
   is opt-in: pass --use-cache so the strategy actually fires.  A
   later --rebuild=mtime (scenario 5) still overrides as expected.

   --cache-dir keeps that store inside the test directory: the scenarios
   below assert on whether a .dat was rebuilt, so a hit in the shared
   user-level cache could satisfy a target we expected to see rebuilt. *)
val cache_args = ["--use-cache", "--cache-dir=" ^ cacheDir]

fun run_holmake_out args =
    let val tmp = OS.FileSys.tmpName ()
        val res = Systeml.systeml_out {outfile = tmp}
                                      ([Holmake] @ holstate_args @
                                       cache_args @ args)
    in
      OS.FileSys.remove tmp handle OS.SysErr _ => ();
      res
    end

fun write_file path contents =
    let val strm = TextIO.openOut path
    in TextIO.output(strm, contents); TextIO.closeOut strm end

val baseScript_v1 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n"

(* A byte-different version of baseScript.sml used only to simulate an
   edit that is never actually built. *)
val baseScript_stash =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \(* transient edit *)\n\
    \Theorem base_thm = TRUTH\n"

(* A real content change: adds a new theorem. *)
val baseScript_v2 =
    "Theory base[bare]\n\
    \Ancestors bool\n\
    \Theorem base_thm = TRUTH\n\
    \Theorem base_thm2 = TRUTH\n"

val childScript =
    "Theory child[bare]\n\
    \Ancestors base\n\
    \Theorem child_thm = base_thm\n"

(* --- helpers -------------------------------------------------------- *)

fun rm_rf path =
    let
      fun rm p =
          if (not (OS.FileSys.isLink p) andalso OS.FileSys.isDir p)
               handle OS.SysErr _ => false then
            (let val strm = OS.FileSys.openDir p
                 fun loop () =
                     case OS.FileSys.readDir strm of
                         NONE => OS.FileSys.closeDir strm
                       | SOME f => (rm (p ++ f); loop ())
             in loop () end;
             OS.FileSys.rmDir p handle OS.SysErr _ => ())
          else
            (OS.FileSys.remove p handle OS.SysErr _ => ())
    in rm path end

fun dat_path thy = thy ^ "Theory.dat"

fun mtime_of f =
    if HOLFileSys.access(f, [HOLFileSys.A_READ]) then
      SOME (HOLFileSys.modTime f)
    else NONE

(* On coarse filesystems, distinct events may share the same mtime.

   Sleep long enough that a subsequent file-write has a strictly
   greater mtime. *)
fun sleep_for_mtime () = OS.Process.sleep (Time.fromMilliseconds 1100)

(* The real FS path of a .hol/objs/-resident file. *)
fun fs_path_of holpath =
    case HFS_NameMunge.HOLtoFS holpath of
        SOME {fullfile, ...} => fullfile
      | NONE => holpath

fun stamp_path thy =
    let val datFS = fs_path_of (dat_path thy)
        val {base, ...} = OS.Path.splitBaseExt datFS
    in base ^ ".cachekey" end

fun read_file path =
    let val stream = TextIO.openIn path
    in TextIO.inputAll stream before TextIO.closeIn stream end

val read_stamp = read_file o stamp_path

fun timeToString (SOME t) = Time.toString t
  | timeToString NONE = "<missing>"

fun expect_same_mtime label f before_ =
    let val after_ = mtime_of f
    in
      case (before_, after_) of
          (SOME b, SOME a) =>
          if Time.compare (a, b) = EQUAL then OK()
          else die (label ^ ": " ^ f ^ " mtime changed " ^
                    Time.toString b ^ " -> " ^ Time.toString a)
        | _ => die (label ^ ": " ^ f ^ " missing (before=" ^
                    timeToString before_ ^ ", after=" ^ timeToString after_ ^
                    ")")
    end

fun expect_greater_mtime label f before_ =
    let val after_ = mtime_of f
    in
      case (before_, after_) of
          (SOME b, SOME a) =>
          if Time.compare (a, b) = GREATER then OK()
          else die (label ^ ": " ^ f ^ " mtime did not advance " ^
                    Time.toString b ^ " -> " ^ Time.toString a)
        | _ => die (label ^ ": " ^ f ^ " missing")
    end

(* --- setup: scratch directory, then a clean baseline build ---------- *)

(* Remove any leftovers first: a previous run that died part way through
   will have left both the scratch tree and the isolated cache behind.
   Keeping these under the test directory rather than in a system temp
   directory means Holmake's cleanAll reaches them (EXTRA_CLEANS) and
   that they share a filesystem with the products they are compared
   against, which matters to the mtime assertions below. *)
val _ = rm_rf scratch
val _ = rm_rf cacheDir
val _ = OS.FileSys.mkDir scratch
val _ = HOLFileSys.chDir scratch
val _ = write_file "baseScript.sml" baseScript_v1
val _ = write_file "childScript.sml" childScript

val _ = tprint "Setup: initial build of baseTheory+childTheory"
val _ =
    if OS.Process.isSuccess (run_holmake_out ["childTheory"]) andalso
       HOLFileSys.access (dat_path "base", [HOLFileSys.A_READ]) andalso
       HOLFileSys.access (dat_path "child", [HOLFileSys.A_READ]) then OK()
    else die "initial build failed"

val base_t0  = mtime_of (dat_path "base")
val child_t0 = mtime_of (dat_path "child")

val _ = tprint "Setup: cachekey stamps exist for base and child"
val _ =
    if OS.FileSys.access(stamp_path "base", [OS.FileSys.A_READ]) andalso
       OS.FileSys.access(stamp_path "child", [OS.FileSys.A_READ]) then OK()
    else die ("Expected stamps: " ^ stamp_path "base" ^ ", " ^
              stamp_path "child")

(* --- Scenario 1: Holmake twice, no changes -------------------------- *)
(* This is a basic sanity check that Holmake is idempotent when nothing
   has changed.  It doesn't discriminate cachekey from mtime logic --
   both would say "up-to-date" here, because the script's mtime hasn't
   advanced.  Scenarios 2 and 3 are the real tests of the cachekey
   short-circuit. *)

val _ = tprint "Second Holmake with no changes: baseTheory.dat mtime preserved"
val _ = sleep_for_mtime ()
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "Holmake-twice" (dat_path "base") base_t0

val _ = tprint "Second Holmake with no changes: childTheory.dat mtime preserved"
val _ = expect_same_mtime "Holmake-twice" (dat_path "child") child_t0

(* --- Scenario 2: touch-only (no byte change) ------------------------ *)

val _ = tprint "Touch baseScript.sml (no byte change): baseTheory.dat \
                \mtime preserved"
val _ = sleep_for_mtime ()
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "touch" (dat_path "base") base_t0

val _ = tprint "Touch baseScript.sml: childTheory.dat mtime preserved \
                \(no cascade)"
val _ = expect_same_mtime "touch" (dat_path "child") child_t0

(* --- Scenario 3: edit-without-building then revert ------------------ *)

val _ = tprint "Edit-and-revert without intermediate build: baseTheory.dat \
                \mtime preserved"
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_stash
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_v1
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_same_mtime "edit-revert" (dat_path "base") base_t0

val _ = tprint "Edit-and-revert: childTheory.dat mtime preserved"
val _ = expect_same_mtime "edit-revert" (dat_path "child") child_t0

(* --- Scenario 4: real content change (negative control) ------------- *)

val _ = tprint "Adding a theorem to baseScript.sml: baseTheory.dat rebuilt"
val _ = sleep_for_mtime ()
val _ = write_file "baseScript.sml" baseScript_v2
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["childTheory"])
val _ = expect_greater_mtime "real-change" (dat_path "base") base_t0

val _ = tprint "Adding a theorem: childTheory.dat cascade-rebuilt"
val _ = expect_greater_mtime "real-change" (dat_path "child") child_t0

(* Record the post-change mtime as a new baseline for scenario 5. *)
val base_t2 = mtime_of (dat_path "base")

(* --- Scenario 5: --rebuild=mtime escape hatch ----------------------- *)
(* A touch under the cachekey strategy does not advance .dat mtime
   (tested above).  Under --rebuild=mtime it should. *)

val _ = tprint "--rebuild=mtime: touch baseScript.sml does advance \
                \baseTheory.dat mtime"
val _ = sleep_for_mtime ()
val _ = OS.FileSys.setTime ("baseScript.sml", NONE)
val _ = ignore (run_holmake_out ["--rebuild=mtime", "childTheory"])
val _ = expect_greater_mtime "rebuild=mtime" (dat_path "base") base_t2

(* --- Scenario 6: missing target forces rebuild (safety check) ------- *)
(* Even with the stamp present and inputs unchanged, deleting the .dat
   should force a rebuild; we mustn't skip based on stamp alone. *)

val _ = tprint "Deleting baseTheory.dat forces a rebuild despite valid stamp"
val _ = HOLFileSys.remove (dat_path "base")
val _ = ignore (run_holmake_out ["childTheory"])
val _ =
    if HOLFileSys.access (dat_path "base", [HOLFileSys.A_READ]) then OK()
    else die "baseTheory.dat was not rebuilt"

val _ =
    if Systeml.ML_SYSNAME <> "poly" then ()
    else let
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      val bare = Globals.HOLDIR ++ "bin" ++ "hol.state0"
      val min = Globals.HOLDIR ++ "bin" ++ "hol.state.min"
      fun has_key heap =
          OS.FileSys.access (heap ^ ".heapkey", [OS.FileSys.A_READ]) andalso
          OS.Process.isSuccess (run_holmake_out
            ["--holstate", heap, "--no-cache", "--cachekey", "baseTheory"])
      val _ = tprint "Minimum and bare startup heaps publish usable keys"
      val _ = if List.all has_key [min, bare] then OK()
              else die "Missing a usable key for a standard startup heap"
      fun make_heap name =
          OS.Process.isSuccess (Systeml.systeml
            [hol, "--gcthreads=1", "buildheap", "-b", bare,
             "--extra=" ^ name, "-o", name])
      fun build options =
          OS.Process.isSuccess (run_holmake_out (options @ ["baseTheory"]))
      val _ = tprint "Changing only the runner's heap invalidates its stamp"
      val _ = if make_heap "first" andalso make_heap "second" then ()
              else die "Could not build the two startup heaps"
      val _ = if build ["POLY_CLINE_OPTIONS=-bfirst"] then ()
              else die "Could not build with the first startup heap"
      val first_stamp = read_stamp "base"
      val _ = if build ["POLY_CLINE_OPTIONS=--hols second"] then ()
              else die "Could not build with the second startup heap"
      val _ = if read_stamp "base" <> first_stamp then OK()
              else die "The theory kept the first startup heap's stamp"
      val _ = tprint "cleanAll removes only the selected heap's metadata"
      val unrelated = "an ordinary file named with the heapkey extension\n"
      val _ = write_file "Holmakefile" "EXTRA_CLEANS = first ordinary\n"
      val _ = write_file "ordinary.heapkey" unrelated
      val _ = if make_heap "ordinary" andalso
                 read_file "ordinary.heapkey" = unrelated
              then () else die "Building a heap replaced an unrelated file"
      fun exists path = OS.FileSys.access (path, [])
    in
      if exists "first.heapkey" andalso
         OS.Process.isSuccess (run_holmake_out ["cleanAll"]) andalso
         not (List.exists exists ["first", "first.heapkey", "ordinary"]) andalso
         List.all exists ["second", "second.heapkey"] andalso
         read_file "ordinary.heapkey" = unrelated
      then OK() else die "cleanAll removed the wrong heap files"
    end

val _ = let
  val poly = Systeml.ML_SYSNAME = "poly"
  val _ = tprint "Theory stamps distinguish proof modes"
  val _ = write_file "modeScript.sml"
    "Theory mode[bare]\n\
    \Ancestors bool\n\
    \val result = Tactical.store_thm\n\
    \  (\"result\", boolSyntax.T, Tactic.ACCEPT_TAC boolTheory.TRUTH)\n\
    \val _ = let val s = TextIO.openAppend \"mode-runs\"\n\
    \        in TextIO.output (s, \"run\\n\"); TextIO.closeOut s end\n"
  val reader_rule = "readMode.exe: readMode.uo\n\t$(HOLMOSMLC) -o $@ $<\n"
  val asymmetric_hmf = reader_rule ^ "modeTheory.sml: mode-input.txt\n"
  val mode_hmf = if poly then reader_rule else asymmetric_hmf
  val _ = if poly then () else write_file "mode-input.txt" "initial\n"
  val _ = write_file "Holmakefile" mode_hmf
  val _ = write_file "readMode.sml"
    "val tags = #1 (Tag.dest_tag (Thm.tag modeTheory.result))\n\
    \val _ = print (Bool.toString\n\
    \  (List.exists (fn t => t = \"fast_proof\") tags) ^ \"\\n\")\n"
  fun build args fast =
    let
      val _ = if OS.Process.isSuccess
                    (run_holmake_out (args @ ["modeTheory.uo"])) then ()
              else die "Could not build modeTheory"
      val _ = if OS.Process.isSuccess (run_holmake_out
                    ["--no-cache", "--rebuild=mtime", "readMode.exe"]) then ()
              else die "Could not build mode reader"
      val status = Systeml.systeml_out {outfile = "mode-tags"}
                     ["./readMode.exe"]
      val _ = if OS.Process.isSuccess status andalso
                    read_file "mode-tags" = Bool.toString fast ^ "\n" then ()
              else die "wrong proof mode"
    in
      read_stamp "mode"
    end
  val local_args = if poly then [] else ["--no-cache", "--rebuild=cachekey"]
  fun cached args = build (local_args @ args)
  val normal = cached [] false
  val fast = cached ["--fast"] true
  val noqof = cached ["--noqof"] false
  val expected_runs = Position.fromInt (if poly then 12 else 20)
  val _ =
    if normal <> fast andalso normal <> noqof andalso fast <> noqof andalso
       cached ["--noqof", "--fast"] true = fast andalso cached [] false = normal
       andalso cached [] false = normal andalso
       OS.FileSys.fileSize "mode-runs" = expected_runs
    then OK()
    else die "unexpected script runs or proof mode stamps"
  val _ = tprint "Mtime mode preserves a timestamp-current theory"
  val _ = if build ["--no-cache", "--rebuild=mtime", "--fast"] false = normal
             andalso OS.FileSys.fileSize "mode-runs" = expected_runs then OK()
          else die "mtime strategy changed proof mode"
  val _ = tprint "Quiet cachekey queries print only the key"
  val _ = write_file "Holmakefile"
    (mode_hmf ^ "$(info message from Holmakefile)\n")
  val status = Systeml.systeml_out {outfile = "mode-key"}
      ([Holmake] @ holstate_args @
       ["--fast", "-q", "--no-cache", "--cachekey", "modeTheory"])
  val _ = if OS.Process.isSuccess status andalso read_file "mode-key" = fast
          then OK() else die "expected only the fast proof mode key"
  val _ = tprint "Theory outputs with unequal prerequisites share a key"
  val _ = write_file "Holmakefile" asymmetric_hmf
  fun check jobs =
    let
      val args = ["--no-cache", "-j" ^ Int.toString jobs]
      val start = OS.FileSys.fileSize "mode-runs"
      fun edit n = write_file "mode-input.txt" (Int.toString n ^ "\n")
      fun build target count =
        let
          val built = run_holmake_out (args @ ["--rebuild=cachekey", target])
          val queried = Systeml.systeml_out {outfile = "mode-key"}
              ([Holmake] @ holstate_args @ args @ ["--cachekey", "modeTheory"])
          val stamp = read_stamp "mode"
          val _ = if OS.Process.isSuccess built andalso
                     OS.Process.isSuccess queried andalso
                     read_file "mode-key" = stamp andalso
                     OS.FileSys.fileSize "mode-runs" =
                     start + Position.fromInt (4 * count) then ()
                  else die "Theory key, stamp or script runs disagreed"
        in
          stamp
        end
      val _ = edit (2 * jobs)
      val first = build "modeTheory.uo" 1
      val unchanged = build "modeTheory.sml" 1
      val _ = edit (2 * jobs + 1)
      val changed = build "modeTheory.uo" 2
      val final = build "modeTheory.sig" 2
    in
      if first = unchanged andalso changed = final andalso first <> changed
      then () else die "Unexpected stamp after prerequisite edit"
    end
in
  List.app check (if poly then [1, 2] else [1]);
  OK()
end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "Script groups respect prerequisites of every output"
      fun check jobs =
          let
            val dir = scratch ++ ("group-j" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            val _ = HOLFileSys.chDir dir
            val dat_rule = "baseTheory.dat: zzzLib.uo\n"
            fun write_module marker = write_file "zzzLib.sml"
                ("val out = TextIO.openAppend \"load-order\"\n" ^
                 "val _ = TextIO.output (out, \"" ^ marker ^ "\\n\")\n" ^
                 "val _ = TextIO.closeOut out\n")
            fun build opts expected =
                if OS.Process.isSuccess (run_holmake_out
                     (opts @ ["--no-cache", "-j" ^ Int.toString jobs,
                              "baseTheory.sml"])) andalso
                   read_file "load-order" = expected then ()
                else die "Unexpected script or module execution"
            val _ = write_file "Holmakefile" dat_rule
            val _ = write_module "module"
            val _ = write_file "baseScript.sml"
                (baseScript_v1 ^
                 "val out = TextIO.openAppend \"load-order\"\n" ^
                 "val _ = TextIO.output (out, \"script\\n\")\n" ^
                 "val _ = TextIO.closeOut out\n")
            val first = "module\nscript\n"
            val _ = build ["--rebuild=cachekey"] first
            val _ = write_file "Holmakefile"
                ("baseTheory.sml: baseTheory.dat\n" ^ dat_rule)
            val mtime = ["--rebuild=mtime"]
            val _ = build mtime first
            val _ = sleep_for_mtime ()
            val _ = write_module "edited"
            val expected = first ^ "edited\nscript\n"
            val _ = build mtime expected
          in
            build mtime expected
          end
    in
      List.app check [1, 2];
      OK()
    end

val _ = let
  val _ = tprint "Local file inputs keep their script-relative names"
  val project = scratch ++ "local-inputs"
  val _ = OS.FileSys.mkDir project
  val _ = write_file (project ++ "holproject.toml")
      "name = \"LOCAL_INPUTS\"\nholmake = false\n"
  fun prepare dir other content =
      let val path = project ++ dir
          val subdir = path ++ "theories"
          val _ = OS.FileSys.mkDir path
          val _ = OS.FileSys.mkDir subdir
          val _ = List.app (fn d => write_file (d ++ "baseScript.sml")
                                                baseScript_v1) [path,subdir]
          val _ = write_file (path ++ "Holmakefile")
              ("baseTheory.sml: parameters.txt ../" ^ other ^
               "/parameters.txt\n")
          val _ = write_file (subdir ++ "Holmakefile")
              "baseTheory.sml: ../../a/parameters.txt ../../b/parameters.txt\n"
      in write_file (path ++ "parameters.txt") content end
  val _ = prepare "a" "b" "F\n"
  val _ = prepare "b" "a" "T\n"
  fun key dir =
      let
        val _ = HOLFileSys.chDir (project ++ dir)
        val status = Systeml.systeml_out {outfile = "key"}
            ([Holmake] @ holstate_args @ ["--no-cache", "--cachekey",
                                         "baseTheory"])
        val _ = if OS.Process.isSuccess status then ()
                else die "Could not query a local file input key"
      in read_file "key" end
in
  if key "a" <> key "b" andalso key "a/theories" <> key "b/theories" then OK()
  else die "Different local inputs had the same shared key"
end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "Generated theory dependencies make progress"
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      val fixtures = Globals.HOLDIR ++ "src" ++ "1" ++ "theory_tests"
      fun check jobs =
          let
            val dir = scratch ++ ("rescan-j" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            val _ = HOLFileSys.chDir dir
            val _ = List.app OS.FileSys.mkDir ["producer", "lib"]
            val _ = write_file "producer/holproject.toml"
                "name = \"RESCAN_PRODUCER\"\n\
                \[projects.lib]\npath = \"../lib\"\n"
            val _ = write_file "lib/holproject.toml"
                "name = \"RESCAN_LIB\"\n"
            val _ = write_file "producer/Holmakefile"
                "INCLUDES = ../lib\nGeneratedDep.sml: generated.stamp\n\
                \generated.stamp: template\n\
                \\tcp $< GeneratedDep.sml\n\ttouch $@\n"
            val _ = write_file "producer/template"
                "structure GeneratedDep = struct val x = 5 end\n"
            val _ = write_file "producer/addMLdep1Script.sml"
                               (read_file (fixtures ++ "addMLdep1Script.sml"))
            val _ = write_file "lib/MLdepLib.sml"
                "structure MLdepLib = struct\n\
                \  val _ = lateTheory.value\n\
                \  val x = 3\n\
                \end\n"
            val _ = write_file "lib/lateScript.sml"
                "Theory late[bare]\nAncestors bool\nTheorem value = TRUTH\n"
            val _ = write_file "lib/LaterLib.sml"
                "structure LaterLib = struct val x = 4 end\n"
            val _ = write_file "lib/Holmakefile"
                "LaterLib.uo: late-stamp\nlate-stamp:\n\ttouch late-stamp\n"
            val _ = write_file "producer/laterScript.sml"
                "Theory later[bare]\nAncestors addMLdep1\nLibs HolKernel\n\
                \val _ = add_ML_dependency \"LaterLib\"\n\
                \val _ = add_ML_dependency \"GeneratedDep\"\n\
                \Theorem value = addMLdep1Theory.thm\n"
            val _ = HOLFileSys.chDir "producer"
            val built = Systeml.systeml_out {outfile = "build.log"}
                ([Holmake] @ holstate_args @
                 ["--no-cache", "-j" ^ Int.toString jobs,
                  "laterTheory.uo"])
            val log = read_file "build.log"
            val _ =
                if List.all (fn mark => String.isSubstring mark log)
                            ["[1/3]", "[2/3]", "[3/3]"]
                then () else die ("Incorrect theory progress:\n" ^ log)
            val lines = String.tokens (fn c => c = #"\n") log
            fun after_stamp [] = []
              | after_stamp (line::rest) =
                if String.isPrefix "late-stamp " line then rest
                else after_stamp rest
            fun lib_report line =
                String.isPrefix "Finished $(RESCAN_LIB) [#theories: 1]" line
            val _ =
                if jobs = 1 orelse
                   (length (List.filter lib_report lines) = 1 andalso
                    List.exists lib_report (after_stamp lines))
                then () else die ("Incorrect library directory progress:\n" ^ log)
            val _ = write_file "read.sml"
                "val _ = load \"laterTheory\";\n\
                \val _ = if MLdepLib.x = 3 andalso LaterLib.x = 4 andalso\n\
                \           GeneratedDep.x = 5\n\
                \        then () else raise Fail \"bad value\"\n"
          in
            if OS.Process.isSuccess built andalso
               OS.Process.isSuccess (Systeml.systeml_out {outfile = "loaded"}
                ([hol, "run"] @ holstate_args @ ["read.sml"]))
            then () else die "Generated theory dependency is not loadable"
          end
    in
      List.app check [1, 2];
      OK()
    end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "Rescans recognise effective local source rules"
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      val fixtures = Globals.HOLDIR ++ "src" ++ "1" ++ "theory_tests"
      val script = read_file (fixtures ++ "addMLdep1Script.sml")
      val library = "structure MLdepLib = struct val x = 3 end\n"
      val cases =
          [("empty", "MLdepLib.sml: $(GEN)\n"),
           ("recipe", "MLdepLib.sml: template\n\tcp $< $@\n"),
           ("alias", ""),
           ("prerequisites",
            "MLdepLib.sml: stamp\nstamp: template\n\
            \\tcp $< MLdepLib.sml\n\ttouch $@\n")]
      fun check jobs (name, rule) =
          let
            val dir = scratch ++ ("source-" ^ name ^ "-" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            fun build restored =
                let
                  val work = dir ++ (if restored then "restore" else "seed")
                  val _ = OS.FileSys.mkDir work
                  val _ = HOLFileSys.chDir work
                  val _ = OS.FileSys.mkDir "lib"
                  val inc = if name = "alias" then
                              (if OS.Process.isSuccess
                                    (Systeml.systeml ["ln", "-s", "lib",
                                                      "alias"])
                               then "alias"
                               else (die "Could not create include alias";
                                     "alias"))
                            else "lib"
                  val _ = write_file "Holmakefile"
                                     ("INCLUDES = " ^ inc ^ "\n" ^ rule)
                  val _ = write_file "addMLdep1Script.sml" script
                  val _ = if name = "empty" orelse name = "alias"
                          then write_file "lib/MLdepLib.sml" library
                          else write_file "template" library
                  val _ = write_file "read.sml"
                      "val _ = load \"addMLdep1Theory\";\n\
                      \val _ = if MLdepLib.x = 3 then ()\n\
                      \        else raise Fail \"Unexpected library value\"\n"
                  val hm = [Holmake] @ holstate_args @
                      ["--use-cache", "--cache-dir=" ^ (dir ++ "cache"),
                       "--rebuild=cachekey", "-d", "-j" ^ Int.toString jobs,
                       "addMLdep1Theory.uo"]
                  fun check_load () =
                      let
                        val built = Systeml.systeml_out
                             {outfile = "build.log"} hm
                        val _ = if OS.Process.isSuccess built then ()
                                else die (read_file "build.log")
                      in
                        if OS.Process.isSuccess (Systeml.systeml_out
                            {outfile = "loaded"}
                            ([hol, "run"] @ holstate_args @ ["read.sml"]))
                        then () else die (read_file "loaded")
                      end
                  val _ = check_load ()
                  val log = read_file "build.log"
                  val _ = if not restored orelse
                             String.isSubstring "Cache hit" log orelse
                             String.isSubstring " CACHED" log then ()
                          else die ("Expected shared cache restore:\n" ^ log)
                in
                  check_load ()
                end
          in
            List.app build [false, true]
          end
    in
      List.app (fn jobs => List.app (check jobs) cases) [1, 2];
      OK()
    end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "Compiled units follow a changed library resolution"
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      fun check strategy jobs =
          let
            val dir = scratch ++
                ("resolution-" ^ strategy ^ "-j" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            val _ = HOLFileSys.chDir dir
            val _ = List.app OS.FileSys.mkDir ["src", "lib"]
            val _ = if OS.Process.isSuccess
                         (Systeml.systeml ["ln", "-s", "src", "alias"])
                    then () else die "Could not create source alias"
            fun build args =
                if OS.Process.isSuccess (run_holmake_out
                     (["--no-cache", "--rebuild=" ^ strategy,
                       "-j" ^ Int.toString jobs] @ args))
                then () else die "Could not build library resolution fixture"
            val _ = write_file "Holmakefile" "INCLUDES = alias\n"
            val _ = write_file "src/Holmakefile"
                "INCLUDES = ../lib\nMLdepLib.sml: template\n\tcp $< $@\n"
            val _ = write_file "src/template"
                "structure MLdepLib = struct val x = 3 end\n"
            val _ = write_file "lib/MLdepLib.sml"
                "structure MLdepLib = struct val x = 7 end\n"
            val _ = write_file "src/Uses.sml"
                "structure Uses = struct val x = MLdepLib.x end\n"
            val _ = write_file "src/addMLdep1Script.sml"
                "Theory addMLdep1[bare]\nLibs HolKernel Parse boolLib\n\
                \val _ = add_ML_dependency \"MLdepLib\"\n\
                \Theorem value = TRUTH\n"
            val _ = write_file "src/staticScript.sml"
                "Theory static[bare]\nAncestors bool\nLibs MLdepLib\n\
                \Theorem value = Thm.REFL (if MLdepLib.x = 3 then\n\
                \                         boolSyntax.F else boolSyntax.T)\n"
            val _ = write_file "probeScript.sml"
                "Theory probe[bare]\nAncestors bool\nTheorem value = TRUTH\n"
            fun load_value expected (module, expr) =
                let
                  val _ = HOLFileSys.chDir "src"
                  val _ = write_file "read.sml"
                      ("val _ = load \"" ^ module ^ "\";\n" ^
                       "val _ = if " ^ expr ^ " = " ^ Int.toString expected ^
                       " then () else raise Fail \"Unexpected value\"\n")
                  val status = Systeml.systeml_out {outfile = "loaded"}
                      ([hol, "run"] @ holstate_args @ ["read.sml"])
                  val _ = if OS.Process.isSuccess status then ()
                          else die (read_file "loaded")
                in HOLFileSys.chDir dir end
            val checks = [("Uses", "Uses.x"),
                          ("addMLdep1Theory", "MLdepLib.x"),
                          ("staticTheory",
                           "(if Term.aconv (boolSyntax.lhs\
                           \ (Thm.concl staticTheory.value)) boolSyntax.F\
                           \ then 3 else 7)")]
            val targets = map (fn (m, _) => m ^ ".uo") checks
            val _ = build ["lib/MLdepLib.uo"]
            val _ = build targets
            val _ = List.app (load_value 3) checks
            val _ = List.app HOLFileSys.remove
                ["src/MLdepLib.sml", "src/MLdepLib.ui", "src/MLdepLib.uo"]
            (* The old record can be as new as the refreshed depfile. *)
            val _ = List.app (fn target =>
                HOLFileSys.setTime
                  ("src/" ^ target,
                   SOME (Time.+ (Time.now(), Time.fromSeconds 60)))) targets
            val _ = write_file "src/Holmakefile"
                "INCLUDES = ../lib\nMLdepLib.sml: $(GEN)\n"
            val _ = build ["--cachekey", "probeTheory"]
            val _ = build targets
          in
            List.app (load_value 7) checks
          end
    in
      List.app (fn strategy => List.app (check strategy) [1, 2])
               ["mtime", "cachekey"];
      OK()
    end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "A theory loaded by fastbuild changes the script key"
      val hol = Globals.HOLDIR ++ "bin" ++ "hol"
      fun check jobs =
          let
            val dir = scratch ++ ("fast-config-j" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            val _ = HOLFileSys.chDir dir
            val _ = write_file "Holmakefile"
                "Generated.sml: *emitScript.sml\n\
                \emitTheory.dat: parentTheory.uo\n"
            val _ = write_file "emitScript.sml"
                "Theory emit[bare]\nAncestors bool\n\
                \val out = TextIO.openOut \"Generated.sml\"\n\
                \val _ = TextIO.output (out,\n\
                \  \"structure Generated = struct val ready = () end\\n\")\n\
                \val _ = TextIO.closeOut out\n"
            val _ = write_file "fastbuild.sml"
                "val _ = Generated.ready\n\
                \val _ = Globals.goal_line := Bool.toString (Term.aconv\n\
                \  (boolSyntax.lhs (Thm.concl configTheory.value)) boolSyntax.T)\n"
            val _ = write_file "baseScript.sml"
                (baseScript_v1 ^
                 "val term = if !Globals.goal_line = \"true\" then boolSyntax.T\n" ^
                 "           else boolSyntax.F\n" ^
                 "val _ = Theory.save_thm (\"observed\", Thm.REFL term)\n")
            val _ = write_file "read.sml"
                "val _ = load \"baseTheory\";\n\
                \val value = boolSyntax.lhs (Thm.concl baseTheory.observed)\n\
                \val _ = print (Parse.term_to_string value ^ \"\\n\")\n"
            fun build args =
                if OS.Process.isSuccess (run_holmake_out
                     (["--no-cache", "--rebuild=cachekey", "-j" ^
                       Int.toString jobs] @ args))
                then () else die "Could not build fast startup fixture"
            fun read_expected expected =
                if OS.Process.isSuccess (Systeml.systeml_out {outfile = "loaded"}
                     ([hol, "run"] @ holstate_args @ ["read.sml"])) andalso
                   String.isSuffix (expected ^ "\n") (read_file "loaded")
                then () else die "Loaded theory did not match the startup value"
            fun write_theory thy value =
                write_file (thy ^ "Script.sml")
                    ("Theory " ^ thy ^ "[bare]\nAncestors bool\n" ^
                     "Theorem value = Thm.REFL boolSyntax." ^ value ^ "\n")
            val _ = write_theory "parent" "F"
            fun check_value value parent_value =
                let
                  val _ = write_theory "config" value
                  val _ = build ["fastbuild.uo"]
                  val _ = OS.FileSys.remove "Generated.sml"
                  val _ = write_theory "parent" parent_value
                  val _ = build ["--fast", "Generated.uo"]
                  fun verify () =
                      (build ["--fast", "baseTheory.uo"]; read_expected value)
                  val _ = verify ()
                  val before_repeat = read_stamp "base"
                  val _ = verify ()
                  val after_repeat = read_stamp "base"
                  val _ = if before_repeat = after_repeat then ()
                          else die "Unchanged startup stamp changed"
                in
                  after_repeat
                end
            val before_key = check_value "F" "T"
            val after_key = check_value "T" "F"
            val _ = if before_key <> after_key then ()
                    else die "Startup theory data did not change the key"
            val _ = OS.FileSys.mkDir "rescan"
            val _ = HOLFileSys.chDir "rescan"
            val _ = write_theory "a" "F"
            val _ = write_file "fastbuild.sml" "val _ = aTheory.value\n"
            val _ = build ["fastbuild.uo"]
            val _ = write_file "aScript.sml"
                "Theory a[bare]\nAncestors bool\nLibs HolKernel\n\
                \val _ = add_ML_dependency \"ALib\"\n\
                \Theorem value = TRUTH\n"
            val _ = write_file "ALib.sml"
                "structure ALib = struct val x = lateTheory.value end\n"
            val _ = write_theory "late" "T"
            val _ = build ["--fast", "aTheory.uo"]
            val _ = write_file "read.sml" "val _ = load \"aTheory\";\n"
          in
            if OS.Process.isSuccess (Systeml.systeml_out {outfile = "loaded"}
                 ([hol, "run"] @ holstate_args @ ["read.sml"]))
            then () else die (read_file "loaded")
          end
    in
      List.app check [1, 2];
      OK()
    end

val _ = if Systeml.ML_SYSNAME <> "poly" then () else
    let
      val _ = tprint "Live mtime rechecks settle complete command groups"
      fun check jobs =
          let
            val dir = scratch ++ ("live-j" ^ Int.toString jobs)
            val _ = OS.FileSys.mkDir dir
            val _ = HOLFileSys.chDir dir
            fun build args =
                let
                  val cmd = "COLUMNS=120 " ^ Holmake ^
                            String.concatWith " "
                              (""::holstate_args @
                               ["--no-cache", "--rebuild=mtime",
                                "-j" ^ Int.toString jobs] @ args) ^
                            " < /dev/null > build.log 2>&1"
                in
                  if OS.Process.isSuccess (OS.Process.system cmd) then
                    read_file "build.log"
                  else (die (read_file "build.log"); "")
                end
            val _ = write_file "Holmakefile"
                "out: libs\n\techo one > $@\n\techo two >> $@\n\
                \libs: Lib.uo\n"
            val _ = write_file "Lib.sml"
                "structure Lib = struct val n = 1 end\n"
            val _ = build ["out"]
            val _ = write_file "Lib.sml"
                "structure Lib = struct val n = 2 end\n"
            val _ = HOLFileSys.setTime ("Lib.uo", SOME Time.zeroTime)
            val _ = build ["out"]
            val _ = if read_file "out" = "one\ntwo\n" then ()
                    else die "Skipped first recipe line but ran the second"
            val _ = HOLFileSys.setTime ("Lib.uo", SOME Time.zeroTime)
            val _ = OS.FileSys.mkDir "foreign"
            val _ = HOLFileSys.chDir "foreign"
            val _ = write_file "Holmakefile"
                "INCLUDES = ..\nout: ../libs\n\ttouch $@\n"
            val _ = build ["--no_prereqs", "out"]
            val _ = if OS.FileSys.access ("out", []) then ()
                    else die "Foreign aggregate could not finish"
            val _ = HOLFileSys.chDir dir
            val _ = write_file "Holmakefile"
                "bTheory.sml: data.sml\ndata.sml: template\n\
                \\tcmp -s template $@ || cp template $@\n"
            val _ = write_file "template" "structure Data = struct end\n"
            val _ = write_file "bScript.sml"
                "Theory b[bare]\nAncestors bool\n\
                \Theorem value = TRUTH\n"
            val _ = write_file "cScript.sml"
                "Theory c[bare]\nAncestors b\n\
                \Theorem value = bTheory.value\n"
            val _ = write_file "dScript.sml"
                "Theory d[bare]\nAncestors c\n\
                \Theorem value = cTheory.value\n"
            val _ = build ["dTheory.uo"]
            val future = Time.+ (Time.now(), Time.fromSeconds 60)
            val _ = List.app (fn f => HOLFileSys.setTime (f, SOME future))
                             ["template", "dScript.sml"]
            val log = build ["dTheory.uo"]
          in
            if List.all (fn mark => String.isSubstring mark log)
                         ["[1/3]", "[2/3]", "[3/3]"] then ()
            else die ("Incorrect live-skip progress:\n" ^ log)
          end
    in
      List.app check [1, 2];
      OK()
    end

val _ = if Systeml.ML_SYSNAME <> "mosml" then () else
    let
      val _ = tprint "Moscow ML stamps inputs as of script dispatch"
      val dir = scratch ++ "mosml-input"
      val _ = OS.FileSys.mkDir dir
      val _ = HOLFileSys.chDir dir
      val _ = write_file "Holmakefile"
          "probeTheory.sml: parameters.txt\nread.exe: read.uo\n\
          \\t$(HOLMOSMLC) -o $@ $<\n"
      val _ = write_file "parameters.txt" "F\n"
      val _ = write_file "probeScript.sml"
          "Theory probe[bare]\nAncestors bool\n\
          \val input = TextIO.openIn \"parameters.txt\"\n\
          \val line = TextIO.inputLine input before TextIO.closeIn input\n\
          \val out = TextIO.openOut \"parameters.txt\"\n\
          \val _ = TextIO.output (out, \"T\\n\") before TextIO.closeOut out\n\
          \Theorem observed = Thm.REFL (if line = SOME \"T\\n\" then\n\
          \                             boolSyntax.T else boolSyntax.F)\n"
      val _ = write_file "read.sml"
          "val _ = if Term.aconv (boolSyntax.lhs\n\
          \                (Thm.concl probeTheory.observed)) boolSyntax.T\n\
          \        then () else raise Fail \"Stale parameter value\"\n"
      fun build args =
          if OS.Process.isSuccess (Systeml.systeml_out {outfile = "output"}
                ([Holmake, "--no-cache", "--rebuild=cachekey"] @ args))
          then () else die (read_file "output")
      val _ = build ["--cachekey", "probeTheory"]
      val first = read_file "output"
      val _ = build ["probeTheory.uo"]
      val _ = if read_stamp "probe" = first then ()
              else die "Stamp describes a file edited during the script"
      val _ = build ["--cachekey", "probeTheory"]
      val second = read_file "output"
      val _ = if first <> second then ()
              else die "Changed parameter did not change the key"
      val _ = build ["read.exe"]
      val _ = if OS.Process.isSuccess (Systeml.systeml ["./read.exe"]) andalso
                 read_stamp "probe" = second then ()
              else die "Theory was not rebuilt after the parameter changed"
    in OK() end

val _ = HOLFileSys.chDir testRoot
val _ = rm_rf scratch
val _ = rm_rf cacheDir
