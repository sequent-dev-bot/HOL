open testutils

infix ++
val op++ = OS.Path.concat
val holmake = Globals.HOLDIR ++ "bin" ++ "Holmake"
val hol = Globals.HOLDIR ++ "bin" ++ "hol"

fun run cmd =
    if OS.Process.isSuccess (Systeml.systeml cmd) then ()
    else die ("Command failed: " ^ String.concatWith " " cmd)

fun hm dir args =
    run ([holmake, "--nolmbc", "--no-cache", "--no_overlay",
          "--poly_not_hol", "-C", dir] @ args)

fun check jobs =
    let
      fun build () =
          (hm "consumer" [jobs, "Consumer.uo"];
           Holmake_tools.pushdir "consumer" run
             [hol, "run", "--poly", "check.ML"])
    in
      tprint ("Build via symlinked INCLUDES with " ^ jobs);
      hm "library" ["cleanAll"];
      hm "consumer" ["cleanAll"];
      build ();
      build ();
      hm "library" ["clean"];
      build ();
      OK ()
    end

val _ = OS.FileSys.remove "alias" handle OS.SysErr _ => ()
val _ = Posix.FileSys.symlink {old = "library", new = "alias"}
val _ = OS.Process.atExit (fn () => OS.FileSys.remove "alias")
val _ = List.app check ["-j1", "-j2"]

fun write path contents =
    let val out = TextIO.openOut path
    in TextIO.output (out, contents); TextIO.closeOut out end

fun check_project root (project_name, bundle) =
    let
      val project = root ++ project_name
      val app = project ++ "app"
      val library = root ++ "library"
      val _ = List.app OS.FileSys.mkDir [project, app]
      val _ = write (project ++ "holproject.toml")
                    "external_includes = [\"../vendor\"]\n"
      val _ = run ["cp", "consumer" ++ "Consumer.sml",
                   "consumer" ++ "check.ML", app]
      val _ = if bundle then
                write (app ++ "Holmakefile")
                      "Bundle: ../../library/SymlinkIncludeLib.uo\n"
              else ()
      fun check jobs =
          (tprint ("Project include in " ^ project_name ^ " with " ^ jobs);
           hm library ["cleanAll"];
           hm app ["cleanAll"];
           hm project [jobs, "app/Consumer.uo"];
           if OS.FileSys.access (library ++ "ready", []) then ()
           else die "Library recipe did not run its first command";
           Holmake_tools.pushdir app run [hol, "run", "--poly", "check.ML"];
           OK ())
    in
      List.app check ["-j1", "-j2"]
    end

val root = OS.FileSys.tmpName ()
val _ = OS.FileSys.remove root handle OS.SysErr _ => ()
val library = root ++ "library"
val _ = List.app OS.FileSys.mkDir [root, library]
val _ = OS.Process.atExit
          (fn () => ignore (Systeml.systeml ["rm", "-r", root]))
val _ = run ["cp", "library" ++ "SymlinkIncludeLib.sml", library]
val _ = write (library ++ "Holmakefile")
              "SymlinkIncludeLib.uo: SymlinkIncludeLib.sml\n\
              \\t@touch ready\n\
              \\t$(HOLMOSMLC) --no_overlay -c $<\n\
              \EXTRA_CLEANS = ready\n"
val _ = Posix.FileSys.symlink {old = "library", new = root ++ "vendor"}

(* Project roots are scanned in path order. *)
val _ = List.app (check_project root) [("p", false), ("z-project", true)]
