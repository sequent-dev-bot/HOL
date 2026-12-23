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
