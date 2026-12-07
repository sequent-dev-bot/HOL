(* Writes the parity report to the file HOLPARITYREPORT names.  The path
   comes from the environment because the Poly/ML wrapper Holmake writes
   for an executable does not pass its command-line arguments on. *)
val _ =
  case OS.Process.getEnv "HOLPARITYREPORT" of
      SOME path => parityLib.write path
    | NONE =>
        (TextIO.output
           (TextIO.stdErr,
            "genparity: set HOLPARITYREPORT to the report's path\n");
         OS.Process.exit OS.Process.failure)
