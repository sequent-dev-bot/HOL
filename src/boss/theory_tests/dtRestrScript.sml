Theory dtRestr
Ancestors
  dtBase
Libs
  dtRestrLib dtCheck

(* the constants that a script's first evaluation leaves alone are still
   evaluated by the declared libraries' updates *)
val _ = dtCheck.gives "RESTR_EVAL_CONV" (computeLib.RESTR_EVAL_CONV [“dt_f”])
                      “(1n + 1, dt_f 1)” “(2n, dt_f 1)”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”

(* also when the caller sets computeLib.stoppers itself; the setting stays
   even while an update restricts its own evaluation, since evaluations on
   other threads use it too *)
val () = computeLib.set_compset_from_modules
           (DeclaredTables.visible_modules ["dtBase"] ["dtRestrLib"])
val _ = dtCheck.gives "EVAL_CONV with stoppers set"
          (Lib.with_flag (computeLib.stoppers, SOME (same_const “dt_f”))
                         computeLib.EVAL_CONV)
          “(1n + 1, dt_f 1)” “(2n, dt_f 1)”
val _ = dtCheck.holds "building the compset changed computeLib.stoppers"
                      (case !dtRestrLib.seen of
                           SOME stops => stops “dt_f”
                         | NONE => false)
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
