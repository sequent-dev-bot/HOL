Theory dtOwnSet
Ancestors
  dtBase
Libs
  dtOwnSetLib dtCheck

(* rules added to a compset that dtOwnSetLib's update gave, in the script's
   declared tables or in the session's, don't reach the library's own, and
   rules added to that one don't reach the script *)
fun add_late () = computeLib.add_funs [dtBaseTheory.dt_f_SUC]
val () = add_late ()
val () = computeLib.upd_compset (fn _ => dtOwnSetLib.own)
val () = add_late ()
val _ = computeLib.add_thms [dtBaseTheory.dt_f_SUC] dtOwnSetLib.own
val () = DeclaredTables.set_from_declarations ["dtBase"]
                                              ["dtOwnSetLib", "dtCheck"]
val _ = dtCheck.eval_gives “dt_f y” “y + 1”
