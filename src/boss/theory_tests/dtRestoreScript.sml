Theory dtRestore
Ancestors
  dtBase
Libs
  dtRestrLib dtCheck

(* a context restored while the compset is built doesn't change what the
   declared libraries' updates evaluate with *)
val waiting = Context.snapshot ()
val () = computeLib.put_compset (computeLib.copy computeLib.bool_compset)
val () = dtRestrLib.restored := SOME (Context.snapshot ())
val () = Context.restore waiting
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
