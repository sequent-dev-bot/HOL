Theory dtSaved
Ancestors
  dtBase
Libs
  dtCheck

(* an update can evaluate in a saved context whose compset still has rules
   waiting for its first read *)
Definition dt_late_def:
  dt_late (x:num) = x
End
val saved = Context.snapshot ()
val () = computeLib.put_compset (computeLib.copy computeLib.bool_compset)
fun evaluate cs =
    (TAC_PROOF (([], “dt_late 1 = 1”),
                fn g => fn _ => computeLib.EVAL_TAC g saved); cs)
val () = computeLib.upd_compset evaluate
