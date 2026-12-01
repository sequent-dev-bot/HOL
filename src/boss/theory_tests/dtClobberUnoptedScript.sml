Theory dtClobberUnopted
Ancestors
  dtBase
Libs
  dtClobberLib dtCheck

(* without [hermetic] the script gets what the library left *)
val _ = dtCheck.simp_stuck “dtBase$dt_f 0”
val _ = dtCheck.eval_stuck “dtBase$dt_f 3”
