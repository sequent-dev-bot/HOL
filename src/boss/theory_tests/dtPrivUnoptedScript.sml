Theory dtPrivUnopted
Ancestors
  dtBase
Libs
  dtPrivLib dtCheck

(* without [hermetic], what the process loaded is what the script gets *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
