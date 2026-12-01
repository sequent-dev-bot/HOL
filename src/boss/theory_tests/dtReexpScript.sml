Theory dtReexp[hermetic]
Ancestors
  dtBase
Libs
  dtReexpLib dtCheck

(* dtReexpLib re-exports dtLeakLib *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
val _ = dtCheck.eval_gives “dtSide$dt_g 3” “6n”
