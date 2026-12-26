Theory dtSeal
Ancestors
  dtBase
Libs
  dtCheck dtSealLib

(* a declared library's seal doesn't stop the script from adding rules for a
   constant that has some *)
Theorem dt_f_eq_SUC[compute] = dtBaseTheory.dt_f_SUC

val _ = dtCheck.eval_gives “dt_f y” “SUC y”
