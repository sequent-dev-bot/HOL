Theory dtOrderLoaded[loaded_rules]
Ancestors
  dtBase
Libs
  dtLeakLib dtAltLib dtCheck

(* the header of dtOrder; dtLeakLib is loaded last *)
val _ = dtCheck.simp_gives “dtBase$dt_f y” “y + 1”
