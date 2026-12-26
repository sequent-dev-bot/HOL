Theory dtSetup
Ancestors
  dtBase
Libs
  dtCheck

(* a datatype's conversion can evaluate while it is set up, also before the
   script's first EVAL *)
fun setup _ _ = (EVAL “2 + 2n”; NO_CONV)
val _ = TypeBase.write
          [TypeBasePure.add_ssfrag_convs
             [{name = "dt_setup", key = SOME ([], “dt_f x”), trace = 2,
               conv = setup}]
             (valOf (TypeBase.fetch “:dtcol”))]
val _ = dtCheck.eval_gives “dt_f 1” “2n”
