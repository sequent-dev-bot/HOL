structure dtCheck =
struct
open HolKernel boolLib

fun fail_with msg tm = raise Fail (msg ^ ": " ^ term_to_string tm)

fun result c tm = SOME (rhs (concl (c tm))) handle Conv.UNCHANGED => NONE

fun gives name c tm expected =
    case result c tm of
        SOME r => if aconv r expected then ()
                  else fail_with (name ^ " gave " ^ term_to_string r) tm
      | NONE => fail_with (name ^ " left unchanged") tm

fun stuck name c tm =
    case result c tm of
        SOME r => if aconv r tm then ()
                  else fail_with (name ^ " rewrote to " ^ term_to_string r) tm
      | NONE => ()

fun simp_gives tm = gives "simp" (simpLib.SIMP_CONV (BasicProvers.srw_ss()) [])
                          tm
fun simp_stuck tm = stuck "simp" (simpLib.SIMP_CONV (BasicProvers.srw_ss()) [])
                          tm
val eval_gives = gives "EVAL" computeLib.EVAL_CONV
val eval_stuck = stuck "EVAL" computeLib.EVAL_CONV
end
