structure dtRestrLib =
struct
open HolKernel boolLib

(* a context to restore while the next updates evaluate, as another thread
   may do *)
val restored : Context.t option ref = ref NONE
(* computeLib.stoppers as they were inside the last update's evaluation *)
val seen : (term -> bool) option ref = ref NONE

(* Its compset update adds dtSide's dt_g only if EVAL reduces dtBase's dt_f
   and RESTR_EVAL_CONV and CBVn_CONV can still be told not to *)
fun evaluates () =
    let
      val (tm, value) = dest_eq (concl dtBaseTheory.dt_f_0)
      fun gives c r = aconv (rhs (concl (Conv.QCONV c tm))) r
      fun look _ = (seen := !computeLib.stoppers; raise Conv.UNCHANGED)
      val looking =
          computeLib.add_conv (rator tm, 1, look) (computeLib.new_compset [])
    in
      gives computeLib.EVAL_CONV value andalso
      gives (computeLib.RESTR_EVAL_CONV [rator tm]) tm andalso
      gives (computeLib.CBVn_CONV 1 looking) tm
    end

fun update cs =
    let
      val now = Context.snapshot ()
      val () = Option.app Context.restore (!restored)
      val ok = evaluates ()
      val () = if isSome (!restored) then Context.restore now else ()
    in
      if ok then computeLib.add_thms [dtSideTheory.dt_g_def] cs else cs
    end
val () = computeLib.upd_compset update
end
