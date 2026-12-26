Theory dtOwn
Ancestors
  dtBase
Libs
  dtCountLib dtCheck

Definition dt_k_def:
  dt_k x = dt_f x * 2
End

(* a theorem that the compset can't take is refused when it is exported *)
val _ = (save_thm ("dt_bad[compute]", ASSUME “∀f:num->num. f 0 = 1”);
         raise Fail "bad [compute] theorem accepted")
        handle HOL_ERR _ => ()

(* the compset is built at the first EVAL, not by the header or a Definition,
   and the script's own rules join those its header declares *)
val _ = dtCheck.holds "compset built before the first EVAL"
                      (!dtCountLib.runs = 1)
val _ = dtCheck.eval_gives “dt_k 3” “8n”
val _ = dtCheck.holds "compset not built by the first EVAL"
                      (!dtCountLib.runs = 2)
