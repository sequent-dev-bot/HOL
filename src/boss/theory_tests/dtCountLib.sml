structure dtCountLib =
struct
(* counts the runs of its compset update: one as it loads, and one each time
   a compset is built from the declarations of a script that lists it *)
val runs = ref 0
val () = computeLib.upd_compset (fn cs => (runs := !runs + 1; cs))
end
