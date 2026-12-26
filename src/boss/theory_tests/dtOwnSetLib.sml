structure dtOwnSetLib =
struct
(* As it loads, replaces the compset by one that it keeps *)
local open dtBaseTheory in end
val own = computeLib.copy (computeLib.the_compset ())
val () = computeLib.upd_compset (fn _ => own)
end
