structure dtSealLib =
struct
(* As it loads, seals the compset *)
val () = computeLib.upd_compset computeLib.seal
end
