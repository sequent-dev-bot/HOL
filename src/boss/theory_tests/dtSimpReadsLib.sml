structure dtSimpReadsLib =
struct
(* its simpset update depends on what is loaded *)
val () = BasicProvers.logged_update {thyname = "dtBase"}
           (fn ss => (BasicProvers.srw_ss (); ss))
end
