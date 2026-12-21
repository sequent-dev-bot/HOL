structure HM_Progress :> HM_Progress =
struct

val total = ref 0
val completed = ref (Binaryset.empty HM_DepGraph.node_compare)

(* U+2193 DOWNWARDS ARROW in UTF-8 (3 bytes, 1 display column).
   Marks the count-down variant of the progress field so the reader
   sees "decreasing" rather than mistaking the number for a built
   count. *)
val down_arrow = "\226\134\147"

fun init announce n =
    (total := n;
     completed := Binaryset.empty HM_DepGraph.node_compare;
     if n > 0 then
       announce ("Building " ^ Int.toString n ^
                 " theory file" ^ (if n = 1 then "" else "s"))
     else ())

fun note_completion g nodes =
    let
      fun is_theory n =
          case HM_DepGraph.peeknode g n of
              SOME nI => HM_DepGraph.is_theory_dat_node nI
            | NONE => false
      val old = Binaryset.numItems (!completed)
      val _ = completed := Binaryset.addList (!completed,
                                            List.filter is_theory nodes)
      val built = Binaryset.numItems (!completed)
    in
      if built = old orelse !total = 0 then NONE
      else if !total <= 99 then
        SOME ("[" ^ Int.toString built ^ "/" ^ Int.toString (!total) ^ "]")
      else SOME ("[" ^ down_arrow ^ Int.toString (!total - built) ^ "]")
    end

end
