structure HM_Progress :> HM_Progress =
struct

open HM_DepGraph

val empty_theories = Binaryset.empty node_compare
val needed = ref empty_theories
val completed = ref empty_theories

(* U+2193 DOWNWARDS ARROW in UTF-8 (3 bytes, 1 display column).
   Marks the count-down variant of the progress field so the reader
   sees "decreasing" rather than mistaking the number for a built
   count. *)
val down_arrow = "\226\134\147"

fun command_nodes g (nI : 'a nodeInfo) =
    find_nodes_by_command g (#dir nI, #command nI)

fun is_dat g n =
    case peeknode g n of
        SOME nI => is_theory_dat_node nI
      | NONE => false

fun init announce g =
    let
      (* A starred rule can need another output of the .dat's script. *)
      fun add (n, nI) ids =
          if is_theory_dat_node nI andalso
             List.exists (fn m => nodeStatus g m = Pending {needed=true})
                         (command_nodes g nI)
          then Binaryset.add (ids, n)
          else ids
      val planned = fold add g empty_theories
      val n = Binaryset.numItems planned
    in
      needed := planned;
      completed := empty_theories;
      if n > 0 then
        announce ("Building " ^ Int.toString n ^
                  " theory file" ^ (if n = 1 then "" else "s"))
      else ()
    end

fun note_pending g (nI : 'a nodeInfo) =
    case #command nI of
        BuiltInCmd (BIC_BuildScript _, _) =>
          needed := Binaryset.addList
            (!needed, List.filter (is_dat g) (command_nodes g nI))
      | _ => ()

fun note_completion g nodes =
    let
      val old = Binaryset.numItems (!completed)
      val _ = completed := Binaryset.addList (!completed,
                                            List.filter (is_dat g) nodes)
      val built = Binaryset.numItems (!completed)
      val total = Binaryset.numItems (!needed)
    in
      if built = old orelse total = 0 then NONE
      else if total <= 99 then
        SOME ("[" ^ Int.toString built ^ "/" ^ Int.toString total ^ "]")
      else SOME ("[" ^ down_arrow ^ Int.toString (total - built) ^ "]")
    end

end
