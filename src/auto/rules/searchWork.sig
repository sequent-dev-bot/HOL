(*
  Cumulative search-work meter shared by the automation engines.  It
  accumulates across the stages of an iteratively deepened or staged run,
  so a caller can bracket a whole tactic invocation.
*)
signature searchWork =
sig
  type work = {
    expansions : int,
    tableau_depth : int,
    tableau_branches : int,
    inferences : int,
    rule_applications : int
  }

  val zero : work
  (* Expansions, branches, inferences and rule applications summed;
     the deepest tableau bound is a level, not an amount, so it is not
     part of the sum. *)
  val total : work -> int
  val render : work -> string

  val read : unit -> work
  (* Returns the body's result and the work it alone did, and adds that
     work to the enclosing count, also when the body raises. *)
  val measure : (unit -> 'a) -> 'a * work

  val note_expansion : unit -> unit
  val note_tableau :
    {depth : int, branches : int, inferences : int} -> unit
  val note_rule_applications : int -> unit
end
