(* Operational work admitted by one automation invocation.  A budget is
   passed explicitly to nested consumers; it is not a diagnostic meter. *)
signature searchBudget =
sig
  datatype kind = Candidate | Application | Normalization

  type limits =
    {candidates : int option,
     applications : int option,
     normalization : int option}

  type usage =
    {candidates : int,
     applications : int,
     normalization : int}

  type budget
  exception LimitReached of kind * usage

  val create : limits -> budget
  val unbounded : unit -> budget
  (* A child has its own limits and charges each unit to every ancestor
     as well; a unit is admitted only if no budget on the chain is
     exhausted. *)
  val child : budget -> limits -> budget
  val usage : budget -> usage
  val available : budget -> kind -> bool
  (* Charge before work starts.  A zero limit rejects its first unit.
     Raises LimitReached with the usage of the innermost exhausted budget,
     before any counter changes. *)
  val charge : budget -> kind -> unit
  (* Equivalent to consecutive charges with no intervening work. *)
  val charge_many : budget -> kind -> int -> unit
  (* Add an allocation to a finite limit; an unbounded dimension remains
     unbounded.  Usage is kept, so a suspended invocation can resume with
     its existing cursors. *)
  val extend : budget -> kind -> int -> unit

  (* One charge callback per kind; [free_charger] charges nothing. *)
  type charger =
    {candidate : unit -> unit,
     application : unit -> unit,
     normalization : unit -> unit}
  val free_charger : charger
  val charger : budget -> charger
end
