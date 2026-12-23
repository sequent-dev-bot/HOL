(* Copyright (c) 2026 The HOL4 contributors. *)
signature SmtLib_CollectionMarkers =
sig
  (* Classification is supplied by the existing theory registry. These
     roles describe argument positions, not operator names or proof rules. *)
  datatype role = Membership | UnaryObservation | Insert | Delete | Update
                | BinaryConstruction | UnaryConstruction | Inclusion
                | Literal | Equality of {seed : bool} | Other

  type operations =
    {special_children : Term.term -> Term.term list,
     dest_let : Term.term -> (Term.term * Term.term) list * Term.term,
     is_collection_type : Term.term -> bool,
     classify : Term.term * Term.term -> role}

  (* Set and Bag preserve different traversal policies. Set markers flow
     from let-local variables back to binding values. Bag markers also
     classify every application prefix with its own arguments and walk the
     head, as well as the flattened arguments. Without binding propagation
     this gives the markers, in order, of walking every prefix in full.
     Body and binding discovery fall back on HOL_ERR. *)
  val collect : operations ->
    {propagate_bindings : bool, visit_prefix : bool} ->
    Term.term -> Term.term list -> Term.term list

  (* Propagate seeds through the inventory and shared symbol positions. *)
  val close_indexed : operations -> (Term.term -> bool) ->
    Term.term list -> Term.term list list -> Term.term list ->
    Term.term list * (Term.term * int * Term.term) list
end
