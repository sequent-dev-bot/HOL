(* Copyright (c) 2026 The HOL4 contributors. *)

signature CPC_Concat =
sig
  type carrier =
    {string : bool, operator : Term.term,
     dest : Term.term -> Term.term * Term.term,
     mk : Term.term * Term.term -> Term.term,
     assoc : Thm.thm, empty : Term.term,
     nil_left : Thm.thm, nil_right : Thm.thm}

  val carrier : Type.hol_type -> carrier

  val outer_edge_decomposition : carrier -> bool -> Term.term -> Term.term ->
    {theorem : Thm.thm, other : Term.term}
end
