(* Copyright (c) 2026 The HOL4 contributors. *)

signature CPC_CoreLaw =
sig
  val theorems : CPC_Proof.law -> Thm.thm list

  val prove : CPC_Proof.law ->
    {premises : Thm.thm list, args : Term.term list,
     stated : Term.term option} -> Thm.thm

  (* Replay can infer a conclusion before reading the printed one. *)
  val prove_lazy : CPC_Proof.law ->
    {premises : Thm.thm list, args : Term.term list,
     stated : unit -> Term.term option,
     congruence : unit -> Thm.thm, distinct_value : Term.term -> Thm.thm,
     premise_sources : unit -> CPC_Proof.term_provenance list,
     record_result : CPC_Proof.located_term -> unit} -> Thm.thm
end
