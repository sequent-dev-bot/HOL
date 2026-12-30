signature SmtLawMatch =
sig
  (* Index checked laws by the head of their conclusions. *)
  val index : Thm.thm list -> Thm.thm Net.net

  (* Prove the exact target using a net from index and the supplied
     premise theorems. *)
  val prove : Thm.thm Net.net -> Thm.thm list -> Term.term -> Thm.thm

  val string_laws : Thm.thm list -> Term.term -> Thm.thm
  val string_implication : Term.term -> Thm.thm
end
