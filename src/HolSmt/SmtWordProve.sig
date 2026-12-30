(* Copyright (c) 2026 The HOL4 contributors. *)

(* Checked proofs of bit-vector goals and shared word replay budgets. *)

signature SmtWordProve =
sig

  (* Whether bit-blasting reads the operator, so that the equality of two of
     its applications follows from that of their arguments. *)
  val decides : Term.term -> bool

  (* some subterm has a word type *)
  val has_word_atom : Term.term -> bool

  (* a HOL_ERR unless [has_word_atom] holds *)
  val require_bv_family : string -> Term.term -> unit

  (* Runs a word method under the size and time limits of the current
     budgeted rung; without limits in an unbudgeted one. *)
  val bv_resource_prove_after_admission_using :
    (int -> Term.term -> int) -> string ->
    (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  val bv_resource_prove_after_admission :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm
  (* Shared-source variant counts distinct nodes within the same envelope. *)
  val bv_dag_resource_prove_after_admission :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* [require_bv_family], then [bv_resource_prove_after_admission] *)
  val bv_resource_prove :
    string -> (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* [expose_conditionals prove t] is a theorem of [t] from [prove] applied
     to a goal in which BBLAST can read every conditional: those in the
     applications it takes as atoms are lifted out, and word conditionals
     are then named.  It grows linearly in independent conditionals. *)
  val expose_conditionals : (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* Admit the actual input to a native tree conversion. *)
  val require_native_tree : string -> Term.term -> unit

  (* Share repeated word and Boolean subterms in tree-based
     decision methods. *)
  val prove_with_shared_names :
    (Term.term -> Thm.thm) -> Term.term -> Thm.thm

  (* Normalize a word ring equation over its non-ring operands. *)
  val ring_prove : Term.term -> Thm.thm

  (* Share division decisions with the certificate's contextual prover. *)
  val with_divider_context : SmtWordDivider.cache -> SmtWordGraph.context ->
                             ('a -> 'b) -> 'a -> 'b

  (* An unsigned conversion of a word to Int and its checked expansion. *)
  val dest_unsigned_int : Term.term -> Term.term
  val unsigned_bit_sum_conv : Conv.conv

  (* Normalize word and integer operators across a conversion boundary. *)
  val prove_conversion_rewrite : Term.term -> Thm.thm

  (* Word rewrite laws and arithmetic normalization, followed by checked
     bit-blasting with the shared word abstractions. *)
  val prove : Term.term -> Thm.thm

  (* The full prover after rewriting has already been tried on this target. *)
  val prove_after_rewrite : Term.term -> Thm.thm

end
