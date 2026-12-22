(* Copyright (c) 2026 The HOL4 contributors. *)

signature SmtSeqProve =
sig

  (* Restore terminal admission exceptions only outside consumer fallback
     ladders. Nested scopes preserve the same original exception. *)
  val with_admission_errors : (unit -> 'a) -> 'a

  val has_seq_type : Term.term -> bool

  (* Checked normalization of closed solver operations to literal values. *)
  val ground_regex_replace_conv : Conv.conv
  (* A theorem of the closed query [assumptions /\ ~goal]. *)
  val ground_seq_regex_satisfiable :
    Term.term list * Term.term -> Thm.thm option
  val ground_last_indexof_conv : Conv.conv

  val seq_prove : Term.term -> Thm.thm
  val seq_prove_with_admission : (Term.term -> unit) -> Term.term -> Thm.thm
  (* seq_prove_with_admission on a term that has_seq_type holds of *)
  val typed_seq_prove_with_admission : (Term.term -> unit) ->
    Term.term -> Thm.thm
  val seq_contextual_prove_with_admission : (Term.term -> unit) ->
    Term.term list -> Term.term -> Thm.thm

  (* Required replay rungs. Budgeted runs retain their own old limits
     and return NONE on expiry. Unbudgeted retries use shared forms. *)
  val seq_rung : (Term.term -> unit) -> SmtResource.step_budget ->
    Term.term -> Thm.thm option
  val contextual_rung : (Term.term -> unit) -> SmtResource.step_budget ->
    Term.term list -> Term.term -> Thm.thm option

end
