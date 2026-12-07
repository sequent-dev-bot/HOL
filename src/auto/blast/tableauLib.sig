signature tableauLib =
sig
  include Abbrev

  type proof = blastSearch.proof
  type branch = blastSearch.branch
  type try_result =
    {fullTrace : branch list list,
     result : proof option}

  (* Supplied implications become invocation-local unsafe destruction
     rules; other facts are added as assumptions.  A fact with schematic
     type variables is also a safe introduction rule, so a type exposed
     during tableau search can still use it. *)
  val BLAST_TAC : thm list -> tactic
  val BLAST_DEPTH_TAC : int -> thm list -> tactic
  (* Fixed-depth search with the given claset extended by the safe
     elimination rules the tableau engine needs to decompose a negated
     implication or a negated universal; a caller supplies only its own
     rules. *)
  val CS_BLAST_DEPTH_TAC : clasetLib.claset -> int -> tactic
  (* Fixed-depth search with an invocation-owned budget.  The successful
     result has completed kernel replay in the supplied context.  A
     yielded turn retains the fixed-depth tableau frontier and its
     reconstruction continuation.  The caller extends the same budget
     before resuming. *)
  val CS_BLAST_DEPTH_RESUMABLE :
    searchBudget.budget -> clasetLib.claset -> int ->
    goal -> Context.t ->
    (goal list * validation) blastSearch.budget_outcome

  val depth_limit : int ref

  (* Fixed-depth tableau search only, with no reconstruction.  The result
     holds the recorded proof and the branch states at every search step. *)
  val tryIt : int -> thm list -> goal -> try_result
end
