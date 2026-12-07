signature benchMetis =
sig
  (* The tactic Isabelle's [metis] stands for: METIS_TAC, after
     LAMBDA_LIFT_TAC where it applies, with each fact offered in the
     ambient normal form as well as its own.  A first-order step runs on
     a goal the simplification before it normalised, and a library lemma
     is not stated in that normal form; offering both spellings is what
     lets the fact meet the goal. *)
  val AMBIENT_METIS_TAC : Thm.thm list -> Abbrev.tactic

  (* Name each abstraction that stands in an argument position with a
     goal-level variable and carry its defining equation into the goal.
     A first-order search can then instantiate a function variable with
     the name, where instantiating it with the abstraction itself leaves
     a redex the search has no rule to reduce.  Fails if there is no
     such abstraction. *)
  val LAMBDA_LIFT_TAC : Abbrev.tactic
end
