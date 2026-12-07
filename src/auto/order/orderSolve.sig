signature orderSolve =
sig
  include Abbrev

  (* How many distinct terms a single unbudgeted query may relate; a
     larger graph is not searched.  The bound is on the size of the
     relation graph the facts present, not on the length of a chain. *)
  val node_limit : int ref

  (* The term, proved from the order the theorems supply: by chaining
     when it is itself a literal, otherwise by refuting its negation.
     Raises [HOL_ERR] when no context decides it.  [prove_using] takes
     the contexts already derived, which is what a repeatedly consulted
     decision procedure holds on to. *)
  val prove_using : orderData.context list -> thm list -> term -> thm
  val prove_with : thm list -> term -> thm
  (* [prepare_using contexts theorems] reads the theorems into one graph
     per context once and decides each later term against it.  Each query
     reads node_limit afresh. *)
  val prepare_using : orderData.context list -> thm list -> term -> thm

  (* Reuse a reducer's already derived order contexts while charging its
     invocation for the search and reconstruction work.  The budget
     bounds graph scans, derived order steps and normalization, in place
     of node_limit, which caps only the unbudgeted entries above.  NONE
     when no context decides the term; a work cutoff raises
     searchBudget.LimitReached. *)
  val prove_using_budgeted :
    searchBudget.budget -> orderData.context list -> thm list -> term ->
    thm option
end
