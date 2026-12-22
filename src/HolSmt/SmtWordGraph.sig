signature SmtWordGraph =
sig
  val normalize : Conv.conv
  val prove : Term.term -> Thm.thm
  (* Refuted means a checked SAT model of the target's exact circuit.
     Inconclusive attempts keep the existing decline exceptions. *)
  datatype outcome = Proved of Thm.thm | Refuted
  val prove_outcome : Term.term -> outcome
  (* The caller supplies structurally distinct leaves. Each must be a
     Boolean variable or a canonical in-range bit of a finite word
     variable with a numeric dimension. *)
  val independent_leaves : Term.term list -> bool
  (* Closed normalization proofs may be reused across certificate steps.
     Each context belongs to one replay and has a bounded cache. *)
  type context
  val new_context : unit -> context
  val prove_in : context -> Term.term -> Thm.thm
  (* Retained replay after the ordinary source admission has declined. *)
  val prove_retained_in : context -> Term.term -> Thm.thm
  (* Late recovery for conjunctions with a scoped word binder equality. *)
  val prove_retained_binders_in : context -> Term.term -> Thm.thm
  (* Inside with_shared_schemas the builtin normalizations share checked
     operator schemas; a nested call starts empty and restores the outer
     scope's on exit.  A certificate replay runs in one such scope. *)
  val with_shared_schemas : ('a -> 'b) -> 'a -> 'b
  (* Empties the current scope's schemas; outside a scope, does nothing. *)
  val clear_shared_schemas : unit -> unit
  (* Discovery/checked assembly, including the Boolean proof, precedes the
     only realization. Callbacks receive bounded typed operator frontiers. *)
  val prove_with_node_conversion : Conv.conv -> Term.term -> Thm.thm
  val prove_with_node_conversion_outcome : Conv.conv -> Term.term -> outcome
  (* Complete Boolean closure of retained word/constructor recipes, then
     perform their sole realization. Supply the recipe's graph and scope
     with the caller's original admissions. *)
  val prove_discovered_in : context -> SmtReplayGraph.graph ->
    SmtReplayGraph.scope -> SmtReplayCanonGraph.graph_conversion -> Thm.thm
  val graph_normalize_in : context -> SmtReplayGraph.graph ->
    SmtReplayGraph.scope -> SmtReplayGraph.node ->
    SmtReplayCanonGraph.graph_conversion
  val graph_normalize_using :
    {word_conversion : Conv.conv, bit_conversion : Conv.conv,
     node_conversion : Conv.conv} -> SmtReplayGraph.graph ->
    SmtReplayGraph.scope -> SmtReplayGraph.node ->
    SmtReplayCanonGraph.graph_conversion
  (* Term-facing FP local-binder compatibility adapter. Graph producers
     use graph_normalize_using and retain their recipe. *)
  val normalize_with_node_conversion : Conv.conv -> Conv.conv
  (* Opt-in term adapter: exact source pointers are uninterpreted data.
     The original input DAG is still walked and measured before any stop.
     Neither callbacks nor normalization/binder descent visit these leaves.
     Existing adapters have no stops. *)
  val normalize_with_node_conversion_stopping :
    Term.term list -> Conv.conv -> Conv.conv
  (* Same retained-source admission as graph_normalize_using;
     complete discovery precedes checked local-law realization. Bounded
     closed operator frontiers may be reused within this invocation. *)
  (* For an owning budget rung. The initial import records only its own
     limit refusal; the unbudgeted run uses the exact policy importer. *)
  val normalize_retaining_sources_with_steering_import :
    Term.term list -> Conv.conv -> Conv.conv
  val normalize_retaining_sources_with_node_conversion :
    Term.term list -> Conv.conv -> Conv.conv
  (* Operation-local numeric admission shared by word-bearing converters.
     Unknown dimensions decline (Conv.UNCHANGED) before an eager evaluator
     is called. *)
  type type_admission
  val new_type_admission : unit -> type_admission
  val admit_primitive_type : type_admission -> Type.hol_type -> unit
  val word_width : type_admission -> Type.hol_type -> Arbnum.num
end
