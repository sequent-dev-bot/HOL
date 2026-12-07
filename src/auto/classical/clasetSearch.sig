signature clasetSearch =
sig
  type node = clasetGoal.node
  type expansion = node -> node seq.seq

  (* Zero or a negative value disables the frontier-search bound. *)
  val node_limit : int ref
  val node_count : unit -> int

  (* Each driver's first argument is the classical.trace level it reports
     at; a tactic reads it from its context with traceUtil.level_of
     clasetReplay.tracer. *)
  val DEPTH_SOLVE : traceUtil.level -> expansion -> expansion
  val BEST_FIRST : traceUtil.level -> (node -> bool) -> expansion -> expansion
  val ASTAR : traceUtil.level -> (node -> bool) -> expansion -> expansion

  type frontier_session
  datatype frontier_outcome =
      FrontierResult of {node : node, session : frontier_session}
    | FrontierExhausted
    | FrontierYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : frontier_session}

  (* The budgeted frontier keeps the heap, visited set, and a partially
     consumed child sequence across yields; it does not read [node_limit].
     A budget cutoff raised inside the supplied expansion also yields, and
     resuming retries the cut-off pull.  Extend the same budget before
     resuming a yield. *)
  val new_best_session :
    traceUtil.level -> searchBudget.budget -> (node -> bool) -> expansion ->
    node -> frontier_session
  val resume_frontier : frontier_session -> frontier_outcome

  (* [DEEPEN level (inc, limit) bounded start] runs [bounded] at bounds
     start, start + inc, ..., up to [limit].  Once one bound has a result,
     all of that bound's results are retained and no later bound is
     attempted.  [inc] must be positive. *)
  val DEEPEN :
    traceUtil.level -> int * int -> (int -> expansion) -> int -> expansion
end
