signature classicalLib =
sig
  include Abbrev

  val SAFE_TAC : thm list -> tactic
  val CLARIFY_TAC : thm list -> tactic
  val SAFE_STEP_TAC : thm list -> tactic
  val CLARIFY_STEP_TAC : thm list -> tactic
  val STEP_TAC : thm list -> tactic
  val SLOW_STEP_TAC : thm list -> tactic
  val INST_STEP_TAC : thm list -> tactic

  val FAST_TAC : thm list -> tactic
  val SLOW_TAC : thm list -> tactic
  val BEST_TAC : thm list -> tactic
  val SLOW_BEST_TAC : thm list -> tactic
  val FIRST_BEST_TAC : thm list -> tactic
  val ASTAR_TAC : thm list -> tactic
  val SLOW_ASTAR_TAC : thm list -> tactic
  val DEEPEN_TAC : thm list -> tactic

  val CS_SAFE_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_CLARIFY_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SAFE_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_CLARIFY_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_STEP_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_INST_STEP_TAC : clasetLib.claset -> NTactical.ntactic

  val CS_FAST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_FIRST_BEST_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_ASTAR_TAC : clasetLib.claset -> NTactical.ntactic
  val CS_SLOW_ASTAR_TAC : clasetLib.claset -> NTactical.ntactic

  type budget_session
  datatype budget_outcome =
      BudgetProved of
        {result : goal list * validation, session : budget_session}
    | BudgetExhausted
    | BudgetYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : budget_session}
    | BudgetLimitReached of
        {kind : searchBudget.kind, usage : searchBudget.usage}

  (* A resumable, budgeted run of the first-best engine.  A yield keeps
     the frontier and any candidate awaiting replay.  The heap survives a
     candidate result, so a failed reconstruction advances to another
     candidate.  Each replay attempt charges one normalization work unit,
     then checks every step with Tactical.VALID in the supplied proof
     context. *)
  val CS_FIRST_BEST_SESSION :
    searchBudget.budget -> clasetLib.claset -> goal -> Context.t ->
    budget_session
  val RESUME_FIRST_BEST_SESSION : budget_session -> budget_outcome

  val CS_DEPTH_SOLVE_TAC :
    {dup : bool} -> int -> clasetLib.claset -> NTactical.ntactic
  (* A one-shot depth stage. Repeating it after a limit restarts its
     frontier, and the repeated scans charge the same invocation budget. *)
  val CS_DEPTH_SOLVE_TAC_BUDGETED :
    searchBudget.budget -> {dup : bool} -> int ->
    clasetLib.claset -> tactic
  type depth_session
  datatype depth_outcome =
      DepthProved of
        {result : goal list * validation, session : depth_session}
    | DepthExhausted
    | DepthYielded of
        {kind : searchBudget.kind, usage : searchBudget.usage,
         session : depth_session}
  (* The lazy depth cursor and a candidate awaiting replay survive a
     yield. Initial safe saturation may repeat if it yields mid-pass. *)
  val CS_DEPTH_SESSION :
    searchBudget.budget -> {dup : bool} -> int ->
    clasetLib.claset -> goal -> Context.t -> depth_session
  val RESUME_DEPTH_SESSION : depth_session -> depth_outcome
  val CS_DEEPEN_TAC : clasetLib.claset ->
                      {start : int} -> NTactical.ntactic
end
