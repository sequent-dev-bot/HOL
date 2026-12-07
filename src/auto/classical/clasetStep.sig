signature clasetStep =
sig
  include Abbrev

  type node = clasetGoal.node
  type goalpos = int

  datatype rule_variant = datatype clasetReplay.rule_variant
  datatype step_kind = datatype clasetReplay.step_kind
  datatype hyp_subst_side = datatype clasetReplay.hyp_subst_side

  type created = clasetReplay.created
  type step_record = clasetReplay.step_record
  type step = node * goalpos -> (step_record * node) seq.seq

  val kind_of : step_record -> step_kind
  val created_of : step_record -> created
  val validation_of : step_record -> validation

  (* The declaration an applied theorem came from, and which of that
     declaration's derived forms the theorem is -- the origin and variant a
     RuleApplication record reports.  The boolean says the application came
     from a duplicating net, which is what tells a rule's duplicated form
     from its plain one where the two coincide.  A theorem no declaration
     derived is its own origin. *)
  val rule_origin :
    clasetLib.claset -> bool -> thm -> thm * rule_variant

  (* [_in] carries the tactic's proof context through lazy wrapper and
     built-in tactic calls.  A step without it snapshots the context at
     its invocation boundary. *)
  val safe_step_in : Context.t -> clasetLib.claset -> step
  val clarify_step_in : Context.t -> clasetLib.claset -> step
  val inst_step_in : Context.t -> clasetLib.claset -> step
  val step_in : Context.t -> clasetLib.claset -> step
  (* [step_in_with derive] runs [derive] before each lazy constructor pair
     its safe0 lookup derives afresh, so a budget can meter it. *)
  val step_in_with :
    (unit -> unit) -> Context.t -> clasetLib.claset -> step
  val slow_step_in : Context.t -> clasetLib.claset -> step

  (* Fold each transition of a complete safe fixed point in replay order,
     charging each candidate safe step and each accepted transition.  A
     one-shot caller restarts this fixed point after a work cutoff. *)
  val fold_safe_saturation :
    (searchBudget.kind -> unit) -> Context.t -> clasetLib.claset -> node ->
    ((goalpos * step_record * node) * 'a -> 'a) -> 'a -> 'a

  (* Wrapper-free application of one supplied rule through the ordinary
     child policy.  Each sequence result is one application alternative.
     In Match mode a rule that would leave premise variables unfixed is
     refused; the refusal is traced at the given level, at threshold 1.
     The step charges the charger a Candidate before each introduction
     or elimination-major attempt; the lazy sequence keeps the unexamined
     attempt on a budget cutoff. *)
  val rule_step :
    traceUtil.level ->
    {theorem : thm, elim : bool, mode : clasetUnify.mode} ->
    searchBudget.charger -> step

  (* Engine-native forward application.  The first [immediate] premises are
     discharged from assumptions without consuming them; the residual
     theorem is added as a new head assumption of the sole child.  NONE
     asks for every premise of the canonical rule; the step canonicalizes
     the theorem once and reuses it for every application.  Every
     combination of assumptions that discharges the immediate premises is
     an alternative, except that no result adds an assumption the goal
     already has, or one an earlier result added with the same bindings
     of existing metavariables.  The step charges the charger a Candidate
     before each premise/major examination and each raw result
     inspection; LimitReached propagates to the caller. *)
  val forward_rule_step :
    {theorem : thm, immediate : int option,
     mode : clasetUnify.mode} -> searchBudget.charger -> step

  (* Exact, wrapper-free engine transitions used by blast reconstruction.
     Rule application uses the supplied canonical source rather than doing
     another claset lookup. *)
  val blast_assumption_step : step
  val blast_contradiction_step : step
  (* The [_at] forms take the assumption occurrences to use instead of
     enumerating them.  [major] is NONE for an introduction and a positive,
     in-range position for an elimination; a shape, range, polarity or
     matching error gives no result rather than an exception. *)
  val blast_assumption_step_at : int -> step
  val blast_contradiction_step_at :
    {negative : int, positive : int} -> step
  val blast_rule_step_at :
    clasetLib.claset ->
    {theorem : thm, elim : bool, major : int option} -> step

  val blast_disch_step_in : Context.t -> step
  val blast_gen_step_in : Context.t -> step
  val blast_ccontr_step_in : Context.t -> step
  val blast_hyp_subst_step_in : Context.t -> step
  val blast_hyp_subst_step_at_in :
    Context.t ->
    {equality : int, changed : bool list,
     side : hyp_subst_side} -> step
  val blast_move_back_step_in : Context.t -> int -> step

  (* [depth_step_in_with derive ctxt cs part m] selects the duplicating or
     non-duplicating unsafe net through [part], and runs [derive] as
     [step_in_with] does.  Safe and inst0 inferences cost nothing; an
     instp/part inference costs one unit. *)
  val depth_step_in_with :
    (unit -> unit) -> Context.t -> clasetLib.claset ->
    clasetLib.claset_part -> int -> step
end
