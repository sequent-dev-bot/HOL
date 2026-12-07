signature aesopRule =
sig
  type term = Term.term
  type thm = Thm.thm
  type hol_type = Type.hol_type

  datatype rphase =
      RNorm of int
    | RSafe
    | RUnsafe of int

  (* A step is applied with the charger of the search applying it: a
     budgeted session's budget, [searchBudget.free_charger] otherwise.
     The steps the theorem builders and claset declarations make charge
     it a Candidate per introduction or elimination-major attempt and per
     forward premise scan (src/auto/RESOURCE_BUDGETS.md). *)
  datatype rapply =
      EngineStep of searchBudget.charger -> clasetStep.step
    | ContextualStep of
        Context.t -> searchBudget.charger -> clasetStep.step
    | RenderedTactic of NTactical.ntactic
    | MultiStep of
        (Context.t -> searchBudget.charger -> clasetStep.step) list

  type rule =
    {name : string, phase : rphase, apply : rapply, once : bool}

  type safe_scaffold =
    {closers : rule list,
     safe0_claset : rule list,
     safe_forward : rule list,
     safep_claset : rule list,
     conclusion_splits : rule list,
     assumption_splits : rule list}

  type ruleset =
    {norm : rule list, safe : safe_scaffold, unsafe : rule list}

  val apply_rule :
    {name : string, phase : rphase, theorem : thm,
     mode : clasetUnify.mode} -> rule

  (* HOL goals are propositions, so the theorems are the introduction
     rules of an inductive relation rather than datatype constructors in
     Lean's sense.  Each theorem is one alternative.  The ordinary form is
     unsafe, at 50 percent unless [percent] says otherwise. *)
  val constructors_rule :
    {name : string, theorems : thm list, percent : int option,
     mode : clasetUnify.mode} -> rule
  val safe_constructors_rule :
    {name : string, theorems : thm list,
     mode : clasetUnify.mode} -> rule

  (* The first [immediate] premises of the theorem are discharged from
     assumptions without consuming them; the remaining premises stay as an
     implication in the added hypothesis.  [default_forward_rule] makes
     every premise of the canonical rule immediate. *)
  val forward_rule :
    {name : string, phase : rphase, theorem : thm, immediate : int,
     mode : clasetUnify.mode} -> rule
  val default_forward_rule :
    {name : string, phase : rphase, theorem : thm,
     mode : clasetUnify.mode} -> rule

  (* The search layer keeps the branch history.  This predicate performs
     its instantiate-then-alpha-equivalence duplicate check. *)
  val forward_duplicate :
    clasetMeta.store -> term list -> term -> bool

  val cases_rule :
    {name : string, phase : rphase, theorem : thm,
     patterns : term list, mode : clasetUnify.mode} -> rule
  val cases_rule_for : hol_type -> rule

  datatype tactic_index =
      TargetPattern of term
    | HypPattern of term

  (* Rendered tactic rules see engine metavariables as rigid marked frees.
     Consequently they can neither create nor assign engine metavariables. *)
  val tactic_rule :
    {name : string, phase : rphase, tactic : NTactical.ntactic,
     index : tactic_index option} -> rule
  val register_tactic_rule :
    {name : string, phase : rphase, tactic : NTactical.ntactic,
     index : tactic_index option} -> unit
  val registered_tactic_rules : unit -> rule list
  (* Registration and scoped restoration advance this revision, so a
     suspended search can discard scans built from an obsolete registry. *)
  val registry_generation : unit -> int

  (* Registration is session-global and permanent, which is what a library
     augmenting the engine wants.  Registrations belonging to a bounded
     scope are made inside this combinator instead: it restores the
     registry when [f] returns and when it raises. *)
  val with_tactic_rules : ('a -> 'b) -> ('a -> 'b)

  val split_rule_pair :
    {name : string, theorem : thm} ->
    {conclusion : rule, assumption : rule}
  val simp_rule_with :
    {name : string, simpset : simpLib.simpset,
     controls : thm list} -> rule
  val simp_rule : thm list -> rule

  (* The penalty-zero built-ins have this fixed order: implication
     introduction, universal introduction, hypothesis substitution, simp.
     Stable penalty ordering puts negative user rules before this chain and
     positive user rules after it. *)
  val norm_builtins : thm list -> rule list

  val closers : unit -> rule list
  val safe_rules : safe_scaffold -> rule list

  (* [ctxt] is the context of the invocation; the rule set's [split]
     rules are read from it.  Candidate retrieval is unification-based.
     [qvars] identifies the engine metavariables which the invocation
     permits the index to match.
     The unsafe phase holds claset candidates and the registered unsafe
     tactic rules in one order of decreasing success percentage; at equal
     percentage claset candidates precede tactic rules. *)
  val claset_rules :
    {ctxt : Context.t,
     claset : clasetLib.claset,
     mode : clasetUnify.mode,
     conclusion : term,
     assumptions : term list,
     qvars : term HOLset.set,
     simp_args : thm list} -> ruleset

  (* Explicit-context callers have already assembled their invocation
     simpset.  This form preserves that simpset and forwards only the
     generic simplifier controls to the built-in normalisation rule.
     Candidate retrieval charges [budget] when one is given. *)
  val claset_rules_with :
    searchBudget.budget option ->
    {ctxt : Context.t,
     claset : clasetLib.claset,
     mode : clasetUnify.mode,
     conclusion : term,
     assumptions : term list,
     qvars : term HOLset.set,
     simpset : simpLib.simpset,
     simp_controls : thm list} -> ruleset
end
