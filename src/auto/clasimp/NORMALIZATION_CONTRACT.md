# Clasimp normalization

Ordinary HOL4 simplification keeps its parent-first traversal.  The
clasimp tactics (`asm_full_simp`, `safe_asm_full_simp`, AUTO, FORCE,
FASTFORCE, SLOWSIMP, BESTSIMP, CLARSIMP and their search wrappers) opt
into the passes below.  Work is charged to the invocation budget as
described in `../RESOURCE_BUDGETS.md`.

## Passes

- **Child-first traversal** (`Traverse.ChildFirst`,
  `simpLib.prepare_child_first`, `simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST`
  and `_BOUND`).  A `Traverse.child_first_policy` is
  `{charge, keep_abstraction}`: `charge` runs before each step, and the
  subterms of a term are simplified before the reducers see it.
  Congruences still control descent and context.  Before descending
  into an application, a non-binder abstraction argument is
  eta-contracted unless `keep_abstraction` holds; simpLib's ETA
  conversion is guarded the same way.  Clasimp computes
  `keep_abstraction` from the (constant kernel identity, argument
  count) positions at which the rewrites in force take an abstraction
  argument (`position_policy`, `rule_abstraction_positions`), so no
  library theorem or client constant is named.  `Traverse.charge_only`
  is the policy that keeps no abstraction.
- **Mutual fixpoint** (`simpLib.GEN_GLOBAL_SIMP_TAC_CHILD_FIRST`,
  `xsimptac_config`).  Assumptions and conclusion are simplified until
  nothing changes (`asm_full_simp_config`).  `cascade_simp_config`
  disables implication rebuild and premise discharge, which would
  otherwise cycle with the safe cascade's negation and implication
  introduction.  Aesop's normalisation rule calls
  `safe_asm_full_simp`.
- **Weak conditional congruence** (`cond_weak_cong`,
  `weaken_cond_congruence`).  The condition is simplified; the branches
  are left to the case split (`split_ss`), so a recursive equation
  whose right-hand side is a conditional does not unfold without end.
- **Conditional witness subgoaler** (`witness_subgoaler`,
  `witness_subgoaler_budgeted`).  After the traversal's own recursion, a
  side condition left existentially closed is matched, condition by
  condition, against the context theorems, with the other variables and
  types fixed.  The proof is built from those theorems; no witness is
  guessed.
- **Permutation instances** (`permutation_instances`).  Before unsafe
  simplification, a permutative rule among the goal's assumptions
  (where supplied facts are inserted) is instantiated at each matching
  redex of the goal, its conditions are discharged from the
  assumptions, and the instance is added bounded by the number of redex
  occurrences.
- **Bottom-up reducers** (`[iff_bottom_up]`, `[simp_bottom_up]`).  The
  declarations are installed in `srw_ss` as one low-priority
  higher-order rewrite reducer, the `clasimp-bottom-up` fragment, which
  is offered a term only after the ordinary rewrites leave it alone; the
  fragment is replaced when the declarations change.
  `normalised_subject_fragment` is the same reducer for rules supplied
  to one invocation (used by the parity benchmark recipes).
- **Extensionality** (`extensional_normalize`, `with_extensionality`,
  `reads_as_membership`).  A function equation at the goal boundary,
  under leading universal quantifiers and implications, is read
  pointwise: as a membership equivalence where a side is headed by a
  constant the simpset states membership facts about
  (`membership_heads_of`), otherwise with `FUN_EQ_THM`.  Each step
  strips one arrow; nested equations are not entered.  The step stands
  down where a rewrite of the invocation states the reading
  (`states_a_reading`).  AUTO and FORCE apply `extensional_normalize`
  before simplification and the pointwise step after it; FASTFORCE,
  SLOWSIMP and BESTSIMP apply only `extensional_normalize`; CLARSIMP
  and the safe cascade take neither.
- **Rewrite LHS views** (`derive_lhs_view_entries`,
  `make_lhs_view_cache`, `working_simpset`).  An ambient or supplied
  rewrite gains a kernel-certified view whose left-hand side arguments
  are in child-first normal form; the original stays installed.
  Unchanged, joinable, renaming-unstable, limited and unsupported
  derivations yield no view (`lhs_view_rejection`).  Only surviving
  ambient rules reduce a view; supplied rules contribute abstraction
  positions but are never reducers.  Tables are cached and updated
  incrementally from dependency footprints.
- **Converse suspension** (`make_supplied_converse_cache`).  An
  unconditional ambient conjunct that reverses a supplied rewrite in
  one parallel step is suspended for that invocation only; its
  siblings and the supplied conditions remain.
- **Fact and rule views** (`clasetFacts`,
  `clasetLib.with_invocation_fact_env`, `fact_consumer`).  The
  invocation's fact environment keeps each original theorem, its
  support, fixed parameters and source ID.  Safe consumers insert
  literal facts; search consumers declare implications as unsafe `Dest`
  rules from lazy schematic views and insert the rest; tableau consumers
  also get a safe introduction view of plain facts with loose types.
  Linarith inserts literal facts.  Order matches theorem views at
  relation sites.

## Contract

1. Congruences decide which children are visited and with which local
   assumptions; conditional branches wait for the split stage.
2. Under a clasimp tactic, permitted children are simplified before
   the parent is offered to rewrites and reducers.  A rewrite is also
   offered in its child-first LHS view, and supplied rules keep
   precedence over attached ambient views.
3. Conditional rewriting obtains witnesses only by matching context
   theorems; fixed parameters and theorem hypotheses stay support.
4. A permutative rule rewrites by the term order; a grounded instance
   whose conditions are discharged from assumptions is bounded by its
   redex occurrences.
5. Extensionality is a certified step at the goal boundary only, never
   part of a safe-only tactic.
6. Immediate ambient converses of a supplied rule are suspended.
   Longer rewrite cycles end with a typed `searchBudget.LimitReached`
   on `Normalization`; the exception propagates out of the traversal
   unchanged and is never read as a failed or finished step.
7. Public tactics run a raw pass first.  Views are requested only if it
   leaves goals open; the viewed pass continues the residual goals with
   the same budget, policy and remaining `Once`/`Ntimes` allowances,
   and a view never grants fresh rewrite uses.  If work is still open,
   facts and claset rules are transported through certified views and
   the tactic is retried with the originals installed; transported rules
   keep their declared role, and a safe consumer gains no unsafe rule.
