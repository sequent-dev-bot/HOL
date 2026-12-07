# Automation work budgets

A `searchBudget.budget` (`rules/searchBudget.sig`) meters the operational
work of one tactic invocation.  It is passed explicitly to every nested
consumer, and no consumer resets it.  It is not a diagnostic meter
(`searchWork` is), and it is independent of semantic depth bounds such as
BLAST or classical search depth.

## Model

- Three kinds of work: `Candidate` (something examined: a rule, fact,
  heap entry, alternative), `Application` (a committed step), and
  `Normalization` (rewriting, conversion and kernel replay).
- Each kind has an `int option` limit: `NONE` is unbounded, `SOME 0`
  rejects the first charge, a negative limit is an error.
- `charge` happens before the work it admits and raises
  `LimitReached (kind, usage)` at the limit.  `charge_many n` is `n`
  consecutive charges.
- `child parent limits` has its own (turn) limits and charges every
  ancestor as well.  A charge is rejected before any counter is written
  if any budget on the chain is exhausted.
- `extend` adds to a finite limit (an unbounded one stays unbounded).
  Usage is never reset, so a yielded session resumes with its cursors.
- `charger` / `free_charger` adapt the budget to callback-style code.

## Charges

Each consumer charges C (`Candidate`), A (`Application`) and N
(`Normalization`) as follows.

- Literal fact insertion (`clasetLib.INSERT_FACTS_TAC_BUDGETED`) and the
  fact environment (`clasetFacts.create_with_charge`).  C: subterm
  scans, head and type matches, duplicate and support checks, fact
  classification.  A: admitted assumptions.  N: theorem specialisation
  and type instances, first construction of each schematic view.
- Classical first-best and depth search
  (`classicalLib.CS_FIRST_BEST_SESSION`, `CS_DEPTH_SESSION`,
  `CS_DEPTH_SOLVE_TAC_BUDGETED`).  C: heap selections, lazy child
  pulls, forward-rule premise scans.  A: node expansions.  N: each
  kernel replay attempt.
- Constructor-distinctness lookup (`clasetLib`).  C: each constructor
  pair not yet derived.  Derived pairs stay cached in the claset and
  cost nothing later.  A lookup at a rigid type variable derives no
  pair; one at a type metavariable covers every datatype.
- Aesop (`aesopLib.CS_AESOP_SESSION`, `aesopSearch`).  C: forward-rule
  premise scans, introduction/elimination-major attempts,
  rendered-tactic and multi-step alternative pulls.  A: committed safe
  rules, installed unsafe alternatives.  N: each normalisation-rule
  scan.  Work inside a rendered tactic's callback is the callback's own.
  The session applies every rule with its budget's `charger`, so rules
  from the `aesopRule` builders are charged as claset rules are; an
  unbudgeted search applies them with `free_charger`.  The rule source
  receives the budget for candidate retrieval.
- BLAST (`tableauLib.CS_BLAST_DEPTH_RESUMABLE`).  C: scan and
  unification checkpoints.  A: committed tableau transitions.  N: term
  normalisation, equality substitution.
- Order (`orderLib.ORDER_ss_budgeted`, `orderSolve.prove_using_budgeted`
  with contexts from `orderData.contexts`).  C: theorem and conjunct
  classification, relation grouping, axiom lookup, graph scans,
  reachability.  A: derived rules, chained edges, closures.  N: context
  and fact reduction, conjunct splitting, goal reduction.
- Linarith (`LINARITH_TAC_BUDGETED`, `CFG_LINARITH_TAC_BUDGETED`,
  `SIMPLE_LINARITH_TAC_BUDGETED`, `LINARITH_PROVE_BUDGETED_IN`,
  `LINARITH_ss_budgeted`).  C: coefficient, atom, row, disjunction and
  case scans; the budgeted reducer charges its question and each
  context theorem only after the arithmetic applicability check.  A:
  row-pair eliminations, disequality branches, search nodes.  N:
  decomposition, row construction, preprocessing, augmentation,
  justification replay.
- Clasimp child-first traversal (the `charge` of a
  `Traverse.child_first_policy`).  N: each traversal step.
- Clasimp witness subgoaler (`clasimpLib.witness_subgoaler_budgeted`).
  C: each context-theorem match.  A: each proof construction.  N: each
  condition and its replay.

## Resumption

- Classical first-best keeps its heap, visited set and partially
  consumed child sequence across a yield; a pull cut off inside an
  expansion is not charged again on retry.  A candidate awaiting replay
  survives a `Normalization` cutoff.  The depth session keeps its lazy
  cursor and pending candidate; initial safe saturation may repeat.  A
  cutoff inside a constructor-pair lookup keeps the pairs derived so far.
- Aesop resumes only a `Candidate` cutoff taken during a rule scan;
  other cutoffs are terminal.  A change of the tactic-rule registry
  generation restarts the search from the original goal under the same
  budget, so repeated work is charged again.
- BLAST: `CS_BLAST_DEPTH_RESUMABLE` keeps trail, branches, script,
  rule cache and backtracking handlers across turns.
- Order and linarith are one-shot: extending the budget permits a retry,
  not a resumption.

## FORCE schedule

`FORCE_TAC` interleaves classical first-best, BLAST at
`blast_depth` and staged classical depth search up to
`classical_depth` (`clasimpLib.force_schedule`, defaults 8 and 4).
`forceScheduler.run` offers one turn per round to each live engine.
Each engine runs on a `child` budget with its own slice (default
5000 candidates, 500 applications, 500 normalization); after a yield the
slice is added to the child's limits and doubled for the next turn.  A
parent limit propagates as `LimitReached`.  Simplification inside the
search wrappers is atomic: it charges the invocation budget, not the
slice, so a small slice cannot restart it.

## Clasimp invocations

- Public tactics allocate one budget per invocation: `FORCE_TAC`
  100000 candidates, 10000 applications, 100000 normalization; AUTO,
  FASTFORCE, SLOWSIMP, BESTSIMP, CLARSIMP, `asm_full_simp` and
  `safe_asm_full_simp` 1000000 normalization, the rest unbounded.
  `FORCE_TAC_BUDGETED` and `CLARSIMP_TAC_BUDGETED` take a caller-owned
  budget and propagate `LimitReached` rather than failing.
- That budget's `Normalization` charge is the child-first policy charge
  for the whole invocation: mutual simplification, search wrappers,
  extensional steps, FORCE's initial simplification and target
  restoration.  The order and linarith decision fragments of the working
  simpset are replaced by budgeted copies charging the same budget.
- Rewrite LHS views and fact/rule transport have a private cap of
  20000 normalization units per source or view and also charge the
  caller's callback; exhausting the cap only rejects that view, while
  the invocation's `LimitReached` propagates.
- The raw pass runs first; views are requested only if it leaves goals
  open, and the viewed pass shares the budget and the remaining
  `Once`/`Ntimes` allowances.  Building the cached ambient view tables
  is simpset derivation and is not charged to any invocation.
