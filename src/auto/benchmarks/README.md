# Automation parity benchmarks

This directory measures `src/auto`'s tactics on goals translated from
Isabelle/HOL proofs, each run under the HOL4 counterpart of the
Isabelle method that proved it.  What is measured, the definitions of
the reported categories, and the results are in the report
`genparity.exe` writes (see Running); this file describes the harness.

## The corpus

A corpus goal (`benchLib.source_goal`) records a HOL4 statement, the
Isabelle method string that proved it, its provenance (Isabelle file,
line and commit), and whether it belongs to the routine selftest subset.
The goals live in the `bench*Corpus.sml` and `bench*.sml` files; the
constants and lemmas they need are in `parityTranslationScript.sml`.
`benchClassical`, `benchSets`, `benchListMap` and `benchLinarith` are
the four families.

A goal has no recipe or exclusion field: `benchDerive.prepare` derives
both from the method string, the goal and its provenance, so a goal
cannot be handed a fact its source proof did not name.

- `benchRecipe` parses the method string.  A string it does not
  understand is an error, never a fallback to a bare tactic.
- `benchTactics` maps each Isabelle method name to a `src/auto`
  tactic; an unmapped method raises.  `arith`, `linarith` and
  `presburger` all stand for `LINARITH_TAC`.
- `benchNames` maps each cited Isabelle name to HOL4 theorems.  It is
  keyed by the citation alone, never by goal.  A citation resolved
  `[OF assms]` is supplied at the instance the goal's leading
  antecedents determine.
- `benchAmbient` supplies the ambient context an Isabelle method reads
  without naming it: the translation's definitions Isabelle's simpset
  carries, results it declares `simp`/`iff`, and rules it declares
  `intro`/`elim`/`dest`.  `benchIsabelleAmbient` records how Isabelle
  introduces each translated constant and the theory order;
  `benchAmbient.arguments_at` cuts the context to what was in scope at
  the goal's source line (`benchIsabelleAmbient.in_scope_at`).  Rewrites
  reach only the methods for which `benchLib.consults_simpset` holds,
  classical rules only those for which `benchLib.consults_claset` holds.
- A citation or ambient result that states the goal itself is withheld
  on that goal (`benchLib.permitted_for`); `benchDerive.self_supplied`
  names those citations for the report.

A *shortfall* is a dated record of a goal the assigned tactic does not
close, or of a source result that could not be translated, with its
root cause.  `benchSetShortfalls` and `benchLibraryShortfalls` hold
them.  The selftest checks the solved set against these records in both
directions: an unexpected failure and an unrecorded success both fail.

## Running

From this directory:

```sh
Holmake
./selftest.exe                       # routine subset
HOLSELFTESTLEVEL=2 ./selftest.exe    # every goal, plus the battery
HOLPARITYREPORT=report.md ./genparity.exe   # writes the report
```

`HOLSELFTESTLEVEL=1` (the default) runs the goals marked
representative, a fixed subset.  Level 2 runs every executable goal and
also runs the battery: general-purpose tactics tried on each goal whose
recipe does not use them.  Battery results never decide whether the
selftest passes.  `./genparity.exe` runs the whole measurement and
writes the report to the file `HOLPARITYREPORT` names only when it is
complete.

Each goal runs under a wall-clock budget, 30 seconds unless
`HOLBENCHBUDGET` gives another number of seconds.  `Timeout.apply`
interrupts a runaway tactic asynchronously, and the selftest checks
that it does.  A tactic whose handler swallows every exception also
swallows the interrupt; it then runs until it returns on its own and is
reported as over budget.  A run that goes quiet after naming a goal is
that goal still running.

Environment variables for partial and debugging runs:

- `HOLBENCHFAMILY` (`classical`, `sets`, `listmap` or `linarith`)
  measures one family; with `HOLBENCHGOAL` (comma-separated goal ids)
  it measures only those goals.
- `HOLBENCHSHORTFALLSONLY=1` measures only goals with an execution
  shortfall record.
- `HOLBENCHNOBATTERY=1` skips the battery.
- `HOLBENCHPROGRESS=1` names each goal as it runs.
- `HOLBENCHDIAGNOSTICS=1` prints, per goal, the source method, the
  assigned recipe, the withheld ambient analogues, the outcome, the
  elapsed time, the search statistics and the shortfall classification;
  set it to a path to append the same blocks to that file.
- `HOLBENCHBLASTRESIDUAL=1` prints residual tableau goals, and
  `HOLBENCHPATTERNTRACE=1` traces restricted predicate abstraction.

`HOLBENCHGOAL` and `HOLBENCHSHORTFALLSONLY` restrict the corpus
families only, not the families the selftest builds by hand to test the
harness.  Under `HOLBENCHSHORTFALLSONLY` the selftest's exact
slice-size checks fail; read its output, not its exit status.

`./focus.exe` runs one family (`HOLBENCHFAMILY`, required) at the
current `HOLSELFTESTLEVEL`.  With `HOLBENCHOVERRIDE` set to `simp`,
`auto`, `blast`, `force`, `fastforce` or `metis`, it instead runs the
goal named by `HOLBENCHGOAL` under that tactic with the recipe's first
arguments.  `HOLBENCHBLASTTRACE`, `HOLBENCHCLASSICALTRACE` and
`HOLBENCHLINARITHTRACE` set the `blast.trace`, `classical.trace` and
`linarith.trace` levels.

## Corpus integrity detectors

`benchGuards` answers questions a corpus entry cannot be trusted to
answer about itself.  Each detector returns findings; the caller
decides whether a finding is fatal.

- **A1 recognition**: whether a supplied theorem alone closes the goal,
  by `MATCH_ACCEPT_TAC`, `REWRITE_TAC`, `REWRITE_TAC` with its `GSYM`,
  `SIMP_TAC bool_ss`, `MATCH_MP_TAC` then `SAFE_TAC`, or a
  0.5-second `METIS_TAC`.  A route counts only when it fails without
  the theorem.  The sweep covers the ambient context as well as the
  recipe's arguments.  `benchLib.theorem_is_goal` is the cheap syntactic
  pre-filter; it compares statements up to reordering of conjunctions
  and disjunctions, orientation of equations and equivalences, renaming
  of free variables, and the translation's wrapper definitions.
- **A2 provenance**: every `parityTranslation$source_X` argument must be
  named by the entry's Isabelle method, modulo a closed suffix list, or
  be a registered definition of a constant of the goal.
- **A3 search work**: a goal whose Isabelle method is a search method
  and that solves must report search work to the `searchWork` meter.
- **A4 single-use rules**: a translation lemma used by exactly one
  corpus goal must be named by that goal's method.
- **A5 alias audit**: every hand-mapped display name in
  `benchExplicit.special` is reported unless it renders a real lemma
  under a documented Isabelle attribute.
- **A6 goal-term pin**: a structural hash of the goal statements, de
  Bruijn for bound variables and theory-qualified for constants, is
  pinned per family in `selftest.sml`.  A changed hash means a goal
  statement moved.

Detector logic, thresholds and pins are owner-signed.  Widening one to
make a run green is the defect they exist to catch.

`./guards.exe` sweeps the corpus and writes the findings to
`guards-findings.md`, or to the file `HOLGUARDSOUT` names.
`HOLGUARDSSKIP` (comma-separated detectors), `HOLGUARDSFAMILY` (a
family name as the parity report spells it), `HOLGUARDSGOAL` (comma-separated
goal ids) and `HOLGUARDSLIMIT` (goals per family) restrict the sweep,
and the report header records each restriction.  `HOLGUARDSPROGRESS=1`
names each goal as it is swept.
