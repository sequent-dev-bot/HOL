# Automation seeds

Optional automation rules, built after `src/boss`.  Each source theory
has its own `*AutoSeed` theory; `autoSeed` has all of them as ancestors
and adds a few rules of its own.  A child theory inherits the rules of
every seed theory in its ancestry.  Nothing outside `src/auto` loads a
seed, so the default `srw_ss` is unchanged unless a seed is an
ancestor; then its `[simp]`, `[iff]` and bottom-up declarations join
`srw_ss` like any theory's.

`seedCollections` exposes the named `algebra_simps` and `field_simps`
collections as `simpLib.ssfrag` values.  The test-only `seedAudit`
(in `tests/`) checks every rule classified as safe by proving the
reverse direction showing that applying the rule cannot lose
solutions.

Declarations are grouped by the job they do, rather than by the theory
in which their theorem was first proved:

- Structural normalization uses `[simp]`, `[iff]`, or the subject-last
  `[simp_bottom_up]` and `[iff_bottom_up]` views.  These read
  constructors, membership, list operators and quantifier bodies into
  forms other rules can match.  The bottom-up views are for rules such
  as option non-`NONE` and miniscoping laws whose subject must be
  simplified first.
- Contextual simplification uses `[simp]` rules with premises and the
  explicit `algebra_simps` and `field_simps` collections.  Assumptions
  discharge rewrite conditions; algebraic expansion and field rewrites
  stay opt-in because they may enlarge terms.
- Safe decomposition uses `[sintro]`, `[selim]` and `[sdest]` to expose
  all branches or premises without committing to a witness or losing
  solutions.
- Search choices use `[intro]`, `[elim]` and `[dest]` to offer witnesses,
  case splits and consequences only to unsafe search.  Universe
  membership and transitive-closure steps should not fire in every
  safe pass.
- Bridges use dual declarations such as `[simp, dest]` for order
  components and `[simp, intro]` for well-founded inverse images.  They
  make a fact available both at a rewrite side condition and at a
  search rule premise, where rewriting the goal alone cannot reach it.

`[iff]` also supplies classical views of an equivalence; each derived
rule's safe or unsafe role comes from its direction, not from the fact
that it is an equivalence.  The `[split]` declaration in `autoSeed` is
a case-split rule, not a rewrite law.

`INJ_DEF_AUTO` unfolds an `INJ` head in the simplifier to expose its
defining obligations.  A client may still supply an unsafe rule with an
`INJ` premise: clasimp keeps the original rule and, if the first attempt
leaves work open, retries with a certified view whose premise is in the
seed's normal form, with conjunctive premises curried so separately
simplified assumptions can meet them.  The seeds selftest exercises this
with an independently defined client predicate; the clasimp selftests
and `clasimp/theory_tests` cover the same transport for tagged and
persistent rules.  Safe-rule inversion does not establish rewrite
termination or search completeness; those need separate normalization
and consumer tests.

For the complete seeded state, make `autoSeed` an ancestor of a theory
(or `open autoSeedTheory` in an ML consumer).  A smaller consumer can
depend on one per-theory seed such as `listAutoSeed` instead.  The
numeric collections remain explicit:

```sml
SIMP_TAC (srw_ss() ++ seedCollections.algebra_ss ()) []
SIMP_TAC (srw_ss() ++ seedCollections.field_ss ()) []
```

Use `remove_algebra_simps` and `remove_field_simps` with persistent
theorem names when a descendant theory needs to retract an inherited
member.
