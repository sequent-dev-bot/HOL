# Examples for the `src/auto` automation layer

The theories in this directory are a user-level tour of the tactics
provided by `src/auto` — HOL4 analogues of Isabelle/HOL's automation
(`auto`, `blast`, `force`, `safe`, `clarify`, `arith`, …).  Every
theorem here is proved by the tactic it demonstrates; the files build
as ordinary theory scripts (only through `tools/sequences/upto-auto`)
and double as documentation.

Suggested reading order:

| Theory              | Shows                                             |
|---------------------|---------------------------------------------------|
| `clasetExamples`    | declaring rules: `[intro]`/`[elim]`/`[dest]`/…    |
|                     | attributes, priorities, markers, persistence      |
| `classicalExamples` | `FAST_TAC`, `BEST_TAC`, `SLOW_TAC`,               |
|                     | `SLOW_BEST_TAC`, `FIRST_BEST_TAC`, `ASTAR_TAC`,   |
|                     | `SLOW_ASTAR_TAC`, `DEEPEN_TAC`, `SAFE_TAC`,       |
|                     | `CLARIFY_TAC`, single-step tactics                |
| `blastExamples`     | `BLAST_TAC`, `BLAST_DEPTH_TAC` (tableau prover)   |
| `clasimpExamples`   | `AUTO_TAC`, `FORCE_TAC`, `FASTFORCE_TAC`,         |
|                     | `SLOWSIMP_TAC`, `BESTSIMP_TAC`, `CLARSIMP_TAC`,   |
|                     | `[iff]`, `Simp`/`Iff` markers                     |
| `aesopExamples`     | `AESOP_TAC`, `AESOP_SAFE_TAC` (best-first engine) |
| `linarithExamples`  | `LINARITH_TAC`, `SIMPLE_LINARITH_TAC`,            |
|                     | `CFG_LINARITH_TAC`, `LINARITH_CONV` over          |
|                     | num/int/real/rat and mixed goals, `[arith]`,      |
|                     | `[arith_split]`, `LINARITH_ss`                    |

To experiment interactively, start `bin/hol` and load the library for
the tactic family you want (`classicalLib`, `tableauLib`, `clasimpLib`,
`aesopLib`, `linarithLib`), e.g.:

    > load "clasimpLib"; open clasetLib clasimpLib;

The num instance of `LINARITH_TAC` is built in; the int, real and rat
instances register themselves when their modules are loaded:

    > load "intLinarith"; load "realLinarith"; load "ratLinarith";
    > load "linarithLib"; open linarithLib;

The implementation lives one directory up: `rules/` (rule database and
attributes), `classical/`, `blast/`, `order/`, `clasimp/`, `aesop/` and
`linarith/` (with `linarith/instances/`).  Their test suites
(`selftest.sml`, or `tests/selftest.sml` in `clasimp/`, `aesop/`,
`linarith/` and `linarith/instances/`) are a further source of worked
goals.
