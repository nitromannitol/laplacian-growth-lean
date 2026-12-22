# Design of the comparator surface

The frozen statements of the book are the `Prop` definitions of `LaplacianGrowth/Book/Statements/*.lean`, one per
statement, each with the book label and the book lines in its docstring; their text is pinned by hash in
[`tools/frozen.tsv`](../tools/frozen.tsv) (`python3 tools/frozen.py check`). Each is proved
by a Book theorem `LaplacianGrowth.Book.<name> : Statement.<name>` under `LaplacianGrowth/Book/<Chapter>/`. The
comparator surface checks these proofs independently of the build: every frozen statement is restated as the type of a
challenge theorem, and [leanprover/comparator](https://github.com/leanprover/comparator) checks that the solution
proves exactly that type, from the standard axioms only, and replays the proof in two kernels.

## One pair per Statements file

For each file `LaplacianGrowth/Book/Statements/<Stem>.lean` the directory `<Stem>/` holds three files.

- `Challenge.lean` imports that Statements module and nothing else. For every frozen statement of the file that a
  Book theorem proves, it states
  `theorem LaplacianGrowthAudit.<Stem>.<name> : LaplacianGrowth.Book.Statement.<name> := sorry`
  (with the universe parameter `.{u}` where the statement has one). This file is the object of trust: a reader checks
  the Statements file it imports, not how the theorems are proved.
- `Solution.lean` imports the same Statements module and the Book modules of the proofs, restates the same theorem
  headers byte for byte, and proves each by the Book theorem of the same name.
- `comparator.json` names the challenge module, the solution module, the theorems, and the permitted axioms
  (`propext`, `Quot.sound`, `Classical.choice`), with the nanoda kernel enabled.

The three files are generated from `tools/frozen.tsv` and the Book theorems by
[`pairs.py`](pairs.py); `python3 -I LaplacianGrowthAudit/pairs.py --check` fails if a pair is missing or differs from
what it would write, if a frozen `Prop` statement has no Book theorem, or if a Book theorem proves a statement that is
not frozen. It prints the coverage:

```
pairs: OK 96 pairs, 456 theorems; 480 frozen records (456 statements proved by Book theorems, 24 Book-level definitions)
```

The 480 frozen records are the 456 statements, all of them challenge theorems, and 24 Book-level definitions (the
`def` and `abbrev` blocks of the Statements files that the statements use, such as `completeDigraph3` or
`homogeneousPolys`). The definitions are not theorems; they are checked as part of the dependency closure of the
statements that use them (below).

## What the comparator checks

For each theorem of a pair, comparator exports from the challenge environment the theorem's type with its full
dependency closure (the frozen `def`, the Book-level definitions, and every library and Mathlib declaration they
reach), exports the same from the solution environment, and requires the two to coincide. A solution therefore cannot
change the meaning of a statement: every definition the statement unfolds to must be the same declaration with the same
value on both sides. It then rejects any axiom outside the permitted three in the closure of the solution, and replays
the whole exported closure of the solution, proofs included, from an empty environment through the Lean kernel and
through nanoda, an independent implementation of the Lean kernel in Rust. This is an independent kernel replay of
every Book proof and of everything it uses down to the Lean core.

## Why the challenge imports the Statements module

A comparator challenge for a single headline theorem often rebuilds its vocabulary from Mathlib primitives. Here the
object of trust is the set of all 480 frozen records of a whole book, and these are already written as a separate
layer: the Statements files contain
only the frozen statements, the Book-level definitions, seven lemmas about those definitions and one `example` (a sanity check), each statement was checked against the book by a reviewer
who did not write it (the reviews are not part of this repository), and their bytes are pinned by hash. A challenge that imports a Statements module trusts exactly that file, the
library definitions it imports, and Mathlib, which is the surface a reader of the formalization checks. Copying the
library's definition layer into 96 Mathlib-only challenges would duplicate it without adding a check the comparator
does not already make: the comparator compares the full closure of each statement, so a solution can neither replace
a definition nor prove a different statement.

## Why one pair per Statements file, and the shards

A Statements file is the unit of `frozen.tsv` and of the statement reviews, so a failing pair names the file to read.
One pair per file is also what comparator's model expects (one challenge module, one solution module).

The cost of a pair is dominated by its dependency closure, not by the number of its theorems: comparator loads both
environments, exports the closure (mostly Mathlib), and replays it in both kernels. Measured locally (Lean `v4.32.0`,
comparator `5756749`, nanoda `6ae1f0c`, landrun `811cfff`, both kernels, on a shared machine):

| Pair | Theorems | Wall time | Result |
|---|---|---|---|
| `IDLA` | 10 | 280 s | `Your solution is okay!` |
| `DivisibleSandpileExercisesPoisson` | 1 | 456 s | `Your solution is okay!` |
| `ContinuousPotential` | 40 | 779 s | `Your solution is okay!` |
| `Rotor` | 45 | 825 s | `Your solution is okay!` |

At about five to fifteen minutes a pair, the 96 pairs take far longer than one job's time limit (the workflow sets 350
minutes; GitHub's limit is six hours).
The workflow [`.github/workflows/comparator.yml`](../.github/workflows/comparator.yml) therefore builds the library and
the pairs once, builds the verification tools once, and runs the pairs in eight parallel jobs, the pairs being split
by their index in alphabetical order modulo 8 (`run_comparators.sh --shard i/8`, about twelve pairs a job). Merging the
pairs into fewer, larger pairs would shorten the total time, since the closures share most of Mathlib, but would lose
the one-to-one correspondence with the Statements files; the shards keep it.

## Scripts

- [`pairs.py`](pairs.py) writes the pairs, or with `--check` checks that they are current.
- [`check_standalone.sh`](check_standalone.sh) `<Challenge.lean>` elaborates one challenge on its own with the
  library's options (expected: `rc=0` and one `declaration uses 'sorry'` warning per theorem, nothing else);
  `--headers` checks that every challenge imports exactly its Statements module and that the theorem headers of every
  challenge and its solution are byte-identical.
- [`run_comparators.sh`](run_comparators.sh) runs comparator on all pairs, on named pairs, or on one shard, and
  passes only if every run prints `Your solution is okay!` after both kernels accept.
