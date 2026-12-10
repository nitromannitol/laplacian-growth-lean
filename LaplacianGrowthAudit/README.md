# LaplacianGrowthAudit: comparator surface

This directory checks every frozen statement of the formalization of *Discrete Laplacian Growth*, Volume I, with
[leanprover/comparator](https://github.com/leanprover/comparator) and an independent kernel. There is one pair per
file of [`LaplacianGrowth/Book/Statements/`](../LaplacianGrowth/Book/Statements/): `<Stem>/Challenge.lean` states
each frozen statement of `<Stem>.lean` as the type of a theorem proved by `sorry`, and `<Stem>/Solution.lean` proves
the same theorems by the Book theorems. The design and its reasons are in [`DESIGN.md`](DESIGN.md).

## What is checked

For every pair and every theorem in its `comparator.json`, comparator checks that

- the solution's theorem has the same type as the challenge's, compared with the full dependency closure of the type
  (the frozen statement, the Book-level definitions, and every library and Mathlib definition they use);
- the solution uses no axiom beyond `propext`, `Quot.sound` and `Classical.choice`;
- the exported solution, proofs included, is accepted by the Lean kernel (replay from an empty environment) and by
  nanoda.

The pairs cover all 467 frozen records of [`tools/frozen.tsv`](../tools/frozen.tsv): the 443
statements are the challenge theorems, and the 24 Book-level definitions are compared inside the closures of the
statements that use them.

## Reproducing the checks

Build the library and the pairs (`LaplacianGrowthAudit` is not a default target):

```bash
lake exe cache get
lake build LaplacianGrowthAudit
```

Check that the pairs are current and consistent, and elaborate a challenge on its own:

```bash
python3 -I LaplacianGrowthAudit/pairs.py --check
bash LaplacianGrowthAudit/check_standalone.sh --headers
bash LaplacianGrowthAudit/check_standalone.sh LaplacianGrowthAudit/IDLA/Challenge.lean
```

The last command is expected to end with `rc=0` and one `declaration uses 'sorry'` warning per theorem.

Build `leanprover/comparator` at `575674928e239f5bc452aab72d1dd7b0f1326494`, `lean4export` at the tag `v4.32.0` of
[`lean-toolchain`](../lean-toolchain), nanoda (`ammkrn/nanoda_lib`) at `6ae1f0cd962f081f6c423454c5da729d841236a7` and
landrun (`Zouuup/landrun`) at `811cfff51ceaf3d9843708aa6d22e9b84ccac8b4` (the steps are in
[`.github/workflows/comparator.yml`](../.github/workflows/comparator.yml)), then from the repository root:

```bash
COMPARATOR_BIN=<comparator> COMPARATOR_LANDRUN=<landrun> COMPARATOR_LEAN4EXPORT=<lean4export> \
  COMPARATOR_NANODA=<nanoda_bin> bash LaplacianGrowthAudit/run_comparators.sh IDLA
```

which prints `IDLA: OK (<seconds> s)` (and `comparator: 1 of 1 pairs OK`) when comparator exits 0, prints
`Your solution is okay!`, and nanoda accepts the solution. Without pair names the
script runs every pair; `--shard i/n` runs the pairs whose index is `i` modulo `n`, as the workflow does with `n = 8`.
One pair can also be run directly, with the three variables `COMPARATOR_LANDRUN`, `COMPARATOR_LEAN4EXPORT`,
`COMPARATOR_NANODA` exported as above:

```bash
lake env <comparator> LaplacianGrowthAudit/IDLA/comparator.json   # expect: Your solution is okay!
```
