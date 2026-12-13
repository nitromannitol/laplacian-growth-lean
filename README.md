# Discrete Laplacian Growth, Volume I, in Lean

[![CI](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/comparator.yml)

A machine-checked **Lean 4** formalization of Volume I of the book

> Ahmed Bou-Rabee, Lionel Levine and Yuval Peres,
> *Discrete Laplacian Growth: Sandpiles, Rotors, and DLA*, Volume I,
> cited at revision `65beea4` of its source (book line numbers in the Lean files refer to
> that revision).

The book's LaTeX source is not yet public. `65beea4`, and the older revisions some docstrings name (`202e94f`,
`e62dbdb`, `2b6269b`), are commits of that source.

Laplacian growth models build a random or deterministic cluster in a graph by moving particles until they settle, and
the shape of the cluster is governed by the Laplacian. Volume I develops the potential theory these models need, in
`ℝ^d` and in `ℤ^d` (harmonic and superharmonic functions, Green functions, Brownian motion and random walk, harmonic
measure), and then studies the models themselves: the divisible sandpile and its scaling limit in `ℤ^d`, internal DLA,
rotor aggregation, aggregation from two sources in `ℤ^2`, external DLA, the abelian sandpile, the divisible sandpile on
graphs, and rotor walk. The book proves its results from first principles, apart from a few standard facts it cites
(such as a consequence of the Jordan curve theorem).

## What is proved

**All of Volume I.** Every item of the eleven chapters of Volume I, that is every theorem-like environment and every
exercise, has a Lean statement and a Lean proof: the 248 items of the body (132 lemmas, 38 theorems, 28 propositions,
20 corollaries, 16 definitions, 11 examples, 3 remarks) and the 188 exercises, 436 items in all.
For a definition the Lean statement says that the library's object is the book's definition, and its proof unfolds
the library declarations (there is no printed proof to follow); the same holds for the few items without a printed
proof.

| Chapter (book file) | Body items | Exercises |
|---|---:|---:|
| Models of Laplacian Growth (`chapter-guided-tour.tex`) | 0 | 4 |
| Potential Theory in `ℝ^d` (`chapter-continuous-potential-theory.tex`) | 53 | 54 |
| Potential Theory in `ℤ^d` (`chapter-discrete-potential-theory.tex`) | 29 | 46 |
| Divisible Sandpile in `ℤ^d`: Single Source (`chapter-divisible-zd-scaling.tex`, `divisible-foundations.tex`) | 11 | 14 |
| Internal DLA in `ℤ^d`: Single Source (`chapter-idla-single-source.tex`) | 10 | 6 |
| Rotor Aggregation in `ℤ^d`: Single Source (`chapter-rotor-router-single-source.tex`) | 6 | 4 |
| Internal Aggregation in `ℤ^2`: Two Sources (`chapter-multiple-sources.tex`) | 8 | 2 |
| External DLA in `ℤ^d` (`chapter-external-dla.tex`) | 16 | 10 |
| Combinatorics of the Abelian Sandpile (`chapter-sandpile.tex`) | 43 | 18 |
| The Divisible Sandpile (`chapter-divisible-sandpile.tex`) | 26 | 19 |
| Rotor Walk on Graphs (`chapter-rotor-basic.tex`) | 46 | 11 |
| **Total** | **248** | **188** |

**Every statement is frozen.** The statements are `Prop` definitions in
[`LaplacianGrowth/Book/Statements/`](LaplacianGrowth/Book/Statements/), each with the book label, the book lines and,
where the Lean form needs one, the reading of the statement in its docstring. They are frozen: the Lean text of a statement is never
edited once recorded (a changed statement gets a successor `<name>_v2`),
[`tools/frozen.tsv`](tools/frozen.tsv) holds one hash of the `def` text (not of its docstring) for each of the 467 frozen blocks (443 statements and 24
Book-level definitions they use), and `python3 tools/frozen.py check` fails if one changed (it prints
`frozen: OK (467 statements)`, counting all 467 blocks). Each of the 443 statements is
proved by a Book theorem: the statements of the 436 items (the examples `E.poisson` and `E.poisson2` share one; the
unlabelled definition of lower semicontinuity, `chapter-continuous-potential-theory.tex` line 125, is stated as
`bridge_lowerSemicontinuousWithinAt_iff_seq`), the earlier forms of six statements whose successors `<name>_v2` state
the items, the other statement of the two-part exercise `x.reduced-laplacian-positive-definite` (part (a),
`x_reduced_laplacian_positive_definite_a`; the item's statement is part (b)), and one bridge
(`bridge_isMVHarmonicOn_iff_isHarmonicR`) between the two definitions of a harmonic function in `ℝ^d`.
(`l_lemma_toppling_inf_often_criteria_v2` replaced a draft before it was frozen and has no earlier form.)

**Standard axioms only.** No `sorry`, `admit`, `native_decide`, `axiom` or `unsafe` occurs in the Lean code (outside
comments) of [`LaplacianGrowth/`](LaplacianGrowth/) (`python3 tools/forbidden.py LaplacianGrowth`), and every theorem of the library
depends only on `propext`, `Classical.choice` and `Quot.sound` (`python3 tools/axioms.py` prints `#print axioms` for
every theorem and lemma and fails on any other axiom). Each of the 443 Book theorems has exactly the type `Statement.<name>`,
so it takes no hypothesis, in particular no other result of the book (the Book directories also hold eleven sanity
lemmas about Book-level definitions; they are not results of the book).

**Independent kernel replay.** [`LaplacianGrowthAudit/`](LaplacianGrowthAudit/) states every frozen statement as the type of a
challenge theorem (the challenge imports its Statements file, so the types are the frozen definitions themselves), one pair per Statements file, and the comparator workflow
([`.github/workflows/comparator.yml`](.github/workflows/comparator.yml)) runs
[leanprover/comparator](https://github.com/leanprover/comparator) on every pair: it checks that the Book theorems
prove exactly the frozen statements, with every definition they mention unchanged, from the three standard axioms, and
replays the proofs through the Lean kernel and through nanoda, an independent implementation of the Lean kernel. See
[`LaplacianGrowthAudit/README.md`](LaplacianGrowthAudit/README.md) and
[`LaplacianGrowthAudit/DESIGN.md`](LaplacianGrowthAudit/DESIGN.md). The comparator badge at the top shows the result of the
latest comparator run on `main` (94 pairs); the workflow is started by hand (it takes several hours over eight jobs),
so it may refer to an earlier commit than the CI badge.
Each challenge proves its theorems by an intentional `sorry` (the solution files prove them), so
`lake build LaplacianGrowthAudit` prints one `declaration uses 'sorry'` warning per challenge theorem (443);
`python3 tools/forbidden.py` checks `LaplacianGrowth/` only.

## How the statements map to the book

A book item is found from its `\label`:

- its statement is a `def <name> : Prop` in one of the files `LaplacianGrowth/Book/Statements/<Stem>.lean` (94 files,
  grouped by chapter and topic), whose docstring starts with the book label in backquotes and the book lines of the
  statement, followed by the reading of the statement where the Lean form needs one;
- its proof is `theorem <name> : Statement.<name>` under `LaplacianGrowth/Book/` (one directory per chapter,
  `Potential/` for both potential-theory chapters, `Definitions/` for most of the definitions), a short application of library
  theorems whose docstrings cite the book lines of the proof they formalize; `grep -rn 'theorem <name> '
  LaplacianGrowth/Book` finds it.

Nine items have no `\label`; their statements are named after the item (`rem_after_d_ballaverage`,
`cor_after_t_harnack`, `d_stabilization`, ...; the definition of lower semicontinuity is
`bridge_lowerSemicontinuousWithinAt_iff_seq`, above), and their docstrings begin by naming the item and its book lines.

Every book line number cited in the library and in the Book proofs refers to the pinned revision `65beea4`; the
docstrings of the frozen statements cite `65beea4` too. A citation names another revision only on purpose, for a
sentence that is history: a statement as frozen at an earlier pin and its successor, and part (ii) of
`l.finite-source-topplings` with its proof as printed at `2b6269b`.

The name `<name>` is usually the label with `.`, `-` and `:` replaced by `_` (`t.IDLAinner` is `t_IDLAinner`,
`x.finite-toppling-support` is `x_finite_toppling_support`).

The Lean proofs are written along the book's proofs, step by step and in the book's order, with the lemmas the book
cites. Where the printed text has an error, a statement or a proof departs from it at that place only: the docstring of
the Lean declaration says so (`ROUTE DEVIATION (erratum E-…)` for a proof). The errors found in the book while
formalizing it that the cited revision has not yet corrected are listed in [`ERRATA.md`](ERRATA.md); in short: one gap
in a printed bound (E-075, the `n³/(2d)` bound of `l.finite-source-topplings` (ii)). It is filled in the Lean at the
place where it occurs.

Docstrings use these marks: `FILL` for a step the book leaves to the reader, proved by the minimal argument;
`DIFFERENCE OF FORM` where the book's step is carried out on the library's objects in a form the book does not
literally print (same argument); `ROUTE DEVIATION (erratum E-…)` where the printed step has an error
([`ERRATA.md`](ERRATA.md): E-075). A reading ("reading:") is the interpretation of a book sentence recorded in the
statement's docstring.

## Building

The toolchain is pinned in [`lean-toolchain`](lean-toolchain) (Lean `v4.32.0`) and managed by
[elan](https://github.com/leanprover/elan). From the repository root:

```bash
lake exe cache get            # prebuilt Mathlib
lake build                    # the library LaplacianGrowth
lake build LaplacianGrowthAudit   # the comparator pairs (not a default target)
```

Besides the build, which must have no warnings, the CI workflow ([`build.yml`](.github/workflows/build.yml)) runs the
first four checks below and checks that no library file imports `Book`; the comparator workflow runs the last two:

```bash
python3 tools/forbidden.py LaplacianGrowth      # no sorry, admit, native_decide, axiom, ...
python3 tools/decl_length.py LaplacianGrowth    # every declaration under 200 lines
python3 tools/frozen.py check                   # the frozen statements are unchanged
python3 tools/axioms.py                         # standard axioms only
python3 -I LaplacianGrowthAudit/pairs.py --check  # the comparator pairs cover every frozen record
bash LaplacianGrowthAudit/check_standalone.sh --headers  # challenge and solution headers agree
```

To see the axioms of one theorem, run `#print axioms LaplacianGrowth.Book.<name>` in a file that imports its module.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4) at `81a5d257c8e410db227a6665ed08f64fea08e997`.
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at
  `99cfc20cb60d38c947523641e991a84350e77309`, for Brownian motion only, imported module by module.

Lake fetches both, and the packages Mathlib requires, at the revisions of
[`lake-manifest.json`](lake-manifest.json).

## Repository layout

```
LaplacianGrowth/
  Order/ Graph/ Lattice/   orders for termination, digraphs (Laplacian, Eulerian digraphs, spanning trees and the
                           matrix-tree theorem), the lattice ℤ^d with its balls and cubes
  Walk/ Potential/         random walk on digraphs; discrete potential theory on ℤ^d (harmonic functions, Green
                           function and potential kernel, Harnack, external harmonic measure)
  Continuum/               potential theory in ℝ^d (mean values, Newtonian and logarithmic potentials, Poisson
                           integral) and the bridge to Brownian motion
  Sandpile/ Divisible/     the abelian sandpile and the divisible sandpile (odometer, least action, stabilization)
  Stack/ Rotor/            stacks of instructions, rotor walks
  Growth/                  aggregation in ℤ^d: the divisible sandpile from one source, internal DLA, rotor
                           aggregation, external DLA (with the discrete Beurling estimate)
  MultipleSources/         aggregation in the plane from two sources (the comparison with the continuum limit)
  Percolation/             bond percolation on ℤ^2 (duality, Harris), for the recurrence of rotor walk
                           on ℤ^2 (`t.layer`, `t.square-recurrence`) and its exercises
  Book/Statements/         the frozen statements, one Prop per book item, by chapter
  Book/<Dir>/              the Book theorems, by chapter (and Definitions/)
LaplacianGrowth.lean       the root module, importing the whole library
LaplacianGrowthAudit/      the comparator pairs, one per Statements file, and their scripts
tools/                     the checks above; frozen.tsv, the hashes of the frozen statements
.github/workflows/         build.yml (CI), comparator.yml (comparator audit)
ERRATA.md                  the errors in the book found while formalizing it
lakefile.lean  lake-manifest.json  lean-toolchain  LICENSE
```

The library never imports `Book`; the Book layer restates the library's results in the book's words.

## Authors and citation

The Lean development is by Ahmed Bou-Rabee. The formalized book is Ahmed Bou-Rabee, Lionel Levine and Yuval Peres, *Discrete Laplacian Growth: Sandpiles, Rotors, and DLA*, Volume I. Built on Lean 4, Mathlib, Lake and the Lattice-Probability library.

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
