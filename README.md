# Discrete Laplacian Growth in Lean

[![CI](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/build.yml/badge.svg?branch=main)](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/comparator.yml/badge.svg?branch=main)](https://github.com/nitromannitol/laplacian-growth-lean/actions/workflows/comparator.yml)

This repository formalizes the rough draft of the following textbook in Lean 4.

> Ahmed Bou-Rabee, Lionel Levine and Yuval Peres,
> *Discrete Laplacian Growth: Sandpiles, Rotors, and DLA*.

The eleven chapters listed below contain 248 results, definitions, examples and remarks, and 188 exercises.
All 436 items have a Lean statement and proof. Each proof uses only the three standard axioms, and no proof
assumes another result of the book.

## The book

In a Laplacian growth model, particles move through a graph until they settle, and the shape of the resulting cluster
is governed by the Laplacian. The book first develops the potential theory that these models need, in `ℝ^d` and in
`ℤ^d`: harmonic and superharmonic functions, Green functions, Brownian motion and random walk, and harmonic measure. It
then studies the models: the divisible sandpile and its scaling limit in `ℤ^d`, internal DLA, rotor aggregation,
aggregation from two sources in `ℤ^2`, external DLA, the abelian sandpile, the divisible sandpile on graphs, and rotor
walk. The book proves its results from first principles, except for a few standard facts that it cites, such as a
consequence of the Jordan curve theorem.

The LaTeX source of the book is not public. [`CONTRIBUTING.md`](CONTRIBUTING.md) says which revision of it the line
numbers in the Lean files refer to.

## What is proved

| Chapter | Source file | Body items | Exercises |
|---|---|---:|---:|
| Models of Laplacian Growth | `chapter-guided-tour.tex` | 0 | 4 |
| Potential Theory in `ℝ^d` | `chapter-continuous-potential-theory.tex` | 53 | 54 |
| Potential Theory in `ℤ^d` | `chapter-discrete-potential-theory.tex` | 29 | 46 |
| Divisible Sandpile in `ℤ^d`: Single Source | `chapter-divisible-zd-scaling.tex`, `divisible-foundations.tex` | 11 | 14 |
| Internal DLA in `ℤ^d`: Single Source | `chapter-idla-single-source.tex` | 10 | 6 |
| Rotor Aggregation in `ℤ^d`: Single Source | `chapter-rotor-router-single-source.tex` | 6 | 4 |
| Internal Aggregation in `ℤ^2`: Two Sources | `chapter-multiple-sources.tex` | 8 | 2 |
| External DLA in `ℤ^d` | `chapter-external-dla.tex` | 16 | 10 |
| Combinatorics of the Abelian Sandpile | `chapter-sandpile.tex` | 43 | 18 |
| The Divisible Sandpile | `chapter-divisible-sandpile.tex` | 26 | 19 |
| Rotor Walk on Graphs | `chapter-rotor-basic.tex` | 46 | 11 |
| **Total** | | **248** | **188** |

The 248 body items are 132 lemmas, 38 theorems, 28 propositions, 20 corollaries, 16 definitions, 11 examples and 3
remarks.

### Proposed additions

These results are not among the items counted above.

**Point sources without partially filled sites** (`x.no-partial-sites-new`). In the divisible sandpile on `ℤ^d`, `d ≥ 2`,
a site holds mass at most `1` and passes any excess in equal parts to its neighbours. Start with mass `m > 0` at the
origin and topple in any order that visits every site infinitely often. A site is *partially filled* if its final mass is
neither `0` nor `1`.

- No site is partially filled if and only if `m = 1` or `m = 2d + 1`.
- If `m > 2d + 1`, at least `2d` sites are partially filled.
- If `m = 2d² + d + 1`, the partially filled sites are exactly the `2d` sites `±2e_i`.

**Explosion at mean one** (`t.divsand-transitive-critical`). Let `G` be an infinite, connected, locally finite, simple,
undirected, vertex-transitive graph. Let the masses of the sites be independent with a common law that is integrable, has
mean `1` and is not constant. Then the probability that the configuration stabilizes is `0`.

**Rotor aggregation with all rotors North** (`t.rotor-north`, `c.rotor-north-settling`;
`chapter-rotor-north-temporary.tex`, not yet checked by the authors). In `ℤ^2`, with rotors that turn clockwise and all
point North at the start, and with `n` particles released at the origin, let `A_n` be the occupied set and `r = √(n/π)`.
There is a constant `C` such that for every `n ≥ 1` each site with `|x| < r − C` has emitted a particle, and `A_n` is
contained in `{|x| < r + C}`. Moreover the `j`-th particle stops at a site `x_j` with `||x_j| − √(j/π)| ≤ C + 1`, for
every `j ≥ 1`. The Lean proof takes another route than the chapter (see the proof notes).

**Logarithmic fluctuations of internal DLA** (`t.idla-log`, `c.idla-log-as`; `chapter-idla-log-temporary.tex`, not yet
checked by the authors). Let `A_n` be the internal DLA cluster of `n` particles started at the origin of `ℤ^d`, `d ≥ 2`,
let `r` be the radius of the ball of volume `n` in `ℝ^d`, and let `B_s = {y ∈ ℤ^d : |y| < s}`. Put
`m = K log r` if `d = 2` and `m = K √(log r)` if `d ≥ 3`.

- For every `p > 0` there are `K > 0` and `n₀`, depending only on `d` and `p`, such that for every `n ≥ n₀` the inclusions
  `B_{r−m} ⊆ A_n ⊆ B_{r+m}` hold with probability at least `1 − r^{−p}`.
- There is `K > 0`, depending only on `d`, such that almost surely both inclusions hold for all large `n`.

The theorem is due to Jerison, Levine and Sheffield and to Asselah and Gaudillière. The chapter gives a different proof.

The statement of each item is a `def <name> : Prop` in
[`LaplacianGrowth/Book/Statements/`](LaplacianGrowth/Book/Statements/), and its proof is a theorem
`<name> : Statement.<name>` under [`LaplacianGrowth/Book/`](LaplacianGrowth/Book/). The type of each such theorem is
exactly its statement, so it takes no hypothesis. For a definition, the statement says that the library's object is
the book's definition, and the proof unfolds the library's declarations. Every other proof follows the book's proof
step by step and in the book's order, with the lemmas that the book cites, except for the few items that the book does
not prove.

The statement files hold 460 statements, each proved by a theorem of the same name. They are the statements of the 436
items, except that the examples `E.poisson` and `E.poisson2` share one statement, together with:

- seventeen statements for the proposed additions;
- the earlier forms of six corrected statements, kept beside their successors `<name>_v2`, which state the book items;
- part (a) of the two-part exercise `x.reduced-laplacian-positive-definite`, whose part (b) is the item;
- the equivalence `bridge_isMVHarmonicOn_iff_isHarmonicR` of the two definitions of a harmonic function in `ℝ^d`.

The item `l.lemma-toppling-inf-often-criteria` is stated only as `l_lemma_toppling_inf_often_criteria_v2`. The Book
directories also hold eleven lemmas about the book-level definitions that are not results of the book.

Statements do not change once recorded. [`tools/frozen.tsv`](tools/frozen.tsv) holds a hash of the Lean text, without
the docstring, of each of 484 blocks: the 460 statements and the 24 book-level definitions that they use.
`python3 tools/frozen.py check` fails if one of them changes.

## Reading the proofs

The docstrings explain how the Lean proofs follow the book. A `FILL` supplies a step left to the reader.
A `DIFFERENCE OF FORM` uses the same argument with the definitions in the Lean library. A line beginning
with `reading:` explains how a sentence in the book is interpreted in Lean.

The [proof notes](PROOF-NOTES.md) give details for individual results.

## Finding a book item in the Lean

The Lean name of a labelled item is usually its `\label` with `.`, `-` and `:` replaced by `_`: `t.IDLAinner` is
`t_IDLAinner`, and `x.finite-toppling-support` is `x_finite_toppling_support`.

- The statement is in one of the 98 files `LaplacianGrowth/Book/Statements/<Stem>.lean`, grouped by chapter and topic.
  Its docstring begins with the book label and the book lines of the statement.
- The proof is under `LaplacianGrowth/Book/`, in one directory per chapter. Both potential theory chapters are in
  `Potential/`, and most definitions are in `Definitions/`. The docstrings of the proofs cite the book lines of the
  printed proof, and `grep -rn 'theorem <name> ' LaplacianGrowth/Book` finds a proof.

Nine items have no `\label`. Their statements are named after the item, for example `rem_after_d_ballaverage`,
`cor_after_t_harnack` and `d_stabilization`, and their docstrings begin by naming the item and its book lines. The
unlabelled definition of lower semicontinuity, at line 125 of `chapter-continuous-potential-theory.tex`, is stated as
`bridge_lowerSemicontinuousWithinAt_iff_seq`.

## Checking the proofs

- **No `sorry`.** No `sorry`, `admit`, `native_decide`, `axiom` or `unsafe` occurs in the Lean code of
  [`LaplacianGrowth/`](LaplacianGrowth/), and the CI build fails on any warning.
- **Standard axioms only.** [`tools/axioms.py`](tools/axioms.py) prints the axioms of every theorem and lemma of the
  library, and fails on any axiom other than `propext`, `Classical.choice` and `Quot.sound`.
- **Independent check of the statements.** [`LaplacianGrowthAudit/`](LaplacianGrowthAudit/) holds 98 comparator
  pairs, one for each statements file. A challenge imports its statements file, states every statement of that file
  as the type of a theorem, and proves it by an intentional `sorry`; the matching solution proves it from the library.
  [leanprover/comparator](https://github.com/leanprover/comparator) checks that the Book theorems prove exactly these
  statements, with every definition they mention unchanged and only the standard axioms, and it replays the proofs
  through the Lean kernel and through nanoda, another implementation of the Lean kernel. Building
  `LaplacianGrowthAudit` therefore prints one `declaration uses 'sorry'` warning for each of the 460 challenge
  theorems. The design is described in [`LaplacianGrowthAudit/README.md`](LaplacianGrowthAudit/README.md) and
  [`LaplacianGrowthAudit/DESIGN.md`](LaplacianGrowthAudit/DESIGN.md).
- **Continuous integration.** The **CI** workflow builds the library, runs the first four checks below, and checks
  that no library file imports `Book`; it does not run on changes to documentation alone. The **Comparator audit**
  workflow runs the last two checks and the comparator on all 98 pairs. It is started by hand and takes several hours
  over eight jobs, so its badge can refer to an earlier commit than the CI badge.

## Building

Install [elan](https://github.com/leanprover/elan). The toolchain, Lean `v4.32.0`, is pinned in
[`lean-toolchain`](lean-toolchain). From the repository root:

```bash
lake exe cache get                # prebuilt Mathlib
lake build                        # the library LaplacianGrowth
lake build LaplacianGrowthAudit   # the comparator pairs, not a default target
```

The checks:

```bash
python3 tools/forbidden.py LaplacianGrowth               # no sorry, admit, native_decide, axiom or unsafe
python3 tools/decl_length.py LaplacianGrowth             # every declaration under 200 lines
python3 tools/frozen.py check                            # the statements are unchanged
python3 tools/axioms.py                                  # standard axioms only
python3 -I LaplacianGrowthAudit/pairs.py --check         # the comparator pairs cover every statement
bash LaplacianGrowthAudit/check_standalone.sh --headers  # challenge and solution headers agree
```

To see the axioms of one theorem, run `#print axioms LaplacianGrowth.Book.<name>` in a file that imports its module.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4) at `81a5d257c8e410db227a6665ed08f64fea08e997`.
- [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability) at
  `99cfc20cb60d38c947523641e991a84350e77309`, imported module by module, for Brownian motion only.

Lake fetches both, and the packages that Mathlib requires, at the revisions in
[`lake-manifest.json`](lake-manifest.json).

## Repository layout

```
LaplacianGrowth/
  Order/ Graph/ Lattice/   orders for termination; digraphs: Laplacian, Eulerian digraphs, spanning trees and
                           the matrix-tree theorem; the lattice ℤ^d with its balls and cubes
  Walk/ Potential/         random walk on digraphs; discrete potential theory on ℤ^d: harmonic functions,
                           Green function and potential kernel, Harnack inequality, external harmonic measure
  Continuum/               potential theory in ℝ^d: mean values, Newtonian and logarithmic potentials,
                           Poisson integral, and the connection with Brownian motion
  Sandpile/ Divisible/     the abelian sandpile and the divisible sandpile: odometer, least action, stabilization
  Stack/ Rotor/            stacks of instructions, rotor walk
  Growth/                  aggregation in ℤ^d: the divisible sandpile from one source, internal DLA, rotor
                           aggregation, external DLA with the discrete Beurling estimate
  MultipleSources/         aggregation in the plane from two sources and the comparison with its continuum limit
  Percolation/             bond percolation on ℤ^2: duality and Harris's inequality, for the recurrence of rotor
                           walk on ℤ^2 in t.layer and t.square-recurrence and their exercises
  Book/Statements/         the statements, one Prop for each book item, by chapter
  Book/<Dir>/              the proofs of the statements, by chapter, and Definitions/
LaplacianGrowth.lean       the root module, which imports the whole library
LaplacianGrowthAudit/      the comparator pairs, one for each statements file, and their scripts
tools/                     the checks above, and frozen.tsv, the hashes of the statements
.github/workflows/         build.yml for CI, comparator.yml for the comparator audit
PROOF-NOTES.md             notes on how the Lean proofs follow the book
lakefile.lean  lake-manifest.json  lean-toolchain  LICENSE
```

The library never imports `Book`. The Book layer restates the results of the library in the words of the book.

## How this was built

The Lean code was written with AI assistance, using language models, under the direction of Ahmed Bou-Rabee. Every
proof is checked by the Lean kernel.

## Authors and citation

The book is by **Ahmed Bou-Rabee**, **Lionel Levine** and **Yuval Peres**. The Lean development is by **Ahmed
Bou-Rabee**. It is built on [Lean 4](https://lean-lang.org), [Mathlib](https://github.com/leanprover-community/mathlib4)
and the library [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability).

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
