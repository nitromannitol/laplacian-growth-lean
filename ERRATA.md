# Errata: errors in the book found while formalizing it

*Discrete Laplacian Growth: Sandpiles, Rotors, and DLA*, Volume I, by Ahmed Bou-Rabee, Lionel Levine and Yuval Peres.

One line per error found while formalizing Volume I that the book (revision `65beea4`) has not yet corrected, most
serious first. Listed are gaps in printed proofs and omitted steps (at present one entry, E-075, a gap); errors already
corrected at `65beea4` are not. All line numbers refer to `65beea4`. Severity: S1 is a false statement or a gap the text
cannot close; S2 a misleading or ambiguous passage, or a missing hypothesis or step; S3 notation, wording, a
cross-reference, or a proof-route note with no mathematical problem.

Each entry is filled in the Lean at the place where it occurs, and the docstring of the Lean declaration there names
the entry (`ROUTE DEVIATION (erratum E-075)`, where the Lean proof departs from the printed one).

| id | item | severity | what is wrong | fix |
|---|---|---|---|---|
| E-075 | `l.finite-source-topplings` (ii) | S2 gap | the last step of the proof of the bound `n³/(2d)` (`chapter-divisible-zd-scaling.tex` line 466), "`M_t ≤ ∑_{w∈W} σ_t(w)\|w\|²`", fails: `M_t` also counts grains next to `W` (`d = 1`, `n = 2`: `2 ≤ 0`) | every grain lies in `W` or next to it, hence within distance `\|W\|` of `0`; if `\|W\| ≤ n` this is at most `n`; if `\|W\| = n+1`, then by (i) all `n` grains end in `W`, within distance `n`; so `2dt = M_t ≤ n·n² = n³` |

## Other identifiers cited in the Lean

The docstrings also cite the identifiers below. None of them is an error of the book: no change to the book was needed
for any of them, and the book at `65beea4` prints the argument as the Lean follows it. They record either a proof that was
first written along another route and then reworked to follow the book (E-001, E-003), a routine construction the book
names with its reason and the Lean writes out (E-005, marked `FILL`), an accepted rephrasing of a printed argument
(E-007, marked `DIFFERENCE OF FORM`), or another `DIFFERENCE OF FORM`: a printed step carried out on the library's objects in a form the
book does not literally print, with the same argument (all others).

- E-001: `l.size` (`chapter-sandpile.tex`): the Lean proof was reworked to count the cosets by volume, as printed.
- E-003: `l.finite-sandpile-stabilizes` (`chapter-sandpile.tex`): the Lean proof was reworked to use the printed lexicographic order of distances.
- E-005: `l.recurrent-rotors-acyclic` (`chapter-rotor-basic.tex`): fill: the book's reason, "every vertex has a directed path to the sink" (lines 503-504), made explicit: each rotor points along the first edge of a shortest path to the sink.
- E-007: `l.rotor-cycle-reversal` (`chapter-rotor-basic.tex`): the printed argument (a spanning tree, the one new cycle, injectivity), phrased differently in the Lean.
- E-009: `l.rotor-recurrence-start-independent`, `x.fin.rotormechanism.differ` (`chapter-rotor-basic.tex`): form: the abelian property applied in its library form (locally finite digraphs) on the whole split graph, without the book's implicit restriction to a finite digraph.
- E-033: `l.finite-source-topplings` (i) (`chapter-divisible-zd-scaling.tex`): form: "the last grain that crosses it" (the library's sandpiles have heights, not individual grains).
- E-034: `x.recurrent-edge-bound` (solutions): form: grains remaining at a site, counted by mass balance after its last toppling.
- E-035: `x.openhalfline`, `x.lowersemiinfimumattained`, `x.supremumoflsc`, `x.supremumofcontinuous` (solutions): form: lower semicontinuity by sequences, reached from Mathlib's definition through the library lemma `LscExercises.lowerSemicontinuousWithinAt_iff_seq`.
- E-036: `x.liminf` (solutions): form: the balls `𝔹(x, 1/(n+1))`, sequences being indexed from `0`.
- E-037: `x.supremumofcontinuous` (solutions): form: `arctan` extended to `[-∞, +∞]`; `δ` from Mathlib's lower semicontinuity.
- E-038: `x.laplacian.finitegraph` (solutions): form: the expected number of visits written as a sum of probabilities.
- E-039: `x.aboveharmonic` (solutions): form: the discrete minimum principle in the form of `Statement.l_discreteMP`.
- E-040: `x.selfadjoint` (solutions): form: `𝒯_i^* = 𝒯_i⁻¹` as the two identities of inner products (no adjoint object).
- E-042: `t.continuum-beurling` (`chapter-continuous-potential-theory.tex`): form: the bound on `E_z log||Z_{T_n}| - t|`.
- E-043: `l.harmonic-exit` (`chapter-continuous-potential-theory.tex`): form: the expectations `E_z h(Z_{T_k})`.
- E-044: `l.harmonic-exit`: form: "uniformly distributed on that circle given the path up to time `T_k`".
- E-045: `l.harmonic-exit`: form: "Fix `z ∈ D`" (the motion from `z` as `z` plus the motion from `0`).
- E-046: `x.spherical-measure-smoothing` (solutions): form: "by rotational invariance" (solution, `chapter-solutions.tex` lines 290-292), read as the invariance under orthogonal maps that the book states at `chapter-continuous-potential-theory.tex` line 524; a reflection carries one point of the sphere to another, which also covers `d = 1`.
- E-047: `t.dirichletconvergenceC2` (`chapter-discrete-potential-theory.tex`): form: the graph `δℤ^d`.
- E-048: `t.harmonicsmooth` (`chapter-continuous-potential-theory.tex`): form: "the dominated convergence theorem applies".
- E-049: `l.harmonic-holomorphic-composition` (`chapter-continuous-potential-theory.tex`): form: "integrating along a path in `Ω` from `z_0` to `z`".
- E-050: `l.potential-regularity` (b) (`chapter-continuous-potential-theory.tex`): form: "differentiate twice under the integral sign".
- E-052: `x.supremumofcontinuous` (solutions): form: the infimum `f_n(x) = inf_{y∈K} {ψ(y) + n|x − y|}` as an infimum in `ℝ`.
- E-053: `x.square-mu-harmonic` (solutions): form: `E f(U)` for `U` of law `μ` written as `∫ f dμ`.
- E-054: `x.square-mu-harmonic` (solutions): form: the Taylor expansion of a polynomial, monomial by monomial.
- E-056: `x.superharmonicinonedimension` (solutions): form: concavity of an `ℝ ∪ {+∞}`-valued function, in chord form.
- E-057: `x.finite-toppling-support` (solutions): form: first toppling times of an infinite sequence, read in a finite prefix.
- E-058: `x.idla-line` (solutions): form: `Y_n = a_n − b_n` through its square on the interval event.
- E-061: `t.beurling-projection`, `l.reflection` (`chapter-continuous-potential-theory.tex`): form: the hitting probability `h_x(E)` for the law of `x` plus the motion from `0`.
- E-062: `c.projection-beurling` (`chapter-continuous-potential-theory.tex`), `x.sharp-continuum-beurling` (solutions): form: the escape probability `P_y{τ_r < τ_K}` (in the exercise `P_y{τ_R < τ_{K₀}}`) written as `1 − h_y` with the law-level `h_y` of E-061, and the printed strong Markov property (at `τ_1` in the corollary, at `τ_r` in the exercise) stated for `h`.
- E-063: `c.projection-beurling`, `x.sharp-continuum-beurling`: form: rotation invariance at the law level, and the motions from `-1` (in the exercise also from `-r`), realised as translates of the given motion.
- E-064: `t.layer`, `x.percolation-annulus-cycle` (solutions): form: the parity property (P) cited from the Jordan curve theorem, proved for each discrete instance by a mod-2 count.
- E-065: `t.layer`, `x.percolation-annulus-cycle` (solutions): form: "by the Jordan curve theorem `z` lies inside this cycle", by the odd crossing count of the ray.
- E-066: `t.square-recurrence` (`chapter-rotor-basic.tex`): form: "the directions inside the cycle", by ray parity.
- E-067: `t.square-recurrence` (`chapter-rotor-basic.tex`): form: the cycle of Step 1 with odd ray parity at the origin.
- E-068: `x.harmonic-polynomial-growth` (solutions): form: `D^α` for a multi-index as derivatives along a word of directions.
- E-069: `x.optional.stopping.simple` (solutions): form: martingales and stopping times for the filtration of the walk's instructions.
- E-070: `x.greenunique` (solutions): form: the martingale `u(X_{n∧τ_K})` as the library's compensated martingale, stopped.
- E-071: `x.transient-harmonic-measure` (solutions): form: the path reversal in kernel form.
- E-072: `x.harmonic-compactness` (solutions): form: harmonicity reached from the mean value property.
- E-073: `x.planardualiso` (solutions): form: the circulation along closed walks of the dual, for the plane graph given with its dual; the solution's topological step (a simple closed dual walk separates the vertices of `G`) enters through the field `dual_cycle` of the statement's plane-dual structure (every circulation of the dual is a difference of a function on `G`), since no plane embedding exists in the library.
- E-074: `t.divsand-bounded-degree` (`chapter-divisible-sandpile.tex`): form: the martingale of revealed masses.
- E-076: `p.finvol` (`chapter-divisible-sandpile.tex`): form: eq:voltageidentity at the bounded times `τ_{A^c} ∧ n` and a limit (stopping times are `ℕ`-valued on every path).
