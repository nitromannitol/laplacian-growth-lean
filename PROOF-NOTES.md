# Notes on the proofs

The identifiers below appear in the Lean docstrings for *Discrete Laplacian Growth* by Ahmed Bou-Rabee,
Lionel Levine and Yuval Peres. The notes describe how the formal proofs implement the arguments in the book.
Line numbers refer to revision `65beea4` unless otherwise indicated.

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

## Proposed additions of December 2026

**Point sources with no partially filled sites** (`x.no-partial-sites-new`; `LaplacianGrowth/Divisible/PartialSites/`).
For `m ≤ 2d+1` the odometer is found in closed form, and for `m = 2d²+d+1` a given function is checked to be the
odometer by uniqueness of the finitely supported solution of the odometer conditions. For `m > 2d+1` take, among the
sites with positive odometer, one that is extremal in a signed coordinate direction and then in a second coordinate. The
next site in the first direction receives mass from that site only, and its final mass lies strictly between `0` and `1`.
The `2d` signed directions give `2d` sites.

**Explosion at mean one** (`t.divsand-transitive-critical`; `LaplacianGrowth/Divisible/CriticalExplosion/`). Suppose that
the configuration stabilizes with positive probability. By ergodicity it does so almost surely, and by `p.cden` the final
masses are all `1`. Take two independent copies `σ` and `τ`. Every configuration equal to `τ` on a finite set and to `σ`
elsewhere also has the law of `σ`; comparing their odometers along an exhaustion shows that `1 + (σ − τ)_+`
stabilizes. These masses are i.i.d. with mean above `1`, which contradicts `p.notstab`.

Credit. The step of resampling masses and comparing two configurations that both stabilize to `1` is the idea of
Lemma 4.4 of Levine, Murugan, Peres and Ugurcan (*The divisible sandpile at critical density*, arXiv:1501.07258),
extended from one vertex to all vertices. The fact that a stabilizing configuration of mean `1` stabilizes to the
constant `1` is also theirs. Earlier results on explosion at mean one: the same paper (finite positive variance; and
every law on recurrent vertex-transitive graphs), Cipriani, Hazra and Ruszel (arXiv:1610.09863; symmetric heavy
tails), and Bou-Rabee, Peres and Sava-Huss (arXiv:2604.13968; bounded degree, with finite positive variance or a
symmetric law). The theorem here covers every integrable law of mean `1` that is not constant, including transient
graphs, infinite variance and laws that are not symmetric, for vertex-transitive graphs only.

**Rotor aggregation with all rotors initially North** (`t.rotor-north`, `c.rotor-north-settling`;
`LaplacianGrowth/Rotor/Aligned/`). The statements are those of the temporary chapter, which the authors have not yet
checked. The Lean proof does not follow the chapter's proof. Let `D` be the largest radial error for `n` particles. The
number of departures, divided by four, is compared with the solution of the obstacle problem for the disk; the
difference solves a Laplace equation whose right-hand side is the divergence of a bounded field. This field averages
out near the circle: the average is computed for periodic patterns of rotors and carried over to the aggregate by an
energy inequality, which uses that the net flows are integers and that the last rotors form no cycle. So the difference
is close to an affine function on every scale, and the sum of the changes of the slope over all scales is bounded. If
`D` were unbounded, the aggregates near a point of largest error, rescaled by `D`, would have a limit; the limit
satisfies an equation in the plane whose only solution has no radial error. The corollary follows from the theorem and
from the fact that releasing the particles one at a time gives nested aggregates that grow by one site. No theorem from
the literature is assumed.

**Logarithmic fluctuations of internal DLA** (`t.idla-log`, `c.idla-log-as`; `LaplacianGrowth/Growth/IDLA/Log/`). The
statements are those of the temporary chapter, which the authors have not yet checked. The theorem is known (Jerison,
Levine and Sheffield; Asselah and Gaudillière); only the proof is new, and its text has not been refereed. The basic
tool is a product over the sites where the particles settle: for a function `f` that is superharmonic on a finite set,
the product of `f(Y)/f(0)` over these sites has mean at most one. To bound the inner error one takes `f` to be one minus
a small multiple of the Green function of a ball with its pole at a given site, and the product is large when that site
stays vacant. For the outer error the particles that leave the ball of radius `r + m` are paused, and one has to show
that with high probability none is. At a first pause, at a site `z`, there are three cases: some site of the inner ball
is vacant, the cluster has few sites near `z`, or it has many there. The first case is the inner bound. The second is a
thin tentacle: in a thinly occupied cube one finds sparsely occupied shells, a walk that reaches such a shell has a
small chance to cross it without leaving the occupied sites, and a product of weights for these trials shows that the
particles rarely reach the middle of the cube while the cube stays thin. In the third case the product with `f` one plus
a small multiple of the Green function, with the pole just beyond `z`, is exponentially large. A sum over the sites `z`
gives the bound, and the Borel–Cantelli lemma gives the almost sure statement. No theorem from the literature is
assumed.
