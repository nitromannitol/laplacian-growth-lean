import LaplacianGrowth.MultipleSources.Defs

/-!
# Statements: `chapter-multiple-sources.tex`, without the stack objects (frozen)

One `Prop` per labelled result of the chapter that does not need stacks of instructions, in book order (book pin
`65beea4`): `t.ms-oval`, `l.ms-potential-c1`, `l.ms-domain-continuity`, `l.ms-comparison`, `l.ms-growth`. Docstring line
numbers are lines of `chapter-multiple-sources.tex` of `65beea4`: the `\label` line, then the lines of the statement.
Definitions in `LaplacianGrowth/MultipleSources/Defs.lean`. Not here (they wait for the stack and aggregation
definitions): `t.multiple-sources`, `l.ms-rotor-inner`, `l.ms-rotor-density`, and the two exercises.

Readings common to all statements:

* The plane is `ℂ` (book line 29). `𝒢` and `𝒢σ` are `cGreen` and `cPotential`, the library's `contGreen 2` and
  `contPotential 2` read through the isometry `planarEquiv : ℂ ≃ₗᵢ[ℝ] EucSpace 2`.
* The book's `𝒢(0) = +∞` is the library's `0`. `w_a` and `U_q` are real valued with a junk value at the sources, so
  every statement about them is made away from the sources (where the book's value is a real number); that the sources
  belong to the shape is a conjunct of `t_ms_oval` (proved as `ofReal_mem_oval`), and `zero_mem_limitShape_and_mem`
  proves it for `Ω(q)`.
* "For all sufficiently large `n`" is `∃ N, ∀ n ≥ N`; "`O_η(√n)` uniformly in `x`" is a constant depending on `η` (and on the
  fixed `p`, `(b_n)`).
* `ℤ²` is the library's `Fin 2 → ℤ` with `zd 2` its lattice digraph, `Δ = (zd 2).laplacian`, and `\dgreen` is `zdGreen 2`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### Section `s.ms-oval`: the potential of the limit shape -/

/-- `t.ms-oval` (65beea4 line 157, statement lines 157-167): let `a ≥ 0`. Then `𝒪_a` has area two, and `w_a` is
nonnegative, positive exactly on `𝒪_a`, and continuously differentiable away from the two sources. Moreover `w_a` and
`∇w_a` vanish on `ℂ ∖ 𝒪_a`. If `a < r₀`, then the boundary of `𝒪_a` consists of the points `x + iy ≠ 0` with `x, y ∈ ℝ`
satisfying `(x² + y²)² - 2 r₀² (x² + y²) - 2 a² (x² - y²) = 0` (`eq:ms-quartic`, line 163).

(reading: at the sources `±a` the book's value is `w_a(±a) = +∞` (line 300), so `w_a` is positive there and, "positive
exactly on `𝒪_a`", the sources are points of `𝒪_a`: this is the conjunct `(a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a`
(proved in the library as `ofReal_mem_oval`). The Lean `w_a` has a junk value at the sources, so nonnegativity and
"positive iff in `𝒪_a`" are asserted for `z ≠ ±a` only. "Continuously differentiable away from the sources" is `ContDiffOn ℝ 1` on
`{z ≠ ±a}`, an open set containing the boundary of `𝒪_a`; "`∇w_a` vanishes" is `HasFDerivAt (w_a) 0 z`, so that no
junk value of `fderiv` is used. "Area two" is the Lebesgue measure of `ℂ`, `volume (𝒪_a) = 2` in `ℝ≥0∞`.) -/
def t_ms_oval : Prop :=
  ∀ a : ℝ, 0 ≤ a →
    volume (oval a) = 2 ∧
    ((a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a) ∧
    (∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)) ∧
    ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} ∧
    (∀ z : ℂ, z ∉ oval a → potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z) ∧
    (a < r₀ → frontier (oval a) =
      {z : ℂ | z ≠ 0 ∧ (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) = 0})

/-- `l.ms-potential-c1` (65beea4 line 187, statement lines 187-194): let `σ` be a bounded measurable function on `ℝ²`
with bounded support. Then `𝒢σ` is continuously differentiable, and `∇𝒢σ(x) = ∫ ∇𝒢(x - y) σ(y) dy`.

(reading: `ℝ² = ℂ`; the gradient is the derivative `fderiv ℝ`, a linear form `ℂ →L[ℝ] ℝ`, and the formula is an equality
of such linear forms, the integral being the Bochner integral in the Banach space `ℂ →L[ℝ] ℝ`. The book's formula
presupposes that the integral exists (the kernel `|∇𝒢(z)| = (2π|z|)⁻¹` is locally integrable, line 197), so the
Lean statement also asserts that the integrand is integrable, for every `x`. The integrand is evaluated at the null set
`y = x`, where `𝒢` is not differentiable and `fderiv` is the junk value `0`, which does not matter.) -/
def l_ms_potential_c1 : Prop :=
  ∀ σ : ℂ → ℝ, Measurable σ → (∃ M : ℝ, ∀ z, |σ z| ≤ M) → Bornology.IsBounded (Function.support σ) →
    ContDiff ℝ 1 (cPotential σ) ∧
    ∀ x : ℂ, Integrable (fun y : ℂ => σ y • fderiv ℝ cGreen (x - y)) ∧
      fderiv ℝ (cPotential σ) x = ∫ y : ℂ, σ y • fderiv ℝ cGreen (x - y)

/-! ### Section `s.ms-oval`, continued: continuity in the sources and a quadratic bound -/

/-- `l.ms-domain-continuity` (65beea4 line 330, statement lines 330-346): let `q ∈ ℂ`. (i) If `q_n → q` in `ℂ`, then for
every `η > 0` and all sufficiently large `n` we have `Ω(q)_η ⊂ Ω(q_n) ⊂ Ω(q)^η`, and `U_{q_n} → U_q` uniformly on compact
sets disjoint from `{0, q}`. (ii) The set `Ω(q)` contains the disks of radius `r₀` about `0` and `q`. (iii) For every
`w ∈ ∂Ω(q)` and every `z` with `|z - w| < r₀/4`, `0 ≤ U_q(z) ≤ 6 |z - w|²` (`eq:ms-quadratic`, line 341).

(reading: the disks in (ii) are the open disks (`Ω(q)` is open, and for `|q| ≥ 2 r₀` it is the union of two open disks
of radius `r₀`); `U_{q_n}` and `U_q` have their junk value at their sources `0, q_n` and `0, q`, which lie outside every
compact set `K` of (i) for `n` large (`q_n → q ∉ K`), and `TendstoUniformlyOn` only asks for large `n`; in (iii)
the point `z` is at distance `> 3 r₀/4` from the sources by (ii), so `U_q(z)` is not a junk value. "Sufficiently
large `n`" is `∃ N, ∀ n ≥ N`, for each `η`.) -/
def l_ms_domain_continuity : Prop :=
  ∀ q : ℂ,
    (∀ qn : ℕ → ℂ, Tendsto qn atTop (𝓝 q) →
      (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
        innerNbhd (limitShape q) η ⊆ limitShape (qn n) ∧ limitShape (qn n) ⊆ outerNbhd (limitShape q) η) ∧
      ∀ K : Set ℂ, IsCompact K → Disjoint K {0, q} →
        TendstoUniformlyOn (fun n => potentialU (qn n)) (potentialU q) atTop K) ∧
    (Metric.ball (0 : ℂ) r₀ ⊆ limitShape q ∧ Metric.ball q r₀ ⊆ limitShape q) ∧
    ∀ w ∈ frontier (limitShape q), ∀ z : ℂ, dist z w < r₀ / 4 →
      0 ≤ potentialU q z ∧ potentialU q z ≤ 6 * dist z w ^ 2

/-! ### Section `s.ms-sandpile`: the comparison function and the growth lemma -/

/-- `l.ms-comparison` (65beea4 line 457, statement lines 457-474), in the setting of `t.multiple-sources` (lines 79-81,
419-421): `p ∈ ℝ²` and `b_n ∈ ℤ²` with `b_n/√n → p`; `p_n = b_n/√n`, `F_n` the comparison function (lines 436-439). There
is a constant `C`, independent of `n`, with the following properties. (i) For every fixed `η > 0`, uniformly over sites
`x` at distance at least `η√n` from both sources, `F_n(x) = n U_{p_n}(x/√n) + O_η(√n)` (`eq:ms-comparison`,
line 462). (ii) Let `x` be a site at distance `r ≤ √n` from the nearer source. Then
`F_n(x)/n ≥ (2π)⁻¹ log(√n/(1 + r)) - C` (`eq:ms-source-bound`, line 468). (iii) `F_n ≥ -C √n` everywhere.

(reading: the sources are `0` and `b_n`; "distance" is the Euclidean distance `zdNorm` of `ℤ²`, and the distance to the
nearer source is `min |x| |x - b_n|`. The constant `C` of (ii) and (iii) and the constants `C_η` of (i) are chosen after
`p` and `(b_n)`, as the book's setting is the fixed sequence `(b_n)` (the proof of (ii) uses that `x/√n` stays bounded
because `p_n` does). `O_η(√n)` is a constant `C_η` with `|F_n(x) - n U_{p_n}(x/√n)| ≤ C_η √n` for every `n ≥ 1` and every
such site; the book's "constant independent of `n`" covers all `n ≥ 1` (the finitely many small `n` by enlarging the
constants, line 511). `n ≥ 1` since `p_n = b_n/√n`. The sum over `y ∈ ℤ²` in `F_n` is finite, `cellArea_support_finite`.) -/
def l_ms_comparison : Prop :=
  ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
    ∃ C : ℝ,
      (∀ η : ℝ, 0 < η → ∃ Cη : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ,
        η * Real.sqrt n ≤ zdNorm x → η * Real.sqrt n ≤ zdNorm (x - b n) →
          |comparisonFun n (b n) x - n * potentialU (pn n (b n)) (scaledSite n x)| ≤ Cη * Real.sqrt n) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ, ∀ r : ℝ, r = min (zdNorm x) (zdNorm (x - b n)) → r ≤ Real.sqrt n →
        1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - C ≤ comparisonFun n (b n) x / n) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ x : Fin 2 → ℤ, -(C * Real.sqrt n) ≤ comparisonFun n (b n) x

/-- `l.ms-growth` (65beea4 line 519, statement lines 519-531): there is an absolute constant `C₀ ≥ 1` with the following
property. Let `z ∈ ℤ²`, `r ≥ 1` and `λ ≥ 0`, and let `e` be a function on ordered pairs of neighboring sites with
`|e| ≤ λ` and `∑_{w ∼ v} e(v, w) = 0` for every site `v`. Let `f : ℤ² → ℝ` satisfy `f(z) > C₀ λ r` and
`Δf(v) = 1 - ∑_{w ∼ v} e(w, v)` for every `v ∈ 𝔹^∙(z, r)` with `f(v) > 0`. Then there is a site `y ∈ ∂𝔹^∙(z, r)` with
`f(y) > r²/4`.

(reading: `e` is a function `ℤ² → ℤ² → ℝ` of which only the values on neighboring ordered pairs `(v, head v i)` are used,
`∑_{w ∼ v}` is the sum over the four out-edges of `v` in `zd 2` (the four neighbors of a site of `ℤ²` are distinct), and
`e(w, v)` in the Laplacian equation is `e (head v i) v`, an ordered pair of neighbors since `zd 2` is symmetric;
`Δ` is `(zd 2).laplacian f v = ∑_{w ∼ v} (f(w) - f(v))` (no normalization), `𝔹^∙(z, r)` is `zdBallAt 2 z r`
(`|y - z| < r`, with `r` real) and `∂` is `Digraph.outerBoundary`, the sites outside the ball with a neighbor in it
(`chapter-discrete-potential-theory.tex`: outer boundary lines 39-40, discrete ball lines 44-46).) -/
def l_ms_growth : Prop :=
  ∃ C₀ : ℝ, 1 ≤ C₀ ∧
    ∀ (z : Fin 2 → ℤ) (r lam : ℝ), 1 ≤ r → 0 ≤ lam →
      ∀ e : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℝ,
        (∀ v : Fin 2 → ℤ, ∀ i : Fin ((zd 2).deg v), |e v ((zd 2).head v i)| ≤ lam) →
        (∀ v : Fin 2 → ℤ, ∑ i : Fin ((zd 2).deg v), e v ((zd 2).head v i) = 0) →
        ∀ f : (Fin 2 → ℤ) → ℝ, C₀ * lam * r < f z →
          (∀ v ∈ zdBallAt 2 z r, 0 < f v →
            (zd 2).laplacian f v = 1 - ∑ i : Fin ((zd 2).deg v), e ((zd 2).head v i) v) →
          ∃ y ∈ (zd 2).outerBoundary (zdBallAt 2 z r), r ^ 2 / 4 < f y

end LaplacianGrowth.Book.Statement
