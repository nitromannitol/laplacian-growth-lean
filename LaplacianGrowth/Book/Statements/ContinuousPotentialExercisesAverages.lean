import LaplacianGrowth.Continuum.Basic

/-!
# Statements: five exercises on averages and approximation of superharmonic functions
(`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

The exercises `x.mvt-without-green`, `x.convexity`, `x.sequenceinf`, `x.uniform-local-averages` and
`x.supersmoothapprox` (chapter lines 2479-2569). Notions taken from the library (`LaplacianGrowth/Continuum/Basic.lean`):
`EucSpace d = ℝ^d`, `euclLaplacian` (`Δ`), `IsSuperharmonicOn`, `IsSubharmonicOn`, the ball average `eBallAvg`
(`Avg_r`), the spherical average `sphereAvg` (`avg_r`) of a real function, the surface measure `unitSphereMeasure` and
the Poisson kernel `poissonKernel`. New notions, each with a sanity lemma in
`LaplacianGrowth/Book/Potential/ContinuousExercisesAverages.lean`: the spherical average of a function with values in
`[-∞, +∞]` (`eSphereAvg`), the change of variable `r(t)` of `x.convexity` (`convexityRadius`), convexity of a function
with values in `[-∞, +∞]` (`EConvexOn`), the uniform convergence of the ball averages on compact sets
(`BallAvgTendstoLocallyUniformly`) and the inner set `Ω_ε` (`innerSet`).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### New notions -/

/-- The spherical average `avg_r u(x)` (65beea4 chapter line 321) of a function with values in `[-∞, +∞]`: the average
over the unit sphere of the positive part of `y ↦ u(x + r y)` minus the average of its negative part, both in
`[0, +∞]`. It is used for `u` upper semicontinuous near the sphere `∂𝔹(x, r)`, hence bounded above there: the first
average is finite and the difference is the average in `[-∞, +∞)`. -/
noncomputable def eSphereAvg {d : ℕ} (u : EucSpace d → EReal) (x : EucSpace d) (r : ℝ) : EReal :=
  (((∫⁻ y, (u (x + r • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) / unitSphereMeasure d Set.univ : ℝ≥0∞) :
      EReal) -
    (((∫⁻ y, (-u (x + r • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) / unitSphereMeasure d Set.univ :
      ℝ≥0∞) : EReal)

/-- The change of variable `r(t)` of `x.convexity` (65beea4 chapter lines 2509-2515): `t` for `d = 1`, `e^t` for
`d = 2`, `t^{-1/(d-2)}` for `d ≥ 3`. It is used for `t > 0` when `d ≠ 2` and for all real `t` when `d = 2`. -/
noncomputable def convexityRadius (d : ℕ) (t : ℝ) : ℝ :=
  if d = 1 then t else if d = 2 then Real.exp t else t ^ (-(1 : ℝ) / ((d : ℝ) - 2))

/-- Convexity on a set `I ⊂ ℝ` of a function with values in `[-∞, +∞]`: `m(a s + b t) ≤ a m(s) + b m(t)` for
`s, t ∈ I` and real `a, b ≥ 0` with `a + b = 1` (with `0 · (±∞) = 0`, the convention of `EReal`). For a real valued
function this is `ConvexOn ℝ I m` on a convex `I`. -/
def EConvexOn (I : Set ℝ) (m : ℝ → EReal) : Prop :=
  ∀ s ∈ I, ∀ t ∈ I, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    m (a * s + b * t) ≤ (a : EReal) * m s + (b : EReal) * m t

/-- "`Avg_r u → u` uniformly on compact subsets of `Ω`" as `r ↓ 0` (65beea4 chapter line 2557), for `u` with values in
`[-∞, +∞]`: for every compact `K ⊂ Ω` and `ε > 0` there is `δ > 0` with `u(x) - ε ≤ Avg_r u(x) ≤ u(x) + ε` for all
`x ∈ K` and `0 < r < δ` (uniform convergence in the sense of real functions; it does not hold on a compact set
containing a point where `u = +∞`). -/
def BallAvgTendstoLocallyUniformly {d : ℕ} (Ω : Set (EucSpace d)) (u : EucSpace d → EReal) : Prop :=
  ∀ K : Set (EucSpace d), K ⊆ Ω → IsCompact K → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r < δ →
    ∀ x ∈ K, u x - (ε : EReal) ≤ (eBallAvg u x r : EReal) ∧ (eBallAvg u x r : EReal) ≤ u x + (ε : EReal)

/-- The set `Ω_ε` of the points `x ∈ Ω` with `𝔹̄(x, ε) ⊂ Ω` (65beea4 chapter line 2566). -/
def innerSet {d : ℕ} (Ω : Set (EucSpace d)) (ε : ℝ) : Set (EucSpace d) :=
  {x | x ∈ Ω ∧ Metric.closedBall x ε ⊆ Ω}

/-! ### The exercises -/

/-- `x.mvt-without-green` (65beea4 line 2479): let `Ω ⊂ ℝ^d` be a bounded domain and `u ∈ C²(Ω)` with `Δu ≤ 0`. Then
`avg_r u(x) ≤ u(x)` for all balls with `𝔹̄(x, r) ⊂ Ω`. With `B = 𝔹(0, 1)` (`B̄ ⊂ Ω`), `w` the Poisson integral of
`u|_{∂B}` in `B` and `w = u` on `∂B`: (a) `w ∈ C(B̄)` and `Δw = 0` in `B`; (b) `avg_1 u(0) = w(0) ≤ u(0)`.

Reading choices: `d ≥ 1`; a domain is a connected open set; `r > 0`; in (a) and (b), "by translation and scaling it
suffices to consider `B`" is read as `B̄ ⊂ Ω`; `w` is any function equal to the Poisson integral in `B` and to `u` on
`∂B`; "`Δw = 0` in `B`" includes that `w` is `C²` in `B`. -/
def x_mvt_without_green : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω →
    ∀ u : EucSpace d → ℝ, ContDiffOn ℝ 2 u Ω → (∀ x ∈ Ω, euclLaplacian d u x ≤ 0) →
      (∀ (x : EucSpace d) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ω → sphereAvg u x r ≤ u x) ∧
      (Metric.closedBall (0 : EucSpace d) 1 ⊆ Ω → ∀ w : EucSpace d → ℝ,
        (∀ x ∈ Metric.ball (0 : EucSpace d) 1,
          w x = ⨍ y, poissonKernel x (y : EucSpace d) * u (y : EucSpace d) ∂unitSphereMeasure d) →
        (∀ x ∈ Metric.sphere (0 : EucSpace d) 1, w x = u x) →
          (ContinuousOn w (Metric.closedBall (0 : EucSpace d) 1) ∧
            ContDiffOn ℝ 2 w (Metric.ball (0 : EucSpace d) 1) ∧
            ∀ x ∈ Metric.ball (0 : EucSpace d) 1, euclLaplacian d w x = 0) ∧
          (sphereAvg u 0 1 = w 0 ∧ w 0 ≤ u 0))

/-- `x.convexity` (65beea4 line 2505): let `d ≥ 1` and `r(t)` be `t` (`d = 1`), `e^t` (`d = 2`), `t^{-1/(d-2)}`
(`d ≥ 3`), for `t > 0` when `d ≠ 2` and `t ∈ ℝ` when `d = 2`. (a) If `R > 0` and `u` is subharmonic and upper
semicontinuous in `𝔹(0, R)`, then `t ↦ avg_{r(t)} u(0)` is convex on the interval where `0 < r(t) < R`. (b) The same
for `u` subharmonic and upper semicontinuous in `𝔹(0, R_1) ∖ 𝔹̄(0, R_0)`, `0 < R_0 < R_1`, on the interval where
`R_0 < r(t) < R_1`.

Reading choices: `u` has values in `[-∞, +∞]` (`IsSubharmonicOn`: `u ≠ +∞` on the set), its spherical average is
`eSphereAvg`, with values in `[-∞, +∞)`, and convexity is `EConvexOn`. -/
def x_convexity : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ R : ℝ, 0 < R → ∀ u : EucSpace d → EReal, IsSubharmonicOn (Metric.ball (0 : EucSpace d) R) u →
      UpperSemicontinuousOn u (Metric.ball (0 : EucSpace d) R) →
        EConvexOn {t | (d ≠ 2 → 0 < t) ∧ 0 < convexityRadius d t ∧ convexityRadius d t < R}
          (fun t => eSphereAvg u 0 (convexityRadius d t))) ∧
    ∀ R₀ R₁ : ℝ, 0 < R₀ → R₀ < R₁ → ∀ u : EucSpace d → EReal,
      IsSubharmonicOn (Metric.ball (0 : EucSpace d) R₁ \ Metric.closedBall (0 : EucSpace d) R₀) u →
      UpperSemicontinuousOn u (Metric.ball (0 : EucSpace d) R₁ \ Metric.closedBall (0 : EucSpace d) R₀) →
        EConvexOn {t | (d ≠ 2 → 0 < t) ∧ R₀ < convexityRadius d t ∧ convexityRadius d t < R₁}
          (fun t => eSphereAvg u 0 (convexityRadius d t))

/-- `x.sequenceinf` (65beea4 line 2538): let `d ≥ 2`, `Ω ⊂ ℝ^d` a bounded open set and `F : ∂Ω → ℝ` bounded; consider
the family of the continuous superharmonic functions `u` on `Ω` with `liminf_{x → z} u(x) ≥ F(z)` for every
`z ∈ ∂Ω`. Is the pointwise infimum of a sequence of the family a member of the family? The answer is no, in every
dimension `d ≥ 2`.

Reading choices: the answer is stated for every `d ≥ 2` (the solution gives an example in each); a member is a real
function, continuous on `Ω`, superharmonic on `Ω`, whose lower limit at each `z ∈ ∂Ω` along `Ω` (in `[-∞, +∞]`) is at
least `F(z)`; the infimum is the pointwise infimum in `ℝ` of a sequence bounded below at each point. -/
def x_sequenceinf : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ (Ω : Set (EucSpace d)) (F : EucSpace d → ℝ) (u : ℕ → EucSpace d → ℝ),
    Bornology.IsBounded Ω ∧ IsOpen Ω ∧ (∃ M : ℝ, ∀ z ∈ frontier Ω, |F z| ≤ M) ∧
    (∀ n, ContinuousOn (u n) Ω ∧ IsSuperharmonicOn Ω (fun x => (u n x : EReal)) ∧
      ∀ z ∈ frontier Ω, (F z : EReal) ≤ liminf (fun x => (u n x : EReal)) (𝓝[Ω] z)) ∧
    (∀ x ∈ Ω, BddBelow (Set.range fun n => u n x)) ∧
    ¬ (ContinuousOn (fun x => ⨅ n, u n x) Ω ∧ IsSuperharmonicOn Ω (fun x => ((⨅ n, u n x : ℝ) : EReal)) ∧
      ∀ z ∈ frontier Ω, (F z : EReal) ≤ liminf (fun x => ((⨅ n, u n x : ℝ) : EReal)) (𝓝[Ω] z))

/-- `x.uniform-local-averages` (65beea4 line 2553): let `u` be superharmonic on an open set `Ω ⊂ ℝ^d`. (a) The uniform
version of `l.approximationbylocalaverages`, "`Avg_r u → u` uniformly on compact subsets of `Ω`", does not hold (in any
dimension `d ≥ 1`). (b) If `u` is also lower semicontinuous: for `d ≥ 2` it does not hold either; for `d = 1` it
holds.

Reading choices: the uniform convergence is `BallAvgTendstoLocallyUniformly`; (a) and the case `d ≥ 2` of (b) are
stated as the negation of "for every open `Ω` and every such `u`", in each dimension; in these two negated parts `u`
is finite on `Ω` (`u x ≠ ⊤`), so that a value `+∞` alone does not break the uniform convergence. -/
def x_uniform_local_averages : Prop :=
  (∀ d : ℕ, 1 ≤ d → ¬ ∀ (Ω : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
    (∀ x ∈ Ω, u x ≠ ⊤) → BallAvgTendstoLocallyUniformly Ω u) ∧
  (∀ d : ℕ, 2 ≤ d → ¬ ∀ (Ω : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
    (∀ x ∈ Ω, u x ≠ ⊤) → LowerSemicontinuousOn u Ω → BallAvgTendstoLocallyUniformly Ω u) ∧
  ∀ (Ω : Set (EucSpace 1)) (u : EucSpace 1 → EReal), IsOpen Ω → IsSuperharmonicOn Ω u →
    LowerSemicontinuousOn u Ω → BallAvgTendstoLocallyUniformly Ω u

/-- `x.supersmoothapprox` (65beea4 line 2565): let `Ω ⊂ ℝ^d` be open and `Ω_ε` the set of the `x ∈ Ω` with
`𝔹̄(x, ε) ⊂ Ω`. For every superharmonic `u` in `Ω` there are `C^∞` superharmonic functions `u_n` in `Ω_{1/n}`
(`n ≥ 1`) with `u_n ≤ u` in `Ω_{1/n}` and `u_n → u` almost everywhere in `Ω`; moreover, if `u` is continuous, the
convergence is uniform on compact subsets of `Ω`.

Reading choices: `d ≥ 1`; the sequence is indexed by `n ≥ 0` with `u_n` attached to `Ω_{1/(n+1)}`; the `u_n` are real
functions; the convergence almost everywhere is in `[-∞, +∞]`; "`u` is continuous" is: `u` is a real function `v`,
continuous on `Ω`, and the uniform convergence is that of the same sequence to `v`. -/
def x_supersmoothapprox : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, IsSuperharmonicOn Ω u →
    ∃ v : ℕ → EucSpace d → ℝ,
      (∀ n : ℕ, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (v n) (innerSet Ω (1 / ((n : ℝ) + 1))) ∧
        IsSuperharmonicOn (innerSet Ω (1 / ((n : ℝ) + 1))) (fun x => (v n x : EReal)) ∧
        ∀ x ∈ innerSet Ω (1 / ((n : ℝ) + 1)), (v n x : EReal) ≤ u x) ∧
      (∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n => (v n x : EReal)) atTop (𝓝 (u x))) ∧
      ∀ w : EucSpace d → ℝ, (∀ x ∈ Ω, u x = (w x : EReal)) → ContinuousOn w Ω →
        ∀ K : Set (EucSpace d), K ⊆ Ω → IsCompact K → TendstoUniformlyOn v w atTop K

end LaplacianGrowth.Book.Statement
