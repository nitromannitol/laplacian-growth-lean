import LaplacianGrowth.Continuum.Basic

/-!
# Statements: `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

One `Prop` per labelled result of the body (lines 1-2143), in book order, and the bridge of line 375. Definitions in
`LaplacianGrowth/Continuum/Basic.lean`.
The seven labels of the planar Brownian motion section that need Brownian motion (l.harmonic-exit,
t.continuum-beurling, c.continuum-beurling, t.beurling-projection, c.projection-beurling, l.reflection, l.slit-escape)
are stated in `LaplacianGrowth/Book/Statements/ContinuousPotentialBrownian.lean` (frozen on 2026-12-08).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### Section `s.harmonic` -/

/-- `d.ballaverage` (65beea4 line 17): the book's averaging operator `Avg_r u(x) = (ω_d r^d)⁻¹ ∫_{𝔹(x, r)} u` is Mathlib's
average over the open ball (identification of the definition, `r > 0`). -/
def d_ballaverage : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ), 0 < r →
    (⨍ y in Metric.ball x r, u y) = (unitBallVolume d * r ^ d)⁻¹ * ∫ y in Metric.ball x r, u y

/-- `t.harmonicsmooth` (65beea4 line 105): if `Ω ⊂ ℝ^d` is open and `u` is harmonic on `Ω`, then `u ∈ C^∞(Ω)`. -/
def t_harmonicsmooth : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, IsMVHarmonicOn Ω u →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u Ω

/-! ### Section `s.superharmonic` -/

/-- `l.openhalfline` (65beea4 line 137): let `Ω ⊂ ℝ^d` be open and `u : Ω → ℝ ∪ {+∞}`. Then `u` is lower semicontinuous in
`Ω` if and only if `L_a = {x ∈ Ω : u(x) > a}` is open for every `a ∈ ℝ`. -/
def l_openhalfline : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, (∀ x ∈ Ω, u x ≠ ⊥) →
    (LowerSemicontinuousOn u Ω ↔ ∀ a : ℝ, IsOpen {x | x ∈ Ω ∧ (a : EReal) < u x})

/-- `E.distancefunction` (65beea4 line 171): the function `|x|` is subharmonic in `ℝ^d`. -/
def E_distancefunction : Prop :=
  ∀ d : ℕ, 1 ≤ d → IsSubharmonicOn (Set.univ : Set (EucSpace d)) (fun x => ((‖x‖ : ℝ) : EReal))

/-- `l.strongmin` (65beea4 line 189), the strong minimum principle: let `Ω ⊂ ℝ^d` be a connected open set. If `u` is
superharmonic and lower semicontinuous in `Ω` and `inf_Ω u` is attained, then `u` is constant in `Ω`. -/
def l_strongmin : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → IsPreconnected Ω → ∀ u : EucSpace d → EReal,
    IsSuperharmonicOn Ω u → LowerSemicontinuousOn u Ω → (∃ x ∈ Ω, ∀ y ∈ Ω, u x ≤ u y) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, u x = u y

/-- `l.boundaryofcomponent` (65beea4 line 221): if `Y` is a connected component of an open set `Ω ⊂ ℝ^d`, then
`∂Y ⊂ ∂Ω` (`Y` is the component of `Ω` containing some `x ∈ Ω`). -/
def l_boundaryofcomponent : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ x ∈ Ω, frontier (connectedComponentIn Ω x) ⊆ frontier Ω

/-- `l.unboundedminimumprinciple` (65beea4 line 230): let `Ω ⊂ ℝ^d` be open. If `u` is superharmonic and lower
semicontinuous in `Ω`, there is a sequence `(x_n)` in `Ω` converging to a point of `∂Ω` or to `∞` with
`u(x_n) ↓ inf_Ω u` (weakly decreasing, with limit the infimum in `[-∞, +∞]`). `Ω` is nonempty: a sequence in `Ω` must
exist (implicit in the book). -/
def l_unboundedminimumprinciple : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → Ω.Nonempty → ∀ u : EucSpace d → EReal,
    IsSuperharmonicOn Ω u → LowerSemicontinuousOn u Ω →
      ∃ x : ℕ → EucSpace d, (∀ n, x n ∈ Ω) ∧
        ((∃ y ∈ frontier Ω, Tendsto x atTop (𝓝 y)) ∨ Tendsto x atTop (Bornology.cobounded (EucSpace d))) ∧
        Antitone (fun n => u (x n)) ∧ Tendsto (fun n => u (x n)) atTop (𝓝 (⨅ y ∈ Ω, u y))

/-- `c.unboundedsupermajorize` (65beea4 line 240): let `Ω ⊂ ℝ^d` be open, `u` superharmonic and lower semicontinuous in
`Ω`, `h` subharmonic and upper semicontinuous in `Ω`, and `liminf (u(x_n) - h(x_n)) ≥ 0` for every sequence in `Ω`
converging to a point of `∂Ω` or to `∞`. Then `u ≥ h` in `Ω` (`u - h` has no `∞ - ∞`: `u ≠ -∞`, `h ≠ +∞`). -/
def c_unboundedsupermajorize : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u h : EucSpace d → EReal,
    IsSuperharmonicOn Ω u → LowerSemicontinuousOn u Ω → IsSubharmonicOn Ω h → UpperSemicontinuousOn h Ω →
    (∀ x : ℕ → EucSpace d, (∀ n, x n ∈ Ω) →
      ((∃ y ∈ frontier Ω, Tendsto x atTop (𝓝 y)) ∨ Tendsto x atTop (Bornology.cobounded (EucSpace d))) →
        0 ≤ liminf (fun n => u (x n) - h (x n)) atTop) →
    ∀ x ∈ Ω, h x ≤ u x

/-- `l.minimumprinciple` (65beea4 line 252), the minimum principle: let `Ω ⊂ ℝ^d` be a bounded open set and
`u : Ω̄ → ℝ ∪ {+∞}` lower semicontinuous on `Ω̄` and superharmonic in `Ω`. (a) `min_{Ω̄} u = min_{∂Ω} u` (written: if `Ω̄`
is nonempty, the minimum of `u` over `Ω̄` is attained at a point of `∂Ω`). (b) If `h` is harmonic in `Ω`, continuous in
`Ω̄`, and `u ≥ h` on `∂Ω`, then `u ≥ h` in `Ω̄`. -/
def l_minimumprinciple : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), Bornology.IsBounded Ω → IsOpen Ω → ∀ u : EucSpace d → EReal,
    (∀ x ∈ closure Ω, u x ≠ ⊥) → LowerSemicontinuousOn u (closure Ω) → IsSuperharmonicOn Ω u →
      ((closure Ω).Nonempty → ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x) ∧
      ∀ h : EucSpace d → ℝ, IsMVHarmonicOn Ω h → ContinuousOn h (closure Ω) →
        (∀ x ∈ frontier Ω, (h x : EReal) ≤ u x) → ∀ x ∈ closure Ω, (h x : EReal) ≤ u x

/-- `l.linearquadratic` (65beea4 line 275): let `L(x) = ∑_i b_i x_i` and `Q(x) = ∑_{i,j} M_{ij} x_i x_j`. (a) `L` is
harmonic on `ℝ^d`. (b) `Q` is harmonic on `ℝ^d` iff `∑_i M_{ii} = 0`. (c) `Q` is superharmonic on `ℝ^d` iff
`∑_i M_{ii} ≤ 0`. -/
def l_linearquadratic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (b : Fin d → ℝ) (M : Fin d → Fin d → ℝ),
    IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => ∑ i, b i * x i) ∧
    (IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun x => ∑ i, ∑ j, M i j * x i * x j) ↔ ∑ i, M i i = 0) ∧
    (IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (fun x => ((∑ i, ∑ j, M i j * x i * x j : ℝ) : EReal)) ↔
      ∑ i, M i i ≤ 0)

/-- `l.equivalentdefs` (65beea4 line 338): let `Ω ⊂ ℝ^d` be open and `u ∈ C²(Ω)`. Then `u` is superharmonic in `Ω` if and
only if `Δu ≤ 0` in `Ω`. -/
def l_equivalentdefs : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, ContDiffOn ℝ 2 u Ω →
    (IsSuperharmonicOn Ω (fun x => (u x : EReal)) ↔ ∀ x ∈ Ω, euclLaplacian d u x ≤ 0)

/-- `l.harmonic-holomorphic-composition` (65beea4 line 416): let `Ω₁, Ω₂ ⊂ ℂ` be open. If `u` is harmonic on `Ω₂` and
`ψ : Ω₁ → Ω₂` is holomorphic, then `u ∘ ψ` is harmonic on `Ω₁` (`ℝ²` is `ℂ` with Lebesgue measure). -/
def l_harmonic_holomorphic_composition : Prop :=
  ∀ Ω₁ Ω₂ : Set ℂ, IsOpen Ω₁ → IsOpen Ω₂ → ∀ u : ℂ → ℝ, IsMVHarmonicOn Ω₂ u →
    ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω₁ → Set.MapsTo ψ Ω₁ Ω₂ → IsMVHarmonicOn Ω₁ (u ∘ ψ)

/-! ### Section `s.smalltoall` -/

/-- `l.harmonicextensionofpolynomial` (65beea4 line 461): let `B = 𝔹(0, 1) ⊂ ℝ^d` and `F ∈ ℝ[x_1, …, x_d]` of total
degree `m`. There is a polynomial `h` of total degree at most `m` with `Δh = 0` on `ℝ^d` (as a polynomial, as in
`l.discretepolynomial`) and `h = F` on `∂B`; moreover `F = (1 - |x|²) g + h` for a polynomial `g` of total degree at most
`m - 2` (`MvDegLE`: `g = 0` when `m < 2`). -/
def l_harmonicextensionofpolynomial : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ F : MvPolynomial (Fin d) ℝ, ∃ h g : MvPolynomial (Fin d) ℝ,
    h.totalDegree ≤ F.totalDegree ∧ mvLaplacian d h = 0 ∧
    (∀ x ∈ Metric.sphere (0 : EucSpace d) 1,
      MvPolynomial.eval (fun i => x i) h = MvPolynomial.eval (fun i => x i) F) ∧
    F = (1 - ∑ i, (MvPolynomial.X i : MvPolynomial (Fin d) ℝ) ^ 2) * g + h ∧
    MvDegLE ((F.totalDegree : ℤ) - 2) g

/-- `t.poisson` (65beea4 line 493), the Poisson integral formula: let `B = 𝔹(0, 1) ⊂ ℝ^d`, `P` the Poisson kernel and
`F : ∂B → ℝ` integrable for the surface measure. Then `h(x) = ⨍_{∂B} P(x, y) F(y) dS(y)` is harmonic in `B`, and if `F`
is continuous at `y₀ ∈ ∂B`, then `h(x) → F(y₀)` as `x → y₀` within `B`. -/
def t_poisson : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ F : Metric.sphere (0 : EucSpace d) 1 → ℝ, Integrable F (unitSphereMeasure d) →
    IsMVHarmonicOn (Metric.ball (0 : EucSpace d) 1)
        (fun x => ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d) ∧
      ∀ y₀ : Metric.sphere (0 : EucSpace d) 1, ContinuousAt F y₀ →
        Tendsto (fun x => ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d)
          (𝓝[Metric.ball (0 : EucSpace d) 1] (y₀ : EucSpace d)) (𝓝 (F y₀))

/-- `c.poisson-ball` (65beea4 line 549): let `B = 𝔹(x₀, r)` (`r > 0`) and `F ∈ C(∂B)`. There is a unique continuous
`h : B̄ → ℝ` harmonic in `B` with `h = F` on `∂B`; it satisfies `h(x₀) = ⨍_{∂B} F dS`, and if `B = 𝔹(0, 1)`, `h` is the
Poisson integral of `F` in `B`. -/
def c_poisson_ball : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (x₀ : EucSpace d) (r : ℝ), 0 < r → ∀ F : EucSpace d → ℝ, ContinuousOn F (Metric.sphere x₀ r) →
    ∃ h : EucSpace d → ℝ, ContinuousOn h (Metric.closedBall x₀ r) ∧ IsMVHarmonicOn (Metric.ball x₀ r) h ∧
      (∀ y ∈ Metric.sphere x₀ r, h y = F y) ∧
      (∀ h' : EucSpace d → ℝ, ContinuousOn h' (Metric.closedBall x₀ r) → IsMVHarmonicOn (Metric.ball x₀ r) h' →
        (∀ y ∈ Metric.sphere x₀ r, h' y = F y) → ∀ y ∈ Metric.closedBall x₀ r, h' y = h y) ∧
      h x₀ = sphereAvg F x₀ r ∧
      (x₀ = 0 → r = 1 → ∀ x ∈ Metric.ball (0 : EucSpace d) 1,
        h x = ⨍ y, poissonKernel x (y : EucSpace d) * F y ∂unitSphereMeasure d)

/-- `l.allballsmeanvalue` (65beea4 line 567), mean value equality for all spheres and balls: if `h` is harmonic in an
open set `Ω` and `𝔹̄(x, R) ⊂ Ω`, then `h(x) = avg_r h(x) = Avg_r h(x)` for every `r ∈ (0, R]`. -/
def l_allballsmeanvalue : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ h : EucSpace d → ℝ, IsMVHarmonicOn Ω h →
    ∀ (x : EucSpace d) (R : ℝ), Metric.closedBall x R ⊆ Ω → ∀ r : ℝ, 0 < r → r ≤ R →
      h x = sphereAvg h x r ∧ h x = ⨍ y in Metric.ball x r, h y

/-- `l.allsmallballs` (65beea4 line 583), mean value inequality for all small balls: if `Ω` is a bounded domain
(connected open set) and `u` is superharmonic in a neighbourhood `U` of `Ω̄`, there is `δ > 0` with `Avg_r u ≤ u` on
`Ω̄` for all `0 < r ≤ δ`. -/
def l_allsmallballs : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → IsPreconnected Ω → Bornology.IsBounded Ω →
    ∀ (U : Set (EucSpace d)) (u : EucSpace d → EReal), IsOpen U → closure Ω ⊆ U → IsSuperharmonicOn U u →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, ∀ r : ℝ, 0 < r → r ≤ δ → (eBallAvg u x r : EReal) ≤ u x

/-- `l.averagesaresuperharmonic` (65beea4 line 590): let `x ∈ ℝ^d`, `r > 0`, `Ω ⊃ 𝔹̄(x, r)` open and `u` superharmonic in
`Ω`. (a) `Avg_r u` is superharmonic at `x`. (b) If `u` is continuous (real valued), then `avg_r u` is superharmonic at
`x`. -/
def l_averagesaresuperharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (x : EucSpace d) (r : ℝ), 0 < r → ∀ Ω : Set (EucSpace d), IsOpen Ω →
    Metric.closedBall x r ⊆ Ω →
    (∀ u : EucSpace d → EReal, IsSuperharmonicOn Ω u →
      IsSuperharmonicAt (fun y => (eBallAvg u y r : EReal)) x) ∧
    ∀ u : EucSpace d → ℝ, IsSuperharmonicOn Ω (fun y => (u y : EReal)) → ContinuousOn u Ω →
      IsSuperharmonicAt (fun y => (sphereAvg u y r : EReal)) x

/-- `l.monotonicityofaverages` (65beea4 line 616): if `u` is superharmonic and continuous (real valued) on an open set
`Ω ⊂ ℝ^d`, then for all `x` and `0 < r < R` with `𝔹̄(x, R) ⊂ Ω`, `avg_R u(x) ≤ avg_r u(x) ≤ u(x)` and
`Avg_R u(x) ≤ Avg_r u(x) ≤ u(x)`. -/
def l_monotonicityofaverages : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ,
    IsSuperharmonicOn Ω (fun y => (u y : EReal)) → ContinuousOn u Ω →
    ∀ (x : EucSpace d) (r R : ℝ), 0 < r → r < R → Metric.closedBall x R ⊆ Ω →
      sphereAvg u x R ≤ sphereAvg u x r ∧ sphereAvg u x r ≤ u x ∧
      (⨍ y in Metric.ball x R, u y) ≤ (⨍ y in Metric.ball x r, u y) ∧ (⨍ y in Metric.ball x r, u y) ≤ u x

/-- `l.limitsuperharmonic` (65beea4 line 637): let `Ω_n ↑ Ω` be open sets. If `u_n` is superharmonic and continuous in
`Ω_n` and `u_n → u` uniformly on compact subsets of `Ω`, then `u` is superharmonic and continuous in `Ω` (all real
valued; the limit is written `v`). -/
def l_limitsuperharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (Ωn : ℕ → Set (EucSpace d)) (Ω : Set (EucSpace d)), (∀ n, IsOpen (Ωn n)) → Monotone Ωn →
    (⋃ n, Ωn n) = Ω → ∀ (u : ℕ → EucSpace d → ℝ) (v : EucSpace d → ℝ),
      (∀ n, IsSuperharmonicOn (Ωn n) (fun y => (u n y : EReal)) ∧ ContinuousOn (u n) (Ωn n)) →
      (∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u v atTop K) →
        IsSuperharmonicOn Ω (fun y => (v y : EReal)) ∧ ContinuousOn v Ω

/-- `t.harnackprinciple` (65beea4 line 652), the Harnack principle: let `(u_n)` be uniformly bounded harmonic functions
that converge pointwise in an open set `Ω ⊂ ℝ^d`. Then the convergence is uniform on compact subsets of `Ω`, and the
limit is harmonic in `Ω` (the limit is written `v`). -/
def t_harnackprinciple : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : ℕ → EucSpace d → ℝ, (∀ n, IsMVHarmonicOn Ω (u n)) →
    (∃ M : ℝ, ∀ n, ∀ x ∈ Ω, |u n x| ≤ M) → ∀ v : EucSpace d → ℝ, (∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) →
      (∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u v atTop K) ∧ IsMVHarmonicOn Ω v

/-- `t.lscrepresentative` (65beea4 line 682): let `u` be superharmonic on an open set `Ω ⊂ ℝ^d`. (a) For `0 < r < R`,
`Avg_R u(x) ≤ Avg_r u(x)` for all `x ∈ Ω_R` (`𝔹̄(x, R) ⊂ Ω`). (b) The limit `ũ(x) = lim_{ε↓0} Avg_ε u(x)` exists (in
`ℝ ∪ {+∞}`) for every `x ∈ Ω`; `ũ` is lower semicontinuous and superharmonic in `Ω`, and `ũ = u` almost everywhere in
`Ω` (`ũ` is written `v`). -/
def t_lscrepresentative : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, IsSuperharmonicOn Ω u →
    (∀ r R : ℝ, 0 < r → r < R → ∀ x : EucSpace d, Metric.closedBall x R ⊆ Ω → eBallAvg u x R ≤ eBallAvg u x r) ∧
    ∃ v : EucSpace d → EReal, (∀ x ∈ Ω, Tendsto (fun ε : ℝ => (eBallAvg u x ε : EReal)) (𝓝[>] 0) (𝓝 (v x))) ∧
      LowerSemicontinuousOn v Ω ∧ IsSuperharmonicOn Ω v ∧ ∀ᵐ x ∂(volume.restrict Ω), v x = u x

/-- `c.allballs-superharmonic` (65beea4 line 743): let `u` be superharmonic on an open set `Ω ⊂ ℝ^d` and
`𝔹̄(x, R) ⊂ Ω` (`R > 0`). Then `Avg_R u(x) ≤ u(x)`. -/
def c_allballs_superharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal, IsSuperharmonicOn Ω u →
    ∀ (x : EucSpace d) (R : ℝ), 0 < R → Metric.closedBall x R ⊆ Ω → (eBallAvg u x R : EReal) ≤ u x

/-- `l.approximationbylocalaverages` (65beea4 line 757): if `u` is lower semicontinuous and superharmonic on an open set
`Ω ⊂ ℝ^d`, then `u(x) = lim_{r↓0} Avg_r u(x)` for all `x ∈ Ω` (in `ℝ ∪ {+∞}`, also when `u(x) = +∞`). -/
def l_approximationbylocalaverages : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → EReal,
    LowerSemicontinuousOn u Ω → IsSuperharmonicOn Ω u →
      ∀ x ∈ Ω, Tendsto (fun r : ℝ => (eBallAvg u x r : EReal)) (𝓝[>] 0) (𝓝 (u x))

/-- `t.distributionalsuper` (65beea4 line 797): let `u` be continuous (real valued) on an open set `Ω ⊂ ℝ^d`. Then `u`
is superharmonic in `Ω` iff `∫ u Δψ ≤ 0` for every nonnegative `C^∞` function `ψ` with compact support in `Ω` (written as
a `C^∞` function on `ℝ^d` with compact support inside `Ω`; the integrand vanishes off `Ω`). -/
def t_distributionalsuper : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, ContinuousOn u Ω →
    (IsSuperharmonicOn Ω (fun y => (u y : EReal)) ↔
      ∀ ψ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        (∀ x, 0 ≤ ψ x) → ∫ x, u x * euclLaplacian d ψ x ≤ 0)

/-! ### Section `s.harnack` -/

/-- `t.harnack` (65beea4 line 851), the Harnack inequality: let `d ≥ 1`, `0 ≤ r < 1` and `h` a nonnegative harmonic
function on `𝔹(0, 1) ⊂ ℝ^d`. Then `h(x) ≤ ((1 + r)/(1 - r))^d h(y)` for all `x, y ∈ 𝔹̄(0, r)`. -/
def t_harnack : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 ≤ r → r < 1 → ∀ h : EucSpace d → ℝ,
    (∀ x ∈ Metric.ball (0 : EucSpace d) 1, 0 ≤ h x) → IsMVHarmonicOn (Metric.ball (0 : EucSpace d) 1) h →
      ∀ x ∈ Metric.closedBall (0 : EucSpace d) r, ∀ y ∈ Metric.closedBall (0 : EucSpace d) r,
        h x ≤ ((1 + r) / (1 - r)) ^ d * h y

/-- `p.continuumatmostquadratic` (65beea4 line 935): let `f` be nonnegative and continuous on `𝔹(0, R) ⊂ ℝ^d`,
`λ > 0` and `1/2 ≤ β < 1`. If `f + λ|x|²` is subharmonic and `f - λ|x|²` is superharmonic in `𝔹(0, R)`, then
`f(x) ≤ C (f(0) + 8λ|x|²)` for every `x ∈ 𝔹(0, βR)`, `C = (1 + β)/(1 - β)^{d-1}` (`λ` is written `lam`). -/
def p_continuumatmostquadratic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ R : ℝ, ∀ f : EucSpace d → ℝ, (∀ x ∈ Metric.ball (0 : EucSpace d) R, 0 ≤ f x) →
    ContinuousOn f (Metric.ball (0 : EucSpace d) R) → ∀ lam β : ℝ, 0 < lam → 1 / 2 ≤ β → β < 1 →
    IsSubharmonicOn (Metric.ball (0 : EucSpace d) R) (fun x => ((f x + lam * ‖x‖ ^ 2 : ℝ) : EReal)) →
    IsSuperharmonicOn (Metric.ball (0 : EucSpace d) R) (fun x => ((f x - lam * ‖x‖ ^ 2 : ℝ) : EReal)) →
      ∀ x ∈ Metric.ball (0 : EucSpace d) (β * R), f x ≤ (1 + β) / (1 - β) ^ (d - 1) * (f 0 + 8 * lam * ‖x‖ ^ 2)

/-! ### Section `s.superharmonic-potentials` -/

/-- `l.newtonshell` (65beea4 line 992), Newton's shell theorem: let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)` and `𝐞_1` the first
basis vector. Then `⨍_{∂B} 𝒢(x - y) dS(y)` equals `𝒢(r𝐞_1)` for `|x| < r` and `𝒢(x)` for `|x| ≥ r` (the average is
written on the unit sphere, `y = r ω`; the integrand is integrable, its pole at `y = x` when `|x| = r` being a null set,
where the book's value `𝒢(0) = +∞` and the library's value `0` do not matter). -/
def l_newtonshell : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∀ r : ℝ, 0 < r → ∀ x : EucSpace d,
    Integrable (fun y : Metric.sphere (0 : EucSpace d) 1 => contGreen d (x - r • (y : EucSpace d)))
        (unitSphereMeasure d) ∧
      (⨍ y, contGreen d (x - r • (y : EucSpace d)) ∂unitSphereMeasure d) =
        if ‖x‖ < r then contGreen d (r • eucBasis d ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hd⟩) else contGreen d x

open scoped Classical in
/-- `c.greensuperharmonic` (65beea4 line 1031): let `d ≥ 2`. For fixed `x ∈ ℝ^d` the function `y ↦ 𝒢(x - y)` is
superharmonic in `ℝ^d` (with the book's value `𝒢(0) = +∞` at `y = x`). -/
def c_greensuperharmonic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ x : EucSpace d,
    IsSuperharmonicOn (Set.univ : Set (EucSpace d))
      (fun y => if y = x then (⊤ : EReal) else ((contGreen d (x - y) : ℝ) : EReal))

/-- `l.superharmonic-nonnegative-two-dimensions` (65beea4 line 1057): if `u ≥ 0` is superharmonic in `ℝ²`, then `u` is
constant almost everywhere (the constant is finite). -/
def l_superharmonic_nonnegative_two_dimensions : Prop :=
  ∀ u : EucSpace 2 → EReal, (∀ x, 0 ≤ u x) → IsSuperharmonicOn (Set.univ : Set (EucSpace 2)) u →
    ∃ c : ℝ, ∀ᵐ x ∂(volume : Measure (EucSpace 2)), u x = c

/-- `l.superharmonicpotential` (65beea4 line 1093): let `d ≥ 2` and `σ` a bounded measurable function on `ℝ^d` with
compact support. (a) If `σ ≥ 0` on an open set `Ω`, then `𝒢σ` is superharmonic in `Ω`. (b) `𝒢σ` is harmonic off the
closed support `tsupport σ` of `σ`. -/
def l_superharmonicpotential : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ σ : EucSpace d → ℝ, Measurable σ → (∃ M : ℝ, ∀ x, |σ x| ≤ M) → HasCompactSupport σ →
    (∀ Ω : Set (EucSpace d), IsOpen Ω → (∀ x ∈ Ω, 0 ≤ σ x) →
      IsSuperharmonicOn Ω (fun x => (contPotential d σ x : EReal))) ∧
    IsMVHarmonicOn (tsupport σ)ᶜ (contPotential d σ)

/-- `l.potentialofaball` (65beea4 line 1135): let `r > 0` and `B = 𝔹(0, r)`. For `d ≥ 3`, `𝒢1_B(x)` equals
`r²/(2(d-2)) - |x|²/(2d)` for `|x| < r` and `(r²/(d(d-2))) (|x|/r)^{2-d}` for `|x| ≥ r` (`eq:ballpotential`); for `d = 2`
it equals `(r²/4)(1 - 2 log r) - |x|²/4` for `|x| < r` and `-(r²/2) log |x|` for `|x| ≥ r` (`eq:ballpotentialdim2`). -/
def l_potentialofaball : Prop :=
  ∀ r : ℝ, 0 < r →
    (∀ d : ℕ, 3 ≤ d → ∀ x : EucSpace d,
      contPotential d ((Metric.ball (0 : EucSpace d) r).indicator fun _ => (1 : ℝ)) x =
        if ‖x‖ < r then r ^ 2 / (2 * ((d : ℝ) - 2)) - ‖x‖ ^ 2 / (2 * (d : ℝ))
        else r ^ 2 / ((d : ℝ) * ((d : ℝ) - 2)) * (‖x‖ / r) ^ (2 - (d : ℝ))) ∧
    ∀ x : EucSpace 2,
      contPotential 2 ((Metric.ball (0 : EucSpace 2) r).indicator fun _ => (1 : ℝ)) x =
        if ‖x‖ < r then r ^ 2 / 4 * (1 - 2 * Real.log r) - ‖x‖ ^ 2 / 4 else -(r ^ 2 / 2) * Real.log ‖x‖

/-- `t.greenisinverse` (65beea4 line 1173): let `d ≥ 2` and `σ` continuous on `ℝ^d` with compact support. If `𝒢σ` is
`C²`, then `Δ(𝒢σ) = -σ`. -/
def t_greenisinverse : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ σ : EucSpace d → ℝ, Continuous σ → HasCompactSupport σ → ContDiff ℝ 2 (contPotential d σ) →
    ∀ x, euclLaplacian d (contPotential d σ) x = -σ x

/-- `l.potential-regularity` (65beea4 line 1205): let `d ≥ 2` and `σ` bounded measurable with compact support. (a) `𝒢σ`
is continuous. (b) If `σ` is `C²`, then `𝒢σ` is `C²` and `Δ𝒢σ = 𝒢(Δσ)`. -/
def l_potential_regularity : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ σ : EucSpace d → ℝ, Measurable σ → (∃ M : ℝ, ∀ x, |σ x| ≤ M) → HasCompactSupport σ →
    Continuous (contPotential d σ) ∧
    (ContDiff ℝ 2 σ → ContDiff ℝ 2 (contPotential d σ) ∧
      ∀ x, euclLaplacian d (contPotential d σ) x = contPotential d (euclLaplacian d σ) x)

/-- `c.otherorder` (65beea4 line 1241): let `d ≥ 2` and `ψ : ℝ^d → ℝ` be `C²` with compact support. Then
`𝒢(Δψ) = -ψ`. -/
def c_otherorder : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ψ : EucSpace d → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
    ∀ x, contPotential d (euclLaplacian d ψ) x = -ψ x

/-- `c.otherorder.dist` (65beea4 line 1262): let `d ≥ 2` and `σ` bounded, measurable and compactly supported. Then
`∫ (𝒢σ) Δψ = -∫ σψ` for every compactly supported `C²` function `ψ`. -/
def c_otherorder_dist : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ σ : EucSpace d → ℝ, Measurable σ → (∃ M : ℝ, ∀ x, |σ x| ≤ M) → HasCompactSupport σ →
    ∀ ψ : EucSpace d → ℝ, ContDiff ℝ 2 ψ → HasCompactSupport ψ →
      ∫ x, contPotential d σ x * euclLaplacian d ψ x = -∫ x, σ x * ψ x

open scoped Classical in
/-- `E.discontinuous` (65beea4 line 1285): let `d ≥ 2`, `y_n ∈ ℝ^d ∖ {0}` with `y_n → 0`, and `m_n > 0` with
`∑ m_n 𝒢(y_n) < 1` (a convergent series). Then `u(x) = min(1, ∑ m_n 𝒢(x - y_n))` is superharmonic on `ℝ^d` and
discontinuous at `0`. With `𝒢(0) = +∞`, `u = 1` at the points `y_n`; elsewhere the series converges and `u` is the real
expression. -/
def E_discontinuous : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ (y : ℕ → EucSpace d) (m : ℕ → ℝ), (∀ n, y n ≠ 0) → Tendsto y atTop (𝓝 0) →
    (∀ n, 0 < m n) → Summable (fun n => m n * contGreen d (y n)) → ∑' n, m n * contGreen d (y n) < 1 →
      IsSuperharmonicOn (Set.univ : Set (EucSpace d))
          (fun x => (((if ∃ n, x = y n then 1 else min 1 (∑' n, m n * contGreen d (x - y n))) : ℝ) : EReal)) ∧
        ¬ ContinuousAt (fun x => if ∃ n, x = y n then 1 else min 1 (∑' n, m n * contGreen d (x - y n))) 0

/-- `l.arcsine-potential` (65beea4 line 1344): let `α < β` and `μ_{α,β}` the arcsine law. (a) For every real `s`,
`∫ log|s - t| μ_{α,β}(dt) ≥ log((β - α)/4)`, with equality when `α ≤ s ≤ β`. (b) For every `q ≥ 0`,
`∫ log(1 + q/(t - α)) μ_{α,β}(dt) ≤ 2 √(q/(β - α))`. (The integrands are integrable.) -/
def l_arcsine_potential : Prop :=
  ∀ α β : ℝ, α < β →
    (∀ s : ℝ, Integrable (fun t => Real.log |s - t|) (arcsineLaw α β) ∧
      Real.log ((β - α) / 4) ≤ ∫ t, Real.log |s - t| ∂arcsineLaw α β ∧
      (s ∈ Set.Icc α β → ∫ t, Real.log |s - t| ∂arcsineLaw α β = Real.log ((β - α) / 4))) ∧
    ∀ q : ℝ, 0 ≤ q → Integrable (fun t => Real.log (1 + q / (t - α))) (arcsineLaw α β) ∧
      ∫ t, Real.log (1 + q / (t - α)) ∂arcsineLaw α β ≤ 2 * Real.sqrt (q / (β - α))

/-! ### Section `s.beurling-continuum`: plane geometry -/

/-- `l.folding-capture` (65beea4 line 1867): let `K ⊂ ℝ²` be compact, `δ > 0` and
`K^δ = {e^{iφ} z : z ∈ K, |φ| ≤ δ}`. There are `N ≥ 0` and lines `ℓ_1, …, ℓ_{2N+1}` through the origin, none the real
axis, with `K* ⊂ 𝓕_{ℓ_{2N+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1} K^δ` (line `ℓ_j = ℝ e^{iθ_j}` with `sin θ_j ≠ 0`; the fold across `ℓ_1` is
applied first). -/
def l_folding_capture : Prop :=
  ∀ K : Set ℂ, IsCompact K → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∃ θ : Fin (2 * N + 1) → ℝ, (∀ j, Real.sin (θ j) ≠ 0) ∧
    circProj K ⊆ (List.ofFn θ).foldl (fun E t => foldAcross t E)
      {w | ∃ z ∈ K, ∃ φ : ℝ, |φ| ≤ δ ∧ w = Complex.exp ((φ : ℂ) * Complex.I) * z}

/-! ### Bridges (not book labels) -/

/-- Book line 375 (after `l.equivalentdefs`, from `t.harmonicsmooth`): a function on an open set `Ω ⊂ ℝ^d` is harmonic
(mean value property) iff it is `C²` with vanishing Laplacian on `Ω`, the library's `IsHarmonicR` used by the frozen
statements of `chapter-discrete-potential-theory.tex`. -/
def bridge_isMVHarmonicOn_iff_isHarmonicR : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, IsMVHarmonicOn Ω u ↔ IsHarmonicR d Ω u

end LaplacianGrowth.Book.Statement
