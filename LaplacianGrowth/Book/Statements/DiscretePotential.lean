import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Potential.ReflectionCoupling
import LaplacianGrowth.Potential.DiscretePolynomial
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Process.Stopping

/-!
# Frozen statements: `chapter-discrete-potential-theory.tex`

One `Prop` per book `\label`. Book pin `65beea4` (re-pinned from `202e94f` through `e62dbdb`; docstring line numbers refer to `65beea4`). A locally finite connected graph is a simple symmetric strongly connected
`Digraph`; `Δ` is `Digraph.laplacian` (book eq. `general-laplace-graph`).
-/

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `l.finite-graph-maximum` as frozen at book pin `202e94f` (superseded at `e62dbdb` by `l_finite_graph_maximum_v2`): if `A`
is a nonempty finite proper subset and `Δh ≥ 0` on `A`, the maximum of `h`
on `A` is at most its maximum on the vertices outside `A` adjacent to `A`. -/
def l_finite_graph_maximum : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ A : Set V, A.Finite → A.Nonempty → A ≠ Set.univ → ∀ h : V → ℝ, (∀ x ∈ A, 0 ≤ G.laplacian h x) →
      ∀ x ∈ A, ∃ y ∈ G.outerBoundary A, h x ≤ h y

/-- `l.finite-graph-maximum` (65beea4 line 73, Maximum Principle). Successor of `l_finite_graph_maximum` at book pin
`e62dbdb`, where the statement became: for `h : Ā → ℝ` with `Δh ≥ 0` on `A`, `max_{Ā} h = max_{∂A} h`. Here `∂A` is
the outer boundary (vertices outside `A` with a neighbour in `A`) and `Ā = A ∪ ∂A`; `Ā` is finite, so the equation says:
`∂A` is nonempty and every value of `h` on `Ā` is at most some value of `h` on `∂A` (as in `l_discreteMP`). Only the
values of `h` on `Ā` enter (`Δh` on `A` reads `h` on `Ā`), so `h` is taken on all of `V`. -/
def l_finite_graph_maximum_v2 : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
    ∀ A : Set V, A.Finite → A.Nonempty → A ≠ Set.univ → ∀ h : V → ℝ, (∀ x ∈ A, 0 ≤ G.laplacian h x) →
      (G.outerBoundary A).Nonempty ∧ ∀ x ∈ A ∪ G.outerBoundary A, ∃ y ∈ G.outerBoundary A, h x ≤ h y

/-- `l.discreteMP` (65beea4 line 97), the discrete minimum principle on `ℤ^d`: if `A` is nonempty and finite and `f` is
superharmonic on `A`, then `min_{Ā} f = min_{∂A} f` (here: `∂A` is nonempty and every value of `f` on `Ā = A ∪ ∂A` is at
least some value on `∂A`). -/
def l_discreteMP : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → A.Nonempty → ∀ f : (Fin d → ℤ) → ℝ,
    (∀ x ∈ A, (zd d).laplacian f x ≤ 0) → ((zd d).outerBoundary A).Nonempty ∧
      ∀ x ∈ A ∪ (zd d).outerBoundary A, ∃ y ∈ (zd d).outerBoundary A, f y ≤ f x

/-- `t.DOST` (65beea4 line 200), Doob's optional stopping theorem: for a martingale `M` and an almost surely finite stopping time
`T`, if (a) `|M_{n∧T}| ≤ Z` a.s. for every `n` with `Z` integrable, or (b) `E[T] < ∞` and `sup_{n≥1} |M_n - M_{n-1}| ≤ K`
a.s., then `M_T` is integrable and `E[M_T] = E[M_0]`. -/
def t_DOST : Prop :=
  ∀ {Ω : Type u} {m0 : MeasurableSpace Ω} (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure μ]
    (ℱ : MeasureTheory.Filtration ℕ m0) (M : ℕ → Ω → ℝ) (T : Ω → ℕ∞),
    MeasureTheory.Martingale M ℱ μ → MeasureTheory.IsStoppingTime ℱ T → (∀ᵐ ω ∂μ, T ω ≠ ⊤) →
      ((∃ Z : Ω → ℝ, MeasureTheory.Integrable Z μ ∧
          ∀ n, ∀ᵐ ω ∂μ, |MeasureTheory.stoppedProcess M T n ω| ≤ Z ω) ∨
        ((∫⁻ ω, (T ω : ENNReal) ∂μ) < ⊤ ∧ ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂μ, ∀ n, 1 ≤ n → |M n ω - M (n - 1) ω| ≤ K)) →
      MeasureTheory.Integrable (MeasureTheory.stoppedValue M T) μ ∧
        ∫ ω, MeasureTheory.stoppedValue M T ω ∂μ = ∫ ω, M 0 ω ∂μ

-- Batch 7a (frozen)

section Batch7a

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### Statements of Batch 7a; definitions are in `LaplacianGrowth/Potential/GreenZd.lean` and `LaplacianGrowth/Walk/Green.lean` -/

/-- `l.ballexittime` (65beea4 line 247): fix `r > 0` and `B = 𝔹^∙(0, r) ⊂ ℤ^d`. Then for `x ∈ B`,
`r² - |x|² ≤ E_x[τ_{∂B}] < (r + 1)² - |x|²`. -/
def l_ballexittime : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ r : ℝ, 0 < r → ∀ x ∈ zdBall d r,
    ENNReal.ofReal (r ^ 2 - zdNorm x ^ 2) ≤ (zd d).expHitTime ((zd d).outerBoundary (zdBall d r)) x ∧
      (zd d).expHitTime ((zd d).outerBoundary (zdBall d r)) x < ENNReal.ofReal ((r + 1) ^ 2 - zdNorm x ^ 2)

/-- `l.exitharmonic` (65beea4 line 292): let `A ⊂ ℤ^d` be finite and `h₀ : ∂A → ℝ` (written as a function on all of `ℤ^d`, only its values on `∂A` enter).
Then `h(x) = E_x[h₀(X_{τ_{∂A}})]` agrees with `h₀` on `∂A` and is discrete harmonic in `A`. -/
def l_exitharmonic : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Finite → ∀ h₀ : (Fin d → ℤ) → ℝ,
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x, h x = zdExitExp d A h₀ x) →
      (∀ y ∈ (zd d).outerBoundary A, h y = h₀ y) ∧ ∀ x ∈ A, (zd d).laplacian h x = 0

/-- `l.polya` (65beea4 line 469): simple random walk in `ℤ^d` is recurrent for `d = 1, 2` and transient for `d ≥ 3`; for `d = 1, 2` the walk from any
starting point visits every site infinitely often, almost surely; and for every `d ≥ 1` there is `C_d` with `sup_x P_0{X_n = x} ≤ C_d n^{-d/2}` for all `n ≥ 1`. -/
def l_polya : Prop :=
  (∀ d : ℕ, 1 ≤ d → d ≤ 2 → ∀ x : Fin d → ℤ, (zd d).IsRecurrentAt x) ∧
  (∀ d : ℕ, 3 ≤ d → ∀ x : Fin d → ℤ, ¬ (zd d).IsRecurrentAt x) ∧
  (∀ d : ℕ, 1 ≤ d → d ≤ 2 → ∀ x y : Fin d → ℤ, ∀ᵐ ω ∂driverLaw, {k : ℕ | (zd d).walkPath x ω k = y}.Infinite) ∧
  (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ x : Fin d → ℤ,
    (driverLaw {ω | (zd d).walkPath 0 ω n = x}).toReal ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2))

/-- `l.diagonal-potential` (65beea4 line 590): in dimension two the limit defining `a` exists at the diagonal sites `(n, n)`, `n ≥ 0` (the reading of the printed proof;
every `x ∈ ℤ²` is `l.potential-kernel`), and for every integer
`n ≥ 0`, `a(n+1, n+1) - a(n, n) = 1/(π (2n + 1))` and `a(n, n) = (1/π) ∑_{j=1}^n 1/(2j - 1)`. -/
def l_diagonal_potential : Prop :=
  (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun m : ℕ => zdGreenN 2 m 0 - zdGreenN 2 m ![(n : ℤ), (n : ℤ)]) atTop (𝓝 L)) ∧
  ∀ n : ℕ, potentialKernel 2 ![(n + 1 : ℤ), (n + 1 : ℤ)] - potentialKernel 2 ![(n : ℤ), (n : ℤ)] = 1 / (Real.pi * (2 * n + 1)) ∧
    potentialKernel 2 ![(n : ℤ), (n : ℤ)] = (1 / Real.pi) * ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1)

/-- `l.potential-kernel` (65beea4 line 678): in dimension two the limit defining `a` exists at every `x ∈ ℤ²`; `a` is even, vanishes at the origin and is
positive elsewhere; `Δ a = δ_0` (`Δ` the discrete Laplacian, `∑_{y∼x}(a(y) - a(x))`) and `a(𝐞_1) = 1/4`; and there is a constant `C` with
`|a(x) - (1/2π) log(1 + |x|)| ≤ C` for every `x ∈ ℤ²`. -/
def l_potential_kernel : Prop :=
  (∀ x : Fin 2 → ℤ, ∃ L : ℝ, Tendsto (fun m : ℕ => zdGreenN 2 m 0 - zdGreenN 2 m x) atTop (𝓝 L)) ∧
  (∀ x : Fin 2 → ℤ, potentialKernel 2 (-x) = potentialKernel 2 x) ∧ potentialKernel 2 0 = 0 ∧
  (∀ x : Fin 2 → ℤ, x ≠ 0 → 0 < potentialKernel 2 x) ∧
  (∀ x : Fin 2 → ℤ, (zd 2).laplacian (potentialKernel 2) x = if x = 0 then 1 else 0) ∧
  potentialKernel 2 ![1, 0] = 1 / 4 ∧
  ∃ C : ℝ, ∀ x : Fin 2 → ℤ, |potentialKernel 2 x - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤ C

/-- `t.greenasymp` (65beea4 line 776): as `|x| → ∞`, for `d ≥ 3`, `𝒢(x) = a_d |x|^{2-d} + O(|x|^{-d})`; for `d = 2`,
`𝒢(x) = -a(x) = -(1/2π) log |x| - κ + O(|x|^{-2})`. The `O` constants depend only on `d`: there are `C` and `R` with the bound for all `x` with `|x| ≥ R`. -/
def t_greenasymp : Prop :=
  (∀ d : ℕ, 3 ≤ d → ∃ C R : ℝ, ∀ x : Fin d → ℤ, R ≤ zdNorm x →
    |zdGreen d x - greenConstAd d * zdNorm x ^ (2 - (d : ℝ))| ≤ C * zdNorm x ^ (-(d : ℝ))) ∧
  ∃ C R : ℝ, ∀ x : Fin 2 → ℤ, R ≤ zdNorm x →
    |(-potentialKernel 2 x) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm x) - potentialKappa)| ≤ C * zdNorm x ^ (-(2 : ℝ))

/-- `l.potential-killed-green` (65beea4 line 876): for all `x, y ∈ ℤ² ∖ {0}`, the sum defining the killed Green function of `A = ℤ² ∖ {0}` is finite and
`𝒢_A(x, y) = a(x) + a(y) - a(x - y)`. -/
def l_potential_killed_green : Prop :=
  ∀ x y : Fin 2 → ℤ, x ≠ 0 → y ≠ 0 →
    zdKilledGreen 2 {0}ᶜ x y < ⊤ ∧
      (zdKilledGreen 2 {0}ᶜ x y).toReal = potentialKernel 2 x + potentialKernel 2 y - potentialKernel 2 (x - y)

/-- `c.potential-subadditive` (65beea4 line 930): for all `u, v ∈ ℤ²`, `a(u + v) ≤ a(u) + a(v)`; and for all `x, y ∈ ℤ²`,
`|a(x) - a(x - y)| ≤ a(y) ≤ (|y_1| + |y_2|)/4`. -/
def c_potential_subadditive : Prop :=
  (∀ u v : Fin 2 → ℤ, potentialKernel 2 (u + v) ≤ potentialKernel 2 u + potentialKernel 2 v) ∧
  ∀ x y : Fin 2 → ℤ, |potentialKernel 2 x - potentialKernel 2 (x - y)| ≤ potentialKernel 2 y ∧
    potentialKernel 2 y ≤ (|(y 0 : ℝ)| + |(y 1 : ℝ)|) / 4

/-- `l.crude-potential` (65beea4 line 954): in dimensions `d ≥ 3` the Green function is positive and bounded, and `𝒢(x) → 0` as `|x| → ∞`
(`Tendsto … cofinite`: outside every finite set of sites, equivalently outside every ball). -/
def l_crude_potential : Prop :=
  ∀ d : ℕ, 3 ≤ d → (∀ x : Fin d → ℤ, 0 < zdGreen d x) ∧ (∃ C : ℝ, ∀ x : Fin d → ℤ, zdGreen d x ≤ C) ∧
    Tendsto (zdGreen d) cofinite (𝓝 0)

/-- `l.ballgreens` (65beea4 line 974): let `d ≥ 2`, `r ≥ 2`, `B = 𝔹^∙(0, r) ⊂ ℤ^d`, and `a_d`, `κ` as in `t.greenasymp`. The killed Green function of `B` with
pole at the center satisfies, for `x ∈ B ∖ {0}` (a), and at the center (b): in `d = 2`, `𝒢_B(0, x) = (1/2π) log (r/|x|) + O(r⁻¹ + |x|⁻²)` and
`𝒢_B(0, 0) = (1/2π) log r + κ + O(r⁻¹)`; in `d ≥ 3`, `𝒢_B(0, x) = a_d (|x|^{2-d} - r^{2-d}) + O(r^{1-d} + |x|^{-d})` and
`𝒢_B(0, 0) = 𝒢(0) - a_d r^{2-d} + O(r^{1-d})`. The `O` constants depend only on `d` (uniform in `r ≥ 2` and `x`). -/
def l_ballgreens : Prop :=
  (∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    (∀ x ∈ zdBall 2 r, x ≠ 0 →
      |(zdKilledGreen 2 (zdBall 2 r) 0 x).toReal - (1 / (2 * Real.pi)) * Real.log (r / zdNorm x)| ≤ C * (r⁻¹ + zdNorm x ^ (-(2 : ℝ)))) ∧
    |(zdKilledGreen 2 (zdBall 2 r) 0 0).toReal - ((1 / (2 * Real.pi)) * Real.log r + potentialKappa)| ≤ C * r⁻¹) ∧
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ, ∀ r : ℝ, 2 ≤ r →
    (∀ x ∈ zdBall d r, x ≠ 0 →
      |(zdKilledGreen d (zdBall d r) 0 x).toReal - greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - r ^ (2 - (d : ℝ)))| ≤
        C * (r ^ (1 - (d : ℝ)) + zdNorm x ^ (-(d : ℝ)))) ∧
    |(zdKilledGreen d (zdBall d r) 0 0).toReal - (zdGreen d 0 - greenConstAd d * r ^ (2 - (d : ℝ)))| ≤ C * r ^ (1 - (d : ℝ))

/-- `l.taylor234` (65beea4 line 1099): let `Ω ⊂ ℝ^d` be open. (a) If `f ∈ C²(Ω)` has uniformly continuous second derivatives in `Ω`, then
`sup_{Ω_δ^+} |Δ_δ^∙ f - Δ f| → 0` as `δ → 0` (written with `ε`, `δ₀`). (b) If `f ∈ C⁴(Ω)` has uniformly bounded fourth derivatives in `Ω`, then
`sup_{Ω_δ^+} |Δ_δ^∙ f - Δ f| ≤ (δ²/12) ∑_i sup_Ω |∂_i⁴ f|`. (c) If `f ∈ C⁶(Ω)` has uniformly bounded sixth derivatives in `Ω`, then
`sup_{x ∈ Ω_δ^+} |Δ_δ^∙ f(x) - Δ f(x) - (δ²/12) ∑_i ∂_i⁴ f(x)| ≤ (2 δ⁴/6!) ∑_i sup_Ω |∂_i⁶ f|`. (b) and (c) hold for every `δ > 0`; "uniformly bounded
derivatives" is `‖iteratedFDeriv ℝ k f x‖ ≤ M` for `x ∈ Ω`; the suprema over `Ω_δ^+` are written as bounds at every `x ∈ Ω_δ^+`. -/
def l_taylor234 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ f : EucSpace d → ℝ,
    (ContDiffOn ℝ 2 f Ω → UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 f x) Ω →
      ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ interiorLatticePoints d δ Ω,
        |discreteLapDelta d δ f x - euclLaplacian d f x| ≤ ε) ∧
    (ContDiffOn ℝ 4 f Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∀ x ∈ interiorLatticePoints d δ Ω,
        |discreteLapDelta d δ f x - euclLaplacian d f x| ≤ δ ^ 2 / 12 * ∑ i, ⨆ y : Ω, |purePartial d 4 f i y|) ∧
    (ContDiffOn ℝ 6 f Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 f x‖ ≤ M) →
      ∀ δ : ℝ, 0 < δ → ∀ x ∈ interiorLatticePoints d δ Ω,
        |discreteLapDelta d δ f x - euclLaplacian d f x - δ ^ 2 / 12 * ∑ i, purePartial d 4 f i x| ≤
          2 * δ ^ 4 / (Nat.factorial 6 : ℝ) * ∑ i, ⨆ y : Ω, |purePartial d 6 f i y|)

/-- `t.dirichletconvergenceC2` (65beea4 line 1193). SUPERSEDED by `t_dirichletconvergenceC2_v2` (its hypothesis "`U_δ` nonempty
for every `δ > 0`" cannot hold). Let `x₀ ∈ ℝ^d`, `R > 0`, `Ω ⊂ 𝔹(x₀, R)` open and `h` harmonic in `Ω`. For `δ > 0` let `U_δ` be a nonempty
subset of `Ω_δ^+` and `h_δ` discrete harmonic in `U_δ` (`Δ_δ^∙ h_δ = 0` on `U_δ`) with boundary values `h` on `∂U_δ`. (a) If `h` has uniformly continuous second derivatives
in `Ω`, then `max_{U_δ} |h_δ - h| → 0` as `δ ↓ 0`. (b) If `h` has uniformly bounded fourth derivatives, then
`max_{U_δ} |h_δ - h| ≤ (R² δ²/(24 d)) ∑_i sup_Ω |∂_i⁴ h|` (every `δ > 0`). (c) If `h` has uniformly bounded sixth derivatives and `(1/12) ∑_i ∂_i⁴ h ≥ 2β` in `Ω` for some `β > 0`,
then for all sufficiently small `δ > 0`, `h_δ(x) - h(x) ≥ (β/2d) δ² dist(x, ∂U_δ)²` for every `x ∈ U_δ`. The families `δ ↦ U_δ`, `δ ↦ h_δ` are functions on
`(0, ∞)`; `h_δ` and `h` are functions on `ℝ^d` (only values on `U_δ ∪ ∂U_δ ⊂ Ω` enter). -/
def t_dirichletconvergenceC2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (x₀ : EucSpace d) (R : ℝ), 0 < R → ∀ Ω : Set (EucSpace d), IsOpen Ω → Ω ⊆ Metric.ball x₀ R →
    ∀ h : EucSpace d → ℝ, IsHarmonicR d Ω h →
      ∀ (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ),
        (∀ δ : ℝ, 0 < δ → (U δ).Nonempty ∧ U δ ⊆ interiorLatticePoints d δ Ω) →
        (∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y) →
          (UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 h x) Ω →
            ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ, |hδ δ x - h x| ≤ ε) ∧
          (ContDiffOn ℝ 4 h Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 h x‖ ≤ M) →
            ∀ δ : ℝ, 0 < δ → ∀ x ∈ U δ,
              |hδ δ x - h x| ≤ R ^ 2 * δ ^ 2 / (24 * d) * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y|) ∧
          (ContDiffOn ℝ 6 h Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 h x‖ ≤ M) →
            ∀ β : ℝ, 0 < β → (∀ x ∈ Ω, 2 * β ≤ (1 / 12) * ∑ i, purePartial d 4 h i x) →
              ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ,
                β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ (U δ)) ^ 2 ≤ hδ δ x - h x)

/-- `t.dirichletconvergenceC2` (65beea4 line 1193), successor of `t_dirichletconvergenceC2`, whose hypothesis "`U_δ` nonempty for every `δ > 0`"
cannot hold (`Ω ⊂ 𝔹(x₀, R)` gives `Ω_δ^+ = ∅` for `δ ≥ R`): here `U_δ ⊆ Ω_δ^+` may be empty, and every conclusion is over `x ∈ U_δ`. Let `x₀ ∈ ℝ^d`, `R > 0`, `Ω ⊂ 𝔹(x₀, R)` open and `h` harmonic in `Ω`. For `δ > 0` let `U_δ` be a
subset of `Ω_δ^+` and `h_δ` discrete harmonic in `U_δ` (`Δ_δ^∙ h_δ = 0` on `U_δ`) with boundary values `h` on `∂U_δ`. (a) If `h` has uniformly continuous second derivatives
in `Ω`, then `max_{U_δ} |h_δ - h| → 0` as `δ ↓ 0`. (b) If `h` has uniformly bounded fourth derivatives, then
`max_{U_δ} |h_δ - h| ≤ (R² δ²/(24 d)) ∑_i sup_Ω |∂_i⁴ h|` (every `δ > 0`). (c) If `h` has uniformly bounded sixth derivatives and `(1/12) ∑_i ∂_i⁴ h ≥ 2β` in `Ω` for some `β > 0`,
then for all sufficiently small `δ > 0`, `h_δ(x) - h(x) ≥ (β/2d) δ² dist(x, ∂U_δ)²` for every `x ∈ U_δ`. The families `δ ↦ U_δ`, `δ ↦ h_δ` are functions on
`(0, ∞)`; `h_δ` and `h` are functions on `ℝ^d` (only values on `U_δ ∪ ∂U_δ ⊂ Ω` enter). -/
def t_dirichletconvergenceC2_v2 : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ (x₀ : EucSpace d) (R : ℝ), 0 < R → ∀ Ω : Set (EucSpace d), IsOpen Ω → Ω ⊆ Metric.ball x₀ R →
    ∀ h : EucSpace d → ℝ, IsHarmonicR d Ω h →
      ∀ (U : ℝ → Set (EucSpace d)) (hδ : ℝ → EucSpace d → ℝ),
        (∀ δ : ℝ, 0 < δ → U δ ⊆ interiorLatticePoints d δ Ω) →
        (∀ δ : ℝ, 0 < δ → (∀ x ∈ U δ, discreteLapDelta d δ (hδ δ) x = 0) ∧ ∀ y ∈ latticeOuterBoundary d δ (U δ), hδ δ y = h y) →
          (UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 h x) Ω →
            ∀ ε : ℝ, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ, |hδ δ x - h x| ≤ ε) ∧
          (ContDiffOn ℝ 4 h Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 h x‖ ≤ M) →
            ∀ δ : ℝ, 0 < δ → ∀ x ∈ U δ,
              |hδ δ x - h x| ≤ R ^ 2 * δ ^ 2 / (24 * d) * ∑ i, ⨆ y : Ω, |purePartial d 4 h i y|) ∧
          (ContDiffOn ℝ 6 h Ω → (∃ M : ℝ, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 h x‖ ≤ M) →
            ∀ β : ℝ, 0 < β → (∀ x ∈ Ω, 2 * β ≤ (1 / 12) * ∑ i, purePartial d 4 h i x) →
              ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ U δ,
                β / (2 * d) * δ ^ 2 * Metric.infDist x (latticeOuterBoundary d δ (U δ)) ^ 2 ≤ hδ δ x - h x)

end Batch7a

-- Batch 7b (frozen)

section Batch7b

open MeasureTheory Filter Topology

/-! ### Statements of Batch 7b; definitions are in `Potential/GreenZd.lean`, `Potential/ReflectionCoupling.lean` and `Potential/DiscretePolynomial.lean` -/

/-- `l.killed-green-convergence` (65beea4 line 1325): let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r) ⊂ ℝ^d`; for `y ∈ B` let `h_y` be harmonic in `B` with boundary values `𝒢_{ℝ^d}(· - y)`
and `𝒢_B(x, y) = 𝒢_{ℝ^d}(x - y) - h_y(x)`. Let `K ⊂ B × B` be compact and disjoint from the diagonal. Then there are `C` and `R₀`, depending only on `d`, `r` and `K`, such that
`|R^{d-2} 𝒢_{𝔹^∙_{rR}}(x, y) - 𝒢_B(x/R, y/R)| ≤ C/R` for every `R ≥ R₀` and all `x, y ∈ 𝔹^∙_{rR}` with `(x/R, y/R) ∈ K`. The family `h` is given as a function `h y x = h_y(x)`
(harmonic in `B`, continuous on the closed ball, equal to `𝒢_{ℝ^d}(· - y)` on the sphere); `C, R₀` are chosen before `h`, so they do not depend on it. -/
def l_killed_green_convergence : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ, 0 < r → ∀ K : Set (EucSpace d × EucSpace d),
    IsCompact K → K ⊆ Metric.ball 0 r ×ˢ Metric.ball 0 r → (∀ p ∈ K, p.1 ≠ p.2) →
    ∃ C R₀ : ℝ, ∀ h : EucSpace d → EucSpace d → ℝ,
      (∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧ IsHarmonicR d (Metric.ball 0 r) (h y) ∧
        ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y)) →
      ∀ R : ℝ, 0 < R → R₀ ≤ R → ∀ x y : Fin d → ℤ, x ∈ zdBall d (r * R) → y ∈ zdBall d (r * R) →
        (R⁻¹ • zdToEuc d x, R⁻¹ • zdToEuc d y) ∈ K →
          |R ^ (d - 2) * (zdKilledGreen d (zdBall d (r * R)) x y).toReal -
              (contGreen d (R⁻¹ • zdToEuc d x - R⁻¹ • zdToEuc d y) - h (R⁻¹ • zdToEuc d y) (R⁻¹ • zdToEuc d x))| ≤ C / R

/-- `l.continuous-killed-green` (65beea4 line 1482): let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)`, `h_y` as in `l.killed-green-convergence` and `𝒢_B(x, y) = 𝒢_{ℝ^d}(x - y) - h_y(x)` for `x ≠ y`.
(a) `𝒢_B` is positive and continuous on `{(x, y) ∈ B × B : x ≠ y}`. (b) For `0 < s < t < r`, every `p ∈ B` with `|p| ≥ t` and all `ξ, η ∈ 𝔹̄(0, s)`,
`𝒢_B(ξ, p) ≤ ((t + s)/(t - s))^d 𝒢_B(η, p)`. -/
def l_continuous_killed_green : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ r : ℝ, 0 < r → ∀ h : EucSpace d → EucSpace d → ℝ,
    (∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧ IsHarmonicR d (Metric.ball 0 r) (h y) ∧
      ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y)) →
    ((∀ p ∈ {p : EucSpace d × EucSpace d | p.1 ∈ Metric.ball 0 r ∧ p.2 ∈ Metric.ball 0 r ∧ p.1 ≠ p.2},
        0 < contGreen d (p.1 - p.2) - h p.2 p.1) ∧
      ContinuousOn (fun p : EucSpace d × EucSpace d => contGreen d (p.1 - p.2) - h p.2 p.1)
        {p : EucSpace d × EucSpace d | p.1 ∈ Metric.ball 0 r ∧ p.2 ∈ Metric.ball 0 r ∧ p.1 ≠ p.2}) ∧
    ∀ s t : ℝ, 0 < s → s < t → t < r → ∀ p ∈ Metric.ball (0 : EucSpace d) r, t ≤ ‖p‖ →
      ∀ ξ ∈ Metric.closedBall (0 : EucSpace d) s, ∀ η ∈ Metric.closedBall (0 : EucSpace d) s,
        contGreen d (ξ - p) - h p ξ ≤ ((t + s) / (t - s)) ^ d * (contGreen d (η - p) - h p η)

/-- `l.discrete-harnack` (65beea4 line 1525), the discrete Harnack inequality: for each `d ≥ 2` there is `R₀(d) < ∞` such that, for every `z ∈ ℤ^d`, every `R ≥ R₀(d)` and every `h : 𝔹^∙(z, R) → ℝ_{≥0}`
that is discrete harmonic at every lattice point whose nearest neighbours all lie in `𝔹^∙(z, R)`, `max_{𝔹^∙(z, R/2)} h ≤ 4^d min_{𝔹^∙(z, R/2)} h`
(written as `h x ≤ 4^d h y` for all `x, y ∈ 𝔹^∙(z, R/2)`; `h` is a function on `ℤ^d` of which only the values on `𝔹^∙(z, R)` enter). -/
def l_discrete_harnack : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ 4 ^ d * h y

/-- `l.zeroboundary` (65beea4 line 1641): if `h : ℤ^d → ℝ` is discrete harmonic and `h(x) → 0` as `|x| → ∞`, then `h = 0` (`|x| → ∞` is the cofinite filter of `ℤ^d`; `d ≥ 1`). -/
def l_zeroboundary : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x = 0) → Tendsto h cofinite (𝓝 0) → ∀ x, h x = 0

/-- `t.polynomialgrowth` (65beea4 line 1657): let `d ≥ 2`. If `h : ℤ^d → ℝ` is discrete harmonic and there is an integer `n ≥ 0` with `|h(x)|/|x|^n → 0` as `|x| → ∞`,
then `h` is a polynomial function of degree at most `n - 1` (degree at most `-1` means `h = 0`). -/
def t_polynomialgrowth : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x = 0) →
    ∀ n : ℕ, Tendsto (fun x => |h x| / zdNorm x ^ n) cofinite (𝓝 0) → IsPolyLE d ((n : ℤ) - 1) h

/-- `l.finitedif` (65beea4 line 1670): let `n ≥ 0`. A function `f : ℤ^d → ℝ` is a polynomial of degree at most `n` if and only if, for every `1 ≤ i ≤ d`, the difference
`D_i f(x) = f(x + 𝐞_i) - f(x)` is a polynomial of degree at most `n - 1` (degree at most `-1` means zero). -/
def l_finitedif : Prop :=
  ∀ d n : ℕ, ∀ f : (Fin d → ℤ) → ℝ,
    IsPolyLE d n f ↔ ∀ i : Fin d, IsPolyLE d ((n : ℤ) - 1) (fun x => f (x + Pi.single i 1) - f x)

/-- `l.reflectioncoupling` (65beea4 line 1806): let `d ≥ 2` and `R > 0`. For the reflection coupling `(X, Y)` of lazy random walks started at `x` and `x + 𝐞_i`,
let `τ_R` be the first time at which either walk is outside `𝔹^∙(x, R)`. Then `P{τ_R < T_meet} ≤ 4d/R`, `T_meet = inf {t ≥ 0 : X_t = Y_t}`. The coupling is the explicit one
on the driver space of `Potential/ReflectionCoupling.lean`; the times are in `ℕ∞` (`τ_R < T_meet` includes `T_meet = ∞` with `τ_R` finite). -/
def l_reflectioncoupling : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ R : ℝ, 0 < R → ∀ (x : Fin d → ℤ) (i : Fin d),
    (driverLaw {ω | Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 ∉ zdBallAt d x R ∨ p.2 ∉ zdBallAt d x R} (reflectPath d x i ω) <
      Digraph.hitTime {p : (Fin d → ℤ) × (Fin d → ℤ) | p.1 = p.2} (reflectPath d x i ω)}).toReal ≤ 4 * d / R

/-- `l.slicedball` (65beea4 line 1827): let `R > 0`, `r ≥ 0` and `b ∈ ℝ^d` a unit vector. Let `T_R` and `T_ℍ` be the first exit times of simple random walk from the ball `𝔹^∙(0, R)` and from the
half-space `ℍ = {x ∈ ℤ^d : b · x ≤ r}`. Then `P_0{T_R ≤ T_ℍ} ≤ d (r + 1)(R + 1)/R²` (times in `ℕ∞`; `d ≥ 1`). -/
def l_slicedball : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ R r : ℝ, 0 < R → 0 ≤ r → ∀ b : EucSpace d, ‖b‖ = 1 →
    (driverLaw {ω | Digraph.hitTime (zdBall d R)ᶜ ((zd d).walkPath 0 ω) ≤
      Digraph.hitTime {x : Fin d → ℤ | ¬ (inner ℝ b (zdToEuc d x) ≤ r)} ((zd d).walkPath 0 ω)}).toReal ≤ d * (r + 1) * (R + 1) / R ^ 2

/-- `l.first-differences` (65beea4 line 1915): let `d ≥ 2`, `x ∈ ℤ^d`, `R > 0`, and `h` a real function on the closure of `𝔹^∙(x, R)` that is discrete harmonic in `𝔹^∙(x, R)`.
Then for every unit step `v ∈ {±𝐞_1, …, ±𝐞_d}`, `|h(x + v) - h(x)| ≤ (4d/R) osc_{∂𝔹^∙(x, R)} h`, `osc_S h = max_S h - min_S h` and `∂` the outer boundary in `ℤ^d`
(`h : ℤ^d → ℝ`, of which only the values on the closure enter; the closure is `𝔹^∙(x, R) ∪ ∂𝔹^∙(x, R)`). -/
def l_first_differences : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ x : Fin d → ℤ, ∀ R : ℝ, 0 < R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d x R, (zd d).laplacian h y = 0) →
    ∀ (i : Fin d) (σ : ℤ), σ = 1 ∨ σ = -1 →
      |h (x + σ • Pi.single i 1) - h x| ≤
        4 * d / R * ((⨆ y : (zd d).outerBoundary (zdBallAt d x R), h y) - ⨅ y : (zd d).outerBoundary (zdBallAt d x R), h y)

/-- `l.discretepolynomial` (65beea4 line 2065): let `f ∈ ℝ[x_1, …, x_d]` be a polynomial of total degree `k ≥ 0` and `Ξ` the map defined on monomials by `Ξ(∏ x_j^{k_j}) = ∏ P_{k_j}(x_j)`.
(a) `Δ^∙ Ξ(f) = Ξ(Δ f)` (as functions on `ℤ^d`); in particular `Ξ(f)` is discrete harmonic on `ℤ^d` iff `f` is harmonic on `ℝ^d` (here: `Δ f = 0` as a polynomial).
(b) If `k = 0` then `Ξ(f) = f`; if `k ≥ 1` then `f - Ξ(f)` has total degree at most `k - 2` (`0` has degree `-1`). -/
def l_discretepolynomial : Prop :=
  ∀ d k : ℕ, ∀ f : MvPolynomial (Fin d) ℝ, f.totalDegree = k →
    (∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d (discXi d f)) x = mvPolyFun d (discXi d (mvLaplacian d f)) x) ∧
    ((∀ x : Fin d → ℤ, (zd d).laplacian (mvPolyFun d (discXi d f)) x = 0) ↔ mvLaplacian d f = 0) ∧
    (k = 0 → discXi d f = f) ∧ (1 ≤ k → MvDegLE ((k : ℤ) - 2) (f - discXi d f))

/-- `l.dimension` (65beea4 line 2110): let `k ≥ 0`. The vector space of discrete harmonic polynomials of degree at most `k` in `x_1, …, x_d` has dimension
`C(k + d, d) - C(k + d - 2, d)`, the second binomial coefficient being zero when `k < 2` (`d ≥ 1`; the set of such polynomials is a subspace, so its dimension is that of its span). -/
def l_dimension : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ k : ℕ,
    Module.finrank ℝ (Submodule.span ℝ (discHarmPolySet d k)) = Nat.choose (k + d) d - (if k < 2 then 0 else Nat.choose (k + d - 2) d)

/-- `l.green-integral` (65beea4 line 2181): for `d ≥ 3` and `(u, m) ∈ ℤ^{d-1} × ℤ`, with `γ(θ) ≥ 0` defined by `cosh γ(θ) = 1 + ∑_{j=1}^{d-1} (1 - cos θ_j)`,
`𝒢(u, m) = (1/(2 (2π)^{d-1})) ∫_{[-π, π]^{d-1}} e^{-|m| γ(θ)} cos(u · θ) / sinh γ(θ) dθ`. For `d = 2` and `(n, m) ∈ ℤ²`, with `cosh γ(t) = 2 - cos t`,
`a(n, m) = (1/2π) ∫_0^π (1 - e^{-|m| γ(t)} cos(n t)) / sinh γ(t) dt`. (`γ` is any nonnegative function with the stated `cosh γ`; the write-up uses `d = e + 1`, `u = x ∘ castSucc`, `m = x (last e)`.) -/
def l_green_integral : Prop :=
  (∀ e : ℕ, 2 ≤ e → ∀ γ : (Fin e → ℝ) → ℝ, (∀ θ, 0 ≤ γ θ ∧ Real.cosh (γ θ) = 1 + ∑ j, (1 - Real.cos (θ j))) →
    ∀ x : Fin (e + 1) → ℤ,
      zdGreen (e + 1) x = 1 / (2 * (2 * Real.pi) ^ e) *
        ∫ θ in Set.pi Set.univ (fun _ : Fin e => Set.Icc (-Real.pi) Real.pi),
          Real.exp (-(|(x (Fin.last e) : ℝ)|) * γ θ) * Real.cos (∑ j, (x (Fin.castSucc j) : ℝ) * θ j) / Real.sinh (γ θ)) ∧
  ∀ γ : ℝ → ℝ, (∀ t, 0 ≤ γ t ∧ Real.cosh (γ t) = 2 - Real.cos t) → ∀ n m : ℤ,
    potentialKernel 2 ![n, m] = 1 / (2 * Real.pi) *
      ∫ t in Set.Icc 0 Real.pi, (1 - Real.exp (-(|(m : ℝ)|) * γ t) * Real.cos ((n : ℝ) * t)) / Real.sinh (γ t)

/-- `l.external-harmonic-measure-exists` (65beea4 line 2469): let `K ⊂ ℤ²` be finite and nonempty, `ℋ_K` its harmonic measure from infinity (`d.external-harmonic-measure`, 65beea4 line 2403),
`a` the potential kernel and `(a * ν)(x) = ∑_{v ∈ K} ν(v) a(x - v)`. (a) For every `z ∈ K` the limit `lim_{|y|→∞} P_y{X_{τ_K} = z}` exists (equals `ℋ_K(z)`), and `ℋ_K` is the unique probability measure on `K` whose potential
is constant on `K`. (b) Let `U_K` be the potential of `ℋ_K` minus its value on `K`. Then `U_K ≥ 0`, `U_K = 0` on `K`, `U_K` is harmonic on `ℤ² ∖ K`, `Δ U_K(v) = ℋ_K(v)` for `v ∈ K`, and `U_K(x) = a(x) + O(1)`
as `|x| → ∞`. (c) If `F : ℤ² → ℝ` is harmonic on `ℤ² ∖ K` and `F - a` is bounded, then `F(x) - U_K(x) = E_x[F(X_{τ_K})]` for every `x`. A measure on `K` is a function `ℤ² → ℝ`, nonnegative on `K`,
whose values off `K` are ignored; the "value of the potential on `K`" is its value at any `z₀ ∈ K` (all agree by (a)). -/
def l_external_harmonic_measure_exists : Prop :=
  ∀ K : Finset (Fin 2 → ℤ), K.Nonempty →
    ((∀ z ∈ K, Tendsto (fun y => zdHitProb 2 (K : Set (Fin 2 → ℤ)) y z) cofinite (𝓝 (extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z))) ∧
      (∀ z ∈ K, 0 ≤ extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z) ∧ ∑ z ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z = 1 ∧
      (∃ c : ℝ, ∀ x ∈ K, ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) = c) ∧
      ∀ ν : (Fin 2 → ℤ) → ℝ, (∀ z ∈ K, 0 ≤ ν z) → ∑ z ∈ K, ν z = 1 →
        (∃ c : ℝ, ∀ x ∈ K, ∑ v ∈ K, ν v * potentialKernel 2 (x - v) = c) →
          ∀ z ∈ K, ν z = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z) ∧
    (∀ z₀ ∈ K, ∀ U : (Fin 2 → ℤ) → ℝ,
        (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
          ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
        (∀ x, 0 ≤ U x) ∧ (∀ x ∈ K, U x = 0) ∧ (∀ x ∉ K, (zd 2).laplacian U x = 0) ∧
        (∀ v ∈ K, (zd 2).laplacian U v = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v) ∧
        ∃ C R : ℝ, ∀ x, R ≤ zdNorm x → |U x - potentialKernel 2 x| ≤ C) ∧
    (∀ z₀ ∈ K, ∀ U : (Fin 2 → ℤ) → ℝ,
        (∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
          ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) →
        ∀ F : (Fin 2 → ℤ) → ℝ, (∀ x ∉ K, (zd 2).laplacian F x = 0) → (∃ C : ℝ, ∀ x, |F x - potentialKernel 2 x| ≤ C) →
          ∀ x, F x - U x = zdHitExp 2 (K : Set (Fin 2 → ℤ)) F x)

end Batch7b

end LaplacianGrowth.Book.Statement
