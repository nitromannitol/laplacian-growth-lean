import LaplacianGrowth.Continuum.Basic

/-!
# Statements: four exercises of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

`x.growth-rate-in-cylinder` (line 2275), `x.mudonsker` (line 2364), `x.log` (line 2385) and `x.conformalsuper`
(line 2402), in the objects of `LaplacianGrowth/Book/Statements/ContinuousPotential.lean`: harmonic is
`IsMVHarmonicOn` (`d.harmonic`), superharmonic is `IsSuperharmonicOn` (`d.superharmonic`), `ℝ²` is `EucSpace 2` where
the minimum principles are used and `ℂ` (with Lebesgue measure) where holomorphic maps are, as in the frozen
`l_harmonic_holomorphic_composition`; the spherical average is `sphereAvg`.
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.growth-rate-in-cylinder` (65beea4 line 2275): let `Ω = {(x, y) : |x| < 1, y > 0}`. Suppose that `u` is
harmonic on `Ω`, that `u` extends continuously to the open boundary edges, with value `1` on the bottom edge and `0`
on the two vertical edges, and that the limit superior of `u` at each bottom corner is at most `1` (these hypotheses
are `Data u` below; the limit superior at a corner `q` is written: for every `ε > 0`, `u < 1 + ε` on `Ω` near `q`).
(a) If moreover `u` is bounded above, then `u(x, y) ≤ C e^{-y}` for some constant `C < ∞`. (b) The hypothesis that
`u` is bounded above cannot be dropped: some `u` satisfies `Data u` and no bound `u(x, y) ≤ C e^{-y}`. -/
def x_growth_rate_in_cylinder : Prop :=
  let Ω : Set (EucSpace 2) := {p | |p 0| < 1 ∧ 0 < p 1}
  let Data : (EucSpace 2 → ℝ) → Prop := fun u =>
    IsMVHarmonicOn Ω u ∧
    (∀ q : EucSpace 2, |q 0| < 1 → q 1 = 0 → Tendsto u (𝓝[Ω] q) (𝓝 1)) ∧
    (∀ q : EucSpace 2, |q 0| = 1 → 0 < q 1 → Tendsto u (𝓝[Ω] q) (𝓝 0)) ∧
    (∀ q : EucSpace 2, |q 0| = 1 → q 1 = 0 → ∀ ε : ℝ, 0 < ε → ∀ᶠ p in 𝓝[Ω] q, u p < 1 + ε)
  (∀ u : EucSpace 2 → ℝ, Data u → (∃ B : ℝ, ∀ p ∈ Ω, u p ≤ B) →
    ∃ C : ℝ, ∀ p ∈ Ω, u p ≤ C * Real.exp (-(p 1))) ∧
  ∃ u : EucSpace 2 → ℝ, Data u ∧ ¬ ∃ C : ℝ, ∀ p ∈ Ω, u p ≤ C * Real.exp (-(p 1))

/-- `x.mudonsker` (65beea4 line 2364): let `μ` be a compactly supported probability measure on `ℝ^d` (some compact
set carries `μ`) with `∫ x_i dμ = 0` and `∫ x_i x_j dμ = c δ_{ij}`, where `c > 0`. If `u` is `μ`-harmonic on an open
set `Ω` (line 2322: `u` is continuous on `Ω` and `Avg_r^μ u(x) = ∫ u(x + r y) dμ(y) = u(x)` whenever
`x + r supp μ ⊂ Ω`, `x ∈ Ω`, `r > 0`; `supp μ` is the set of points all of whose neighbourhoods have positive
measure), then `avg_r u(x) = u(x)` whenever `𝔹̄(x, r) ⊂ Ω`, and `u` is harmonic on `Ω`. -/
def x_mudonsker : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ μ : Measure (EucSpace d), IsProbabilityMeasure μ →
    (∃ K : Set (EucSpace d), IsCompact K ∧ μ Kᶜ = 0) →
    ∀ c : ℝ, 0 < c → (∀ i : Fin d, ∫ y, y i ∂μ = 0) →
    (∀ i j : Fin d, ∫ y, y i * y j ∂μ = if i = j then c else 0) →
    ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ u : EucSpace d → ℝ, ContinuousOn u Ω →
      (∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y : EucSpace d, (∀ U ∈ 𝓝 y, 0 < μ U) → x + r • y ∈ Ω) →
        ∫ y, u (x + r • y) ∂μ = u x) →
      (∀ (x : EucSpace d) (r : ℝ), 0 < r → Metric.closedBall x r ⊆ Ω → sphereAvg u x r = u x) ∧
        IsMVHarmonicOn Ω u

/-- `x.log` (65beea4 line 2385): a function `u` which is harmonic in the punctured disk `Ω = 𝔹(0, 1) ∖ {0}` in
`ℝ² = ℂ` but is not the real part of a holomorphic function in `Ω`. "Find" is stated with the answer of the printed
solution (chapter-solutions.tex 593-602): `u(z) = log |z|` (the standing reading for 'find'
exercises). -/
def x_log : Prop :=
  let u : ℂ → ℝ := fun z => Real.log ‖z‖
  IsMVHarmonicOn (Metric.ball (0 : ℂ) 1 \ {0}) u ∧
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1 \ {0}) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, u z = (F z).re

/-- `x.conformalsuper` (65beea4 line 2402): let `Ω₂ ⊂ ℂ` be open and `Ω₁ ⊂ ℂ` a domain (connected open set). If `u`
is superharmonic on `Ω₂`, and `ψ : Ω₁ → Ω₂` is holomorphic and nonconstant, then `u ∘ ψ` is superharmonic on `Ω₁`. -/
def x_conformalsuper : Prop :=
  ∀ Ω₁ Ω₂ : Set ℂ, IsOpen Ω₁ → IsPreconnected Ω₁ → IsOpen Ω₂ → ∀ u : ℂ → EReal, IsSuperharmonicOn Ω₂ u →
    ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ Ω₁ → Set.MapsTo ψ Ω₁ Ω₂ → (¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) →
      IsSuperharmonicOn Ω₁ (u ∘ ψ)

end LaplacianGrowth.Book.Statement
