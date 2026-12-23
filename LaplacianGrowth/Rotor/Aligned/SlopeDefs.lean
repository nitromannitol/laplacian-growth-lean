import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import LaplacianGrowth.Rotor.Aligned.RootDefs

/-!
# The steps to the bound with a logarithm and to the common affine approximation

All statements are about one aggregate with `D ≥ D₀` and `D⁶ ≤ c r`, near the circle of radius `a = r - 2 D`. The constant `c` is also
the width, over `r`, of the annulus and of the half disk in the chart.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric

/-- Signed counts of an aggregate. -/
def Agg.u (G : Agg) (x : Z2) : ℤ := (G.v x : ℤ)

/-- A statement about all aggregates with `D ≥ D₀` and `D⁶ ≤ c r`, for some constants. -/
def ForLarge (S : ℝ → ℝ → Agg → Prop) : Prop :=
  ∃ C c D₀ : ℝ, 0 < C ∧ 0 < c ∧ ∀ G : Agg, D₀ ≤ G.D → G.D ^ 6 ≤ c * G.r → S C c G

/-- In the annulus `(1 - c) r ≤ |x| ≤ a + 10` the inflow is 1 and the second differences of `U` are bounded. -/
def OuterSecond : Prop :=
  ForLarge fun C c G => ∀ x : Z2, (1 - c) * G.r ≤ zdNorm x → zdNorm x ≤ G.a + 10 → inflow G.u x = 1 ∧ SecondBound G.u C x

/-- In the same annulus `|U - P| ≤ C r`, and `|U - P| ≤ C D²` within 10 of the circle. -/
def OuterSize : Prop :=
  ForLarge fun C c G => ∀ x : Z2, (1 - c) * G.r ≤ zdNorm x → zdNorm x ≤ G.a + 10 →
    |G.U x - radial G.r (toC x)| ≤ C * G.r ∧ (G.a - 10 ≤ zdNorm x → |G.U x - radial G.r (toC x)| ≤ C * G.D ^ 2)

/-- The field `β = (DX)ᵀ (B ∘ X)` at `ζ = t + i h`. The chart is `X(ζ) = y exp(i ζ/a)`, so `(DX)ᵀ` is the product with the
conjugate of `X' = (i/a) X`. -/
noncomputable def Agg.chartField (G : Agg) (y ζ : ℂ) : ℂ :=
  starRingEnd ℂ (Complex.I / G.a * chart G.a y ζ.re ζ.im) * errStar G.u (chart G.a y ζ.re ζ.im)

/-- **The equation in the chart**, `Δ w = div β` weakly in the half disk of radius `c r`, with `|w| ≤ C r`, `|w(t,0)| ≤ C D²`, `|β| ≤ C`. -/
def ChartEquation : Prop :=
  ForLarge fun C c G => ∀ y : ℂ, ‖y‖ = G.a →
    ContinuousOn (fun ζ : ℂ => G.w y ζ.re ζ.im) {ζ | ‖ζ‖ < c * G.r ∧ 0 ≤ ζ.im} ∧
    (∀ ζ : ℂ, ‖ζ‖ < c * G.r → 0 ≤ ζ.im → |G.w y ζ.re ζ.im| ≤ C * G.r) ∧
    (∀ t : ℝ, |t| < c * G.r → |G.w y t 0| ≤ C * G.D ^ 2) ∧
    AEStronglyMeasurable (G.chartField y) volume ∧ (∀ᵐ ζ, ζ ∈ halfDisk (c * G.r) → ‖G.chartField y ζ‖ ≤ C) ∧
    ∀ φ, IsTest (halfDisk (c * G.r)) φ →
      ∫ ζ : ℂ, G.w y ζ.re ζ.im * lapC φ ζ = -∫ ζ, dotC (G.chartField y ζ) (gradC φ ζ)

/-- The field `β` in the half disk of radius `ρ`, reflected so that in `h` the first component is odd and the second even, and 0
elsewhere. The cutoff at the rim is sharp; only boundedness and the values inside are used. -/
noncomputable def Agg.reflected (G : Agg) (y : ℂ) (ρ : ℝ) (ζ : ℂ) : ℂ :=
  if ‖ζ‖ < ρ then
    if 0 < ζ.im then G.chartField y ζ else if ζ.im < 0 then -starRingEnd ℂ (G.chartField y (starRingEnd ℂ ζ)) else 0
  else 0

/-- **Potential representation.** `w = Re (𝒞 b + Φ₁ + Φ₂)` in the half disk of radius `c r`, where `b` is the reflected field,
`Φ₁` comes from the boundary values and `Φ₂` is holomorphic in the whole disk. The stream function is `-Im` of the same sum. -/
def Representation : Prop :=
  ForLarge fun C c G => ∀ y : ℂ, ‖y‖ = G.a → IsField C (c * G.r) (G.reflected y (c * G.r)) ∧ ∃ Φ₁ Φ₂ : ℂ → ℂ,
    DifferentiableOn ℂ Φ₁ {ζ | 0 < ζ.im} ∧
    (∀ ζ : ℂ, 0 < ζ.im → |(Φ₁ ζ).re| ≤ C * G.D ^ 2 ∧ ‖deriv Φ₁ ζ‖ ≤ C * G.D ^ 2 / ζ.im) ∧
    DifferentiableOn ℂ Φ₂ (ball 0 (c * G.r)) ∧ (∀ t : ℝ, |t| < c * G.r → (Φ₂ t).re = 0) ∧
    (∀ ζ ∈ ball (0 : ℂ) (c * G.r / 2), ‖deriv Φ₂ ζ‖ ≤ C ∧ ‖deriv (deriv Φ₂) ζ‖ ≤ C / G.r) ∧
    ∀ ζ ∈ halfDisk (c * G.r), G.w y ζ.re ζ.im = (cauchy (G.reflected y (c * G.r)) ζ + Φ₁ ζ + Φ₂ ζ).re

/-- **Local energy** of the difference to an affine function, at distance at least `50 T` inside the circle, for `T ≥ D²`. -/
def LocalEnergy : Prop :=
  ForLarge fun C c G => ∀ (z : ℂ) (T : ℝ), G.D ^ 2 ≤ T → (1 - c) * G.r ≤ ‖z‖ → ‖z‖ ≤ G.a - 50 * T →
    ∃ l : Fin 2 → ℝ, localEnergy G.u (radial G.r) l z T ≤ C

/-- **Weak estimate** near the circle, for tests that need not vanish at the circle. -/
def WeakEstimate : Prop :=
  ForLarge fun C c G => ∀ (ν : ℂ) (s : ℝ), ‖ν‖ = 1 → G.D ^ 2 ≤ s → s ≤ c * G.r → ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
    tsupport φ ⊆ closedBall (G.a * ν) (10 * s) → (∀ x, |φ x| ≤ 1) → (∀ x, ‖gradC φ x‖ ≤ 1 / s) →
      ‖∫ x in ball (0 : ℂ) G.a, (φ x : ℂ) * errStar G.u x‖ ≤ C * s ^ 2 * gain 2 G.r G.D ν s ^ (-(1 / 1000) : ℝ)

/-- The weak estimate in the chart. -/
def WeakEstimateChart : Prop :=
  ForLarge fun C c G => ∀ (y : ℂ) (s : ℝ), ‖y‖ = G.a → G.D ^ 2 ≤ s → s ≤ c * G.r → ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ →
    tsupport φ ⊆ closedBall 0 (5 * s) → (∀ ζ, |φ ζ| ≤ 1) → (∀ ζ, ‖gradC φ ζ‖ ≤ 1 / s) →
      ‖∫ ζ in {ζ : ℂ | 0 < ζ.im}, (φ ζ : ℂ) * G.chartField y ζ‖ ≤
        C * s ^ 2 * gain 2 G.r G.D (y / G.a) s ^ (-(1 / 1000) : ℝ)

end AlignedRotor
