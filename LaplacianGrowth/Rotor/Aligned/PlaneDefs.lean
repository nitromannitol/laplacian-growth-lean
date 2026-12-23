import LaplacianGrowth.Rotor.Aligned.LocalDefs

/-!
# Statements about the plane

The potential of a bounded field is written as the real part of a Cauchy transform: with `t` the real and `h` the imaginary
coordinate, `𝒞 b (ζ) = (2π)⁻¹ ∫ b(ξ)/(ζ - ξ) dξ` has real part `Γ * div b` and imaginary part `-(Γ * (∂_h b_t - ∂_t b_h))`, where
`Γ = (2π)⁻¹ log`. So a function and its stream function are one complex function. Nothing here mentions a stack.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric

/-- The inner product of two vectors of the plane. -/
def dotC (u v : ℂ) : ℝ := (starRingEnd ℂ u * v).re

/-- The Laplacian of a function with two derivatives. -/
noncomputable def lapC (φ : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ φ) z 1 1 + fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I

/-- Smooth functions with compact support in `S`. -/
structure IsTest (S : Set ℂ) (φ : ℂ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  compact : HasCompactSupport φ
  support : tsupport φ ⊆ S

/-- A measurable field, almost everywhere at most `K`, that vanishes outside the disk of radius `ρ` about 0. -/
structure IsField (K ρ : ℝ) (b : ℂ → ℂ) : Prop where
  meas : AEStronglyMeasurable b volume
  bound : ∀ᵐ ζ, ‖b ζ‖ ≤ K
  support : ∀ ζ, ρ ≤ ‖ζ‖ → b ζ = 0

/-- The Cauchy transform with the factor `1/(2π)`. -/
noncomputable def cauchy (b : ℂ → ℂ) (ζ : ℂ) : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ ξ, b ξ / (ζ - ξ)

/-- `𝒞 b` is continuous, at most `C K ρ`, and `(∂_t + i ∂_h) 𝒞 b = b` against test functions. -/
def CauchyPotential : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K ρ : ℝ) (b : ℂ → ℂ), 0 < ρ → IsField K ρ b →
    Continuous (cauchy b) ∧ (∀ ζ, ‖cauchy b ζ‖ ≤ C * K * ρ) ∧
      ∀ φ, IsTest univ φ → ∫ ζ, cauchy b ζ * gradC φ ζ = -∫ ζ, (φ ζ : ℂ) * b ζ

/-- **Weyl's lemma** in a disk: a continuous weakly harmonic function is the real part of a holomorphic function. -/
def WeakHarmonic : Prop :=
  ∀ (z : ℂ) (R : ℝ) (f : ℂ → ℝ), ContinuousOn f (ball z R) → (∀ φ, IsTest (ball z R) φ → ∫ ζ, f ζ * lapC φ ζ = 0) →
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball z R) ∧ ∀ ζ ∈ ball z R, f ζ = (Φ ζ).re

/-- **Poisson extension** to the upper half plane, with its conjugate. -/
def PoissonHalfPlane : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K : ℝ) (q : ℝ → ℝ), Continuous q → HasCompactSupport q → (∀ t, |q t| ≤ K) →
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ {ζ | 0 < ζ.im} ∧
      (∀ ζ : ℂ, 0 < ζ.im → |(Φ ζ).re| ≤ K ∧ ‖deriv Φ ζ‖ ≤ C * K / ζ.im) ∧
      ∀ t : ℝ, Tendsto (fun ζ => (Φ ζ).re) (𝓝[{ζ | 0 < ζ.im}] (t : ℂ)) (𝓝 (q t))

/-- The upper half of the disk of radius `ρ` about 0, without its diameter. -/
def halfDisk (ρ : ℝ) : Set ℂ := {ζ | ‖ζ‖ < ρ ∧ 0 < ζ.im}

/-- **Odd reflection.** A bounded weakly harmonic function in a half disk that tends to 0 at the diameter is the real part
of a holomorphic function in the whole disk, with derivatives `O(K/ρ)` and `O(K/ρ²)` in half the disk. -/
def OddReflection : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K ρ : ℝ) (f : ℂ → ℝ), 0 < ρ → ContinuousOn f (halfDisk ρ) → (∀ ζ ∈ halfDisk ρ, |f ζ| ≤ K) →
    (∀ t : ℝ, |t| < ρ → Tendsto f (𝓝[halfDisk ρ] (t : ℂ)) (𝓝 0)) →
    (∀ φ, IsTest (halfDisk ρ) φ → ∫ ζ, f ζ * lapC φ ζ = 0) →
      ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 ρ) ∧ (∀ ζ ∈ halfDisk ρ, f ζ = (Φ ζ).re) ∧
        (∀ t : ℝ, |t| < ρ → (Φ t).re = 0) ∧
        ∀ ζ ∈ ball (0 : ℂ) (ρ / 2), ‖deriv Φ ζ‖ ≤ C * K / ρ ∧ ‖deriv (deriv Φ) ζ‖ ≤ C * K / ρ ^ 2

/-- The difference of `𝒞 b` between height `h` and the point 0. -/
def CauchyLog : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K ρ : ℝ) (b : ℂ → ℂ), IsField K ρ b → ∀ h : ℝ, 0 < h → h ≤ ρ →
    ‖cauchy b (h * Complex.I) - cauchy b 0‖ ≤ C * K * h * (1 + Real.log (ρ / h))

/-- In a disk of radius `30 T`, `𝒞 b` is affine up to `C K T`, with slope at most `C K (1 + log (ρ/T))`. -/
def CauchyLocal : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K ρ : ℝ) (b : ℂ → ℂ), IsField K ρ b → ∀ (T : ℝ) (ζ₀ : ℂ), 0 < T → T ≤ ρ →
    ∃ p q : ℂ, ‖p‖ ≤ C * K * (1 + Real.log (ρ / T)) ∧
      ∀ ζ, ‖ζ - ζ₀‖ ≤ 30 * T → ‖cauchy b ζ - (p * (ζ - ζ₀) + q)‖ ≤ C * K * T

/-- **Affine approximation at the diameter.** Let `b` be reflected (first component odd, second even in `h`), and let `δ`
bound its integrals against tests of size 1 and gradient `1/R` in the disk of radius `2R`. Near 0, `𝒞 b` is `A h - i A t + i κ` with
real `A`, `κ`, up to the three errors: truncation at `lam`, the weak estimate, and the curvature of the far part. -/
def CauchyAffine : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K ρ : ℝ) (b : ℂ → ℂ), IsField K ρ b → (∀ ζ, b (starRingEnd ℂ ζ) = -starRingEnd ℂ (b ζ)) →
    ∀ s R lam δ : ℝ, 0 < lam → lam ≤ s → 10 * s ≤ R →
      (∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → tsupport φ ⊆ closedBall 0 (2 * R) → (∀ ζ, |φ ζ| ≤ 1) → (∀ ζ, ‖gradC φ ζ‖ ≤ 1 / R) →
        ‖∫ ζ, (φ ζ : ℂ) * b ζ‖ ≤ δ) →
      ∃ A κ : ℝ, ∀ ζ, ‖ζ‖ ≤ 6 * s →
        ‖cauchy b ζ - (-Complex.I * A * ζ + Complex.I * κ)‖ ≤ C * (K * lam + R * δ / lam ^ 2 + K * s ^ 2 / R)

/-- **Interior affine approximation** for a bounded weak solution of `Δ f = div b` in a disk of radius `R ≥ 100 T`. -/
def InteriorAffine : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K M R T : ℝ) (z : ℂ) (f : ℂ → ℝ) (b : ℂ → ℂ), 0 < T → 100 * T ≤ R → ContinuousOn f (ball z R) →
    AEStronglyMeasurable b volume → (∀ᵐ ζ, ζ ∈ ball z R → ‖b ζ‖ ≤ K) → (∀ ζ ∈ ball z R, |f ζ| ≤ M) →
    (∀ φ, IsTest (ball z R) φ → ∫ ζ, f ζ * lapC φ ζ = -∫ ζ, dotC (b ζ) (gradC φ ζ)) →
      ∃ (p : ℂ) (q : ℝ), ∀ ζ, ‖ζ - z‖ ≤ 12 * T → |f ζ - (dotC p (ζ - z) + q)| ≤ C * (K * T + M * T ^ 2 / R ^ 2)

/-- **Energy of a bounded solution on the lattice.** `Δ f = div b + e` with `|f| ≤ K R`, `|b| ≤ K`, `|e| ≤ K/R`. -/
def LatticeEnergy : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (K R : ℝ) (z : ℂ) (f e : Z2 → ℝ) (b : Fin 2 → Z2 → ℝ), 10 ≤ R →
    (∀ x ∈ latBall z (2 * R), lap f x = divg b x + e x ∧ |e x| ≤ K / R) →
    (∀ x ∈ latBall z (2 * R + 2), |f x| ≤ K * R ∧ ∀ i, |b i x| ≤ K) →
      ∑ x ∈ latBall z R, ∑ i, diff f i x ^ 2 ≤ C * K ^ 2 * R ^ 2

/-- **Few bad centres.** With `k = m^(1/1000)` and `T = s/k¹⁰`, outside a set of area `C s²/k` every centre `z` within `11 s` of the
circle's point `(r - 2D) ν` has a translation `v`, `|v| ≤ C k`, for which `∇² P(z) v` is within `C/k` of a lattice vector and not
closer than `k² (1/T + T/r)`. -/
def ExceptionalSet : Prop :=
  ∃ C c k₀ : ℝ, 0 < C ∧ 0 < c ∧ 1 ≤ k₀ ∧ ∀ (r D : ℝ) (ν : ℂ) (s k : ℝ), ‖ν‖ = 1 → 1 ≤ D → D ^ 2 ≤ s → s ≤ c * r →
    k = gain 2 r D ν s ^ (1 / 1000 : ℝ) → k₀ ≤ k → ∃ E : Set ℂ, MeasurableSet E ∧
      volume E ≤ ENNReal.ofReal (C * s ^ 2 / k) ∧ ∀ z : ℂ, ‖z - ((r - 2 * D : ℝ) : ℂ) * ν‖ ≤ 11 * s → z ∉ E →
        ∃ v K : Z2, v ≠ 0 ∧ zdNorm v ≤ C * k ∧ ‖toC K - hessVec (radial r) z (toC v)‖ ≤ C / k ∧
          k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * r)) ≤ ‖toC K - hessVec (radial r) z (toC v)‖

end AlignedRotor
