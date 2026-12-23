import LaplacianGrowth.Rotor.Aligned.Defs

/-!
# Local estimates

The circuit bound, the energy inequality and the translation lemma for signed counts, the second differences of a function
whose lattice Laplacian is a divergence, and the comparison of lattice fields with their interpolants.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory
open scoped Classical

/-! ### Circuits and paths -/

/-- The value of an antisymmetric edge field on the step from `x` in direction `d`. -/
def along (b : Fin 2 → Z2 → ℝ) (d : Fin 4) (x : Z2) : ℝ :=
  (![b 0 x, b 1 x, -b 0 (x + step 2), -b 1 (x + step 3)] : Fin 4 → ℝ) d

/-- The sites strictly inside the rectangle `[p, q]`. -/
def inner (p q : Z2) : Set Z2 := {x | ∀ i, p i < x i ∧ x i < q i}

/-- **Circuits.** `|∑ b| ≤ m/2` along a simple closed circuit of length `m` in a rectangle without a cycle of top arrows. -/
def CircuitBound : Prop :=
  ∀ (p q : Z2) (u : Z2 → ℤ), AcyclicOn u (Icc p q) → ∀ (m : ℕ) [NeZero m] (x : ZMod m → Z2) (d : ZMod m → Fin 4),
    Function.Injective x → (∀ k, x k ∈ Icc p q) → (∀ k, x (k + 1) = x k + step (d k)) →
      |∑ k, along (errField u) (d k) (x k)| ≤ (m : ℝ) / 2

/-- **Paths between rim sites.** The same bound with an additive constant, for a simple path whose end points are distinct
and on the rim, the other vertices strictly inside. -/
def PathBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p q : Z2) (u : Z2 → ℤ), AcyclicOn u (Icc p q) →
    ∀ (m : ℕ) (x : ℕ → Z2) (d : ℕ → Fin 4), 1 ≤ m → InjOn x (Iic m) → (∀ k < m, x (k + 1) = x k + step (d k)) →
      x 0 ∈ Icc p q \ inner p q → x m ∈ Icc p q \ inner p q → (∀ k, 0 < k → k < m → x k ∈ inner p q) →
        |∑ k ∈ Finset.range m, along (errField u) (d k) (x k)| ≤ (m : ℝ) / 2 + C

/-- The edges `(i, x)` with both ends in `[p, q]`. -/
noncomputable def edges (p q : Z2) : Finset (Fin 2 × Z2) :=
  (Finset.univ ×ˢ Finset.Icc p q).filter fun e => e.2 + unitStep e.1 ∈ Finset.Icc p q

/-- **Energy inequality.** `∑ (b F + F²/2) ≥ - C ∑_{rim} |F|` for an integer field without divergence inside. -/
def EnergyInequality : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (p q : Z2) (u : Z2 → ℤ), AcyclicOn u (Icc p q) → ∀ F : Fin 2 → Z2 → ℤ,
    (∀ x ∈ inner p q, divg (fun i y => (F i y : ℝ)) x = 0) →
      -C * ∑ e ∈ (edges p q).filter (fun e => e.2 ∉ inner p q ∨ e.2 + unitStep e.1 ∉ inner p q), |(F e.1 e.2 : ℝ)| ≤
        ∑ e ∈ edges p q, (errField u e.1 e.2 * F e.1 e.2 + (F e.1 e.2 : ℝ) ^ 2 / 2)

/-! ### The averaging kernel -/

/-- The mollifier: smooth, even, nonnegative, of integral one, and zero outside the disk of radius `1/4`. -/
noncomputable def bump (z : ℂ) : ℝ :=
  (⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℂ)).normed volume z

/-- The kernel `ψ`: the normalized indicator of `[-1/3, 1/3]²` convolved with `bump`. -/
noncomputable def psi (z : ℂ) : ℝ := 9 / 4 * ∫ y in {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3}, bump (z - y)

/-- `ψ_T(z) = T⁻² ψ(z/T)`. -/
noncomputable def psiT (T : ℝ) (z : ℂ) : ℝ := psi (z / T) / T ^ 2

/-- The lattice sites of the closed disk of radius `R` about `z`. -/
noncomputable def latBall (z : ℂ) (R : ℝ) : Finset Z2 :=
  (Finset.Icc ![⌊z.re - R⌋, ⌊z.im - R⌋] ![⌈z.re + R⌉, ⌈z.im + R⌉]).filter fun x => ‖toC x - z‖ ≤ R

/-- **Averaged energy inequality.** -/
def EnergyAverage : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (z : ℂ) (u : Z2 → ℤ) (F : Fin 2 → Z2 → ℤ), 10 ≤ T →
    AcyclicOn u {x | ‖toC x - z‖ ≤ 2 * T} → (∀ x ∈ latBall z (2 * T), divg (fun i y => (F i y : ℝ)) x = 0) →
      -C / T ^ 3 * ∑ x ∈ latBall z (2 * T), ∑ i, (|(F i x : ℝ)| + (F i x : ℝ) ^ 2) ≤
        ∑ x ∈ latBall z (2 * T), ∑ i, psiT T (toC x - z) * (errField u i x * F i x + (F i x : ℝ) ^ 2 / 2)

/-! ### The translation lemma -/

/-- The gradient as a point of the plane. -/
noncomputable def gradC (f : ℂ → ℝ) (z : ℂ) : ℂ := ⟨fderiv ℝ f z 1, fderiv ℝ f z Complex.I⟩

/-- `(∇² P (z)) v` as a point of the plane. -/
noncomputable def hessVec (P : ℂ → ℝ) (z v : ℂ) : ℂ :=
  ⟨fderiv ℝ (fderiv ℝ P) z v 1, fderiv ℝ (fderiv ℝ P) z v Complex.I⟩

/-- The first difference in direction `i`. -/
def diff (f : Z2 → ℝ) (i : Fin 2) (x : Z2) : ℝ := f (x + unitStep i) - f x

/-- `T⁻² ∑_{B(z,5T)} |∇_lat (U - P) - l|²`. -/
noncomputable def localEnergy (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ) (z : ℂ) (T : ℝ) : ℝ :=
  (∑ x ∈ latBall z (5 * T), ∑ i, (diff (fun y => (u y : ℝ) / 4 - P (toC y)) i x - l i) ^ 2) / T ^ 2

/-- **Translation lemma.** `κ` bounds the third derivative of `P`. -/
def TranslationLemma : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∀ (T κ : ℝ) (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ), 10 ≤ T → 0 ≤ κ →
    (∀ x ∈ latBall z (10 * T), inflow u x = 1) → AcyclicOn u {x | ‖toC x - z‖ ≤ 10 * T} →
    ContDiffOn ℝ 4 P (Metric.ball z (10 * T)) → (∀ x ∈ Metric.ball z (10 * T), ‖iteratedFDeriv ℝ 3 P x‖ ≤ κ) →
    fderiv ℝ (fderiv ℝ P) z 1 1 + fderiv ℝ (fderiv ℝ P) z Complex.I Complex.I = 1 →
    localEnergy u P l z T ≤ C₀ → ∀ v K : Z2, v ≠ 0 → zdNorm v ≤ T / 10 →
      0 < ‖toC K - hessVec P z (toC v)‖ → ‖toC K - hessVec P z (toC v)‖ ≤ 1 →
        ∀ i, |∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u i x| ≤
          C * (‖toC K - hessVec P z (toC v)‖ + zdNorm v / (T * ‖toC K - hessVec P z (toC v)‖) +
            κ * zdNorm v * T / ‖toC K - hessVec P z (toC v)‖)

/-! ### Harmonic functions and second differences -/

/-- The mean over the lattice sites of a disk. -/
noncomputable def latMean (f : Z2 → ℝ) (z : ℂ) (R : ℝ) : ℝ := (∑ x ∈ latBall z R, f x) / (latBall z R).card

/-- The difference in the signed direction `d`. -/
def sdiff (d : Fin 4) (f : Z2 → ℝ) (x : Z2) : ℝ := f (x + step d) - f x

/-- First and second differences of a harmonic function at the centre of a disk. -/
def HarmonicDifferences : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (z : Z2) (f : Z2 → ℝ), 20 ≤ R → (∀ x ∈ latBall (toC z) R, lap f x = 0) →
    (∀ d, |sdiff d f z| ≤ C / R * latMean (fun x => |f x|) (toC z) (2 * R)) ∧
    ∀ d e, |sdiff d (sdiff e f) z| ≤ C / R ^ 2 * latMean (fun x => |f x|) (toC z) (2 * R)

/-- Second differences of `f` with `Δ f = div b`, `|b| ≤ K`, by the mean of `|f - λ|`. -/
def SecondDifferences : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (z : Z2) (f : Z2 → ℝ) (b : Fin 2 → Z2 → ℝ), 20 ≤ R →
    (∀ x ∈ latBall (toC z) (2 * R), lap f x = divg b x ∧ ∀ i, |b i x| ≤ K) → ∀ (lam : ℝ) (d e : Fin 4),
      |sdiff d (sdiff e f) z| ≤ C * (1 + latMean (fun x => |f x - lam|) (toC z) (2 * R) / R ^ 2)

/-- The same by the root mean square of the first differences. -/
def SecondDifferencesEnergy : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (z : Z2) (f : Z2 → ℝ) (b : Fin 2 → Z2 → ℝ), 20 ≤ R →
    (∀ x ∈ latBall (toC z) (4 * R), lap f x = divg b x ∧ ∀ i, |b i x| ≤ K) → ∀ d e : Fin 4,
      |sdiff d (sdiff e f) z| ≤ C * (1 + Real.sqrt (latMean (fun x => ∑ i, diff f i x ^ 2) (toC z) (4 * R)) / R)

/-! ### Interpolated fields -/

/-- The current on the unit squares centred at sites: linear in the direction of the component, constant across. -/
noncomputable def curStar (u : Z2 → ℤ) (z : ℂ) : ℂ :=
  let x : Z2 := ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋]
  ⟨(1 - Int.fract (z.re + 1 / 2)) * cur u 0 (x - unitStep 0) + Int.fract (z.re + 1 / 2) * cur u 0 x,
    (1 - Int.fract (z.im + 1 / 2)) * cur u 1 (x - unitStep 1) + Int.fract (z.im + 1 / 2) * cur u 1 x⟩

/-- `B = j* + ∇ I(u/4) - c`. -/
noncomputable def errStar (u : Z2 → ℤ) (z : ℂ) : ℂ :=
  curStar u z + gradC (interp fun y => (u y : ℝ) / 4) z - ⟨1 / 2, -1 / 2⟩

/-- All second differences of `u/4` at `x` are at most `K`. -/
def SecondBound (u : Z2 → ℤ) (K : ℝ) (x : Z2) : Prop := ∀ d e, |sdiff d (sdiff e fun y => (u y : ℝ) / 4) x| ≤ K

/-- `B` is bounded where the second differences are, in a neighbourhood of two steps. The lines of the lattice, where the
interpolant has no gradient, are left out; they have area zero. -/
def ErrStarBound : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ (u : Z2 → ℤ) (z : ℂ), Int.fract z.re ≠ 0 → Int.fract z.im ≠ 0 →
    (∀ x : Z2, ‖toC x - z‖ ≤ 4 → SecondBound u K x) → ‖errStar u z‖ ≤ C

/-- **Averages of `B` and of `b`** at scale `T ≥ 10` differ by `C/T`. -/
def InterpolationAverage : Prop :=
  ∀ K : ℝ, 0 < K → ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (z : ℂ) (u : Z2 → ℤ), 10 ≤ T → (∀ x ∈ latBall z (3 * T), SecondBound u K x) →
    ‖(∫ y, psiT T (y - z) • errStar u y) - ⟨∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u 0 x,
        ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u 1 x⟩‖ ≤ C / T

/-- **Weak equation.** Where the inflow is 1, `Δ I(u/4) = 1 + div B` against test functions. -/
def InterpWeakEquation : Prop :=
  ∀ (u : Z2 → ℤ) (z : ℂ) (R : ℝ), (∀ x : Z2, ‖toC x - z‖ ≤ R + 4 → inflow u x = 1) →
    ∀ φ : ℂ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball z R →
      ∫ y, (starRingEnd ℂ (gradC (interp fun x => (u x : ℝ) / 4) y - errStar u y) * gradC φ y).re = -∫ y, φ y

/-- On a unit square the energy of the bilinear interpolant is comparable with the squares of the four differences. -/
def EnergyCompare : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (f : Z2 → ℝ) (x : Z2),
    let E := diff f 0 x ^ 2 + diff f 0 (x + unitStep 1) ^ 2 + diff f 1 x ^ 2 + diff f 1 (x + unitStep 0) ^ 2
    let I := ∫ z in {z : ℂ | (x 0 : ℝ) ≤ z.re ∧ z.re < x 0 + 1 ∧ (x 1 : ℝ) ≤ z.im ∧ z.im < x 1 + 1}, ‖gradC (interp f) z‖ ^ 2
    c * E ≤ I ∧ I ≤ C * E

end AlignedRotor
