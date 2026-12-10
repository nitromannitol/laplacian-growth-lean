import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Stopping

/-!
# Statements: the exercises on `μ`-harmonic functions of `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

The five exercises `x.muminimum`, `x.mu-harmonic-quadratics`, `x.square-mu-harmonic`, `x.mu-convolution` and
`x.mu-stopping-time` (chapter lines 2326-2361), with the notions the chapter defines just before them (lines 2305-2324):
the average `Avg_r^μ u(x) = ∫ u(x + r y) dμ(y)` against a compactly supported probability measure `μ` on `ℝ^d`
(`muAvg` for real functions, `eMuAvg` for functions with values in `[-∞, +∞]`), `μ`-superharmonic functions
(`IsMuSuperharmonicOn`) and `μ`-harmonic functions (`IsMuHarmonicOn`).

Notions taken from Mathlib: the support of a measure `Measure.support` (the points all of whose neighbourhoods have
positive measure), the convolution of measures `μ ∗ ν` (`Measure.conv`, the image of `μ ⊗ ν` under addition: the law of
a sum of two independent vectors with laws `μ` and `ν`), independence `ProbabilityTheory.iIndepFun`, the natural
filtration `Filtration.natural` and stopping times `IsStoppingTime`, polynomials `MvPolynomial`. Notions taken from the
library: `EucSpace d = ℝ^d`, the reflection `coordReflection i` across the hyperplane `x_i = 0`, the polynomial Laplacian
`mvLaplacian`. Sanity lemmas for the four new notions are in
`LaplacianGrowth/Book/Potential/ContinuousExercisesMuHarmonic.lean`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### The notions of lines 2305-2324 -/

/-- The average `Avg_r^μ u(x) = ∫ u(x + r y) dμ(y)` (65beea4 lines 2308-2314) of a real function. It is used for `u`
continuous on an open set `Ω` and `x + r supp μ ⊂ Ω` with `supp μ` compact: then the integrand is bounded on `supp μ`,
which carries `μ`, so the integral is a Lebesgue integral. -/
noncomputable def muAvg {d : ℕ} (μ : Measure (EucSpace d)) (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) : ℝ :=
  ∫ y, u (x + r • y) ∂μ

/-- The average `Avg_r^μ u(x) = ∫ u(x + r y) dμ(y)` (65beea4 lines 2308-2314) of a function with values in `[-∞, +∞]`:
the integral of the positive part minus the integral of the negative part, both in `[0, +∞]`. It is used for `u` lower
semicontinuous on an open set `Ω`, with `u ≠ -∞` there, and `x + r supp μ ⊂ Ω` with `supp μ` compact: then the integrand
is bounded below on `supp μ`, the negative part has a finite integral, and the difference is the integral in
`(-∞, +∞]`. -/
noncomputable def eMuAvg {d : ℕ} (μ : Measure (EucSpace d)) (u : EucSpace d → EReal) (x : EucSpace d) (r : ℝ) :
    EReal :=
  ((∫⁻ y, (u (x + r • y)).toENNReal ∂μ : ℝ≥0∞) : EReal) - ((∫⁻ y, (-u (x + r • y)).toENNReal ∂μ : ℝ≥0∞) : EReal)

/-- `μ`-superharmonic (65beea4 lines 2315-2321, `eq:musuperharmonic`): a lower semicontinuous function
`u : Ω → ℝ ∪ {+∞}` (here: `u ≠ -∞` on `Ω`) with `Avg_r^μ u(x) ≤ u(x)` whenever `x ∈ Ω`, `r > 0` and
`x + r supp μ ⊂ Ω`. Only the values of `u` on `Ω` matter when `supp μ` carries `μ`. -/
def IsMuSuperharmonicOn {d : ℕ} (μ : Measure (EucSpace d)) (Ω : Set (EucSpace d)) (u : EucSpace d → EReal) : Prop :=
  (∀ x ∈ Ω, u x ≠ ⊥) ∧ LowerSemicontinuousOn u Ω ∧
    ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) → eMuAvg μ u x r ≤ u x

/-- `μ`-harmonic (65beea4 lines 2322-2323): a continuous (real) function on `Ω` with `Avg_r^μ u(x) = u(x)` whenever
`x ∈ Ω`, `r > 0` and `x + r supp μ ⊂ Ω`. -/
def IsMuHarmonicOn {d : ℕ} (μ : Measure (EucSpace d)) (Ω : Set (EucSpace d)) (u : EucSpace d → ℝ) : Prop :=
  ContinuousOn u Ω ∧ ∀ x ∈ Ω, ∀ r : ℝ, 0 < r → (∀ y ∈ μ.support, x + r • y ∈ Ω) → muAvg μ u x r = u x

/-! ### The exercises -/

/-- `x.muminimum` (65beea4 line 2326): let `μ` be a compactly supported probability measure on `ℝ^d` whose support
contains a neighbourhood of `0`, `Ω ⊂ ℝ^d` a bounded open set and `u` a `μ`-superharmonic function in `Ω`. If `u` is
lower semicontinuous on `Ω̄`, then `min_{Ω̄} u = min_{∂Ω} u`.

Reading choices: `d ≥ 1`; the conclusion is written as in `l_minimumprinciple` (a): if `Ω̄` is nonempty, the minimum of
`u` over `Ω̄` is attained at a point of `∂Ω`; `u` has values in `[-∞, +∞]` on `Ω̄`, with `u ≠ -∞` in `Ω` (part of
`IsMuSuperharmonicOn`) and no condition on the values on `∂Ω`. -/
def x_muminimum : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ μ : Measure (EucSpace d), IsProbabilityMeasure μ → IsCompact μ.support →
    μ.support ∈ 𝓝 (0 : EucSpace d) →
    ∀ Ω : Set (EucSpace d), Bornology.IsBounded Ω → IsOpen Ω → ∀ u : EucSpace d → EReal,
      IsMuSuperharmonicOn μ Ω u → LowerSemicontinuousOn u (closure Ω) →
        (closure Ω).Nonempty → ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x

/-- `x.mu-harmonic-quadratics` (65beea4 line 2334): let `d ≥ 2` and `μ` a compactly supported probability measure on
`ℝ^d`. If `μ` is symmetric under reflection across the hyperplanes `x_i = 0` and `x_i = x_j`, then `x_i` is `μ`-harmonic
for every `i`, and `x_i x_j` and `x_i² - x_j²` are `μ`-harmonic for `i ≠ j`.

Reading choices: the symmetry is the invariance of `μ` under the image by the reflection `x_i ↦ -x_i`
(`coordReflection i`) and by the exchange of the coordinates `i` and `j` (the reflection across `x_i = x_j`), for all
`i` and all `i ≠ j`; "`μ`-harmonic" with no set named is `μ`-harmonic on `ℝ^d` (which gives it on every open set). -/
def x_mu_harmonic_quadratics : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ μ : Measure (EucSpace d), IsProbabilityMeasure μ → IsCompact μ.support →
    (∀ i : Fin d, μ.map (coordReflection i) = μ) →
    (∀ i j : Fin d, i ≠ j → μ.map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)) = μ) →
      (∀ i : Fin d, IsMuHarmonicOn μ Set.univ (fun x => x i)) ∧
      ∀ i j : Fin d, i ≠ j → IsMuHarmonicOn μ Set.univ (fun x => x i * x j) ∧
        IsMuHarmonicOn μ Set.univ (fun x => x i ^ 2 - x j ^ 2)

/-- `x.square-mu-harmonic` (65beea4 line 2343): let `dμ = 2⁻² 1_{[-1,1]²} dx` on `ℝ²`. All harmonic polynomials of
degree at most `3` are `μ`-harmonic, and the harmonic polynomial `x³y - xy³` is `μ`-harmonic, but `Re((x + iy)⁴)` is
not.

Reading choices: `μ` is `1/4` times Lebesgue measure restricted to `{y : |y_1| ≤ 1, |y_2| ≤ 1}`; a harmonic polynomial
is a polynomial `p ∈ ℝ[x, y]` with `Δp = 0` as a polynomial (`mvLaplacian`, as in `l_harmonicextensionofpolynomial`), of
total degree at most `3`, and the function is its evaluation; "`μ`-harmonic" is `μ`-harmonic on `ℝ²`. -/
def x_square_mu_harmonic : Prop :=
  let μ : Measure (EucSpace 2) :=
    (4⁻¹ : ℝ≥0∞) • (volume : Measure (EucSpace 2)).restrict {y | ∀ i, |y i| ≤ 1}
  (∀ p : MvPolynomial (Fin 2) ℝ, p.totalDegree ≤ 3 → mvLaplacian 2 p = 0 →
      IsMuHarmonicOn μ Set.univ (fun x => MvPolynomial.eval (fun i => x i) p)) ∧
    IsMuHarmonicOn μ Set.univ (fun x => x 0 ^ 3 * x 1 - x 0 * x 1 ^ 3) ∧
    ¬ IsMuHarmonicOn μ Set.univ (fun x => ((((x 0 : ℝ) : ℂ) + Complex.I * ((x 1 : ℝ) : ℂ)) ^ 4).re)

/-- `x.mu-convolution` (65beea4 line 2349): let `μ` be a compactly supported probability measure on `ℝ^d` and `μ * μ`
the law of a sum of two independent vectors with law `μ` (Mathlib's convolution `μ ∗ μ`, the image of `μ ⊗ μ` under
addition). If `h` is `μ`-harmonic on `ℝ^d`, then it is `μ * μ`-harmonic on `ℝ^d`. Reading choice: `d ≥ 1`. -/
def x_mu_convolution : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ μ : Measure (EucSpace d), IsProbabilityMeasure μ → IsCompact μ.support →
    ∀ h : EucSpace d → ℝ, IsMuHarmonicOn μ Set.univ h → IsMuHarmonicOn (μ ∗ μ) Set.univ h

/-- `x.mu-stopping-time` (65beea4 line 2354): let `μ` be a compactly supported probability measure on `ℝ^d`,
`(X_n)_{n ≥ 0}` a random walk in `ℝ^d` with `X_0 = 0` whose increments are independent with distribution `μ`, `T` a
bounded integer-valued stopping time and `μ_T` the distribution of `X_T`. Then every `μ`-harmonic function on `ℝ^d` is
`μ_T`-harmonic.

Reading choices: `d ≥ 1`; the walk lives on an arbitrary probability space `(S, P)`, `S : Type u`; `X_n` is measurable,
`X_0 = 0` everywhere, the increments `X_{n+1} - X_n` (`n ≥ 0`) are mutually independent, each with law `μ`; `T : S → ℕ`
is a stopping time of the natural filtration of `(X_n)`, bounded by a constant everywhere; `μ_T` is the image of `P` by
`ω ↦ X_{T(ω)}(ω)`; "`μ_T`-harmonic" is `μ_T`-harmonic on `ℝ^d`. -/
def x_mu_stopping_time : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ μ : Measure (EucSpace d), IsProbabilityMeasure μ → IsCompact μ.support →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S), IsProbabilityMeasure P →
    ∀ (X : ℕ → S → EucSpace d) (hX : ∀ n, StronglyMeasurable (X n)), (∀ ω, X 0 ω = 0) →
      iIndepFun (fun n ω => X (n + 1) ω - X n ω) P → (∀ n, P.map (fun ω => X (n + 1) ω - X n ω) = μ) →
    ∀ T : S → ℕ, IsStoppingTime (Filtration.natural (β := fun _ => EucSpace d) X hX) (fun ω => ((T ω : ℕ) : WithTop ℕ)) →
      (∃ N : ℕ, ∀ ω, T ω ≤ N) →
    ∀ h : EucSpace d → ℝ, IsMuHarmonicOn μ Set.univ h → IsMuHarmonicOn (P.map (fun ω => X (T ω) ω)) Set.univ h

end LaplacianGrowth.Book.Statement
