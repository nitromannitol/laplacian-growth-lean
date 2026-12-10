import LaplacianGrowth.Book.Statements.ContinuousPotential
import LaplacianGrowth.Continuum.ExercisesBrownianDefs

/-!
# Statements: three exercises on Brownian motion in `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

`x.brownian-motion-superharmonic-nonnegative` (line 2726), `x.halfdisk-exit` (line 2735), `x.disk-chords` (line 2747).

Planar Brownian motion, the class of processes and the hitting times are read as in
`LaplacianGrowth.Book.Statements.ContinuousPotentialBrownian` (file header there): every statement is quantified over
every probability space and every process `Z` with `IsPlanarBrownian P Z z`, measurable values and continuous paths;
`τ_F` is `hittingAfter Z F 0`, and `{τ_s < τ_F}` is compared in `WithTop ℝ≥0`. Brownian motion in `ℝ^d` is
`Continuum.IsBrownianEuc` (`LaplacianGrowth/Continuum/ExercisesBrownianDefs.lean`), with the same two extra properties.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.brownian-motion-superharmonic-nonnegative` (65beea4 line 2726): "Let `D ⊂ ℝ^d` be a bounded domain, and let
`Z = (Z_t)_{t ≥ 0}` be Brownian motion started at a point `x ∈ D`. Let `τ_{∂D}` be its exit time. Suppose that `f` is
continuous and superharmonic in a neighborhood of `D̄`. Show that `f(Z_{t ∧ τ_{∂D}})` is a supermartingale, and deduce
`l.superharmonic-nonnegative-two-dimensions` from neighborhood recurrence of planar Brownian motion."

Readings. `d ≥ 1`. A domain is an open connected set (`IsOpen`, `IsConnected`); bounded is `Bornology.IsBounded`. "In a
neighborhood of `D̄`": on an open set `U ⊇ closure D`, `f` is continuous (`ContinuousOn f U`) and superharmonic
(`IsSuperharmonicOn U`, `d.superharmonic`, for the values `(f y : EReal)`). Brownian motion from `x`: `IsBrownianEuc`
with measurable values and continuous paths (file header). `τ_{∂D}` is `hittingAfter Z (frontier D) 0`, and
`f(Z_{t ∧ τ_{∂D}})` is Mathlib's `stoppedProcess` of `t ↦ f(Z_t)` at it. Supermartingale is Mathlib's `Supermartingale`
for the natural filtration of `Z`. The process is `1_U f(Z_t)`: the book's `f` lives on `U`, and `Z_t ∈ U` up to
`τ_{∂D}` except on a null set (`Z_0 = x` holds almost surely), so off `U` its value is set to `0`. The deduced lemma is the frozen statement
`l_superharmonic_nonnegative_two_dimensions` (its proof by Brownian motion is the second part of the exercise; the
statement is the lemma's). -/
def x_brownian_motion_superharmonic_nonnegative : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ D : Set (EucSpace d), IsOpen D → IsConnected D → Bornology.IsBounded D →
    ∀ U : Set (EucSpace d), IsOpen U → closure D ⊆ U → ∀ f : EucSpace d → ℝ, ContinuousOn f U →
      IsSuperharmonicOn U (fun y => (f y : EReal)) → ∀ x ∈ D,
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → EucSpace d),
        IsBrownianEuc P Z x → ∀ hm : (∀ t, Measurable (Z t)), (∀ ω, Continuous fun t => Z t ω) →
          Supermartingale (stoppedProcess (fun t ω => U.indicator f (Z t ω)) (hittingAfter Z (frontier D) 0))
            (Filtration.natural Z fun t => (hm t).stronglyMeasurable) P) ∧
  l_superharmonic_nonnegative_two_dimensions

/-- `x.halfdisk-exit` (65beea4 line 2735): "Let `0 < x < s`. Show that planar Brownian motion started at `x` hits the
circle of radius `s` centered at the origin before hitting the imaginary axis with probability `(4/π) arctan(x/s)`,
and deduce that this probability is at most `4x/(πs)`."

Readings. Planar Brownian motion from the real point `x`: file header. The circle is `Metric.sphere 0 s`, the imaginary
axis is `{z | z.re = 0}`; "hits the circle before hitting the imaginary axis" is `{τ_s < τ_{iℝ}}` (file header). The
probability is the real number `(P {…}).toReal`. -/
def x_halfdisk_exit : Prop :=
  ∀ x s : ℝ, 0 < x → x < s →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (x : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 s) 0 ω < hittingAfter Z {z : ℂ | z.re = 0} 0 ω}).toReal =
            4 / Real.pi * Real.arctan (x / s) ∧
          (P {ω | hittingAfter Z (Metric.sphere 0 s) 0 ω < hittingAfter Z {z : ℂ | z.re = 0} 0 ω}).toReal ≤
            4 * x / (Real.pi * s)

/-- `x.disk-chords` (65beea4 line 2747): "Let `|z| < 1` and `n ≥ 1`. Show that the chords through `z` from `n` equally
spaced points of the unit circle end at points that cut the circle into `n` arcs of equal harmonic measure
(`eq:disk-exit-law`) seen from `z`."

Readings. The `n` equally spaced points are `p_k = e^{i(α + 2πk/n)}`, `k = 0, …, n-1`, for any `α ∈ ℝ`. The chord
through `z` from `p_k` ends at the point `q_k` of the unit circle on the line from `p_k` through `z`, beyond `z`:
`q_k = p_k + t (z - p_k)` with `t > 1` (the line meets the circle in `p_k` and one other point). Consecutive ends: the
arc of `q_k` and `q_{k+1}` (indices mod `n`, `finRotate`) is the arc from `q_k = e^{iβ}` counterclockwise to
`q_{k+1} = e^{i(β+δ)}`, `0 < δ ≤ 2π` (for `n = 1` the whole circle). Its harmonic measure seen from `z` is, by
`eq:disk-exit-law`, `(1/2π) ∫_β^{β+δ} P(z, e^{iθ}) dθ` with the Poisson kernel `P(z, y) = (1 - |z|²)/|y - z|²` of the
disk (`eq:thepoissonkernel`, `d = 2`). "Equal harmonic measure": each of the `n` arcs has harmonic measure `1/n` (the
arcs cut the circle, whose harmonic measure is `1`). -/
def x_disk_chords : Prop :=
  ∀ z : ℂ, ‖z‖ < 1 → ∀ n : ℕ, 1 ≤ n → ∀ α : ℝ, ∀ q : Fin n → ℂ,
    (∀ k : Fin n, ‖q k‖ = 1 ∧ ∃ t : ℝ, 1 < t ∧
      q k = Complex.exp (((α + 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I) +
        t * (z - Complex.exp (((α + 2 * Real.pi * k / n : ℝ) : ℂ) * Complex.I))) →
    ∀ k : Fin n, ∀ β δ : ℝ, Complex.exp ((β : ℂ) * Complex.I) = q k →
      Complex.exp (((β + δ : ℝ) : ℂ) * Complex.I) = q (finRotate n k) → 0 < δ → δ ≤ 2 * Real.pi →
        1 / (2 * Real.pi) * ∫ θ in β..β + δ, (1 - ‖z‖ ^ 2) / ‖Complex.exp ((θ : ℂ) * Complex.I) - z‖ ^ 2 = 1 / n

end LaplacianGrowth.Book.Statement
