import LaplacianGrowth.Continuum.Basic

/-!
# Statements: three exercises on harmonic measure from infinity and the sharp Beurling estimate

Exercises `x.harmonic-measure-infinity` (line 2762), `x.segment-harmonic-measure` (line 2771) and
`x.sharp-continuum-beurling` (line 2781) of `chapter-continuous-potential-theory.tex` (book pin `65beea4`), in the
objects of the section "Harmonic Measure and the Beurling Estimate" as the frozen statements of that section read them
(`LaplacianGrowth/Book/Statements/ContinuousPotentialBrownian.lean`, file header):

* planar Brownian motion started at `z` under `P_z` is every process `Z : ℝ≥0 → Ω → ℂ` on every probability space
  `(Ω, P)` (of one universe `u`) with `IsPlanarBrownian P Z z`, `∀ t, Measurable (Z t)` and every path continuous;
  `P_z{A}` is `P {ω | A}`;
* `τ_F` is `hittingAfter Z F 0`, `τ_r` is `τ_F` for the circle `𝔠_r = Metric.sphere 0 r`, and `{τ_R < τ_K}` is compared
  in `WithTop ℝ≥0` (a path that reaches `𝔠_R` and never visits `K` is in the event);
* `E_z[f(Z_{τ_K})]` is the integral over the event `{τ_K < ∞}` of `f (stoppedValue Z τ_K)`, as in `l.harmonic-exit`;
  in the exercises below this event has probability one, so the values of `Z` at an infinite time do not enter.

A limit "as `|z| → ∞`" of a quantity defined through every process started at `z` is written with explicit `ε` and `M`:
for every `ε > 0` there is `M` such that for every `z` with `|z| ≥ M` and every planar Brownian motion started at `z`,
the quantity is within `ε` of the limit.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.harmonic-measure-infinity` (65beea4 lines 2762-2769): "Let `Z = (Z_t)_{t ≥ 0}` be planar Brownian motion, with
hitting times `τ_F` as in Section `s.beurling-continuum`. Let `K ⊂ ℝ²` be compact, and suppose that `P_z{τ_K < ∞} = 1`
for every `z ∈ ℝ² ∖ K`. Show that, for every continuous function `f` on `K`, the following limit exists:
`lim_{|z| → ∞} E_z[f(Z_{τ_K})]`. The limit, as a function of `f`, is given by integration against a probability measure
on `K`, called harmonic measure from infinity on `K`."

Readings. The two claims together: there is a probability measure `ν` on `ℂ` carried by `K` (`ν Kᶜ = 0`) such that for
every `f` continuous on `K`, `E_z[f(Z_{τ_K})] → ∫ f dν` as `|z| → ∞` (so the limit exists and is integration against
`ν`). `f` is a function on `ℂ` continuous on `K` (`ContinuousOn f K`); only its values on `K` enter. The expectation is
the integral over `{τ_K < ∞}` (the file header). Planar Brownian motion from `z` and `P_z`: the file header. For
`K = ∅` the hypothesis does not hold (no path visits `∅`). -/
def x_harmonic_measure_infinity : Prop :=
  ∀ K : Set ℂ, IsCompact K →
    (∀ z ∉ K, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z K 0 ω < ⊤} = 1) →
    ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      ∀ f : ℂ → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            |(∫ ω in {ω | hittingAfter Z K 0 ω < ⊤}, f (stoppedValue Z (hittingAfter Z K 0) ω) ∂P) -
              ∫ y, f y ∂ν| < ε

/-- `x.segment-harmonic-measure` (65beea4 lines 2771-2779): "Show that harmonic measure from infinity
(Exercise `x.harmonic-measure-infinity`) on `[-1, 1]` has density `1/(π √(1 - x²))` for `-1 < x < 1`."

Readings. `[-1, 1]` is the segment of the real axis, the image `S` of `Set.Icc (-1) 1` in `ℂ`. Harmonic measure from
infinity on `S` is defined through Exercise `x.harmonic-measure-infinity`, whose hypothesis is that Brownian motion from
every point off `S` hits `S` almost surely; the first conjunct states this (the solution proves it, lines 1449-1459, and
it holds from points of `S` as well, where `τ_S = 0`). "Has density `1/(π√(1 - x²))`" is the second conjunct: for every
`f` continuous on `S`, `E_z[f(Z_{τ_S})] → ∫_{-1}^{1} f(x) / (π √(1 - x²)) dx` as `|z| → ∞`, the integral over the open
interval `Set.Ioo (-1) 1` of the real line, with `f` read at the point `(x : ℂ)`. -/
def x_segment_harmonic_measure : Prop :=
  (∀ z : ℂ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0 ω < ⊤} = 1) ∧
    ∀ f : ℂ → ℝ, ContinuousOn f ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) → ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            |(∫ ω in {ω | hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0 ω < ⊤},
                f (stoppedValue Z (hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0) ω) ∂P) -
              ∫ x in Set.Ioo (-1 : ℝ) 1, f (x : ℂ) / (Real.pi * Real.sqrt (1 - x ^ 2))| < ε

/-- `x.sharp-continuum-beurling` (65beea4 lines 2781-2793): "In the notation of Section `s.beurling-continuum`, let
`0 < r < R`, and let `K ⊂ ℝ²` be a compact set with `[r, R] ⊂ {|y| : y ∈ K}`. Show that for every `z` with `|z| ≤ r`,
`P_z{τ_R < τ_K} ≤ (4/π) arctan √(2rR/(r² + R²)) ≤ (4√2/π) √(r/R)`, with equality in the first inequality when
`K = [r, R]` and `z = -r`. Deduce that Theorem `t.continuum-beurling` holds with `4√2/π` in place of `4`, and that the
constant `4√2/π` cannot be replaced by a smaller number."

Readings. Planar Brownian motion from `z`, the hitting times and the event `{τ_R < τ_K}`: the file header; the
probability is the real number `(P {…}).toReal`, as in `t.continuum-beurling`. Four conjuncts:
1. the two inequalities, for the hypotheses of `t.continuum-beurling`;
2. the equality for `K = [r, R]`, the image of `Set.Icc r R` in `ℂ`, and `z = -r`;
3. `t.continuum-beurling` with `4√2/π` in place of `4` (the statement `t_continuum_beurling` with that constant);
4. "cannot be replaced by a smaller number": for every `c < 4√2/π` there are `r, R, K, z` satisfying the hypotheses of
   `t.continuum-beurling` such that `P_z{τ_R < τ_K} > c √(r/R)` for every planar Brownian motion started at `z`. -/
def x_sharp_continuum_beurling : Prop :=
  (∀ r R : ℝ, 0 < r → r < R → ∀ K : Set ℂ, IsCompact K → Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K →
    ∀ z : ℂ, ‖z‖ ≤ r →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
              4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) ∧
            4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2))) ≤
              4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R)) ∧
  (∀ r R : ℝ, 0 < r → r < R →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z (-(r : ℂ)) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω <
              hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r R) 0 ω}).toReal =
            4 / Real.pi * Real.arctan (Real.sqrt (2 * r * R / (r ^ 2 + R ^ 2)))) ∧
  (∀ r R : ℝ, 0 < r → r < R → ∀ K : Set ℂ, IsCompact K → Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K →
    ∀ z : ℂ, ‖z‖ ≤ r →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
            4 * Real.sqrt 2 / Real.pi * Real.sqrt (r / R)) ∧
  (∀ c : ℝ, c < 4 * Real.sqrt 2 / Real.pi →
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∃ K : Set ℂ, IsCompact K ∧ Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K ∧
      ∃ z : ℂ, ‖z‖ ≤ r ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            c * Real.sqrt (r / R) <
              (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal)

end LaplacianGrowth.Book.Statement
