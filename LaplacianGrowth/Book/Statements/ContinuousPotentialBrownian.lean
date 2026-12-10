import LaplacianGrowth.Continuum.Basic

/-!
# Statements: planar Brownian motion in `chapter-continuous-potential-theory.tex` (book pin `65beea4`)

The seven statements of the section "Harmonic Measure and the Beurling Estimate" on planar Brownian motion, all
frozen: `l.harmonic-exit`, `t.continuum-beurling`, `c.continuum-beurling`, `t.beurling-projection`,
`c.projection-beurling`, `l.reflection`, `l.slit-escape`. Definitions in
`LaplacianGrowth/Continuum/Basic.lean`: planar Brownian motion is `Continuum.IsPlanarBrownian` and the circular
projection is `Continuum.circProj`, both frozen with these statements.

## The reading of "planar Brownian motion `Z`, started at `z` under `P_z`" (one reading for the seven statements)

Lines 1441-1442: "Throughout this section `Z = (Z_t)_{t ≥ 0}` is planar Brownian motion, and
`τ_F := inf {t ≥ 0 : Z_t ∈ F}` is its hitting time of a Borel set `F ⊂ ℝ²`"; `P_z`, `E_z` are the probability and the
expectation for the motion started at `z` (lines 1446, 1456, 1462). In Lean (`ℝ²` is `ℂ`): every statement is quantified
over EVERY probability space `(Ω, P)` and EVERY process `Z : ℝ≥0 → Ω → ℂ` with the three properties

* `IsPlanarBrownian P Z z`: `Z_t = z + B¹_t + i B²_t` for independent real Brownian motions `B¹, B²`;
* `∀ t, Measurable (Z t)`: every `Z_t` is a random variable;
* `∀ ω, Continuous fun t => Z t ω`: every path is continuous;

and `P_z{A}` is `P {ω | A}`, `E_z[X]` is `∫ ω, X ω ∂P`. Reasons for the last two properties, which `IsPlanarBrownian`
alone does not give (it gives continuity of almost every path and no measurability of the values):

1. They hold for the book's object: `P_z` is the law of the motion on the space of continuous paths, where the
   coordinate process has measurable values and every path continuous. So the class is not empty
   (`BrownianBridge.exists_isPlanarBrownian`: for every `z` a process with the three properties, on a space in
   `Type`; on spaces of another universe by transport along `ULift`, not in the library). The number
   `P {ω | A}` is the same for every member of the class: the law of `ω ↦ (t ↦ Z t ω)` on `ℝ≥0 → ℂ` with the
   product σ-algebra is determined by the finite dimensional laws, which `IsPlanarBrownian` fixes, and each event
   `A` below is, every path being continuous and the sets hit being closed, the preimage of a set of paths
   measurable for that σ-algebra (written with the values at rational times). The equality of the laws is
   `IsPlanarBrownian.map_path_eq` (`LaplacianGrowth/Continuum/Brownian/Invariance.lean`); the second fact (each event
   is the preimage of a measurable set of paths) is not yet in the library; no statement below depends on them.
2. With them the events below are measurable (a closed set and a continuous path: `τ_F ≤ t` is decided by the values at
   rational times), so `P {ω | A}` is a probability and not an outer measure, and at a finite hitting time of a closed set
   the path is in the set. A member of the class may have `Z 0 ω ≠ z` on a null set
   (`IsPlanarBrownian.ae_eval_zero` is almost sure).
3. The strong Markov lemmas of `Continuum/BrownianBridge.lean` (`IsPlanarBrownian.strongMarkov_restart`,
   `restart_isPlanarBrownian`, `indep_restart`) take exactly these hypotheses (`StronglyMeasurable (Z t)` there, which
   is `Measurable (Z t)` in `ℂ`).
4. This changes least: no definition of the library changes. The other choice, a strengthened library notion, would
   change `Continuum.IsPlanarBrownian` or add a second notion, and the existence and transfer theorems with it.

The statements for a process with almost every path continuous follow from these by passing to a version with every
path continuous; that passage is not part of the book's statements.

## Hitting times

`τ_F` is `hittingAfter Z F 0 : Ω → WithTop ℝ≥0`: the infimum of `{t : Z_t ω ∈ F}` if `Z` visits `F`, and `⊤` if it does
not (the book's `inf ∅ = ∞`). `τ_r` is `τ_F` for the circle `𝔠_r = Metric.sphere 0 r` (lines 1442-1443). The event
`{τ_r < τ_K}` is `{ω | hittingAfter Z (sphere 0 r) 0 ω < hittingAfter Z K 0 ω}`, compared in `WithTop ℝ≥0`: it contains
the paths that reach the circle and never visit `K` (`τ_K = ⊤`), and no path that never reaches the circle; no value
of `Z` at an infinite time is read. `Z_{τ_{∂D}}` is read in `l.harmonic-exit` only, and there only on `{τ_{∂D} < ∞}`
(see its docstring).
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.harmonic-exit` (65beea4 lines 1454-1465): "Let `D ⊂ ℝ²` be open, and suppose that `P_z{τ_{∂D} < ∞} = 1` for every
`z ∈ D`. Let `E ⊂ ∂D` be finite, let `f : ∂D → ℝ` be bounded and Borel measurable, and let `h` be a bounded harmonic
function on `D` such that `h(w) → f(y)` as `w → y` within `D`, for every `y ∈ ∂D ∖ E`. Then, for every `z ∈ D`,
`h(z) = E_z[f(Z_{τ_{∂D}})]`."

Readings. Planar Brownian motion from `z`: the file header (hypothesis and conclusion quantify over the same class of
processes, on probability spaces of the same universe). `∂D` is `frontier D`. `f` is a function on `ℂ` of which only the
restriction to `∂D` is used: Borel (`Measurable ((frontier D).restrict f)`) and bounded on `∂D`. `h` harmonic on `D` is
`IsMVHarmonicOn D h` (`d.harmonic`), bounded on `D`; "as `w → y` within `D`" is the filter `𝓝[D] y`. The expectation
`E_z[f(Z_{τ_{∂D}})]` is the integral over the event `{τ_{∂D} < ∞}`, which has probability `1` by the hypothesis, of
`f (Z_{τ_{∂D}})`, with `Z_{τ_{∂D}} = stoppedValue Z τ_{∂D}`; on that event `τ_{∂D}` is a time in `ℝ≥0` and `Z` at it is a
point of `∂D` (closed set, continuous path), so the value of `stoppedValue` at an infinite time and the values of `f`
outside `∂D` do not enter. -/
def l_harmonic_exit : Prop :=
  ∀ D : Set ℂ, IsOpen D →
    (∀ z ∈ D, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z (frontier D) 0 ω < ⊤} = 1) →
    ∀ E : Set ℂ, E.Finite → E ⊆ frontier D → ∀ f : ℂ → ℝ, Measurable ((frontier D).restrict f) →
    (∃ C : ℝ, ∀ y ∈ frontier D, |f y| ≤ C) → ∀ h : ℂ → ℝ, IsMVHarmonicOn D h → (∃ C : ℝ, ∀ w ∈ D, |h w| ≤ C) →
    (∀ y ∈ frontier D \ E, Tendsto h (𝓝[D] y) (𝓝 (f y))) →
    ∀ z ∈ D, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        h z = ∫ ω in {ω | hittingAfter Z (frontier D) 0 ω < ⊤},
          f (stoppedValue Z (hittingAfter Z (frontier D) 0) ω) ∂P

/-- `t.continuum-beurling` (65beea4 lines 1528-1539), the Beurling estimate: "Let `0 < r < R`, and let `K ⊂ ℝ²` be a
compact set with `[r, R] ⊂ {|y| : y ∈ K}`. Then `P_z{τ_R < τ_K} ≤ 4 √(r/R)` for every `z` with `|z| ≤ r`."

Readings. Planar Brownian motion from `z`, the hitting times and the event `{τ_R < τ_K}`: the file header (`τ_R` for
the circle `𝔠_R`, lines 1442-1443; a path that reaches `𝔠_R` and never visits `K` is in the event). The probability
is the real number `(P {…}).toReal`. -/
def t_continuum_beurling : Prop :=
  ∀ r R : ℝ, 0 < r → r < R → ∀ K : Set ℂ, IsCompact K → Set.Icc r R ⊆ (fun y : ℂ => ‖y‖) '' K →
    ∀ z : ℂ, ‖z‖ ≤ r →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 4 * Real.sqrt (r / R)

/-- `c.continuum-beurling` (65beea4 lines 1644-1654): "Let `R > 0`, and let `K ⊂ ℝ²` be a compact connected set that
contains the origin and meets the circle `𝔠_R`. Then for every `z ∈ ℝ²`, `P_z{τ_R < τ_K} ≤ 4 √(|z|/R)`."

Readings. Planar Brownian motion from `z`, the hitting times and the event: the file header. "Connected" is
`IsPreconnected K` (`K` is not empty: it contains the origin); "meets the circle `𝔠_R`" is
`(K ∩ Metric.sphere 0 R).Nonempty`. Every `z` is allowed (for `|z| ≥ R` the right side is at least `4`). -/
def c_continuum_beurling : Prop :=
  ∀ R : ℝ, 0 < R → ∀ K : Set ℂ, IsCompact K → IsPreconnected K → (0 : ℂ) ∈ K → (K ∩ Metric.sphere 0 R).Nonempty →
    ∀ z : ℂ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 R) 0 ω < hittingAfter Z K 0 ω}).toReal ≤ 4 * Real.sqrt (‖z‖ / R)

/-- `t.beurling-projection` (65beea4 lines 1710-1718), the Beurling projection theorem: "Let `r > 0` and let
`K ⊂ {|z| ≥ r}` be compact with circular projection `K*`. Then for every real `a < -r`,
`P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K*}}`."

Readings. Planar Brownian motion from the point `a` of the real axis, the hitting times and the two events: the file
header. `K* = {|z| : z ∈ K}`, "which we regard as a subset of the positive real axis" (lines 1700-1701), is
`circProj K`. The two probabilities are compared in `[0, ∞]` (both are at most `1`). -/
def t_beurling_projection : Prop :=
  ∀ r : ℝ, 0 < r → ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ a : ℝ, a < -r →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (a : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
          P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (circProj K) 0 ω}

/-- `c.projection-beurling` (65beea4 lines 1724-1732): "Let `K ⊂ ℝ²` be compact and connected, with `0 ∈ K` and
`K ∩ {|z| ≥ 1} ≠ ∅`. Then for every `0 < r < 1` and every starting point `a` with `|a| ≥ 1`,
`P_a{τ_r < τ_K} ≤ (4√2/π) r^{1/2}`."

Readings. Planar Brownian motion from `a`, the hitting times and the event: the file header. "Connected" is
`IsPreconnected K` (`K` contains the origin); `r^{1/2}` is `Real.sqrt r`; the probability is the real number
`(P {…}).toReal`. -/
def c_projection_beurling : Prop :=
  ∀ K : Set ℂ, IsCompact K → IsPreconnected K → (0 : ℂ) ∈ K → (K ∩ {z | 1 ≤ ‖z‖}).Nonempty →
    ∀ r : ℝ, 0 < r → r < 1 → ∀ a : ℂ, 1 ≤ ‖a‖ →
      ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
        IsPlanarBrownian P Z a → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
          (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω}).toReal ≤
            4 * Real.sqrt 2 / Real.pi * Real.sqrt r

/-- `l.reflection` (65beea4 lines 1752-1761): "Let `r > 0`, let `K ⊂ {|z| ≥ r}` be compact, let `K⁺ := K ∩ {Im z > 0}`
and `K⁻ := K ∩ {Im z ≤ 0}`, and let `K̃ := K⁺ ∪ 𝓡K⁻` be the set obtained by reflecting `K⁻` across the real axis. Then
for every real `a` with `|a| > r`, `P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K̃}}`."

Readings. Planar Brownian motion from the point `a` of the real axis, the hitting times and the two events: the file
header. `𝓡z = z̄` and `𝓡K = {𝓡z : z ∈ K}` (lines 1737-1738) are complex conjugation `starRingEnd ℂ` and its image.
The two probabilities are compared in `[0, ∞]`. -/
def l_reflection : Prop :=
  ∀ r : ℝ, 0 < r → ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ a : ℝ, r < |a| →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (a : ℂ) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
          P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
            hittingAfter Z ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) 0 ω}

/-- `l.slit-escape` (65beea4 lines 2018-2025): "For every `0 < r < 1`,
`P_{-1}{τ_r < τ_{[r,1]}} = (4/π) arctan √(2r/(1 + r²))`."

Readings. Planar Brownian motion from `-1`, the hitting times and the event: the file header. `[r, 1]` is the segment
of the real axis, the image of `Set.Icc r 1` in `ℂ`; the probability is the real number `(P {…}).toReal`. -/
def l_slit_escape : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 →
    ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z (-1) → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        (P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω <
            hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc r 1) 0 ω}).toReal =
          4 / Real.pi * Real.arctan (Real.sqrt (2 * r / (1 + r ^ 2)))

end LaplacianGrowth.Book.Statement
