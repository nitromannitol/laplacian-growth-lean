import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.NewtonShell
import LatticeProb.Analysis.HarmonicBridge
import LatticeProb.Prob.BrownianExit
import LatticeProb.Prob.BrownianOpenExit
import LatticeProb.Prob.BrownianOpenExitFinite
import LatticeProb.Prob.BrownianOpenHarmonicExit
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Planar Brownian motion leaves an annulus with the logarithmic probabilities

To upstream: Lattice-Probability (the statements about `IsBrownianSpace` use only that library's vocabulary).

Section "Harmonic Measure and the Beurling Estimate" of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) uses two facts on planar Brownian motion without proof: "Since planar
Brownian motion is neighborhood-recurrent, it hits every circle almost surely, so the hitting times `τ_r` are almost
surely finite" (lines 1443-1444) and "planar Brownian motion almost surely never hits a given point" (line 1497).
Both follow from the exit probabilities of an annulus, which this file proves; the two facts are in
`LaplacianGrowth/Continuum/Brownian/Recurrence.lean`. Everything here is a FILL for those lines: the book gives no
proof.

The Brownian motion is the one of the Lattice-Probability library: `B : ℝ≥0 → Ω → ℝ²` with
`LatticeProb.IsBrownianSpace 2 x B P`, and `τ = LatticeProb.openExitTime B U` is the first exit time of the open set
`U`. The tool is the library's exit identity `LatticeProb.integral_openExit_harmonicNearClosure`:
`E[h(B_τ)] = h(x)` for `U` bounded and open and `h` harmonic on a neighbourhood of the closure of `U`.

* `isHarmonicOn_log_norm_sub`: `y ↦ log |y - w|` is harmonic on `ℝ² ∖ {w}` in the library's sense. It is a multiple
  of `y ↦ 𝒢(w - y)`, which is harmonic there by `NewtonShell.isMVHarmonicOn_contGreen_sub` and the equivalence
  `isMVHarmonicOn_iff_isHarmonicR`. `harmonicNearClosure_log_annulus`: so `a log |y - w| + b` is harmonic near the
  closure of every annulus `{ε < |y - w| < R}` with `0 < ε`.
* `nullMeasurableSet_and_measure_exit`: if `h` is harmonic near the closure of a bounded open set `U ∋ x` of `ℝ^d`,
  equal to `1` on `∂U ∩ S` and to `0` on `∂U ∖ S`, and `h(x) ≠ 0`, then `{B_τ ∈ S}` is a null measurable set of
  probability `h(x)`.
* `ae_exit_annulus`: for `0 < ε < |x - w| < R`, almost surely the exit time of the annulus is finite and
  `|B_τ - w| = ε` or `|B_τ - w| = R`.
* `measure_exit_annulus_inner`: `P(|B_τ - w| = ε) = (log R - log |x - w|) / (log R - log ε)`, and
  `measure_exit_annulus_outer`: `P(|B_τ - w| = R) = (log |x - w| - log ε) / (log R - log ε)`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LatticeProb (IsBrownianSpace openExitTime IsHarmonicOn HarmonicNearClosure)

/-! ### `log |y - w|` is harmonic off `w` -/

/-- FILL (lines 1443-1444 and 1497 of the chapter on continuous potential theory, pin 65beea4): `y ↦ log |y - w|` is
harmonic on `ℝ² ∖ {w}` in the sense of the Lattice-Probability library (`C²` with vanishing Laplacian). It is
`-2π` times `y ↦ 𝒢(w - y)`, harmonic there by `NewtonShell.isMVHarmonicOn_contGreen_sub`. -/
theorem isHarmonicOn_log_norm_sub (w : EuclideanSpace ℝ (Fin 2)) :
    IsHarmonicOn (fun y : EuclideanSpace ℝ (Fin 2) => Real.log ‖y - w‖) {y | y ≠ w} := by
  have hset : {y : EuclideanSpace ℝ (Fin 2) | y ≠ w} = {w}ᶜ := by
    ext y
    simp
  rw [hset]
  have hmv := NewtonShell.isMVHarmonicOn_contGreen_sub (d := 2) le_rfl w
  obtain ⟨hc, hl⟩ := (isMVHarmonicOn_iff_isHarmonicR (by norm_num) isOpen_compl_singleton).1 hmv
  have hH : IsHarmonicOn (fun y : EuclideanSpace ℝ (Fin 2) => contGreen 2 (w - y)) {w}ᶜ := by
    refine ⟨hc, fun y hy => ?_⟩
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
    simpa [euclLaplacian, eucBasis] using hl y hy
  have hN := ((LatticeProb.isHarmonicOn_iff_harmonicOnNhd isOpen_compl_singleton).1 hH).const_smul
    (c := -(2 * Real.pi))
  have hfun : (-(2 * Real.pi)) • (fun y : EuclideanSpace ℝ (Fin 2) => contGreen 2 (w - y)) =
      fun y => Real.log ‖y - w‖ := by
    funext y
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [Pi.smul_apply, smul_eq_mul, contGreen, if_pos rfl, norm_sub_rev]
    field_simp
  rw [hfun] at hN
  exact (LatticeProb.isHarmonicOn_iff_harmonicOnNhd isOpen_compl_singleton).2 hN

/-! ### The annulus -/

/-- The open annulus `{y : ε < |y - w| < R}` of `ℝ²` about `w`. -/
def annulus (w : EuclideanSpace ℝ (Fin 2)) (ε R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ε < ‖y - w‖ ∧ ‖y - w‖ < R}

/-- Membership in the annulus. -/
theorem mem_annulus {w y : EuclideanSpace ℝ (Fin 2)} {ε R : ℝ} :
    y ∈ annulus w ε R ↔ ε < ‖y - w‖ ∧ ‖y - w‖ < R := Iff.rfl

/-- The annulus is open. -/
theorem isOpen_annulus (w : EuclideanSpace ℝ (Fin 2)) (ε R : ℝ) : IsOpen (annulus w ε R) := by
  have hn : Continuous fun y : EuclideanSpace ℝ (Fin 2) => ‖y - w‖ := by fun_prop
  exact (isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)

/-- The annulus is bounded. -/
theorem isBounded_annulus (w : EuclideanSpace ℝ (Fin 2)) (ε R : ℝ) : Bornology.IsBounded (annulus w ε R) :=
  (isBounded_ball (x := w) (r := R)).subset fun y hy => by
    rw [mem_ball, dist_eq_norm]
    exact hy.2

/-- The closure of the annulus is inside `{ε ≤ |y - w| ≤ R}`. -/
theorem closure_annulus_subset (w : EuclideanSpace ℝ (Fin 2)) (ε R : ℝ) :
    closure (annulus w ε R) ⊆ {y | ε ≤ ‖y - w‖ ∧ ‖y - w‖ ≤ R} := by
  have hn : Continuous fun y : EuclideanSpace ℝ (Fin 2) => ‖y - w‖ := by fun_prop
  refine closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩) ?_
  exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)

/-- The boundary of the annulus is inside the union of the circles `|y - w| = ε` and `|y - w| = R`. -/
theorem frontier_annulus_subset (w : EuclideanSpace ℝ (Fin 2)) (ε R : ℝ) :
    frontier (annulus w ε R) ⊆ {y | ‖y - w‖ = ε ∨ ‖y - w‖ = R} := by
  intro y hy
  have h1 := closure_annulus_subset w ε R hy.1
  have h2 : ¬ (ε < ‖y - w‖ ∧ ‖y - w‖ < R) := fun h => hy.2 (by
    rw [(isOpen_annulus w ε R).interior_eq]
    exact h)
  by_cases h : ε < ‖y - w‖
  · exact Or.inr (le_antisymm h1.2 (not_lt.1 fun h' => h2 ⟨h, h'⟩))
  · exact Or.inl (le_antisymm (not_lt.1 h) h1.1)

/-- FILL (lines 1443-1444 and 1497): for `0 < ε`, the function `a log |y - w| + b` is harmonic on a neighbourhood of
the closure of the annulus `{ε < |y - w| < R}`, namely on `ℝ² ∖ {w}`. -/
theorem harmonicNearClosure_log_annulus (w : EuclideanSpace ℝ (Fin 2)) {ε : ℝ} (hε : 0 < ε) (R a b : ℝ) :
    HarmonicNearClosure (fun y : EuclideanSpace ℝ (Fin 2) => a * Real.log ‖y - w‖ + b) (annulus w ε R) := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | y ≠ w} := isOpen_ne
  refine ⟨{y | y ≠ w}, hopen, fun y hy => ?_, ?_⟩
  · have h := (closure_annulus_subset w ε R hy).1
    intro hyw
    rw [hyw, sub_self, norm_zero] at h
    exact absurd hε (not_lt.2 h)
  · have hfun : (fun y : EuclideanSpace ℝ (Fin 2) => a * Real.log ‖y - w‖ + b) =
        a • (fun y : EuclideanSpace ℝ (Fin 2) => Real.log ‖y - w‖) + fun _ => b := by
      funext y
      simp
    rw [hfun, LatticeProb.isHarmonicOn_iff_harmonicOnNhd hopen]
    exact (((LatticeProb.isHarmonicOn_iff_harmonicOnNhd hopen).1 (isHarmonicOn_log_norm_sub w)).const_smul).add
      (InnerProductSpace.harmonicOnNhd_const b)

/-! ### The law of the exit position on a part of the boundary -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- FILL (lines 1443-1444 and 1497): let `B` be a Brownian motion on `ℝ^d` from `x`, `U ∋ x` a bounded open set with
exit time `τ`, and `h` harmonic near the closure of `U`, equal to `1` on `∂U ∩ S` and to `0` on `∂U ∖ S`, with
`h(x) ≠ 0`. Then `{B_τ ∈ S}` is a null measurable set and `P(B_τ ∈ S) = h(x)`. By the exit identity
`E[h(B_τ)] = h(x)`, and `h(B_τ)` is almost surely the indicator of `{B_τ ∈ S}`; since the integral is not zero the
integrand is integrable, which gives the measurability. -/
theorem nullMeasurableSet_and_measure_exit {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : IsBrownianSpace d x B P) {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hUb : Bornology.IsBounded U) (hx : x ∈ U) {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : HarmonicNearClosure h U) {S : Set (EuclideanSpace ℝ (Fin d))} (h1 : ∀ y ∈ frontier U, y ∈ S → h y = 1)
    (h0 : ∀ y ∈ frontier U, y ∉ S → h y = 0) (hne : h x ≠ 0) :
    NullMeasurableSet {ω | B (openExitTime B U ω).toNNReal ω ∈ S} P ∧
      P {ω | B (openExitTime B U ω).toNNReal ω ∈ S} = ENNReal.ofReal (h x) := by
  haveI := hB.isProbabilityMeasure
  have hint := LatticeProb.integral_openExit_harmonicNearClosure hd hB hU hUb hh
  have hae : (fun ω => h (B (openExitTime B U ω).toNNReal ω)) =ᵐ[P]
      {ω | B (openExitTime B U ω).toNNReal ω ∈ S}.indicator (fun _ => (1 : ℝ)) := by
    filter_upwards [hB.start, LatticeProb.ae_openExitTime_ne_top hd hB hUb, hB.cont] with ω hstart hfin hcont
    have hmem : B (openExitTime B U ω).toNNReal ω ∈ frontier U :=
      LatticeProb.openExitTime_mem_frontier hU hcont (by rwa [hstart]) hfin
    by_cases hω : B (openExitTime B U ω).toNNReal ω ∈ S
    · rw [indicator_of_mem (show ω ∈ {ω | B (openExitTime B U ω).toNNReal ω ∈ S} from hω)]
      exact h1 _ hmem hω
    · rw [indicator_of_notMem (show ω ∉ {ω | B (openExitTime B U ω).toNNReal ω ∈ S} from hω)]
      exact h0 _ hmem hω
  have hI : Integrable (fun ω => h (B (openExitTime B U ω).toNNReal ω)) P :=
    Integrable.of_integral_ne_zero (by rw [hint]; exact hne)
  have hnull : NullMeasurableSet {ω | B (openExitTime B U ω).toNNReal ω ∈ S} P :=
    (aemeasurable_indicator_const_iff (1 : ℝ)).1 (hI.aemeasurable.congr hae)
  refine ⟨hnull, ?_⟩
  have hnn : 0 ≤ᵐ[P] fun ω => h (B (openExitTime B U ω).toNNReal ω) := by
    filter_upwards [hae] with ω hω
    rw [hω]
    exact indicator_nonneg (fun _ _ => zero_le_one) ω
  rw [← hint, ofReal_integral_eq_lintegral_ofReal hI hnn, ← lintegral_indicator_one₀ hnull]
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with ω hω
  rw [hω]
  by_cases hmem : ω ∈ {ω | B (openExitTime B U ω).toNNReal ω ∈ S}
  · simp [indicator_of_mem hmem]
  · simp [indicator_of_notMem hmem]

/-! ### Exit from the annulus -/

variable {x w : EuclideanSpace ℝ (Fin 2)} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)} {ε R : ℝ}

/-- ANNULUS EXIT, the position (FILL, lines 1443-1444 and 1497): for `0 < ε < |x - w| < R`, almost surely the exit
time `τ` of the annulus `{ε < |y - w| < R}` is finite and `|B_τ - w| = ε` or `|B_τ - w| = R`. -/
theorem ae_exit_annulus (hB : IsBrownianSpace 2 x B P) (hεx : ε < ‖x - w‖) (hxR : ‖x - w‖ < R) :
    ∀ᵐ ω ∂P, openExitTime B (annulus w ε R) ω ≠ ⊤ ∧
      (‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε ∨
        ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = R) := by
  filter_upwards [hB.start, LatticeProb.ae_openExitTime_ne_top (by norm_num) hB (isBounded_annulus w ε R), hB.cont]
    with ω hstart hfin hcont
  refine ⟨hfin, frontier_annulus_subset w ε R ?_⟩
  exact LatticeProb.openExitTime_mem_frontier (isOpen_annulus w ε R) hcont (by rw [hstart]; exact ⟨hεx, hxR⟩) hfin

/-- FILL (lines 1443-1444 and 1497): for `0 < ε < R` the difference `log R - log ε` is positive. -/
theorem log_sub_log_pos (hε : 0 < ε) (hεR : ε < R) : 0 < Real.log R - Real.log ε :=
  sub_pos.2 (Real.log_lt_log hε hεR)

/-- ANNULUS EXIT, the inner circle (FILL, lines 1443-1444 and 1497): for `0 < ε < |x - w| < R` and `τ` the exit time
of the annulus `{ε < |y - w| < R}`, the event `{|B_τ - w| = ε}` is null measurable and
`P(|B_τ - w| = ε) = (log R - log |x - w|) / (log R - log ε)`. The harmonic function is
`(log R - log |y - w|) / (log R - log ε)`. -/
theorem nullMeasurableSet_and_measure_exit_annulus_inner (hB : IsBrownianSpace 2 x B P) (hε : 0 < ε)
    (hεx : ε < ‖x - w‖) (hxR : ‖x - w‖ < R) :
    NullMeasurableSet {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε} P ∧
      P {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε} =
        ENNReal.ofReal ((Real.log R - Real.log ‖x - w‖) / (Real.log R - Real.log ε)) := by
  have hD : Real.log R - Real.log ε ≠ 0 := (log_sub_log_pos hε (hεx.trans hxR)).ne'
  have hval : ∀ y : EuclideanSpace ℝ (Fin 2),
      -(1 / (Real.log R - Real.log ε)) * Real.log ‖y - w‖ + Real.log R / (Real.log R - Real.log ε) =
        (Real.log R - Real.log ‖y - w‖) / (Real.log R - Real.log ε) := fun y => by ring
  have key := nullMeasurableSet_and_measure_exit (S := {y | ‖y - w‖ = ε}) (by norm_num) hB (isOpen_annulus w ε R)
    (isBounded_annulus w ε R) ⟨hεx, hxR⟩
    (harmonicNearClosure_log_annulus w hε R (-(1 / (Real.log R - Real.log ε)))
      (Real.log R / (Real.log R - Real.log ε)))
    (fun y _ hy => by rw [hval, show ‖y - w‖ = ε from hy, div_self hD])
    (fun y hy hyS => by
      rw [hval, show ‖y - w‖ = R from (frontier_annulus_subset w ε R hy).resolve_left hyS, sub_self, zero_div])
    (by
      rw [hval]
      exact (div_pos (log_sub_log_pos (hε.trans hεx) hxR) (log_sub_log_pos hε (hεx.trans hxR))).ne')
  rw [hval] at key
  exact key

/-- ANNULUS EXIT, the inner circle (FILL, lines 1443-1444 and 1497): for `0 < ε < |x - w| < R` and `τ` the exit time
of the annulus `{ε < |y - w| < R}`, `P(|B_τ - w| = ε) = (log R - log |x - w|) / (log R - log ε)`. -/
theorem measure_exit_annulus_inner (hB : IsBrownianSpace 2 x B P) (hε : 0 < ε) (hεx : ε < ‖x - w‖)
    (hxR : ‖x - w‖ < R) :
    P {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε} =
      ENNReal.ofReal ((Real.log R - Real.log ‖x - w‖) / (Real.log R - Real.log ε)) :=
  (nullMeasurableSet_and_measure_exit_annulus_inner hB hε hεx hxR).2

/-- ANNULUS EXIT, the outer circle (FILL, lines 1443-1444 and 1497): for `0 < ε < |x - w| < R` and `τ` the exit time
of the annulus `{ε < |y - w| < R}`, the event `{|B_τ - w| = R}` is null measurable and
`P(|B_τ - w| = R) = (log |x - w| - log ε) / (log R - log ε)`. The harmonic function is
`(log |y - w| - log ε) / (log R - log ε)`. -/
theorem nullMeasurableSet_and_measure_exit_annulus_outer (hB : IsBrownianSpace 2 x B P) (hε : 0 < ε)
    (hεx : ε < ‖x - w‖) (hxR : ‖x - w‖ < R) :
    NullMeasurableSet {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = R} P ∧
      P {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = R} =
        ENNReal.ofReal ((Real.log ‖x - w‖ - Real.log ε) / (Real.log R - Real.log ε)) := by
  have hεR : ε < R := hεx.trans hxR
  have hD : Real.log R - Real.log ε ≠ 0 := (log_sub_log_pos hε hεR).ne'
  have hval : ∀ y : EuclideanSpace ℝ (Fin 2),
      1 / (Real.log R - Real.log ε) * Real.log ‖y - w‖ + -(Real.log ε / (Real.log R - Real.log ε)) =
        (Real.log ‖y - w‖ - Real.log ε) / (Real.log R - Real.log ε) := fun y => by ring
  have key := nullMeasurableSet_and_measure_exit (S := {y | ‖y - w‖ = R}) (by norm_num) hB (isOpen_annulus w ε R)
    (isBounded_annulus w ε R) ⟨hεx, hxR⟩
    (harmonicNearClosure_log_annulus w hε R (1 / (Real.log R - Real.log ε))
      (-(Real.log ε / (Real.log R - Real.log ε))))
    (fun y _ hy => by rw [hval, show ‖y - w‖ = R from hy, div_self hD])
    (fun y hy hyS => by
      rw [hval, show ‖y - w‖ = ε from (frontier_annulus_subset w ε R hy).resolve_right hyS, sub_self, zero_div])
    (by
      rw [hval]
      exact (div_pos (log_sub_log_pos hε hεx) (log_sub_log_pos hε hεR)).ne')
  rw [hval] at key
  exact key

/-- ANNULUS EXIT, the outer circle (FILL, lines 1443-1444 and 1497): for `0 < ε < |x - w| < R` and `τ` the exit time
of the annulus `{ε < |y - w| < R}`, `P(|B_τ - w| = R) = (log |x - w| - log ε) / (log R - log ε)`. -/
theorem measure_exit_annulus_outer (hB : IsBrownianSpace 2 x B P) (hε : 0 < ε) (hεx : ε < ‖x - w‖)
    (hxR : ‖x - w‖ < R) :
    P {ω | ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = R} =
      ENNReal.ofReal ((Real.log ‖x - w‖ - Real.log ε) / (Real.log R - Real.log ε)) :=
  (nullMeasurableSet_and_measure_exit_annulus_outer hB hε hεx hxR).2

end LaplacianGrowth.Continuum.Brownian
