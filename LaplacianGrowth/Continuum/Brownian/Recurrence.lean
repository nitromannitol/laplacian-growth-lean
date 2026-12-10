import LaplacianGrowth.Continuum.Brownian.AnnulusExit
import LaplacianGrowth.Continuum.BrownianBridge
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field

/-!
# Planar Brownian motion does not hit a given point and is neighbourhood-recurrent

To upstream: Lattice-Probability (the statements about `IsBrownianSpace` use only that library's vocabulary).

Section "Harmonic Measure and the Beurling Estimate" of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) uses, without proof:

* lines 1443-1444, "Since planar Brownian motion is neighborhood-recurrent, it hits every circle almost surely, so
  the hitting times `τ_r` are almost surely finite": `ae_exists_norm_sub_le` (every disk is hit) and
  `ae_exists_norm_sub_eq` (every circle is hit);
* line 1497, "planar Brownian motion almost surely never hits a given point": `ae_forall_ne`.

All are FILLs: the book gives no proof. The proofs use the exit probabilities of an annulus
(`LaplacianGrowth/Continuum/Brownian/AnnulusExit.lean`).

* A given point `w ≠ x` is not hit: fix `R > |x - w|`. A path that visits `w` before leaving the ball of radius `R`
  about `w` leaves every annulus `{ε < |y - w| < R}`, `ε < |x - w|`, through the inner circle
  (`norm_exit_eq_of_hit`); the probability of that is `(log R - log |x - w|) / (log R - log ε)`, which tends to `0`
  as `ε → 0` (`measure_forall_exit_inner`). A continuous path is bounded on `[0, t]`, so `R` runs over
  `|x - w| + n + 1`, `n ∈ ℕ`.
* Every disk is hit: from `|x - w| > r`, a path that never enters the closed disk of radius `r` about `w` leaves
  every annulus `{r < |y - w| < R}` through the outer circle, of probability
  `(log |x - w| - log r) / (log R - log r)`, which tends to `0` as `R → ∞`.
* Every circle is hit: the path enters the closed disk, it leaves the open disk (the exit time of a bounded set is
  almost surely finite), and it is continuous.

The first part is for the Brownian motion of the Lattice-Probability library, `LatticeProb.IsBrownianSpace 2 x B P`.
The second part carries the three facts, and the annulus probability, to our `IsPlanarBrownian P Z z` through
`IsPlanarBrownian.isBrownianSpace`: `BrownianBridge.libPoint` multiplies distances by `1/√2`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LatticeProb (IsBrownianSpace openExitTime)
open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Library

variable {x w : EuclideanSpace ℝ (Fin 2)} {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2)}

/-! ### A given point is not hit -/

omit [MeasurableSpace Ω] in
/-- FILL (line 1497 of the chapter on continuous potential theory, pin 65beea4): a continuous path that starts in
the annulus `{ε < |y - w| < R}`, is in the closed disk of radius `ε` about `w` at a time `t`, and stays in the open
disk of radius `R` up to time `t`, leaves the annulus through the inner circle: `|B_τ - w| = ε`. -/
theorem norm_exit_eq_of_hit {ω : Ω} {ε R : ℝ} (hcont : Continuous fun t : ℝ≥0 => B t ω)
    (h0 : B 0 ω ∈ annulus w ε R) {t : ℝ≥0} (ht : ‖B t ω - w‖ ≤ ε) (hR : ∀ s ≤ t, ‖B s ω - w‖ < R) :
    ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε := by
  have hout : B t ω ∉ annulus w ε R := fun h => (not_lt.2 ht) h.1
  have hle : openExitTime B (annulus w ε R) ω ≤ (t : ℝ≥0∞) := LatticeProb.openExitTime_le_of_not_mem hout
  have hfin : openExitTime B (annulus w ε R) ω ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hle
  have hs : (openExitTime B (annulus w ε R) ω).toNNReal ≤ t := by
    rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hfin]
    exact hle
  rcases frontier_annulus_subset w ε R
    (LatticeProb.openExitTime_mem_frontier (isOpen_annulus w ε R) hcont h0 hfin) with h | h
  · exact h
  · exact absurd h (hR _ hs).ne

/-- FILL (line 1497): for `w ≠ x` and `R > |x - w|`, the event that the Brownian motion from `x` leaves every
annulus `{ε < |y - w| < R}`, `0 < ε < |x - w|`, through the inner circle has probability zero: it is inside the
event for one `ε`, of probability `(log R - log |x - w|) / (log R - log ε)`, which tends to `0` as `ε → 0`. -/
theorem measure_forall_exit_inner (hB : IsBrownianSpace 2 x B P) (hw : w ≠ x) {R : ℝ} (hR : ‖x - w‖ < R) :
    P {ω | ∀ ε, 0 < ε → ε < ‖x - w‖ → ‖B (openExitTime B (annulus w ε R) ω).toNNReal ω - w‖ = ε} = 0 := by
  have hρ : 0 < ‖x - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hw.symm)
  have hlim : Tendsto (fun ε : ℝ =>
      ENNReal.ofReal ((Real.log R - Real.log ‖x - w‖) / (Real.log R - Real.log ε))) (𝓝[>] 0) (𝓝 0) := by
    have h0 := tendsto_atTop_add_const_left (𝓝[>] (0 : ℝ)) (Real.log R)
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
    have h1 : Tendsto (fun ε : ℝ => Real.log R - Real.log ε) (𝓝[>] 0) atTop :=
      h0.congr fun ε => (sub_eq_add_neg _ _).symm
    have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (h1.const_div_atTop (Real.log R - Real.log ‖x - w‖))
    rw [ENNReal.ofReal_zero] at h3
    exact h3
  refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  rw [← measure_exit_annulus_inner hB hε.1 hε.2 hR]
  exact measure_mono fun ω hω => hω ε hε.1 hε.2

/-- A GIVEN POINT IS NOT HIT (FILL for line 1497 of the chapter on continuous potential theory, pin 65beea4, "planar
Brownian motion almost surely never hits a given point"): the Brownian motion on `ℝ²` from `x` almost surely never
visits a point `w ≠ x`. A path that visits `w` at time `t` is bounded on `[0, t]`, so for some `n` it leaves every
annulus `{ε < |y - w| < |x - w| + n + 1}` through the inner circle (`norm_exit_eq_of_hit`), an event of probability
zero (`measure_forall_exit_inner`). -/
theorem ae_forall_ne (hB : IsBrownianSpace 2 x B P) (hw : w ≠ x) : ∀ᵐ ω ∂P, ∀ t, B t ω ≠ w := by
  have hall : ∀ᵐ ω ∂P, ∀ n : ℕ, ¬ ∀ ε, 0 < ε → ε < ‖x - w‖ →
      ‖B (openExitTime B (annulus w ε (‖x - w‖ + n + 1)) ω).toNNReal ω - w‖ = ε := by
    rw [ae_all_iff]
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact measure_eq_zero_iff_ae_notMem.1 (measure_forall_exit_inner hB hw (by linarith))
  filter_upwards [hB.start, hB.cont, hall] with ω hstart hcont hω t ht
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
    (f := fun s => B s ω - w) (hcont.sub continuous_const).continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hρ : 0 ≤ ‖x - w‖ := norm_nonneg _
  refine hω n fun ε hε hερ => norm_exit_eq_of_hit hcont ?_ (t := t) ?_ ?_
  · rw [hstart]
    exact ⟨hερ, by linarith⟩
  · rw [ht, sub_self, norm_zero]
    exact hε.le
  · intro s hs
    have hsC : ‖B s ω - w‖ ≤ C := hC s ⟨zero_le, hs⟩
    linarith

/-! ### Neighbourhood recurrence -/

/-- NEIGHBOURHOOD RECURRENCE, the disks (FILL for lines 1443-1444 of the chapter on continuous potential theory, pin
65beea4, "planar Brownian motion is neighborhood-recurrent"): the Brownian motion on `ℝ²` from `x` almost surely
enters the closed disk of radius `r > 0` about every point `w`. From `|x - w| > r`: a path that never enters the disk
leaves every annulus `{r < |y - w| < R}` through the outer circle, of probability
`(log |x - w| - log r) / (log R - log r)`, which tends to `0` as `R → ∞`. -/
theorem ae_exists_norm_sub_le (hB : IsBrownianSpace 2 x B P) (w : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ t, ‖B t ω - w‖ ≤ r := by
  by_cases hx : ‖x - w‖ ≤ r
  · filter_upwards [hB.start] with ω h
    exact ⟨0, by rwa [h]⟩
  · rw [not_le] at hx
    rw [ae_iff]
    have hlim : Tendsto (fun R : ℝ =>
        ENNReal.ofReal ((Real.log ‖x - w‖ - Real.log r) / (Real.log R - Real.log r))) atTop (𝓝 0) := by
      have h0 := tendsto_atTop_add_const_right atTop (-Real.log r) Real.tendsto_log_atTop
      have h1 : Tendsto (fun R : ℝ => Real.log R - Real.log r) atTop atTop :=
        h0.congr fun R => (sub_eq_add_neg _ _).symm
      have h3 := (ENNReal.continuous_ofReal.tendsto 0).comp
        (h1.const_div_atTop (Real.log ‖x - w‖ - Real.log r))
      rw [ENNReal.ofReal_zero] at h3
      exact h3
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_gt_atTop ‖x - w‖] with R hR
    rw [← measure_exit_annulus_outer hB hr hx hR]
    refine measure_mono_ae ?_
    filter_upwards [ae_exit_annulus hB hx hR] with ω hexit hω
    rcases hexit.2 with h | h
    · exact absurd ⟨_, h.le⟩ hω
    · exact h

/-- NEIGHBOURHOOD RECURRENCE, the circles (FILL for lines 1443-1444 of the chapter on continuous potential theory,
pin 65beea4, "it hits every circle almost surely, so the hitting times `τ_r` are almost surely finite"): the Brownian
motion on `ℝ²` from `x` almost surely visits the circle of radius `r > 0` about every point `w`. The path enters the
closed disk (`ae_exists_norm_sub_le`), it is outside the open disk at the exit time of the open disk, which is almost
surely finite, and `t ↦ |B_t - w|` is continuous. -/
theorem ae_exists_norm_sub_eq (hB : IsBrownianSpace 2 x B P) (w : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂P, ∃ t, ‖B t ω - w‖ = r := by
  filter_upwards [hB.cont, ae_exists_norm_sub_le hB w hr,
    LatticeProb.ae_openExitTime_ne_top (by norm_num) hB (isBounded_ball (x := w) (r := r))] with ω hcont hle hfin
  have hout := LatticeProb.openExitTime_not_mem isOpen_ball hcont hfin
  rw [mem_ball, dist_eq_norm, not_lt] at hout
  exact mem_range_of_exists_le_of_exists_ge (hcont.sub continuous_const).norm hle ⟨_, hout⟩

end Library

/-! ### The same facts for our planar Brownian motion -/

section Planar

variable {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-- FILL (line 1441, the identification of `ℂ` with `ℝ²` in the normalization of the library): `libPoint` multiplies
distances by `1/√2`. -/
theorem norm_libPoint_sub (a b : ℂ) : ‖libPoint a - libPoint b‖ = (Real.sqrt 2)⁻¹ * ‖a - b‖ := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  unfold libPoint
  rw [← smul_sub, ← map_sub, norm_smul, LinearIsometryEquiv.norm_map, Real.norm_eq_abs, abs_of_pos hpos]

/-- FILL (line 1441): `libPoint` is injective. -/
theorem libPoint_injective : Function.Injective libPoint := fun a b h => by
  rw [← libPointInv_libPoint a, ← libPointInv_libPoint b, h]

/-- A GIVEN POINT IS NOT HIT (FILL for line 1497 of the chapter on continuous potential theory, pin 65beea4, "planar
Brownian motion almost surely never hits a given point"): a planar Brownian motion from `z` almost surely never
visits a point `w ≠ z`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.ae_forall_ne (hZ : IsPlanarBrownian P Z z) {w : ℂ}
    (hw : w ≠ z) : ∀ᵐ ω ∂P, ∀ t, Z t ω ≠ w := by
  filter_upwards [Brownian.ae_forall_ne hZ.isBrownianSpace (w := libPoint w) fun h => hw (libPoint_injective h)]
    with ω hω t ht
  exact hω t (congrArg libPoint ht)

/-- NEIGHBOURHOOD RECURRENCE, the disks (FILL for lines 1443-1444 of the chapter on continuous potential theory, pin
65beea4, "planar Brownian motion is neighborhood-recurrent"): a planar Brownian motion almost surely enters the
closed disk of radius `r > 0` about every point `w`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.ae_exists_norm_sub_le (hZ : IsPlanarBrownian P Z z)
    (w : ℂ) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∃ t, ‖Z t ω - w‖ ≤ r := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  filter_upwards [Brownian.ae_exists_norm_sub_le hZ.isBrownianSpace (libPoint w) (mul_pos hpos hr)] with ω hω
  obtain ⟨t, ht⟩ := hω
  have h : ‖libProcess Z t ω - libPoint w‖ = (Real.sqrt 2)⁻¹ * ‖Z t ω - w‖ := norm_libPoint_sub _ _
  rw [h] at ht
  exact ⟨t, le_of_mul_le_mul_left ht hpos⟩

/-- NEIGHBOURHOOD RECURRENCE, the circles (FILL for lines 1443-1444 of the chapter on continuous potential theory,
pin 65beea4, "it hits every circle almost surely, so the hitting times `τ_r` are almost surely finite"): a planar
Brownian motion almost surely visits the circle of radius `r > 0` about every point `w`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.ae_exists_norm_sub_eq (hZ : IsPlanarBrownian P Z z)
    (w : ℂ) {r : ℝ} (hr : 0 < r) : ∀ᵐ ω ∂P, ∃ t, ‖Z t ω - w‖ = r := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  filter_upwards [Brownian.ae_exists_norm_sub_eq hZ.isBrownianSpace (libPoint w) (mul_pos hpos hr)] with ω hω
  obtain ⟨t, ht⟩ := hω
  have h : ‖libProcess Z t ω - libPoint w‖ = (Real.sqrt 2)⁻¹ * ‖Z t ω - w‖ := norm_libPoint_sub _ _
  rw [h] at ht
  exact ⟨t, mul_left_cancel₀ hpos.ne' ht⟩

/-- FILL (line 1441): the preimage under `libPoint` of the annulus `{ε/√2 < |y - libPoint w| < R/√2}` of `ℝ²` is the
annulus `{ε < |y - w| < R}` of `ℂ`. -/
theorem libPoint_preimage_annulus (w : ℂ) (ε R : ℝ) :
    libPoint ⁻¹' annulus (libPoint w) ((Real.sqrt 2)⁻¹ * ε) ((Real.sqrt 2)⁻¹ * R) =
      {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  ext y
  have h : ‖libPoint y - libPoint w‖ = (Real.sqrt 2)⁻¹ * ‖y - w‖ := norm_libPoint_sub y w
  simp only [mem_preimage, mem_annulus, mem_setOf_eq, h, mul_lt_mul_iff_right₀ hpos]

/-- ANNULUS EXIT for a planar Brownian motion `Z` from `z` (FILL, lines 1443-1444 and 1497): for
`0 < ε < |z - w| < R` and `τ` the exit time of the annulus `{ε < |y - w| < R}` of `ℂ`,
`P(|Z_τ - w| = ε) = (log R - log |z - w|) / (log R - log ε)`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.measure_exit_annulus_inner
    (hZ : IsPlanarBrownian P Z z) {w : ℂ} {ε R : ℝ} (hε : 0 < ε) (hεz : ε < ‖z - w‖) (hzR : ‖z - w‖ < R) :
    P {ω | ‖Z (openExitTime Z {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} ω).toNNReal ω - w‖ = ε} =
      ENNReal.ofReal ((Real.log R - Real.log ‖z - w‖) / (Real.log R - Real.log ε)) := by
  have hpos : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have hρ : 0 < ‖z - w‖ := hε.trans hεz
  have hRpos : 0 < R := hρ.trans hzR
  have hτ : ∀ ω, openExitTime (libProcess Z)
      (annulus (libPoint w) ((Real.sqrt 2)⁻¹ * ε) ((Real.sqrt 2)⁻¹ * R)) ω =
        openExitTime Z {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} ω := fun ω =>
    congrArg (fun S => openExitTime Z S ω) (libPoint_preimage_annulus w ε R)
  have key := Brownian.measure_exit_annulus_inner hZ.isBrownianSpace (w := libPoint w) (mul_pos hpos hε)
    (by rw [norm_libPoint_sub]; exact mul_lt_mul_of_pos_left hεz hpos)
    (by rw [norm_libPoint_sub]; exact mul_lt_mul_of_pos_left hzR hpos)
  have hset : {ω | ‖libProcess Z (openExitTime (libProcess Z)
      (annulus (libPoint w) ((Real.sqrt 2)⁻¹ * ε) ((Real.sqrt 2)⁻¹ * R)) ω).toNNReal ω - libPoint w‖ =
        (Real.sqrt 2)⁻¹ * ε} =
      {ω | ‖Z (openExitTime Z {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} ω).toNNReal ω - w‖ = ε} := by
    ext ω
    simp only [mem_setOf_eq]
    rw [hτ ω]
    have h : ‖libProcess Z (openExitTime Z {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} ω).toNNReal ω - libPoint w‖ =
        (Real.sqrt 2)⁻¹ * ‖Z (openExitTime Z {y : ℂ | ε < ‖y - w‖ ∧ ‖y - w‖ < R} ω).toNNReal ω - w‖ :=
      norm_libPoint_sub _ _
    rw [h]
    exact ⟨fun h' => mul_left_cancel₀ hpos.ne' h', fun h' => by rw [h']⟩
  rw [hset, norm_libPoint_sub, Real.log_mul hpos.ne' hRpos.ne', Real.log_mul hpos.ne' hρ.ne',
    Real.log_mul hpos.ne' hε.ne'] at key
  rw [key]
  congr 2 <;> ring

end Planar

end LaplacianGrowth.Continuum.Brownian
