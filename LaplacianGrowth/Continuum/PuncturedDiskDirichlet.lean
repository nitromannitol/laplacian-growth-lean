import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The Dirichlet problem on the punctured disk has no solution with values `0` on the circle and `1` at the origin

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), the unlabelled remark of lines 442-444; all of its
sentences are on line 443: "on the punctured disk `𝔹(0, 1) ∖ {0}` in `ℝ²`, no solution takes the value `0` on the unit
circle and `1` at the origin."

Book-line map (sentences of line 443):
* "The function `ε log(1/|x|)` is harmonic on `ℝ² ∖ {0}` (near each point it is the real part of a branch of
  `-ε log z`)": `isMVHarmonicAt_eps_log_complex` (on `ℂ`, the branch `-ε (Log(z/z₀) + log|z₀|)` near `z₀`, and
  `Planar.isMVHarmonicOn_re`), `isMVHarmonicOn_eps_log` (FILL: the transfer from `ℂ` to `ℝ²`, `Planar.planarEquiv`);
* "If `0 < δ < 1` and `ε log(1/δ) ≥ max h`, then this function is at least `h` on both boundary circles of the annulus
  `{δ < |x| < 1}`, so by the minimum principle `h(x) ≤ ε log(1/|x|)` in the annulus": `le_eps_log_of_mem_annulus`
  (`minimumPrinciple_majorize`, `l.minimumprinciple` (b)), with the FILLs `isOpen_annulus`, `closure_annulus_subset`,
  `frontier_annulus_subset` (the boundary of the annulus is inside the two circles) and `continuousOn_eps_log`;
* "Letting `δ ↓ 0`": `le_eps_log`; "and then `ε ↓ 0` we obtain `h(x) ≤ 0` for all `x ≠ 0`": `nonpos_of_ne_zero`;
* "so `h(0) ≤ 0` by continuity": `value_at_zero_nonpos` (FILL: `zero_mem_closure_puncturedDisk`);
* "a contradiction": `not_exists_solution`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.PuncturedDiskDirichlet

/-! ### `ε log(1/|x|)` is harmonic on `ℝ² ∖ {0}` -/

/-- The remark on the punctured disk (`chapter-continuous-potential-theory.tex`, 65beea4 line 443): "The function
`ε log(1/|x|)` is harmonic on `ℝ² ∖ {0}` (near each point it is the real part of a branch of `-ε log z`)", on `ℂ`.
Near `z₀ ≠ 0`, in the disc `𝔹(z₀, |z₀|)`, the branch is `-ε (Log(z/z₀) + log|z₀|)` (`z/z₀` has positive real part
there), and the real part of a holomorphic function is harmonic (`Planar.isMVHarmonicOn_re`). -/
theorem isMVHarmonicAt_eps_log_complex (ε : ℝ) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    IsMVHarmonicAt (fun z : ℂ => ε * Real.log (1 / ‖z‖)) z₀ := by
  have hr : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
  have hslit : ∀ z ∈ ball z₀ ‖z₀‖, z / z₀ ∈ Complex.slitPlane := fun z hz => by
    have h1 : z / z₀ = 1 + (z - z₀) / z₀ := by
      rw [sub_div, div_self hz₀]
      ring
    rw [h1]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, div_lt_one hr]
    exact mem_ball_iff_norm.1 hz
  have hφ : DifferentiableOn ℂ
      (fun z : ℂ => ((-ε : ℝ) : ℂ) * (Complex.log (z / z₀) + (Real.log ‖z₀‖ : ℂ))) (ball z₀ ‖z₀‖) := fun z hz =>
    ((((differentiableAt_id.div_const z₀).clog (hslit z hz)).add_const _).const_mul _).differentiableWithinAt
  have hre := Planar.isMVHarmonicOn_re isOpen_ball hφ z₀ (mem_ball_self hr)
  refine Planar.isMVHarmonicAt_congr ?_ hre
  filter_upwards [ball_mem_nhds z₀ hr] with z hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    have := hslit 0 hz
    simp [Complex.mem_slitPlane_iff] at this
  show (((-ε : ℝ) : ℂ) * (Complex.log (z / z₀) + (Real.log ‖z₀‖ : ℂ))).re = ε * Real.log (1 / ‖z‖)
  rw [Complex.re_ofReal_mul, Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 hz0) hr.ne', sub_add_cancel, one_div, Real.log_inv]
  ring

/-- The remark on the punctured disk (65beea4 line 443): "The function `ε log(1/|x|)` is harmonic on `ℝ² ∖ {0}`".
FILL: `isMVHarmonicAt_eps_log_complex` carried from `ℂ` to `ℝ²` by the linear isometry `Planar.planarEquiv`
(`Planar.isMVHarmonicAt_comp_linearIsometryEquiv`). -/
theorem isMVHarmonicOn_eps_log (ε : ℝ) :
    IsMVHarmonicOn ({0}ᶜ : Set (EucSpace 2)) (fun x => ε * Real.log (1 / ‖x‖)) := by
  intro x hx
  have hx0 : Planar.planarEquiv.symm x ≠ 0 := fun h0 => hx (by simpa using h0)
  have h := Planar.isMVHarmonicAt_comp_linearIsometryEquiv Planar.planarEquiv.symm
    (isMVHarmonicAt_eps_log_complex ε hx0)
  simpa [Function.comp_def] using h

/-- FILL (the remark on the punctured disk, 65beea4 line 443, for the minimum principle): `ε log(1/|x|)` is
continuous on `ℝ² ∖ {0}`. -/
theorem continuousOn_eps_log (ε : ℝ) :
    ContinuousOn (fun x : EucSpace 2 => ε * Real.log (1 / ‖x‖)) ({0}ᶜ : Set (EucSpace 2)) :=
  continuousOn_const.mul (ContinuousOn.log
    (continuousOn_const.div continuous_norm.continuousOn fun _ hx => norm_ne_zero_iff.2 hx)
    fun _ hx => one_div_ne_zero (norm_ne_zero_iff.2 hx))

/-! ### The annulus `{δ < |x| < 1}` -/

/-- FILL (the remark on the punctured disk, 65beea4 line 443): the annulus `{δ < |x| < 1}` is open. -/
theorem isOpen_annulus (δ : ℝ) : IsOpen {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1} := by
  rw [Set.setOf_and]
  exact (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

/-- FILL (the remark on the punctured disk, 65beea4 line 443): the closure of the annulus `{δ < |x| < 1}` is inside
`{δ ≤ |x| ≤ 1}`. -/
theorem closure_annulus_subset (δ : ℝ) :
    closure {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1} ⊆ {x | δ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
  refine closure_minimal (fun x hx => ⟨hx.1.le, hx.2.le⟩) ?_
  rw [Set.setOf_and]
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- FILL (the remark on the punctured disk, 65beea4 line 443, "both boundary circles of the annulus"): the boundary
of the annulus `{δ < |x| < 1}` is inside the union of the circles `|x| = δ` and `|x| = 1`. -/
theorem frontier_annulus_subset (δ : ℝ) :
    frontier {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1} ⊆ {x | ‖x‖ = δ ∨ ‖x‖ = 1} := by
  intro x hx
  have h1 := closure_annulus_subset δ hx.1
  have h2 : ¬ (δ < ‖x‖ ∧ ‖x‖ < 1) := fun h => hx.2 (by rw [(isOpen_annulus δ).interior_eq]; exact h)
  by_cases h : δ < ‖x‖
  · exact Or.inr (le_antisymm h1.2 (not_lt.1 fun h' => h2 ⟨h, h'⟩))
  · exact Or.inl (le_antisymm (not_lt.1 h) h1.1)

/-- The remark on the punctured disk (65beea4 line 443): "If `0 < δ < 1` and `ε log(1/δ) ≥ max h`, then this function
is at least `h` on both boundary circles of the annulus `{δ < |x| < 1}`, so by the minimum principle
`h(x) ≤ ε log(1/|x|)` in the annulus" (`minimumPrinciple_majorize`, `l.minimumprinciple` (b), for the harmonic, hence
superharmonic, function `ε log(1/|x|)`). On the circle `|x| = 1` both functions vanish; on the circle `|x| = δ` the
function is `ε log(1/δ) ≥ max h`. Here `h` is continuous on the closure of the punctured disk, harmonic in the
punctured disk, and `0` on the unit circle. -/
theorem le_eps_log_of_mem_annulus {h : EucSpace 2 → ℝ}
    (hc : ContinuousOn h (closure (ball (0 : EucSpace 2) 1 \ {0})))
    (hh : IsMVHarmonicOn (ball (0 : EucSpace 2) 1 \ {0}) h) (h1 : ∀ x ∈ sphere (0 : EucSpace 2) 1, h x = 0)
    {ε δ : ℝ} (hδ : 0 < δ)
    (hmax : ∀ x ∈ closure (ball (0 : EucSpace 2) 1 \ {0}), h x ≤ ε * Real.log (1 / δ))
    {x : EucSpace 2} (hx1 : δ < ‖x‖) (hx2 : ‖x‖ < 1) : h x ≤ ε * Real.log (1 / ‖x‖) := by
  have hAS : {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1} ⊆ ball (0 : EucSpace 2) 1 \ {0} := fun y hy =>
    ⟨mem_ball_zero_iff.2 hy.2, fun h0 => by
      rw [mem_singleton_iff] at h0
      have := hy.1
      rw [h0, norm_zero] at this
      exact absurd this (not_lt.2 hδ.le)⟩
  have hne : ∀ y ∈ closure {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1}, y ∈ ({0}ᶜ : Set (EucSpace 2)) := fun y hy h0 => by
    have := (closure_annulus_subset δ hy).1
    rw [mem_singleton_iff] at h0
    rw [h0, norm_zero] at this
    exact absurd this (not_le.2 hδ)
  have hbdd : Bornology.IsBounded {x : EucSpace 2 | δ < ‖x‖ ∧ ‖x‖ < 1} :=
    Metric.isBounded_ball.subset fun y hy => mem_ball_zero_iff.2 hy.2
  have key : ((h x : ℝ) : EReal) ≤ ((ε * Real.log (1 / ‖x‖) : ℝ) : EReal) := by
    refine minimumPrinciple_majorize (d := 2) (by norm_num) hbdd (isOpen_annulus δ)
      (u := fun y => ((ε * Real.log (1 / ‖y‖) : ℝ) : EReal)) (fun _ _ => EReal.coe_ne_bot _)
      (continuous_coe_real_ereal.comp_continuousOn ((continuousOn_eps_log ε).mono hne)).lowerSemicontinuousOn
      (IsMVHarmonicOn.isSuperharmonicOn fun y hy => isMVHarmonicOn_eps_log ε y (hne y (subset_closure hy)))
      (fun y hy => hh y (hAS hy)) (hc.mono (closure_mono hAS)) (fun y hy => ?_) x (subset_closure ⟨hx1, hx2⟩)
    rw [EReal.coe_le_coe_iff]
    rcases frontier_annulus_subset δ hy with hyδ | hy1
    · rw [hyδ]
      exact hmax y (closure_mono hAS (frontier_subset_closure hy))
    · rw [hy1, div_one, Real.log_one, mul_zero, h1 y (mem_sphere_zero_iff_norm.2 hy1)]
  exact EReal.coe_le_coe_iff.1 key

/-! ### The two limits and the contradiction -/

/-- The remark on the punctured disk (65beea4 line 443, "Letting `δ ↓ 0`"): `h(x) ≤ ε log(1/|x|)` for every `x ≠ 0`
of the disk and every `ε > 0`. FILL: `max h` is a bound `K` of `h` on the compact closure of the punctured disk, and
`δ = min(|x|/2, e^{-K/ε})` has `δ < |x|` and `ε log(1/δ) ≥ K`, so `le_eps_log_of_mem_annulus` applies. -/
theorem le_eps_log {h : EucSpace 2 → ℝ} (hc : ContinuousOn h (closure (ball (0 : EucSpace 2) 1 \ {0})))
    (hh : IsMVHarmonicOn (ball (0 : EucSpace 2) 1 \ {0}) h) (h1 : ∀ x ∈ sphere (0 : EucSpace 2) 1, h x = 0)
    {ε : ℝ} (hε : 0 < ε) {x : EucSpace 2} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) : h x ≤ ε * Real.log (1 / ‖x‖) := by
  obtain ⟨K, hK⟩ := (Metric.isBounded_ball.subset sdiff_subset).isCompact_closure.bddAbove_image hc
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hδ0 : 0 < min (‖x‖ / 2) (Real.exp (-(K / ε))) := lt_min (by linarith) (Real.exp_pos _)
  have hδx : min (‖x‖ / 2) (Real.exp (-(K / ε))) < ‖x‖ := (min_le_left _ _).trans_lt (by linarith)
  have hlog : K ≤ ε * Real.log (1 / min (‖x‖ / 2) (Real.exp (-(K / ε)))) := by
    have h2 := Real.log_le_log hδ0 (min_le_right (‖x‖ / 2) (Real.exp (-(K / ε))))
    rw [Real.log_exp] at h2
    rw [one_div, Real.log_inv]
    have h3 : ε * (K / ε) ≤ ε * -Real.log (min (‖x‖ / 2) (Real.exp (-(K / ε)))) :=
      mul_le_mul_of_nonneg_left (by linarith) hε.le
    have h4 : ε * (K / ε) = K := by
      field_simp
    linarith
  exact le_eps_log_of_mem_annulus hc hh h1 hδ0 (fun y hy => (hK (mem_image_of_mem h hy)).trans hlog) hδx hx1

/-- The remark on the punctured disk (65beea4 line 443, "and then `ε ↓ 0` we obtain `h(x) ≤ 0` for all `x ≠ 0`"):
the bound `ε log(1/|x|)` of `le_eps_log` tends to `0` as `ε ↓ 0`. -/
theorem nonpos_of_ne_zero {h : EucSpace 2 → ℝ} (hc : ContinuousOn h (closure (ball (0 : EucSpace 2) 1 \ {0})))
    (hh : IsMVHarmonicOn (ball (0 : EucSpace 2) 1 \ {0}) h) (h1 : ∀ x ∈ sphere (0 : EucSpace 2) 1, h x = 0)
    {x : EucSpace 2} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) : h x ≤ 0 := by
  have ht : Tendsto (fun ε : ℝ => ε * Real.log (1 / ‖x‖)) (𝓝 0) (𝓝 (0 * Real.log (1 / ‖x‖))) :=
    tendsto_id.mul_const _
  rw [zero_mul] at ht
  have ht' : Tendsto (fun ε : ℝ => ε * Real.log (1 / ‖x‖)) (𝓝[>] 0) (𝓝 0) := ht.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht'
    (eventually_mem_nhdsWithin.mono fun ε hε => le_eps_log hc hh h1 (mem_Ioi.1 hε) hx0 hx1)

/-- FILL (the remark on the punctured disk, 65beea4 line 443, "by continuity"): the origin is in the closure of the
punctured disk. -/
theorem zero_mem_closure_puncturedDisk : (0 : EucSpace 2) ∈ closure (ball (0 : EucSpace 2) 1 \ {0}) := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hr : 0 < min ε 1 / 2 := half_pos (lt_min hε one_pos)
  have hn : ‖Planar.planarEquiv ((min ε 1 / 2 : ℝ) : ℂ)‖ = min ε 1 / 2 := by
    rw [LinearIsometryEquiv.norm_map, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hle1 := min_le_right ε 1
  have hle2 := min_le_left ε 1
  refine ⟨Planar.planarEquiv ((min ε 1 / 2 : ℝ) : ℂ), ⟨mem_ball_zero_iff.2 ?_, fun h0 => ?_⟩, ?_⟩
  · rw [hn]
    linarith
  · rw [mem_singleton_iff] at h0
    rw [h0, norm_zero] at hn
    linarith
  · rw [dist_zero_left, hn]
    linarith

/-- The remark on the punctured disk (65beea4 line 443, "so `h(0) ≤ 0` by continuity"): `h ≤ 0` on the punctured disk
(`nonpos_of_ne_zero`), `h` is continuous on its closure, and the origin is in this closure. -/
theorem value_at_zero_nonpos {h : EucSpace 2 → ℝ} (hc : ContinuousOn h (closure (ball (0 : EucSpace 2) 1 \ {0})))
    (hh : IsMVHarmonicOn (ball (0 : EucSpace 2) 1 \ {0}) h) (h1 : ∀ x ∈ sphere (0 : EucSpace 2) 1, h x = 0) :
    h 0 ≤ 0 := by
  have hmem := zero_mem_closure_puncturedDisk
  haveI : (𝓝[ball (0 : EucSpace 2) 1 \ {0}] (0 : EucSpace 2)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hmem
  have ht : Tendsto h (𝓝[ball (0 : EucSpace 2) 1 \ {0}] 0) (𝓝 (h 0)) := (hc 0 hmem).mono subset_closure
  exact le_of_tendsto ht
    (eventually_mem_nhdsWithin.mono fun x hx => nonpos_of_ne_zero hc hh h1 hx.2 (mem_ball_zero_iff.1 hx.1))

/-- The remark on the punctured disk (`chapter-continuous-potential-theory.tex`, 65beea4 line 443): "on the punctured
disk `𝔹(0, 1) ∖ {0}` in `ℝ²`, no solution takes the value `0` on the unit circle and `1` at the origin." Such an `h`
would have `h(0) ≤ 0` (`value_at_zero_nonpos`), "a contradiction". -/
theorem not_exists_solution :
    ¬ ∃ h : EucSpace 2 → ℝ, ContinuousOn h (closure (Metric.ball (0 : EucSpace 2) 1 \ {0})) ∧
      IsMVHarmonicOn (Metric.ball (0 : EucSpace 2) 1 \ {0}) h ∧
      (∀ x ∈ Metric.sphere (0 : EucSpace 2) 1, h x = 0) ∧ h 0 = 1 := by
  rintro ⟨h, hc, hh, h1, h0⟩
  have := value_at_zero_nonpos hc hh h1
  linarith

end LaplacianGrowth.Continuum.PuncturedDiskDirichlet
