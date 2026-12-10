import LaplacianGrowth.Continuum.DiscontinuousExample

/-!
# The discontinuous superharmonic function, mean value inequality by monotone convergence
(`chapter-solutions.tex` lines 1212-1239, book pin `65beea4`)

Exercise `x.discontinuous-superharmonic` (line 2694): the function `u = min(1, v)`, `v(x) = ∑ m_n 𝒢(x - y_n)`, of
Example `E.discontinuous` (`chapter-continuous-potential-theory.tex` lines 1284-1303) is superharmonic on `ℝ^d`,
`d ≥ 2`. The steps of the printed solution up to "By Tonelli's theorem it follows that `v` is locally integrable"
(lines 1213-1226) are the library's (`DiscontinuousExample`: `summable_m`, `exists_lower_bound`,
`exists_integral_bound`, `integrable_shift`). This file carries lines 1226-1228, "by monotone convergence, applied to
these nonnegative functions, the mean value inequality for `v` follows from the one for each term", with the
interchange of the integral and the sum by monotone convergence for the nonnegative terms `m_n (𝒢(· - y_n) + C_D)`
(Mathlib's `lintegral_tsum`): `setAverage_seriesV_le_of_lintegral`. Then lines 1230-1239 as in the library
(`setAverage_exampleU_le_of_lintegral`, `isSuperharmonicOn_exampleU_of_lintegral`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesPotentials

open LaplacianGrowth.Continuum.DiscontinuousExample

variable {d : ℕ} {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-- Solution lines 1226-1228: "by monotone convergence, applied to these nonnegative functions, the mean value
inequality for `v` follows from the one for each term". For `𝔹(a, r) ⊂ D = 𝔹(0, ρ)` and `a ≠ y_n`, the terms
`g_n = m_n (𝒢(· - y_n) + C_D)` are nonnegative on `D`, and by monotone convergence (`lintegral_tsum`)
`∫_B ∑ g_n = ∑ ∫_B g_n ≤ ∑ |B| g_n(a)` (the mean value inequality of each term, `setIntegral_contGreen_sub_le`);
with `∑ g_n = v + C_D ∑ m_n` (`tsum_shift_eq`) this is `Avg_r v(a) ≤ v(a)`. The integrability of `v` on the ball is
line 1226 (`integrable_shift`). -/
theorem setAverage_seriesV_le_of_lintegral (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n)) {a : EucSpace d} {r ρ : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ ball 0 ρ) (ha : ∀ n, a ≠ y n) :
    IntegrableOn (seriesV d y m) (ball a r) ∧ ⨍ x in ball a r, seriesV d y m x ≤ seriesV d y m a := by
  have hsm : Summable m := summable_m hd hy0 hyt hm hs
  have hsum := summable_mul_contGreen_sub hyt hsm hm hs
  obtain ⟨C, -, hC⟩ := exists_lower_bound hd hyt ρ
  obtain ⟨hgD, hint, -⟩ := integrable_shift hd hyt hm hsm hsum hC
  have hle : volume.restrict (ball a r) ≤ volume.restrict (ball (0 : EucSpace d) ρ) :=
    Measure.restrict_mono hsub le_rfl
  have hfinB : volume (ball a r) ≠ ⊤ := measure_ball_lt_top.ne
  have hpos : 0 < volume.real (ball a r) := ENNReal.toReal_pos (Metric.measure_ball_pos volume a hr).ne' hfinB
  have hgB : ∀ n, Integrable (fun x => m n * (contGreen d (x - y n) + C)) (volume.restrict (ball a r)) :=
    fun n => (hgD n).mono_measure hle
  -- the terms are nonnegative on `D`, hence on `B`
  have hnn : ∀ n, ∀ x ∈ ball a r, 0 ≤ m n * (contGreen d (x - y n) + C) := fun n x hx =>
    mul_nonneg (hm n).le (by linarith [hC x (mem_ball_zero_iff.1 (hsub hx)).le n])
  have hsumC : ∀ x, Summable fun n => m n * (contGreen d (x - y n) + C) := fun x => by
    simpa only [mul_add] using (hsum x).add (hsm.mul_right C)
  have hintB : Integrable (fun x => ∑' n, m n * (contGreen d (x - y n) + C)) (volume.restrict (ball a r)) :=
    hint.mono_measure hle
  have hveq : ∀ x, ∑' n, m n * (contGreen d (x - y n) + C) = seriesV d y m x + (∑' n, m n) * C :=
    tsum_shift_eq hsm hsum C
  have hvB : IntegrableOn (seriesV d y m) (ball a r) := by
    refine (hintB.sub (integrableOn_const (C := (∑' n, m n) * C) hfinB)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.sub_apply]
    rw [hveq]
    ring
  -- the mean value inequality for each term
  have hterm : ∀ n, ∫ x in ball a r, m n * (contGreen d (x - y n) + C) ≤
      volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) := by
    intro n
    rw [integral_const_mul, integral_add (integrableOn_term hd n a r) (integrableOn_const hfinB), setIntegral_const,
      smul_eq_mul]
    calc m n * ((∫ x in ball a r, contGreen d (x - y n)) + volume.real (ball a r) * C)
        ≤ m n * (volume.real (ball a r) * contGreen d (a - y n) + volume.real (ball a r) * C) :=
          mul_le_mul_of_nonneg_left (add_le_add (setIntegral_contGreen_sub_le hd (ha n) hr) le_rfl) (hm n).le
      _ = volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) := by ring
  have haB : a ∈ ball a r := mem_ball_self hr
  have hsumA : Summable fun n => volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) :=
    (hsumC a).mul_left _
  -- monotone convergence: `∫_B ∑ g_n = ∑ ∫_B g_n` for the nonnegative `g_n`
  have hmct : ∫⁻ x in ball a r, ENNReal.ofReal (∑' n, m n * (contGreen d (x - y n) + C)) =
      ∑' n, ∫⁻ x in ball a r, ENNReal.ofReal (m n * (contGreen d (x - y n) + C)) := by
    rw [← lintegral_tsum fun n => (measurable_term_shift C n).ennreal_ofReal.aemeasurable]
    exact setLIntegral_congr_fun measurableSet_ball fun x hx =>
      ENNReal.ofReal_tsum_of_nonneg (fun n => hnn n x hx) (hsumC x)
  have hlin : ∫⁻ x in ball a r, ENNReal.ofReal (∑' n, m n * (contGreen d (x - y n) + C)) ≤
      ENNReal.ofReal (∑' n, volume.real (ball a r) * (m n * (contGreen d (a - y n) + C))) := by
    rw [hmct, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg measureReal_nonneg (hnn n a haB)) hsumA]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hgB n) (ae_restrict_of_forall_mem measurableSet_ball (hnn n))]
    exact ENNReal.ofReal_le_ofReal (hterm n)
  have h5 : ∫ x in ball a r, ∑' n, m n * (contGreen d (x - y n) + C) ≤
      ∑' n, volume.real (ball a r) * (m n * (contGreen d (a - y n) + C)) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball fun x hx =>
      tsum_nonneg fun n => hnn n x hx) hintB.1]
    exact ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun n => mul_nonneg measureReal_nonneg (hnn n a haB)) hlin
  rw [tsum_mul_left, hveq a] at h5
  have h6 : ∫ x in ball a r, ∑' n, m n * (contGreen d (x - y n) + C) =
      (∫ x in ball a r, seriesV d y m x) + volume.real (ball a r) * ((∑' n, m n) * C) := by
    simp_rw [hveq]
    rw [integral_add hvB (integrableOn_const hfinB), setIntegral_const, smul_eq_mul]
  rw [h6] at h5
  have h7 : ∫ x in ball a r, seriesV d y m x ≤ volume.real (ball a r) * seriesV d y m a := by linarith
  refine ⟨hvB, ?_⟩
  rw [setAverage_eq, smul_eq_mul, inv_mul_le_iff₀ hpos]
  exact h7

/-- Solution lines 1230-1237, "`Avg_r min(1, v)(x) ≤ min(1, Avg_r v(x)) ≤ min(1, v(x))`", with the mean value inequality
for `v` of `setAverage_seriesV_le_of_lintegral`: at a point `a = y_n`, `Avg_r u(a) ≤ 1 = u(a)` (`u ≤ 1`); otherwise
`Avg_r u(a) ≤ 1` and `Avg_r u(a) ≤ Avg_r v(a) ≤ v(a)` (`u ≤ v` off the countable set of the points `y_n`). -/
theorem setAverage_exampleU_le_of_lintegral (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n)) {a : EucSpace d} {r ρ : ℝ} (hr : 0 < r)
    (hsub : ball a r ⊆ ball 0 ρ) (hu : IntegrableOn (exampleU d y m) (ball a r)) :
    ⨍ x in ball a r, exampleU d y m x ≤ exampleU d y m a := by
  have h1 : ⨍ x in ball a r, exampleU d y m x ≤ 1 := setAverage_le_one hr hu exampleU_le_one
  by_cases hpole : ∃ n, a = y n
  · rw [exampleU_of_pole hpole]
    exact h1
  · rw [exampleU_of_not_pole hpole]
    refine le_min h1 ?_
    obtain ⟨hvint, hv⟩ := setAverage_seriesV_le_of_lintegral hd hy0 hyt hm hs hr hsub (fun n h => hpole ⟨n, h⟩)
    refine le_trans (setAverage_mono_ae hu hvint ?_) hv
    haveI := nontrivial_eucSpace (by omega : 1 ≤ d)
    have hnull : ∀ᵐ x ∂(volume : Measure (EucSpace d)), x ∉ range y := (countable_range y).ae_notMem volume
    filter_upwards [ae_restrict_of_ae (s := ball a r) hnull] with x hx
    rw [exampleU_of_not_pole (fun ⟨n, hn⟩ => hx ⟨n, hn.symm⟩)]
    exact min_le_right _ _

/-- Solution line 1239, "so `u = min(1, v)` is superharmonic" (Exercise `x.discontinuous-superharmonic`, the function
of Example `E.discontinuous`, `chapter-continuous-potential-theory.tex` lines 1284-1303). For `z ∈ ℝ^d`, `W = 𝔹(z, 1)`
inside `D = 𝔹(0, |z| + 1)`: `u` is measurable and `-C_D ∑ m_n ≤ u ≤ 1` on `W`, hence in `L¹(W)` (FILL, as in the
library), and the ball average inequality is `setAverage_exampleU_le_of_lintegral`. -/
theorem isSuperharmonicOn_exampleU_of_lintegral (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n)) :
    IsSuperharmonicOn (Set.univ : Set (EucSpace d)) (fun x => (exampleU d y m x : EReal)) := by
  have hsm := summable_m hd hy0 hyt hm hs
  have hsum := summable_mul_contGreen_sub hyt hsm hm hs
  have hu := measurable_exampleU (measurable_seriesV hsum)
  refine ⟨fun _ _ => EReal.coe_ne_bot _, fun z _ => ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_lower_bound hd hyt (‖z‖ + 1)
  have hW : ball z 1 ⊆ ball (0 : EucSpace d) (‖z‖ + 1) := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball_zero_iff]
    calc ‖x‖ = ‖(x - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - z‖ + ‖z‖ := norm_add_le _ _
      _ < ‖z‖ + 1 := by linarith
  have hS : 0 ≤ (∑' n, m n) * C := mul_nonneg (tsum_nonneg fun n => (hm n).le) hC0
  have hbound : ∀ x ∈ ball z 1, ‖exampleU d y m x‖ ≤ 1 + (∑' n, m n) * C := by
    intro x hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_le_exampleU hm hsm hsum hC0 hC (mem_ball_zero_iff.1 (hW hx)).le],
      by linarith [exampleU_le_one (d := d) (y := y) (m := m) x]⟩
  have hintW : IntegrableOn (exampleU d y m) (ball z 1) :=
    Measure.integrableOn_of_bounded measure_ball_lt_top.ne hu.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_ball hbound)
  refine ⟨ball z 1, ball_mem_nhds z one_pos,
    ⟨Eventually.of_forall fun x => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using hintW
  · intro a r hr hsub
    simp only [eBallAvg, EReal.toReal_coe]
    refine EReal.coe_le_coe_iff.2 ?_
    exact setAverage_exampleU_le_of_lintegral hd hy0 hyt hm hs hr (hsub.trans hW) (hintW.mono_set hsub)

end LaplacianGrowth.Continuum.ExercisesPotentials
