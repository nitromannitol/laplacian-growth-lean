import LaplacianGrowth.Continuum.ExercisesBrownianHalfdiskSides
import LaplacianGrowth.Continuum.ExercisesBrownianHalfdiskCalc
import LaplacianGrowth.Continuum.Brownian.HittingProbability
import LaplacianGrowth.Continuum.Brownian.Invariance

/-!
# Exercise `x.halfdisk-exit`: the reflection (`chapter-solutions.tex`, lines 1378-1399, book pin `65beea4`)

"Let `a = x/s`. By reflection across the imaginary axis after the first visit to that axis, the required probability is
the difference between the probabilities of leaving `𝔹(0, s)` through its right and left half-circles" (lines 1379-1382).
With `τ_s`, `τ_{iℝ}` the hitting times of the circle and of the imaginary axis, `C = {τ_s < τ_{iℝ}}` (the required event),
`T = {τ_{iℝ} < τ_s}`, and `RL`, `LR` the events of leaving through the right and the left half circle
(`ExercisesBrownianHalfdiskSides`):

* FILL (the paths, from `x > 0`): `C ⊆ RL` (`right_of_lt_axis`: the path stays in `{Re > 0}` up to `τ_s`, intermediate
  value theorem), `RL ⊆ C ∪ T` and `LR ⊆ T` (`axis_lt_of_right`, `axis_lt_of_left`);
* the reflection: `P(T ∩ RL) = P(T ∩ LR)` (`measure_axis_right_eq`, in `ExercisesBrownianHalfdiskProb`): the strong Markov property at `τ_{iℝ}`
  (`Brownian.measure_inter_restart_hittingAfter`), and the law of the restarted path from a point `y` of the axis is
  invariant under `z ↦ -z̄`, which fixes `y` and exchanges the half circles (`brownianLaw_right_eq_left`);
* `halfdisk_prob` (in `ExercisesBrownianHalfdiskProb`): `P(C) = P(RL) - P(LR) = (4/π) arctan a` (the values `measure_right`, `measure_left` of
  `eq:disk-exit-law` and the integral of `ExercisesBrownianHalfdiskCalc`).
-/

open MeasureTheory Filter Topology Set Metric Complex Real
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownian

open LaplacianGrowth.Continuum

/-- The imaginary axis. -/
def imAxis : Set ℂ := {z | z.re = 0}

theorem isClosed_imAxis : IsClosed imAxis := isClosed_eq Complex.continuous_re continuous_const

/-- The reflection across the imaginary axis, `z ↦ -z̄`. -/
def refl (z : ℂ) : ℂ := -(starRingEnd ℂ) z

theorem continuous_refl : Continuous refl := Complex.continuous_conj.neg

theorem refl_re (z : ℂ) : (refl z).re = -z.re := by simp [refl]

theorem refl_add (a b : ℂ) : refl (a + b) = refl a + refl b := by simp [refl]; ring

theorem refl_of_mem_imAxis {y : ℂ} (hy : y.re = 0) : refl y = y := by
  apply Complex.ext <;> simp [refl, hy]

theorem refl_involutive : Function.Involutive refl := fun z => by simp [refl]

theorem refl_image_leftHalf (s : ℝ) : refl '' leftHalf s = rightHalf s := by
  have hn : ∀ z, ‖refl z‖ = ‖z‖ := fun z => by simp [refl]
  ext z
  simp only [mem_image, leftHalf, rightHalf, mem_inter_iff, mem_sphere_zero_iff_norm, mem_setOf_eq]
  constructor
  · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
    exact ⟨(hn u).trans h1, by rw [refl_re]; linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨refl z, ⟨(hn z).trans h1, by rw [refl_re]; linarith⟩, refl_involutive z⟩

theorem refl_image_rightHalf (s : ℝ) : refl '' rightHalf s = leftHalf s := by
  rw [← refl_image_leftHalf, ← image_comp, refl_involutive.comp_self, image_id]

/-- FILL (reflection invariance, as in `l.reflection`): the law of `-Z̄` for planar Brownian motion `Z` from `0` is that of
`Z` (`IsPlanarBrownian.conj`, `IsPlanarBrownian.rotate` with `c = -1`, uniqueness of the law). -/
theorem brownianLaw_map_refl :
    Brownian.brownianLaw.map (fun (u : ℝ≥0 → ℂ) t => refl (u t)) = Brownian.brownianLaw := by
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, -, hZ₀, hm₀, -⟩ := BrownianBridge.exists_isPlanarBrownian 0
  have h1 := hZ₀.conj.rotate (c := -1) (by simp)
  rw [map_zero, mul_zero] at h1
  have hm1 : ∀ t, Measurable fun ω => (-1 : ℂ) * (starRingEnd ℂ) (Z₀ t ω) := fun t =>
    (Complex.continuous_conj.measurable.comp (hm₀ t)).const_mul _
  have hrefl : Measurable fun (u : ℝ≥0 → ℂ) t => refl (u t) :=
    measurable_pi_lambda _ fun t => continuous_refl.measurable.comp (measurable_pi_apply t)
  rw [Brownian.brownianLaw_eq_map hZ₀ hm₀, Measure.map_map hrefl (measurable_pi_lambda _ fun t => hm₀ t)]
  have h2 := h1.map_path_eq hZ₀ hm1 hm₀
  convert h2 using 2
  funext ω t
  simp [refl]

/-- The law of the path from a point `y` of the imaginary axis gives the same probability to leaving through the right
and through the left half circle. -/
theorem brownianLaw_right_eq_left {y : ℂ} (hy : y.re = 0) (s : ℝ) :
    Brownian.brownianLaw {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}} =
      Brownian.brownianLaw {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}} := by
  have hA : MeasurableSet {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
      {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}} :=
    (Brownian.measurable_add_path y) (Brownian.measurableSet_pathHit_lt (rightHalf s) (leftHalf s))
  have hB : MeasurableSet {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
      {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}} :=
    (Brownian.measurable_add_path y) (Brownian.measurableSet_pathHit_lt (leftHalf s) (rightHalf s))
  have hrefl : Measurable fun (u : ℝ≥0 → ℂ) t => refl (u t) :=
    measurable_pi_lambda _ fun t => continuous_refl.measurable.comp (measurable_pi_apply t)
  conv_lhs => rw [← brownianLaw_map_refl, Measure.map_apply hrefl hA]
  refine measure_congr ?_
  have hA' := hrefl hA
  have hset : MeasurableSet {u : ℝ≥0 → ℂ | (u ∈ (fun (u : ℝ≥0 → ℂ) t => refl (u t)) ⁻¹'
      {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}}) ↔
      u ∈ {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}}} := by
    have e : {u : ℝ≥0 → ℂ | (u ∈ (fun (u : ℝ≥0 → ℂ) t => refl (u t)) ⁻¹'
      {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}}) ↔
      u ∈ {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}}} =
        (((fun (u : ℝ≥0 → ℂ) t => refl (u t)) ⁻¹' {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
          {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}}) ∩
          {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
            {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}}) ∪
        (((fun (u : ℝ≥0 → ℂ) t => refl (u t)) ⁻¹' {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
          {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}})ᶜ ∩
          {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
            {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}}ᶜ) := by
      ext u
      simp only [mem_setOf_eq, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    rw [e]
    exact (hA'.inter hB).union (hA'.compl.inter hB.compl)
  have hpt : ∀ u : ℝ≥0 → ℂ, Continuous u → u 0 = 0 → (u ∈ (fun (u : ℝ≥0 → ℂ) t => refl (u t)) ⁻¹'
      {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (rightHalf s) v < Brownian.pathHit (leftHalf s) v}} ↔
      u ∈ {u : ℝ≥0 → ℂ | (fun t => y + u t) ∈
        {v | Brownian.pathHit (leftHalf s) v < Brownian.pathHit (rightHalf s) v}}) := by
    intro u hu _
    have hv : Continuous fun t => y + u t := continuous_const.add hu
    have hpath : (fun t => y + refl (u t)) = fun t => refl (y + u t) := by
      funext t
      rw [refl_add, refl_of_mem_imAxis hy]
    have hR : Brownian.pathHit (rightHalf s) (fun t => refl (y + u t)) =
        Brownian.pathHit (leftHalf s) (fun t => y + u t) := by
      rw [← refl_image_leftHalf s]
      exact Brownian.pathHit_image continuous_refl refl_involutive.injective (isClosed_leftHalf s)
        (by rw [refl_image_leftHalf]; exact isClosed_rightHalf s) hv
    have hL : Brownian.pathHit (leftHalf s) (fun t => refl (y + u t)) =
        Brownian.pathHit (rightHalf s) (fun t => y + u t) := by
      rw [← refl_image_rightHalf s]
      exact Brownian.pathHit_image continuous_refl refl_involutive.injective (isClosed_rightHalf s)
        (by rw [refl_image_rightHalf]; exact isClosed_leftHalf s) hv
    simp only [mem_preimage, mem_setOf_eq]
    rw [hpath, hR, hL]
  filter_upwards [Brownian.ae_brownianLaw_of_continuous hset hpt] with u hu
  exact propext hu

/-! ### The paths -/

section Path

variable {w : ℝ≥0 → ℂ} {s : ℝ}

/-- FILL: a continuous path from the right half plane that reaches the circle before the imaginary axis is in the right
half plane at the circle (intermediate value theorem). -/
theorem re_pos_of_lt_axis (hw : Continuous w) (h0 : 0 < (w 0).re)
    (h : Brownian.pathHit (sphere 0 s) w < Brownian.pathHit imAxis w) :
    0 < (w (Brownian.pathHit (sphere 0 s) w).toNNReal).re := by
  have htop : Brownian.pathHit (sphere 0 s) w < ⊤ := lt_of_lt_of_le h le_top
  set τ := (Brownian.pathHit (sphere 0 s) w).toNNReal with hτ
  have hcoe : ((τ : ℝ≥0) : ℝ≥0∞) = Brownian.pathHit (sphere 0 s) w := ENNReal.coe_toNNReal htop.ne
  by_contra hre
  push Not at hre
  have hf : Continuous fun t => (w t).re := Complex.continuous_re.comp hw
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' (bot_le : (0 : ℝ≥0) ≤ τ) hf.continuousOn ⟨hre, h0.le⟩
  have h1 := Brownian.pathHit_le_of_mem isClosed_imAxis hw (show w t ∈ imAxis from hft)
  have h2 : (t : ℝ≥0∞) ≤ τ := by exact_mod_cast ht.2
  rw [hcoe] at h2
  exact lt_irrefl _ (lt_of_lt_of_le h (h1.trans h2))

/-- FILL (`C ⊆ RL`). -/
theorem right_of_lt_axis (hw : Continuous w) (h0 : 0 < (w 0).re)
    (h : Brownian.pathHit (sphere 0 s) w < Brownian.pathHit imAxis w) :
    Brownian.pathHit (rightHalf s) w < Brownian.pathHit (leftHalf s) w :=
  (pathHit_right_lt_iff hw (lt_of_lt_of_le h le_top)).2 (re_pos_of_lt_axis hw h0 h)

/-- FILL (`C ∩ LR = ∅`). -/
theorem not_left_of_lt_axis (hw : Continuous w) (h0 : 0 < (w 0).re)
    (h : Brownian.pathHit (sphere 0 s) w < Brownian.pathHit imAxis w) :
    ¬ Brownian.pathHit (leftHalf s) w < Brownian.pathHit (rightHalf s) w := fun hl => by
  have := (pathHit_left_lt_iff hw (lt_of_lt_of_le h le_top)).1 hl
  linarith [re_pos_of_lt_axis hw h0 h]

/-- A path that reaches the axis and the circle at the same time is on the axis at the circle. -/
theorem re_eq_zero_of_eq (hw : Continuous w) (htop : Brownian.pathHit (sphere 0 s) w < ⊤)
    (heq : Brownian.pathHit imAxis w = Brownian.pathHit (sphere 0 s) w) :
    (w (Brownian.pathHit (sphere 0 s) w).toNNReal).re = 0 := by
  have h := Brownian.pathHit_mem isClosed_imAxis hw (heq ▸ htop)
  rw [heq] at h
  exact h

/-- FILL (`RL ⊆ C ∪ T`). -/
theorem axis_lt_of_right (hw : Continuous w) (h : Brownian.pathHit (rightHalf s) w < Brownian.pathHit (leftHalf s) w)
    (hC : ¬ Brownian.pathHit (sphere 0 s) w < Brownian.pathHit imAxis w) :
    Brownian.pathHit imAxis w < Brownian.pathHit (sphere 0 s) w := by
  have htop : Brownian.pathHit (sphere 0 s) w < ⊤ :=
    lt_of_le_of_lt (Brownian.pathHit_anti (inter_subset_left : rightHalf s ⊆ sphere 0 s) w) (lt_of_lt_of_le h le_top)
  refine lt_of_le_of_ne (not_lt.1 hC) fun heq => ?_
  have h1 := (pathHit_right_lt_iff hw htop).1 h
  rw [re_eq_zero_of_eq hw htop heq] at h1
  exact lt_irrefl _ h1

/-- FILL (`LR ⊆ T`). -/
theorem axis_lt_of_left (hw : Continuous w) (h0 : 0 < (w 0).re)
    (h : Brownian.pathHit (leftHalf s) w < Brownian.pathHit (rightHalf s) w) :
    Brownian.pathHit imAxis w < Brownian.pathHit (sphere 0 s) w := by
  have htop : Brownian.pathHit (sphere 0 s) w < ⊤ :=
    lt_of_le_of_lt (Brownian.pathHit_anti (inter_subset_left : leftHalf s ⊆ sphere 0 s) w) (lt_of_lt_of_le h le_top)
  have hC : ¬ Brownian.pathHit (sphere 0 s) w < Brownian.pathHit imAxis w := fun hC =>
    not_left_of_lt_axis hw h0 hC h
  refine lt_of_le_of_ne (not_lt.1 hC) fun heq => ?_
  have h1 := (pathHit_left_lt_iff hw htop).1 h
  rw [re_eq_zero_of_eq hw htop heq] at h1
  exact lt_irrefl _ h1

end Path

end LaplacianGrowth.Continuum.ExercisesBrownian
