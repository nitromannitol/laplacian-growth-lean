import LaplacianGrowth.MultipleSources.DomainContinuityL1Areas

/-!
# Continuity of the two-source shape and of its potential in the source position

`l.ms-domain-continuity` (i) (`chapter-multiple-sources.tex`, book pin `65beea4`, statement lines 330-346, item (i)
lines 333-336, proof of (i) lines 374-394): if `q_n → q`, then for every `η > 0` and all large `n`,
`Ω(q)_η ⊂ Ω(q_n) ⊂ Ω(q)^η`, and `U_{q_n} → U_q` uniformly on compact sets disjoint from `{0, q}`
(`domain_continuity_i`, the first conjunct of `Statement.l_ms_domain_continuity`).

## Book-line map (proof of (i))

* lines 374-376, "for ovals, the inclusions follow from uniform convergence of the polar radii, also at tangency":
  `polarRadius`, `abs_polarRadius_sub_le`, `mem_oval_polar`, `oval_inner_outer_of_le`;
* line 377, "for two disks they follow from convergence of the centers": `add_norm_sub_le_of_ball_subset`,
  `disk_inner_outer`; both cases: `eventually_oval_inner_outer`;
* lines 378-379, "translations and rotations preserve these conclusions", and the case `q = 0`:
  `limitShape_eq_image`, `exists_translation_rotation`, `eventually_inclusions`;
* lines 380-386, polar integration `|𝒪_a Δ 𝒪_b| = 4|a² - b²|`: `integral_abs_cos_two_mul`, `volume_symmDiff_oval`;
* lines 387-388, annuli for disks: `volume_symmDiff_ball_le`, `volume_symmDiff_oval_le_of_ge`; both cases:
  `tendsto_volume_symmDiff_oval`;
* lines 389-390, continuity of translations and rotations in `L¹`: `tendsto_volume_symmDiff_limitShape`;
* lines 391-394, the split at `|z - y| = t`, the near part and the far part: `integral_abs_cGreen_ball_le`,
  `abs_cPotential_indicator_sub_le`; the source terms (line 394): `tendstoUniformlyOn_cGreen_sub`; together:
  `tendstoUniformlyOn_potentialU`.

Steps the book omits are marked FILL in the docstrings.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal symmDiff

namespace LaplacianGrowth.MultipleSources.DomainContinuityL1
open LaplacianGrowth LaplacianGrowth.MultipleSources

/-! ### Rotations and translations (book lines 378-379 and 389-390) -/

/-- The image of a set under `z ↦ u z + c` (`u ≠ 0`) is its preimage under the inverse map. -/
theorem image_affine_eq_preimage {u : ℂ} (hu : u ≠ 0) (c : ℂ) (S : Set ℂ) :
    (fun z => u * z + c) '' S = (fun z => u⁻¹ * (z - c)) ⁻¹' S := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [hu] using hw
  · intro hz
    refine ⟨u⁻¹ * (z - c), hz, ?_⟩
    show u * (u⁻¹ * (z - c)) + c = z
    rw [mul_inv_cancel_left₀ hu, sub_add_cancel]

/-- A rotation followed by a translation, `z ↦ u z + c` with `|u| = 1`, preserves area. -/
theorem measurePreserving_affine {u : ℂ} (hu : ‖u‖ = 1) (c : ℂ) :
    MeasurePreserving (fun z => u * z + c) volume volume := by
  let v : Circle := ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
  have h := (measurePreserving_add_right volume c).comp (rotation v).measurePreserving
  have e : (fun z => u * z + c) = (fun x => x + c) ∘ (rotation v) := by
    funext z
    simp only [Function.comp_apply, rotation_apply]
    rfl
  rw [e]
  exact h

/-- The image of a measurable set under `z ↦ u z + c` (`u ≠ 0`) is measurable. -/
theorem measurableSet_image_affine {u : ℂ} (hu : u ≠ 0) (c : ℂ) {S : Set ℂ} (hS : MeasurableSet S) :
    MeasurableSet ((fun z => u * z + c) '' S) := by
  rw [image_affine_eq_preimage hu]
  exact (measurable_const.mul (measurable_id.sub measurable_const)) hS

/-- Rotations and translations preserve area: `|u S + c| = |S|` for `|u| = 1`. -/
theorem volume_image_affine {u : ℂ} (hu : ‖u‖ = 1) (c : ℂ) {S : Set ℂ} (hS : MeasurableSet S) :
    volume ((fun z => u * z + c) '' S) = volume S := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  rw [image_affine_eq_preimage hu0]
  have hmp : MeasurePreserving (fun z => u⁻¹ * (z - c)) volume volume := by
    have := measurePreserving_affine (u := u⁻¹) (by rw [norm_inv, hu, inv_one]) (-(u⁻¹ * c))
    convert this using 1
    funext z
    ring
  exact hmp.measure_preimage hS.nullMeasurableSet

/-- Every `q` is `|q| u` for a unit `u`. -/
theorem exists_unit (q : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ q = ‖q‖ * u :=
  ⟨Complex.exp (Complex.arg q * Complex.I), Complex.norm_exp_ofReal_mul_I _, (Complex.norm_mul_exp_arg_mul_I q).symm⟩

/-- `Ω(q) = q/2 + u 𝒪_{|q|/2}` for every unit `u` with `q = |q| u` (book lines 43-45). For `q ≠ 0`, `u = q/|q|`; for
`q = 0` every rotation `u` works, since `Ω(0) = 𝒪_0` is the disk `𝔹(0, √2 r₀)` (`oval_zero`; book line 379, "for every
rotation"). -/
theorem limitShape_eq_image {q u : ℂ} (hu : ‖u‖ = 1) (hq : q = ‖q‖ * u) :
    limitShape q = (fun z => u * z + q / 2) '' oval (‖q‖ / 2) := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  by_cases h0 : q = 0
  · subst h0
    rw [limitShape_zero, image_affine_eq_preimage hu0]
    simp only [norm_zero, zero_div, sub_zero]
    rw [oval_zero]
    ext z
    simp [hu]
  · rw [limitShape, if_neg h0]
    have hn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
    have hu' : q / (‖q‖ : ℂ) = u := by
      rw [div_eq_iff hn, mul_comm]
      exact hq
    rw [hu']
    congr 1
    funext z
    ring

/-- `𝒪_b ⊂ 𝔹(0, b + 2 r₀)` for `b ≥ 0`. -/
theorem oval_subset_ball {b : ℝ} (hb : 0 ≤ b) : oval b ⊆ ball 0 (b + 2 * r₀) := by
  have hr0 := r₀_pos
  intro z hz
  rw [mem_ball_zero_iff]
  by_cases h : b < r₀
  · by_cases hz0 : z = 0
    · rw [hz0, norm_zero]
      positivity
    · have hz' := (mem_oval_polar h.le (norm_pos_iff.2 hz0) (Complex.arg z)).1
        (by rwa [polarCoord_symm_norm_arg])
      refine hz'.trans_le ?_
      have hc := Real.cos_le_one (2 * Complex.arg z)
      calc polarRadius b (Complex.arg z) ≤ Real.sqrt ((b + 2 * r₀) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_le_mul_of_nonneg_left hc (sq_nonneg b)])
        _ = b + 2 * r₀ := Real.sqrt_sq (by positivity)
  · rw [oval_of_le (not_lt.1 h)] at hz
    have hb' : ∀ c : ℂ, ‖c‖ = b → z ∈ ball c r₀ → ‖z‖ < b + 2 * r₀ := by
      intro c hc hzc
      rw [mem_ball, dist_eq_norm] at hzc
      calc ‖z‖ = ‖(z - c) + c‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ < b + 2 * r₀ := by linarith
    rcases hz with hz | hz
    · exact hb' _ (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hb]) hz
    · exact hb' _ (by rw [Complex.norm_real, Real.norm_of_nonneg hb]) hz

/-- `Ω(q) ⊂ 𝔹(0, |q| + 2 r₀)`. -/
theorem limitShape_subset_ball (q : ℂ) : limitShape q ⊆ ball 0 (‖q‖ + 2 * r₀) := by
  obtain ⟨u, hu, hq⟩ := exists_unit q
  rw [limitShape_eq_image hu hq]
  rintro _ ⟨w, hw, rfl⟩
  have hw' := mem_ball_zero_iff.1 (oval_subset_ball (by positivity) hw)
  rw [mem_ball_zero_iff]
  have h2 : ‖q / 2‖ = ‖q‖ / 2 := by
    rw [norm_div]
    norm_num
  calc ‖u * w + q / 2‖ ≤ ‖u * w‖ + ‖q / 2‖ := norm_add_le _ _
    _ = ‖w‖ + ‖q‖ / 2 := by rw [norm_mul, hu, one_mul, h2]
    _ < ‖q‖ + 2 * r₀ := by linarith

/-- `Ω(q)` is a measurable set. -/
theorem measurableSet_limitShape (q : ℂ) : MeasurableSet (limitShape q) := by
  obtain ⟨u, hu, hq⟩ := exists_unit q
  rw [limitShape_eq_image hu hq]
  exact measurableSet_image_affine (by rintro rfl; simp at hu) _ (MultipleSources.DomainContinuity.measurableSet_oval _)

/-- "Translations and rotations preserve these conclusions" (book lines 378-379): for `q_n → q` write, for every `n`,
`Ω(q) = q/2 + v_n 𝒪_{|q|/2}` and `Ω(q_n) = q/2 + v_n (α_n 𝒪_{|q_n|/2} + β_n)` with units `v_n`, `α_n`, where
`α_n → 1` and `β_n → 0`. For `q ≠ 0` the rotation is `v_n = q/|q|` and `α_n = (q/|q|)⁻¹ (q_n/|q_n|)`; for `q = 0` the
rotation `v_n` of `𝒪_0` is the one of `Ω(q_n)` and `α_n = 1` ("at `q = 0` ... for every rotation", line 379). -/
theorem exists_translation_rotation {q : ℂ} {qn : ℕ → ℂ} (h : Tendsto qn atTop (𝓝 q)) :
    ∃ v α β : ℕ → ℂ, (∀ n, ‖v n‖ = 1) ∧ (∀ n, ‖α n‖ = 1) ∧ Tendsto α atTop (𝓝 1) ∧ Tendsto β atTop (𝓝 0) ∧
      (∀ n, limitShape q = (fun z => v n * z + q / 2) '' oval (‖q‖ / 2)) ∧
      ∀ n, limitShape (qn n) =
        (fun z => v n * z + q / 2) '' ((fun w => α n * w + β n) '' oval (‖qn n‖ / 2)) := by
  obtain ⟨u, hu_def⟩ : ∃ u : ℕ → ℂ, u = fun n => if qn n = 0 then 1 else qn n / (‖qn n‖ : ℂ) := ⟨_, rfl⟩
  have hu : ∀ n, ‖u n‖ = 1 := by
    intro n
    rw [hu_def]
    dsimp only
    split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  have hqu : ∀ n, qn n = ‖qn n‖ * u n := by
    intro n
    rw [hu_def]
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have : (‖qn n‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      field_simp
  obtain ⟨v, hv_def⟩ : ∃ v : ℕ → ℂ, v = fun n => if q = 0 then u n else q / (‖q‖ : ℂ) := ⟨_, rfl⟩
  have hv : ∀ n, ‖v n‖ = 1 := by
    intro n
    rw [hv_def]
    dsimp only
    split_ifs with h0
    · exact hu n
    · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
  have hqv : ∀ n, q = ‖q‖ * v n := by
    intro n
    rw [hv_def]
    dsimp only
    split_ifs with h0
    · simp [h0]
    · have : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      field_simp
  have hv0 : ∀ n, v n ≠ 0 := fun n h0 => by simpa [h0] using hv n
  have hu0 : ∀ n, u n ≠ 0 := fun n h0 => by simpa [h0] using hu n
  refine ⟨v, fun n => (v n)⁻¹ * u n, fun n => (v n)⁻¹ * ((qn n - q) / 2), hv, fun n => ?_, ?_, ?_,
    fun n => limitShape_eq_image (hv n) (hqv n), fun n => ?_⟩
  · rw [norm_mul, norm_inv, hv, hu, inv_one, one_mul]
  · by_cases hq : q = 0
    · have : (fun n => (v n)⁻¹ * u n) = fun _ => 1 := by
        funext n
        have hvu : v n = u n := by rw [hv_def]; simp only [if_pos hq]
        rw [hvu, inv_mul_cancel₀ (hu0 n)]
      rw [this]
      exact tendsto_const_nhds
    · have hqn : (‖q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hq
      have hev : ∀ᶠ n in atTop, qn n ≠ 0 := h.eventually_ne hq
      have hlim : Tendsto (fun n => qn n / (‖qn n‖ : ℂ)) atTop (𝓝 (q / (‖q‖ : ℂ))) :=
        h.div ((Complex.continuous_ofReal.tendsto _).comp h.norm) hqn
      have hlim' : Tendsto u atTop (𝓝 (q / (‖q‖ : ℂ))) := by
        refine hlim.congr' ?_
        filter_upwards [hev] with n hn
        rw [hu_def]
        simp only [if_neg hn]
      have hne : q / (‖q‖ : ℂ) ≠ 0 := div_ne_zero hq hqn
      have h1 := (tendsto_const_nhds (x := (q / (‖q‖ : ℂ))⁻¹)).mul hlim'
      rw [inv_mul_cancel₀ hne] at h1
      refine h1.congr fun n => ?_
      have hvq : v n = q / (‖q‖ : ℂ) := by rw [hv_def]; simp only [if_neg hq]
      rw [hvq]
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have e : (fun n => ‖(v n)⁻¹ * ((qn n - q) / 2)‖) = fun n => ‖qn n - q‖ / 2 := by
      funext n
      rw [norm_mul, norm_inv, hv, inv_one, one_mul, norm_div]
      norm_num
    rw [e]
    have h1 := ((h.sub_const q).norm).div_const 2
    rwa [sub_self, norm_zero, zero_div] at h1
  · rw [limitShape_eq_image (hu n) (hqu n), Set.image_image]
    congr 1
    funext w
    field_simp [hv0 n]
    ring

/-- A point of `Ω_η` has its disk `𝔹(z, η)` inside `Ω` (book line 49). -/
theorem ball_subset_of_mem_innerNbhd {Ω : Set ℂ} {η : ℝ} {z : ℂ} (hz : z ∈ innerNbhd Ω η) : ball z η ⊆ Ω := by
  intro w hw
  by_contra hwΩ
  have h1 : Metric.infEDist z Ωᶜ ≤ edist z w := Metric.infEDist_le_edist_of_mem hwΩ
  have h2 : edist z w < ENNReal.ofReal η := by
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg, dist_comm]
    exact hw
  exact absurd hz.2 (not_lt.2 (h1.trans h2.le))

/-- `l.ms-domain-continuity` (i), the inclusions (book lines 374-379): if `q_n → q`, then for every `η > 0` and all
large `n`, `Ω(q)_η ⊂ Ω(q_n) ⊂ Ω(q)^η`. The inclusions for the shapes `𝒪_{|q_n|/2}` and `𝒪_{|q|/2}`
(`eventually_oval_inner_outer`, with `η/2`) are carried to `Ω(q_n)` and `Ω(q)` by the rotations and translations of
`exists_translation_rotation`, which move points of a fixed bounded set by less than `η/2` for large `n`. -/
theorem eventually_inclusions {q : ℂ} {qn : ℕ → ℂ} (h : Tendsto qn atTop (𝓝 q)) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, innerNbhd (limitShape q) η ⊆ limitShape (qn n) ∧
      limitShape (qn n) ⊆ outerNbhd (limitShape q) η := by
  obtain ⟨v, α, β, hv, hα1, hα, hβ, hΩ, hΩn⟩ := exists_translation_rotation h
  have hr0 := r₀_pos
  have ha : 0 ≤ ‖q‖ / 2 := by positivity
  have han : Tendsto (fun n => ‖qn n‖ / 2) atTop (𝓝 (‖q‖ / 2)) := h.norm.div_const 2
  set R := ‖q‖ / 2 + 1 + 2 * r₀ with hR
  have hclose := han.eventually (eventually_oval_inner_outer ha (half_pos hη))
  have hbd : ∀ᶠ n in atTop, ‖qn n‖ / 2 ≤ ‖q‖ / 2 + 1 := han.eventually (eventually_le_nhds (by linarith))
  have hpert : ∀ᶠ n in atTop, ‖α n - 1‖ * R + ‖β n‖ < η / 2 := by
    have h1 : Tendsto (fun n => ‖α n - 1‖ * R + ‖β n‖) atTop (𝓝 (‖(1 : ℂ) - 1‖ * R + ‖(0 : ℂ)‖)) :=
      (((hα.sub_const 1).norm).mul_const R).add hβ.norm
    rw [sub_self, norm_zero, zero_mul, zero_add] at h1
    exact h1.eventually (eventually_lt_nhds (half_pos hη))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hclose.and (hbd.and hpert))
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hc, hb, hp⟩ := hN n hn
  obtain ⟨hIn, hOut⟩ := hc (by positivity)
  have hv0 : v n ≠ 0 := fun h0 => by simpa [h0] using hv n
  have hα0 : α n ≠ 0 := fun h0 => by simpa [h0] using hα1 n
  have hψ : ∀ w : ℂ, ‖w‖ < R → dist (α n * w + β n) w < η / 2 := by
    intro w hw
    have e : α n * w + β n - w = (α n - 1) * w + β n := by ring
    rw [dist_eq_norm, e]
    calc ‖(α n - 1) * w + β n‖ ≤ ‖(α n - 1) * w‖ + ‖β n‖ := norm_add_le _ _
      _ = ‖α n - 1‖ * ‖w‖ + ‖β n‖ := by rw [norm_mul]
      _ ≤ ‖α n - 1‖ * R + ‖β n‖ := by gcongr
      _ < η / 2 := hp
  have hψinv : ∀ y : ℂ, ‖y‖ < R → dist ((α n)⁻¹ * (y - β n)) y < η / 2 := by
    intro y hy
    have e : (α n)⁻¹ * (y - β n) - y = (α n)⁻¹ * ((1 - α n) * y - β n) := by
      linear_combination y * inv_mul_cancel₀ hα0
    rw [dist_eq_norm, e, norm_mul, norm_inv, hα1, inv_one, one_mul]
    calc ‖(1 - α n) * y - β n‖ ≤ ‖(1 - α n) * y‖ + ‖β n‖ := norm_sub_le _ _
      _ = ‖α n - 1‖ * ‖y‖ + ‖β n‖ := by rw [norm_mul, norm_sub_rev]
      _ ≤ ‖α n - 1‖ * R + ‖β n‖ := by gcongr
      _ < η / 2 := hp
  have hT : ∀ x y : ℂ, dist (v n * x + q / 2) (v n * y + q / 2) = dist x y := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul, hv, one_mul]
  have hOa : ∀ y ∈ oval (‖q‖ / 2), ‖y‖ < R := fun y hy => by
    have := mem_ball_zero_iff.1 (oval_subset_ball ha hy)
    linarith
  have hOn : ∀ w ∈ oval (‖qn n‖ / 2), ‖w‖ < R := fun w hw => by
    have := mem_ball_zero_iff.1 (oval_subset_ball (by positivity) hw)
    linarith
  constructor
  · intro z hz
    have hball := ball_subset_of_mem_innerNbhd hz
    rw [hΩ n] at hball
    rw [hΩn n]
    obtain ⟨y, hy, hyz⟩ := hball (mem_ball_self hη)
    simp only at hyz
    subst hyz
    have hyball : ball y η ⊆ oval (‖q‖ / 2) := by
      intro w hw
      obtain ⟨w', hw', hww'⟩ := hball (by rw [mem_ball, hT]; exact hw)
      simp only at hww'
      have : w' = w := mul_left_cancel₀ hv0 (add_right_cancel hww')
      rw [← this]
      exact hw'
    have hw₀ball : ball ((α n)⁻¹ * (y - β n)) (η / 2) ⊆ oval (‖q‖ / 2) := by
      intro x hx
      apply hyball
      rw [mem_ball] at hx ⊢
      linarith [dist_triangle x ((α n)⁻¹ * (y - β n)) y, hψinv y (hOa y hy)]
    have hw₀ := hIn _ hw₀ball
    refine ⟨α n * ((α n)⁻¹ * (y - β n)) + β n, ⟨_, hw₀, rfl⟩, ?_⟩
    simp only [mul_inv_cancel_left₀ hα0, sub_add_cancel]
  · intro z hz
    rw [hΩn n] at hz
    obtain ⟨y', ⟨w, hw, rfl⟩, rfl⟩ := hz
    obtain ⟨y, hy, hwy⟩ := hOut w hw
    rw [mem_outerNbhd_iff, hΩ n]
    refine ⟨v n * y + q / 2, ⟨y, hy, rfl⟩, ?_⟩
    show dist (v n * (α n * w + β n) + q / 2) (v n * y + q / 2) < η
    rw [hT]
    calc dist (α n * w + β n) y ≤ dist (α n * w + β n) w + dist w y := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add (hψ w (hOn w hw)) hwy
      _ = η := add_halves η

/-- Book lines 389-390, "Continuity of translations and rotations in `L¹` now gives `|Ω(q_n) Δ Ω(q)| → 0`". With the
translations and rotations of `exists_translation_rotation`, `|Ω(q_n) Δ Ω(q)| = |ψ_n 𝒪_{a_n} Δ 𝒪_a| ≤ |𝒪_{a_n} Δ 𝒪_a| + |ψ_n 𝒪_a Δ 𝒪_a|`
(`a_n = |q_n|/2`, `a = |q|/2`, `ψ_n(w) = α_n w + β_n`). The first term tends to `0` by `tendsto_volume_symmDiff_oval`;
the second is the `L¹` distance between `1_{𝒪_a}` and its composition with `ψ_n⁻¹ → id`, which tends to `0` by
Mathlib's continuity of compositions with measure preserving maps in `L¹`, for indicators
(`tendsto_measure_symmDiff_preimage_nhds_zero`). -/
theorem tendsto_volume_symmDiff_limitShape {q : ℂ} {qn : ℕ → ℂ} (h : Tendsto qn atTop (𝓝 q)) :
    Tendsto (fun n => volume (limitShape (qn n) ∆ limitShape q)) atTop (𝓝 0) := by
  obtain ⟨v, α, β, hv, hα1, hα, hβ, hΩ, hΩn⟩ := exists_translation_rotation h
  have hO := MultipleSources.DomainContinuity.measurableSet_oval (‖q‖ / 2)
  have hOfin : volume (oval (‖q‖ / 2)) ≠ ∞ := (isBounded_oval _).measure_lt_top.ne
  set G : C(ℂ × ℂ, C(ℂ, ℂ)) :=
    (ContinuousMap.mk (fun p : (ℂ × ℂ) × ℂ => p.1.1 * p.2 + p.1.2) (by fun_prop)).curry with hG
  have hGapp : ∀ p z, G p z = p.1 * z + p.2 := fun _ _ => rfl
  have hα0 : ∀ n, α n ≠ 0 := fun n h0 => by simpa [h0] using hα1 n
  have hGmp : ∀ n, MeasurePreserving (G ((α n)⁻¹, -((α n)⁻¹ * β n))) volume volume := fun n => by
    have hu : ‖(α n)⁻¹‖ = 1 := by rw [norm_inv, hα1, inv_one]
    have e : ⇑(G ((α n)⁻¹, -((α n)⁻¹ * β n))) = fun z => (α n)⁻¹ * z + -((α n)⁻¹ * β n) :=
      funext fun z => hGapp _ z
    rw [e]
    exact measurePreserving_affine hu _
  have hG0 : MeasurePreserving (G (1, 0)) volume volume := by
    have e : ⇑(G (1, 0)) = fun z => 1 * z + 0 := funext fun z => hGapp _ z
    rw [e]
    exact measurePreserving_affine norm_one 0
  have hGt : Tendsto (fun n => G ((α n)⁻¹, -((α n)⁻¹ * β n))) atTop (𝓝 (G (1, 0))) := by
    apply (G.continuous.tendsto _).comp
    have h1 : Tendsto (fun n => (α n)⁻¹) atTop (𝓝 1) := by simpa using hα.inv₀ one_ne_zero
    have h2 : Tendsto (fun n => -((α n)⁻¹ * β n)) atTop (𝓝 0) := by simpa using (h1.mul hβ).neg
    exact h1.prodMk_nhds h2
  have hL1 := tendsto_measure_symmDiff_preimage_nhds_zero hGt (Eventually.of_forall hGmp) hG0
    hO.nullMeasurableSet hOfin
  have hA := tendsto_volume_symmDiff_oval (by positivity : (0 : ℝ) ≤ ‖q‖ / 2) (fun n => by positivity)
    (h.norm.div_const 2)
  have hsum := hA.add hL1
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) (fun n => ?_)
  have hv0 : v n ≠ 0 := fun h0 => by simpa [h0] using hv n
  have hTinj : Function.Injective (fun z => v n * z + q / 2) := fun x y hxy =>
    mul_left_cancel₀ hv0 (add_right_cancel hxy)
  have hψinj : Function.Injective (fun w => α n * w + β n) := fun x y hxy =>
    mul_left_cancel₀ (hα0 n) (add_right_cancel hxy)
  have hmn := MultipleSources.DomainContinuity.measurableSet_oval (‖qn n‖ / 2)
  have hψO : (fun w => α n * w + β n) '' oval (‖q‖ / 2) =
      ⇑(G ((α n)⁻¹, -((α n)⁻¹ * β n))) ⁻¹' oval (‖q‖ / 2) := by
    rw [image_affine_eq_preimage (hα0 n)]
    ext z
    simp only [mem_preimage, hGapp]
    rw [show (α n)⁻¹ * (z - β n) = (α n)⁻¹ * z + -((α n)⁻¹ * β n) by ring]
  have hO1 : ⇑(G (1, 0)) ⁻¹' oval (‖q‖ / 2) = oval (‖q‖ / 2) := by
    ext z
    simp [hGapp]
  show volume (limitShape (qn n) ∆ limitShape q) ≤
    volume (oval (‖qn n‖ / 2) ∆ oval (‖q‖ / 2)) +
      volume ((⇑(G ((α n)⁻¹, -((α n)⁻¹ * β n))) ⁻¹' oval (‖q‖ / 2)) ∆ (⇑(G (1, 0)) ⁻¹' oval (‖q‖ / 2)))
  rw [hO1, ← hψO, hΩn n, hΩ n, ← Set.image_symmDiff hTinj,
    volume_image_affine (hv n) _ ((measurableSet_image_affine (hα0 n) _ hmn).symmDiff hO)]
  calc volume (((fun w => α n * w + β n) '' oval (‖qn n‖ / 2)) ∆ oval (‖q‖ / 2))
      ≤ volume (((fun w => α n * w + β n) '' oval (‖qn n‖ / 2)) ∆ ((fun w => α n * w + β n) '' oval (‖q‖ / 2))) +
        volume (((fun w => α n * w + β n) '' oval (‖q‖ / 2)) ∆ oval (‖q‖ / 2)) := measure_symmDiff_le _ _ _
    _ = volume (oval (‖qn n‖ / 2) ∆ oval (‖q‖ / 2)) +
        volume (((fun w => α n * w + β n) '' oval (‖q‖ / 2)) ∆ oval (‖q‖ / 2)) := by
      rw [← Set.image_symmDiff hψinj, volume_image_affine (hα1 n) _ (hmn.symmDiff hO)]

/-! ### The potentials (book lines 391-394) -/

/-- `|log x - log y| ≤ |x - y| / min(x, y)` for `x, y > 0` (FILL, used for the source terms). -/
theorem abs_log_sub_log_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y, min_comm]
    exact this hy hx (le_of_not_ge h)
  rw [min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hx h)),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h1
  calc Real.log y - Real.log x ≤ y / x - 1 := h1
    _ = (y - x) / x := by rw [sub_div, div_self hx.ne']

/-- "The source terms converge away from `0` and `q`" (book line 394): for `K` closed with `q ∉ K`,
`𝒢(z - q_n) → 𝒢(z - q)` uniformly on `K`. FILL: on `K` the distance to `q` is at least some `d > 0`, and
`|𝒢(z - q_n) - 𝒢(z - q)| ≤ (2π)⁻¹ |q_n - q| / (d/2)` once `|q_n - q| < d/2` (`abs_log_sub_log_le`). -/
theorem tendstoUniformlyOn_cGreen_sub {q : ℂ} {qn : ℕ → ℂ} (h : Tendsto qn atTop (𝓝 q)) {K : Set ℂ}
    (hK : IsClosed K) (hqK : q ∉ K) :
    TendstoUniformlyOn (fun n z => cGreen (z - qn n)) (fun z => cGreen (z - q)) atTop K := by
  obtain ⟨d, hd, hdK⟩ := Metric.isOpen_iff.1 hK.isOpen_compl q hqK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hπ := Real.pi_pos
  have hev : ∀ᶠ n in atTop, qn n ∈ ball q (min (d / 2) (ε * Real.pi * d)) :=
    h.eventually (Metric.ball_mem_nhds q (lt_min (half_pos hd) (by positivity)))
  filter_upwards [hev] with n hn z hz
  rw [mem_ball, dist_eq_norm] at hn
  have hn1 : ‖qn n - q‖ < d / 2 := lt_of_lt_of_le hn (min_le_left _ _)
  have hn2 : ‖qn n - q‖ < ε * Real.pi * d := lt_of_lt_of_le hn (min_le_right _ _)
  have hzq : d ≤ ‖z - q‖ := by
    have : z ∉ ball q d := fun h' => hdK h' hz
    rw [mem_ball, dist_eq_norm, not_lt] at this
    exact this
  have hzqn : d / 2 ≤ ‖z - qn n‖ := by
    have : ‖z - q‖ ≤ ‖z - qn n‖ + ‖qn n - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  rw [Real.dist_eq, cGreen_apply, cGreen_apply, ← mul_sub, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hlog := abs_log_sub_log_le (by linarith : 0 < ‖z - q‖) (by linarith : 0 < ‖z - qn n‖)
  have hmin : d / 2 ≤ min ‖z - q‖ ‖z - qn n‖ := le_min (by linarith) hzqn
  have hdiff : |‖z - q‖ - ‖z - qn n‖| ≤ ‖qn n - q‖ := by
    calc |‖z - q‖ - ‖z - qn n‖| ≤ ‖(z - q) - (z - qn n)‖ := abs_norm_sub_norm_le _ _
      _ = ‖qn n - q‖ := by congr 1; ring
  calc 1 / (2 * Real.pi) * |Real.log ‖z - q‖ - Real.log ‖z - qn n‖|
      ≤ 1 / (2 * Real.pi) * (‖qn n - q‖ / (d / 2)) := by
        gcongr
        calc _ ≤ |‖z - q‖ - ‖z - qn n‖| / min ‖z - q‖ ‖z - qn n‖ := hlog
          _ ≤ ‖qn n - q‖ / (d / 2) := div_le_div₀ (norm_nonneg _) hdiff (half_pos hd) hmin
    _ = ‖qn n - q‖ / (Real.pi * d) := by
        field_simp
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        linarith

/-- "The near part is at most `C t²(1 + |log t|)`" (book line 392), with `C = 1`: for `0 < t < 1`,
`∫_{𝔹(0, t)} |𝒢| ≤ t²(1 + |log t|)`. FILL: for `0 < |w| < t`, `|log |w|| ≤ |log t| + t/|w|` (as `log(t/|w|) ≤ t/|w| - 1`),
and `∫_{𝔹(0, t)} |w|⁻¹ dw = 2πt` (`PotentialC1.integral_inv_norm_ball`). -/
theorem integral_abs_cGreen_ball_le {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    ∫ w in ball (0 : ℂ) t, |cGreen w| ≤ t ^ 2 * (1 + |Real.log t|) := by
  have hπ := Real.pi_pos
  have h5 : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hb : ∀ w : ℂ, w ∈ ball (0 : ℂ) t → w ≠ 0 →
      |cGreen w| ≤ (2 * Real.pi)⁻¹ * |Real.log t| + (2 * Real.pi)⁻¹ * t * ‖w‖⁻¹ := by
    intro w hw hw0
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have hnt : ‖w‖ < t := mem_ball_zero_iff.1 hw
    have h1 : Real.log ‖w‖ < 0 := Real.log_neg hn (by linarith)
    have h2 := Real.log_le_sub_one_of_pos (div_pos ht hn)
    rw [Real.log_div ht.ne' hn.ne', div_eq_mul_inv] at h2
    have h3 : -Real.log t ≤ |Real.log t| := neg_le_abs _
    rw [cGreen_apply, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), abs_of_neg h1,
      one_div]
    have h6 : -Real.log ‖w‖ ≤ |Real.log t| + t * ‖w‖⁻¹ := by linarith
    calc (2 * Real.pi)⁻¹ * -Real.log ‖w‖ ≤ (2 * Real.pi)⁻¹ * (|Real.log t| + t * ‖w‖⁻¹) :=
          mul_le_mul_of_nonneg_left h6 h5.le
      _ = _ := by ring
  have hint1 : IntegrableOn (fun w : ℂ => |cGreen w|) (ball 0 t) := (PotentialC1.integrableOn_ball_cGreen t).abs
  have hic : IntegrableOn (fun _ : ℂ => (2 * Real.pi)⁻¹ * |Real.log t|) (ball 0 t) :=
    integrableOn_const measure_ball_lt_top.ne
  have hii : IntegrableOn (fun w : ℂ => (2 * Real.pi)⁻¹ * t * ‖w‖⁻¹) (ball 0 t) :=
    (PotentialC1.integrableOn_inv_norm_ball t).const_mul _
  have hint2 : IntegrableOn (fun w : ℂ => (2 * Real.pi)⁻¹ * |Real.log t| + (2 * Real.pi)⁻¹ * t * ‖w‖⁻¹) (ball 0 t) :=
    Integrable.add hic hii
  have hae : (fun w : ℂ => |cGreen w|) ≤ᵐ[volume.restrict (ball 0 t)]
      fun w => (2 * Real.pi)⁻¹ * |Real.log t| + (2 * Real.pi)⁻¹ * t * ‖w‖⁻¹ := by
    have h0 : ∀ᵐ w ∂(volume.restrict (ball (0 : ℂ) t)), w ≠ 0 := ae_restrict_of_ae (Measure.ae_ne volume 0)
    filter_upwards [h0, ae_restrict_mem measurableSet_ball] with w hw0 hw
    exact hb w hw hw0
  have hvol : volume.real (ball (0 : ℂ) t) = Real.pi * t ^ 2 := by
    rw [measureReal_def, volume_ball_eq_ofReal 0 ht.le, ENNReal.toReal_ofReal (by positivity)]
  calc ∫ w in ball (0 : ℂ) t, |cGreen w|
      ≤ ∫ w in ball (0 : ℂ) t, ((2 * Real.pi)⁻¹ * |Real.log t| + (2 * Real.pi)⁻¹ * t * ‖w‖⁻¹) :=
        integral_mono_ae hint1 hint2 hae
    _ = (2 * Real.pi)⁻¹ * |Real.log t| * (Real.pi * t ^ 2) + (2 * Real.pi)⁻¹ * t * (2 * Real.pi * t) := by
        rw [integral_add hic hii, setIntegral_const, integral_const_mul, PotentialC1.integral_inv_norm_ball ht.le, hvol, smul_eq_mul]
        ring
    _ ≤ t ^ 2 * (1 + |Real.log t|) := by
        have e : (2 * Real.pi)⁻¹ * |Real.log t| * (Real.pi * t ^ 2) + (2 * Real.pi)⁻¹ * t * (2 * Real.pi * t) =
            t ^ 2 * |Real.log t| / 2 + t ^ 2 := by
          field_simp
        rw [e]
        nlinarith [abs_nonneg (Real.log t), sq_nonneg t]

/-- "To compare potentials, we split their integrals at `|z - y| = t` with `0 < t < 1`" (book lines 391-394): for `A`,
`B` measurable in `𝔹(0, L)`, `L + |z| ≤ R` and `R ≥ 1`,
`|𝒢1_A(z) - 𝒢1_B(z)| ≤ t²(1 + |log t|) + (2π)⁻¹(|log t| + log R) |A Δ B|`. The near part `|z - y| < t` is at most
`∫_{𝔹(0, t)} |𝒢|` (`integral_abs_cGreen_ball_le`); on the remainder `t ≤ |z - y| ≤ R` the kernel is bounded by
`(2π)⁻¹(|log t| + log R)`, and `|1_A - 1_B| = 1_{A Δ B}`. -/
theorem abs_cPotential_indicator_sub_le {A B : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) {L R : ℝ}
    (hAL : A ⊆ ball 0 L) (hBL : B ⊆ ball 0 L) {z : ℂ} (hR : L + ‖z‖ ≤ R) (hR1 : 1 ≤ R) {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) :
    |cPotential (A.indicator fun _ => (1 : ℝ)) z - cPotential (B.indicator fun _ => (1 : ℝ)) z| ≤
      t ^ 2 * (1 + |Real.log t|) + (2 * Real.pi)⁻¹ * (|Real.log t| + Real.log R) * (volume (A ∆ B)).toReal := by
  have hπ := Real.pi_pos
  set M := (2 * Real.pi)⁻¹ * (|Real.log t| + Real.log R) with hM
  have hM0 : 0 ≤ M := by
    have := Real.log_nonneg hR1
    positivity
  have hint : ∀ S : Set ℂ, MeasurableSet S → S ⊆ ball 0 L →
      Integrable (fun w => cGreen (z - w) * S.indicator (fun _ => (1 : ℝ)) w) := by
    intro S hS hSL
    have hM1 : ∀ y, |S.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := fun y => by
      by_cases hy : y ∈ S <;> simp [hy]
    have h1 := PotentialC1.integrable_smul_comp_sub (g := cGreen) (σ := S.indicator fun _ => (1 : ℝ)) (M := 1)
      (L := L) PotentialC1.integrableOn_ball_cGreen PotentialC1.measurable_cGreen.aestronglyMeasurable
      (measurable_const.indicator hS) hM1 (fun y hy => indicator_of_notMem (fun h => hy (hSL h)) _) z
    exact h1.congr (Eventually.of_forall fun w => by simp only [smul_eq_mul]; ring)
  have hdiff : cPotential (A.indicator fun _ => (1 : ℝ)) z - cPotential (B.indicator fun _ => (1 : ℝ)) z =
      ∫ w, cGreen (z - w) * (A.indicator (fun _ => (1 : ℝ)) w - B.indicator (fun _ => (1 : ℝ)) w) := by
    rw [cPotential_apply, cPotential_apply, ← integral_sub (hint A hA hAL) (hint B hB hBL)]
    simp only [mul_sub]
  have hball_int : Integrable ((ball z t).indicator fun w => |cGreen (z - w)|) := by
    rw [integrable_indicator_iff measurableSet_ball]
    exact PotentialC1.integrableOn_comp_sub_ball (g := fun w => |cGreen w|) (PotentialC1.integrableOn_ball_cGreen t).abs
  have hABL : A ∆ B ⊆ ball 0 L := Set.symmDiff_subset_union.trans (Set.union_subset hAL hBL)
  have hsd_int : Integrable ((A ∆ B).indicator fun _ => (1 : ℝ)) := by
    rw [integrable_indicator_iff (hA.symmDiff hB)]
    exact integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hABL))
  have hpt : ∀ w, |cGreen (z - w) * (A.indicator (fun _ => (1 : ℝ)) w - B.indicator (fun _ => (1 : ℝ)) w)| ≤
      (ball z t).indicator (fun w => |cGreen (z - w)|) w + M * (A ∆ B).indicator (fun _ => (1 : ℝ)) w := by
    intro w
    have hind : |A.indicator (fun _ => (1 : ℝ)) w - B.indicator (fun _ => (1 : ℝ)) w| =
        (A ∆ B).indicator (fun _ => (1 : ℝ)) w := by
      by_cases hwA : w ∈ A <;> by_cases hwB : w ∈ B <;> simp [hwA, hwB, Set.mem_symmDiff]
    rw [abs_mul, hind]
    have hle1 : (A ∆ B).indicator (fun _ => (1 : ℝ)) w ≤ 1 := by
      by_cases hw : w ∈ A ∆ B <;> simp [hw]
    have hnn : 0 ≤ (A ∆ B).indicator (fun _ => (1 : ℝ)) w := indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hwb : w ∈ ball z t
    · rw [indicator_of_mem hwb]
      have h1 : |cGreen (z - w)| * (A ∆ B).indicator (fun _ => (1 : ℝ)) w ≤ |cGreen (z - w)| :=
        mul_le_of_le_one_right (abs_nonneg _) hle1
      have h2 : 0 ≤ M * (A ∆ B).indicator (fun _ => (1 : ℝ)) w := mul_nonneg hM0 hnn
      linarith
    · rw [indicator_of_notMem hwb, zero_add]
      by_cases hwS : w ∈ A ∆ B
      · rw [indicator_of_mem hwS, mul_one, mul_one]
        have hwL : ‖w‖ < L := by
          rcases hwS with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact mem_ball_zero_iff.1 (hAL h1)
          · exact mem_ball_zero_iff.1 (hBL h1)
        have h1 : t ≤ ‖z - w‖ := by
          rw [mem_ball, not_lt, dist_comm, dist_eq_norm] at hwb
          exact hwb
        have h2 : ‖z - w‖ ≤ R := by linarith [norm_sub_le z w]
        have hpos : 0 < ‖z - w‖ := lt_of_lt_of_le ht h1
        rw [cGreen_apply, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi)), one_div, hM]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [abs_le]
        constructor
        · have := Real.log_le_log ht h1
          have := neg_abs_le (Real.log t)
          have := Real.log_nonneg hR1
          linarith
        · have := Real.log_le_log hpos h2
          have := abs_nonneg (Real.log t)
          linarith
      · rw [indicator_of_notMem hwS, mul_zero, mul_zero]
  calc |cPotential (A.indicator fun _ => (1 : ℝ)) z - cPotential (B.indicator fun _ => (1 : ℝ)) z|
      = |∫ w, cGreen (z - w) * (A.indicator (fun _ => (1 : ℝ)) w - B.indicator (fun _ => (1 : ℝ)) w)| := by
        rw [hdiff]
    _ ≤ ∫ w, |cGreen (z - w) * (A.indicator (fun _ => (1 : ℝ)) w - B.indicator (fun _ => (1 : ℝ)) w)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ w, ((ball z t).indicator (fun w => |cGreen (z - w)|) w + M * (A ∆ B).indicator (fun _ => (1 : ℝ)) w) :=
        integral_mono_of_nonneg (Eventually.of_forall fun w => abs_nonneg _) (hball_int.add (hsd_int.const_mul M))
          (Eventually.of_forall hpt)
    _ = (∫ w in ball (0 : ℂ) t, |cGreen w|) + M * (volume (A ∆ B)).toReal := by
        rw [integral_add hball_int (hsd_int.const_mul M), integral_indicator measurableSet_ball, integral_const_mul,
          integral_indicator (hA.symmDiff hB), setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          PotentialC1.setIntegral_comp_sub_ball (fun w => |cGreen w|) z t]
    _ ≤ t ^ 2 * (1 + |Real.log t|) + M * (volume (A ∆ B)).toReal := by
        gcongr
        exact integral_abs_cGreen_ball_le ht ht1

/-- `l.ms-domain-continuity` (i), the potentials (book lines 391-394): if `q_n → q`, then `U_{q_n} → U_q` uniformly
on every compact `K` disjoint from `{0, q}`. The source terms `𝒢(z)` cancel and `𝒢(z - q_n) → 𝒢(z - q)` uniformly
(`tendstoUniformlyOn_cGreen_sub`); for the potentials of the shapes, fix `t` with `t²(1 + |log t|) < ε/4` and
use the split `abs_cPotential_indicator_sub_le` with `|Ω(q_n) Δ Ω(q)| → 0` (`tendsto_volume_symmDiff_limitShape`). -/
theorem tendstoUniformlyOn_potentialU {q : ℂ} {qn : ℕ → ℂ} (h : Tendsto qn atTop (𝓝 q)) {K : Set ℂ}
    (hK : IsCompact K) (hdisj : Disjoint K {0, q}) :
    TendstoUniformlyOn (fun n => potentialU (qn n)) (potentialU q) atTop K := by
  have hr0 := r₀_pos
  have hπ := Real.pi_pos
  have hqK : q ∉ K := fun hq => Set.disjoint_left.1 hdisj hq (by simp)
  have hsrc := Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_cGreen_sub h hK.isClosed hqK)
  have hvol := tendsto_volume_symmDiff_limitShape h
  obtain ⟨R₂, hR₂⟩ := hK.isBounded.exists_norm_le
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set L := ‖q‖ + 1 + 2 * r₀ with hL
  set R := L + max R₂ 0 + 1 with hR
  have hR1 : 1 ≤ R := by
    have := le_max_right R₂ 0
    have := norm_nonneg q
    linarith
  set t := min (1 / 2) (ε / 8) with ht_def
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htε : t ≤ ε / 8 := min_le_right _ _
  have hnear : t ^ 2 * (1 + |Real.log t|) ≤ ε / 4 := by
    have h1 := Real.abs_log_mul_self_lt t ht ht1.le
    rw [abs_mul, abs_of_pos ht] at h1
    have h2 : t * (|Real.log t| * t) < t * 1 := mul_lt_mul_of_pos_left h1 ht
    have h3 : t * t < t * 1 := mul_lt_mul_of_pos_left ht1 ht
    nlinarith
  set M := (2 * Real.pi)⁻¹ * (|Real.log t| + Real.log R) with hM
  have hvolr : Tendsto (fun n => (volume (limitShape (qn n) ∆ limitShape q)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvol
    rwa [ENNReal.toReal_zero] at this
  have hev1 : ∀ᶠ n in atTop, M * (volume (limitShape (qn n) ∆ limitShape q)).toReal < ε / 3 := by
    have := hvolr.const_mul M
    rw [mul_zero] at this
    exact this.eventually (eventually_lt_nhds (by positivity))
  have hev2 : ∀ᶠ n in atTop, ‖qn n‖ ≤ ‖q‖ + 1 := h.norm.eventually (eventually_le_nhds (by linarith))
  filter_upwards [hsrc (ε / 3) (by positivity), hev1, hev2] with n hn1 hn2 hn3 z hz
  have hz' : ‖z‖ ≤ max R₂ 0 := (hR₂ z hz).trans (le_max_left _ _)
  have hAL : limitShape q ⊆ ball 0 L :=
    (limitShape_subset_ball q).trans (ball_subset_ball (by linarith))
  have hBL : limitShape (qn n) ⊆ ball 0 L :=
    (limitShape_subset_ball (qn n)).trans (ball_subset_ball (by linarith))
  have hpot := abs_cPotential_indicator_sub_le (measurableSet_limitShape q) (measurableSet_limitShape (qn n))
    hAL hBL (z := z) (by linarith) hR1 ht ht1
  rw [symmDiff_comm] at hpot
  have h1 : |cGreen (z - q) - cGreen (z - qn n)| < ε / 3 := by
    have := hn1 z hz
    rwa [Real.dist_eq] at this
  have e : potentialU q z - potentialU (qn n) z = (cGreen (z - q) - cGreen (z - qn n)) -
      (cPotential ((limitShape q).indicator fun _ => (1 : ℝ)) z -
        cPotential ((limitShape (qn n)).indicator fun _ => (1 : ℝ)) z) := by
    simp only [potentialU]
    ring
  rw [Real.dist_eq, e]
  have h3 : M * (volume (limitShape (qn n) ∆ limitShape q)).toReal < ε / 3 := hn2
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at hpot
  constructor <;> nlinarith [hpot.1, hpot.2, h1.1, h1.2]

/-! ### `l.ms-domain-continuity` (i) -/

/-- `l.ms-domain-continuity` (i) (book lines 330-346, statement of (i) lines 333-336; proof of (i) lines 374-394): if `q_n → q` in
`ℂ`, then for every `η > 0` and all sufficiently large `n`, `Ω(q)_η ⊂ Ω(q_n) ⊂ Ω(q)^η` (`eventually_inclusions`), and
`U_{q_n} → U_q` uniformly on compact sets disjoint from `{0, q}` (`tendstoUniformlyOn_potentialU`). This is the first
conjunct of the statement `Statement.l_ms_domain_continuity`. -/
theorem domain_continuity_i (q : ℂ) (qn : ℕ → ℂ) (h : Tendsto qn atTop (𝓝 q)) :
    (∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n ≥ N,
        innerNbhd (limitShape q) η ⊆ limitShape (qn n) ∧ limitShape (qn n) ⊆ outerNbhd (limitShape q) η) ∧
      ∀ K : Set ℂ, IsCompact K → Disjoint K {0, q} →
        TendstoUniformlyOn (fun n => potentialU (qn n)) (potentialU q) atTop K :=
  ⟨fun _ hη => eventually_inclusions h hη, fun _ hK hdisj => tendstoUniformlyOn_potentialU h hK hdisj⟩

end LaplacianGrowth.MultipleSources.DomainContinuityL1
