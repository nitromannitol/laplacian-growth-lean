/-
The upper envelope of cones: the logarithmic loss along it, and the impossibility of a large slope on one side.
-/
import LaplacianGrowth.Rotor.Aligned.LongDefs

namespace AlignedRotor

open Set MeasureTheory
open scoped ENNReal

/-! ### The integral along one arm -/

/-- The integral of `log (h / (h - x))` over an arm of length `ℓ ≤ h` is at most `ℓ`. -/
theorem lintegral_log_arm_le {h ℓ : ℝ} (hh : 0 < h) (h0 : 0 ≤ ℓ) (hl : ℓ ≤ h) :
    ∫⁻ x in Ioc 0 ℓ, ENNReal.ofReal (Real.log (h / (h - x))) ≤ ENNReal.ofReal ℓ := by
  have hlog : IntervalIntegrable (fun x => Real.log (h - x)) volume 0 ℓ := by
    have := (intervalIntegral.intervalIntegrable_log' (a := h) (b := h - ℓ)).comp_sub_left h
    simpa using this
  have hint : IntervalIntegrable (fun x => Real.log h - Real.log (h - x)) volume 0 ℓ :=
    intervalIntegrable_const.sub hlog
  have hae : ∀ᵐ x ∂volume.restrict (Ioc 0 ℓ),
      Real.log (h / (h - x)) = Real.log h - Real.log (h - x) := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ h := by
      simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne] with x hx
    rw [Real.log_div hh.ne' (sub_ne_zero.2 (Ne.symm hx))]
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 ℓ)] fun x => Real.log h - Real.log (h - x) := by
    have hne : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ h := by
      simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_of_ae hne, ae_restrict_mem measurableSet_Ioc] with x hx hxm
    have h1 : 0 < h - x := by
      have := lt_of_le_of_ne (hxm.2.trans hl) hx
      linarith
    have := Real.log_le_log h1 (show h - x ≤ h by linarith [hxm.1])
    simp only [Pi.zero_apply]
    linarith
  have hval : ∫ x in (0 : ℝ)..ℓ, (Real.log h - Real.log (h - x)) =
      ℓ - (h - ℓ) * (Real.log h - Real.log (h - ℓ)) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hlog,
      intervalIntegral.integral_comp_sub_left (fun x => Real.log x), integral_log,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    ring_nf
  have hle : ∫ x in (0 : ℝ)..ℓ, (Real.log h - Real.log (h - x)) ≤ ℓ := by
    rw [hval]
    have : 0 ≤ (h - ℓ) * (Real.log h - Real.log (h - ℓ)) := by
      rcases eq_or_lt_of_le hl with he | hlt
      · rw [he]; simp
      · have h1 : 0 < h - ℓ := by linarith
        have := Real.log_le_log h1 (show h - ℓ ≤ h by linarith)
        exact mul_nonneg h1.le (by linarith)
    linarith
  rw [lintegral_congr_ae (hae.mono fun x hx => by rw [hx])]
  rw [intervalIntegral.integral_of_le h0] at hle
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le h0).1 hint) hnn]
  exact ENNReal.ofReal_le_ofReal hle

/-- The same over any set of positive offsets below `h` that contains every smaller positive offset. -/
theorem lintegral_log_down_le {h : ℝ} (hh : 0 < h) (T : Set ℝ) (hT : ∀ x ∈ T, 0 < x ∧ x < h)
    (hdown : ∀ x ∈ T, ∀ y, 0 < y → y < x → y ∈ T) :
    ∫⁻ x in T, ENNReal.ofReal (Real.log (h / (h - x))) ≤ volume T := by
  rcases T.eq_empty_or_nonempty with rfl | hne
  · simp
  have hbdd : BddAbove T := ⟨h, fun x hx => (hT x hx).2.le⟩
  set ℓ := sSup T with hℓ
  have h0 : 0 ≤ ℓ := by
    obtain ⟨x, hx⟩ := hne
    exact (hT x hx).1.le.trans (le_csSup hbdd hx)
  have hl : ℓ ≤ h := csSup_le hne fun x hx => (hT x hx).2.le
  have hsub : T ⊆ Ioc 0 ℓ := fun x hx => ⟨(hT x hx).1, le_csSup hbdd hx⟩
  have hsup : Ioo 0 ℓ ⊆ T := fun y hy => by
    obtain ⟨x, hx, hyx⟩ := exists_lt_of_lt_csSup hne hy.2
    exact hdown x hx y hy.1 hyx
  refine (lintegral_mono_set hsub).trans ((lintegral_log_arm_le hh h0 hl).trans ?_)
  have := measure_mono (μ := volume) hsup
  rwa [Real.volume_Ioo, sub_zero] at this

/-- Over a set inside `(t - h, t + h)` that contains the segment from `t` to each of its points, the integral of
`log (h / (h - |u - t|))` is at most the measure of the set. -/
theorem lintegral_log_star_le {h t : ℝ} (hh : 0 < h) (S : Set ℝ) (hS : MeasurableSet S)
    (hsub : ∀ u ∈ S, |u - t| < h) (hstar : ∀ u ∈ S, ∀ v, |v - t| + |u - v| = |u - t| → v ∈ S) :
    ∫⁻ u in S, ENNReal.ofReal (Real.log (h / (h - |u - t|))) ≤ volume S := by
  set f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal (Real.log (h / (h - |u - t|))) with hf
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.log (h / (h - x))) with hg
  -- the two sides of `t`, as sets of positive offsets
  set T₁ : Set ℝ := {x | 0 < x ∧ t + x ∈ S} with hT₁
  set T₂ : Set ℝ := {x | 0 < x ∧ t - x ∈ S} with hT₂
  have hm₁ : MeasurableSet T₁ := measurableSet_Ioi.inter (hS.preimage (measurable_const_add t))
  have hm₂ : MeasurableSet T₂ := measurableSet_Ioi.inter (hS.preimage (measurable_id.const_sub t))
  have h1 : ∫⁻ x in T₁, g x ≤ volume T₁ := by
    refine lintegral_log_down_le hh T₁ (fun x hx => ?_) (fun x hx y hy hyx => ?_)
    · have := hsub _ hx.2
      rw [add_sub_cancel_left, abs_of_pos hx.1] at this
      exact ⟨hx.1, this⟩
    · refine ⟨hy, hstar _ hx.2 _ ?_⟩
      rw [add_sub_cancel_left, add_sub_cancel_left, show t + x - (t + y) = x - y by ring,
        abs_of_pos hy, abs_of_pos hx.1, abs_of_pos (sub_pos.2 hyx)]
      ring
  have h2 : ∫⁻ x in T₂, g x ≤ volume T₂ := by
    refine lintegral_log_down_le hh T₂ (fun x hx => ?_) (fun x hx y hy hyx => ?_)
    · have := hsub _ hx.2
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos hx.1] at this
      exact ⟨hx.1, this⟩
    · refine ⟨hy, hstar _ hx.2 _ ?_⟩
      rw [sub_sub_cancel_left, sub_sub_cancel_left, show t - x - (t - y) = -(x - y) by ring,
        abs_neg, abs_neg, abs_neg, abs_of_pos hy, abs_of_pos hx.1, abs_of_pos (sub_pos.2 hyx)]
      ring
  have hsplit : ∀ᵐ u ∂(volume : Measure ℝ),
      S.indicator f u = (S ∩ Ioi t).indicator f u + (S ∩ Iio t).indicator f u := by
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u hu
    by_cases huS : u ∈ S
    · rcases lt_or_gt_of_ne hu with h' | h'
      · simp [indicator, huS, h', h'.not_gt]
      · simp [indicator, huS, h', h'.not_gt]
    · simp [indicator, huS]
  have hfm : Measurable f := by
    refine (Real.measurable_log.comp ?_).ennreal_ofReal
    fun_prop
  have e1 : ∫⁻ u, (S ∩ Ioi t).indicator f u = ∫⁻ x in T₁, g x := by
    rw [← lintegral_add_left_eq_self _ t, ← lintegral_indicator hm₁]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ T₁
    · have hmem : t + x ∈ S ∩ Ioi t := ⟨hx.2, by simpa using hx.1⟩
      rw [indicator_of_mem hmem, indicator_of_mem hx]
      simp only [hf, hg, add_sub_cancel_left, abs_of_pos hx.1]
    · have hmem : t + x ∉ S ∩ Ioi t := fun h' => hx ⟨by simpa using h'.2, h'.1⟩
      rw [indicator_of_notMem hmem, indicator_of_notMem hx]
  have e2 : ∫⁻ u, (S ∩ Iio t).indicator f u = ∫⁻ x in T₂, g x := by
    rw [← lintegral_sub_left_eq_self _ t, ← lintegral_indicator hm₂]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ T₂
    · have hmem : t - x ∈ S ∩ Iio t := ⟨hx.2, by simpa using hx.1⟩
      rw [indicator_of_mem hmem, indicator_of_mem hx]
      simp only [hf, hg, sub_sub_cancel_left, abs_neg, abs_of_pos hx.1]
    · have hmem : t - x ∉ S ∩ Iio t := fun h' => hx ⟨by simpa using h'.2, h'.1⟩
      rw [indicator_of_notMem hmem, indicator_of_notMem hx]
  have v1 : volume T₁ = volume (S ∩ Ioi t) := by
    have : T₁ = (fun x => t + x) ⁻¹' (S ∩ Ioi t) := by
      ext x
      simp [hT₁, and_comm]
    rw [this, measure_preimage_add]
  have v2 : volume T₂ = volume (S ∩ Iio t) := by
    have : T₂ = (fun x => t - x) ⁻¹' (S ∩ Iio t) := by
      ext x
      simp [hT₂, and_comm]
    rw [this]
    exact (Measure.measurePreserving_sub_left volume t).measure_preimage
      (hS.inter measurableSet_Iio).nullMeasurableSet
  calc ∫⁻ u in S, f u = ∫⁻ u, S.indicator f u := (lintegral_indicator hS _).symm
    _ = ∫⁻ u, ((S ∩ Ioi t).indicator f u + (S ∩ Iio t).indicator f u) := lintegral_congr_ae hsplit
    _ = (∫⁻ u, (S ∩ Ioi t).indicator f u) + ∫⁻ u, (S ∩ Iio t).indicator f u :=
      lintegral_add_left (hfm.indicator (hS.inter measurableSet_Ioi)) _
    _ ≤ volume (S ∩ Ioi t) + volume (S ∩ Iio t) := by
      rw [e1, e2, ← v1, ← v2]
      exact add_le_add h1 h2
    _ = volume ((S ∩ Ioi t) ∪ (S ∩ Iio t)) := by
      refine (measure_union ?_ (hS.inter measurableSet_Iio)).symm
      exact Set.disjoint_left.2 fun u h1 h2 => lt_asymm (show t < u from h1.2) (show u < t from h2.2)
    _ ≤ volume S := measure_mono (union_subset inter_subset_left inter_subset_left)

/-! ### Logarithmic loss along the envelope -/

theorem continuous_cone (p : ℝ × ℝ) : Continuous (cone p) := by
  unfold cone
  fun_prop

theorem cone_le_add (p : ℝ × ℝ) (u v : ℝ) : cone p u ≤ cone p v + |u - v| := by
  unfold cone
  have := abs_sub_le v u p.1
  rw [abs_sub_comm v u] at this
  linarith

theorem envelopeLog_holds : EnvelopeLog := by
  intro F L c d hF hc hcd hd hpos
  have hFne : F.Nonempty := by
    obtain ⟨p, hp, _⟩ := hpos c ⟨le_rfl, hcd⟩
    exact ⟨p, hp⟩
  have hL : 0 ≤ L := by
    obtain ⟨p, hp⟩ := hFne
    exact (hF p hp).2.1.le.trans (hF p hp).2.2
  -- the fixed priority
  set rk : ℝ × ℝ → ℕ := fun p => if h : p ∈ F then (F.equivFin ⟨p, h⟩ : ℕ) else 0 with hrk
  have hinj : ∀ p ∈ F, ∀ q ∈ F, rk p = rk q → p = q := by
    intro p hp q hq h
    simp only [hrk, dif_pos hp, dif_pos hq] at h
    exact congrArg Subtype.val (F.equivFin.injective (Fin.ext h))
  -- the set where the cone of `p` is selected
  set Q : ℝ × ℝ → Set ℝ := fun p =>
    {u | (∀ q ∈ F, cone q u ≤ cone p u) ∧ ∀ q ∈ F, rk q < rk p → cone q u < cone p u} with hQ
  have hsel : ∀ u, ∃ p ∈ F, u ∈ Q p := by
    intro u
    obtain ⟨m, hm, hmax⟩ := F.exists_max_image (fun p => cone p u) hFne
    obtain ⟨p, hp, hmin⟩ := (F.filter fun p => cone m u ≤ cone p u).exists_min_image rk
      ⟨m, Finset.mem_filter.2 ⟨hm, le_rfl⟩⟩
    rw [Finset.mem_filter] at hp
    refine ⟨p, hp.1, fun q hq => (hmax q hq).trans hp.2, fun q hq hlt => ?_⟩
    by_contra h
    have h' : cone p u ≤ cone q u := not_lt.1 h
    exact absurd (hmin q (Finset.mem_filter.2 ⟨hq, hp.2.trans h'⟩)) (not_le.2 hlt)
  have huniq : ∀ u, ∀ p ∈ F, ∀ q ∈ F, u ∈ Q p → u ∈ Q q → p = q := by
    intro u p hp q hq h1 h2
    refine hinj p hp q hq ?_
    rcases lt_trichotomy (rk p) (rk q) with h | h | h
    · exact absurd (h2.2 p hp h) (not_lt.2 (h1.1 q hq))
    · exact h
    · exact absurd (h1.2 q hq h) (not_lt.2 (h2.1 p hp))
  choose i hiF hiQ using hsel
  have hQm : ∀ p, MeasurableSet (Q p) := by
    intro p
    have : Q p = (⋂ q ∈ F, {u | cone q u ≤ cone p u}) ∩
        ⋂ q ∈ F, {u | rk q < rk p → cone q u < cone p u} := by
      ext u
      simp [hQ]
    rw [this]
    refine (F.measurableSet_biInter fun q _ => ?_).inter (F.measurableSet_biInter fun q _ => ?_)
    · exact measurableSet_le (continuous_cone q).measurable (continuous_cone p).measurable
    · by_cases h : rk q < rk p
      · simp only [h, true_implies]
        exact measurableSet_lt (continuous_cone q).measurable (continuous_cone p).measurable
      · simp [h]
  set fp : ℝ × ℝ → ℝ → ℝ := fun p u => Real.log (p.2 / cone p u) with hfp
  set f : ℝ → ℝ := fun u => fp (i u) u with hf
  have hfpm : ∀ p, Measurable (fp p) := fun p =>
    Real.measurable_log.comp (measurable_const.div (continuous_cone p).measurable)
  have hfm : Measurable f := by
    have : f = fun u => ∑ p ∈ F, (Q p).indicator (fp p) u := by
      funext u
      rw [Finset.sum_eq_single_of_mem (i u) (hiF u)]
      · rw [indicator_of_mem (hiQ u)]
      · intro q hq hne
        exact indicator_of_notMem (fun h => hne (huniq u q hq (i u) (hiF u) h (hiQ u))) _
    rw [this]
    exact Finset.measurable_sum F fun p _ => (hfpm p).indicator (hQm p)
  -- the part of the whole line where the cone of `p` is selected and positive
  set P : ℝ × ℝ → Set ℝ := fun p => Q p ∩ {u | 0 < cone p u} with hP
  have hPm : ∀ p, MeasurableSet (P p) := fun p =>
    (hQm p).inter (measurableSet_lt measurable_const (continuous_cone p).measurable)
  have hpos' : ∀ u ∈ Icc c d, 0 < cone (i u) u := by
    intro u hu
    obtain ⟨p, hp, h⟩ := hpos u hu
    exact h.trans_le ((hiQ u).1 p hp)
  have hnn : ∀ u ∈ Icc c d, 0 ≤ f u := by
    intro u hu
    refine Real.log_nonneg ?_
    rw [one_le_div (hpos' u hu)]
    unfold cone
    linarith [abs_nonneg (u - (i u).1)]
  have harm : ∀ p ∈ F, ∫⁻ u in P p, ENNReal.ofReal (fp p u) ≤ volume (P p) := by
    intro p hp
    refine lintegral_log_star_le (hF p hp).2.1 (P p) (hPm p) (fun u hu => ?_) (fun u hu v hv => ?_)
    · have : 0 < p.2 - |u - p.1| := hu.2
      linarith
    · have hv' : cone p v = cone p u + |u - v| := by
        unfold cone
        linarith
      have hle : ∀ q, cone q v - cone p v ≤ cone q u - cone p u := by
        intro q
        have := cone_le_add q v u
        rw [abs_sub_comm] at this
        linarith
      refine ⟨⟨fun q hq => ?_, fun q hq hlt => ?_⟩, ?_⟩
      · linarith [hle q, hu.1.1 q hq]
      · linarith [hle q, hu.1.2 q hq hlt]
      · show 0 < cone p v
        have : 0 < cone p u := hu.2
        linarith [abs_nonneg (u - v)]
  have hdisj : (F : Set (ℝ × ℝ)).PairwiseDisjoint P := by
    intro p hp q hq hne
    exact Set.disjoint_left.2 fun u h1 h2 => hne (huniq u p hp q hq h1.1 h2.1)
  have htotal : ∑ p ∈ F, volume (P p) ≤ ENNReal.ofReal (4 * L) := by
    rw [← measure_biUnion_finset hdisj fun p _ => hPm p]
    have : (⋃ p ∈ F, P p) ⊆ Icc (-(2 * L)) (2 * L) := by
      refine iUnion₂_subset fun p hp u hu => ?_
      have h1 : 0 < p.2 - |u - p.1| := hu.2
      have h2 : |u - p.1| ≤ L := by linarith [(hF p hp).2.2]
      have h3 := abs_le.1 h2
      have h4 := abs_le.1 (hF p hp).1
      constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    refine (measure_mono this).trans ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hbound : ∫⁻ u in Ioc c d, ENNReal.ofReal (f u) ≤ ENNReal.ofReal (4 * L) := by
    have hpt : ∀ u ∈ Ioc c d,
        ENNReal.ofReal (f u) ≤ ∑ p ∈ F, (P p).indicator (fun u => ENNReal.ofReal (fp p u)) u := by
      intro u hu
      have hmem : u ∈ P (i u) := ⟨hiQ u, hpos' u (Ioc_subset_Icc_self hu)⟩
      refine le_trans ?_ (Finset.single_le_sum (fun p _ => zero_le) (hiF u))
      rw [indicator_of_mem hmem]
    refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
    refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_finsetSum F fun p _ => ((hfpm p).ennreal_ofReal).indicator (hPm p)]
    refine le_trans (Finset.sum_le_sum fun p hp => ?_) htotal
    rw [lintegral_indicator (hPm p)]
    exact harm p hp
  have hnnae : 0 ≤ᵐ[volume.restrict (Ioc c d)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact hnn u (Ioc_subset_Icc_self hu)
  have hint : IntegrableOn f (Ioc c d) := by
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnnae]
    exact hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨i, fun u _ => ⟨hiF u, fun p hp => (hiQ u).1 p hp⟩,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).2 hint, ?_⟩
  show ∫ u in c..d, f u ≤ 4 * L
  rw [intervalIntegral.integral_of_le hcd, ← ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ 4 * L),
    ofReal_integral_eq_lintegral_ofReal hint hnnae]
  exact hbound

/-! ### Vertical chains -/

/-- Summing the vertical differences over heights in geometric progression. -/
theorem vertical_chain {K b L : ℝ} {A g : ℝ → ℝ → ℝ} (hS : SlopeStream K b L A g) (hK : 0 ≤ K) (hb : 0 < b)
    {t h₁ h₂ : ℝ} (ht : |t| ≤ 2 * L) (h1 : b / 4 ≤ h₁) (h12 : h₁ ≤ h₂) (h2 : h₂ ≤ L) :
    |A t h₂ - A t h₁| ≤ K * (1 + Real.log (h₂ / h₁) / Real.log 2) ∧ |g t h₂ - g t h₁| ≤ 2 * K * h₂ := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have step : ∀ h h' : ℝ, b / 4 ≤ h → h ≤ L → h ≤ h' → h' ≤ 2 * h →
      |A t h' - A t h| ≤ K ∧ |g t h' - g t h| ≤ K * h := by
    intro h h' ha hb' hc hd
    have h0 : 0 < h := lt_of_lt_of_le (by positivity) ha
    have := hS t h t h' ht ha hb' (by rw [sub_self, abs_zero]; positivity) (by linarith) (by linarith)
    simpa using this
  have main : ∀ n : ℕ, ∀ h₁ h₂ : ℝ, b / 4 ≤ h₁ → h₁ ≤ h₂ → h₂ ≤ L → h₂ ≤ 2 ^ (n + 1) * h₁ →
      |A t h₂ - A t h₁| ≤ K * (1 + Real.log (h₂ / h₁) / Real.log 2) ∧ |g t h₂ - g t h₁| ≤ 2 * K * h₂ := by
    intro n
    induction n with
    | zero =>
      intro h₁ h₂ h1 h12 h2 hn
      have h0 : 0 < h₁ := lt_of_lt_of_le (by positivity) h1
      obtain ⟨ha, hg⟩ := step h₁ h₂ h1 (h12.trans h2) h12 (by simpa using hn)
      have hlog : 0 ≤ Real.log (h₂ / h₁) := Real.log_nonneg ((one_le_div h0).2 h12)
      have h3 : 0 ≤ K * (Real.log (h₂ / h₁) / Real.log 2) := by positivity
      have h4 : K * h₁ ≤ K * h₂ := mul_le_mul_of_nonneg_left h12 hK
      have h5 : 0 ≤ K * h₂ := mul_nonneg hK (by linarith)
      constructor
      · linarith
      · linarith
    | succ n ih =>
      intro h₁ h₂ h1 h12 h2 hn
      have h0 : 0 < h₁ := lt_of_lt_of_le (by positivity) h1
      have h02 : 0 < h₂ := h0.trans_le h12
      by_cases hcase : h₂ ≤ 2 * h₁
      · obtain ⟨ha, hg⟩ := step h₁ h₂ h1 (h12.trans h2) h12 hcase
        have hlog : 0 ≤ Real.log (h₂ / h₁) := Real.log_nonneg ((one_le_div h0).2 h12)
        have h3 : 0 ≤ K * (Real.log (h₂ / h₁) / Real.log 2) := by positivity
        have h4 : K * h₁ ≤ K * h₂ := mul_le_mul_of_nonneg_left h12 hK
        have h5 : 0 ≤ K * h₂ := mul_nonneg hK h02.le
        constructor
        · linarith
        · linarith
      · replace hcase := not_le.1 hcase
        -- the slope goes up from `h₁`, the stream function down from `h₂`
        have hA : |A t h₂ - A t h₁| ≤ K * (1 + Real.log (h₂ / h₁) / Real.log 2) := by
          obtain ⟨ha, _⟩ := step h₁ (2 * h₁) h1 (h12.trans h2) (by linarith) le_rfl
          obtain ⟨hr, _⟩ := ih (2 * h₁) h₂ (by linarith) hcase.le h2 (by
            rw [pow_succ] at hn
            linarith)
          have hsplit : Real.log (h₂ / (2 * h₁)) = Real.log (h₂ / h₁) - Real.log 2 := by
            rw [show h₂ / (2 * h₁) = h₂ / h₁ / 2 by ring,
              Real.log_div (div_ne_zero h02.ne' h0.ne') two_ne_zero]
          rw [hsplit] at hr
          have h3 : K * (1 + (Real.log (h₂ / h₁) - Real.log 2) / Real.log 2) =
              K * (Real.log (h₂ / h₁) / Real.log 2) := by
            field_simp
            ring
          rw [h3] at hr
          have h4 := abs_sub_le (A t h₂) (A t (2 * h₁)) (A t h₁)
          linarith
        refine ⟨hA, ?_⟩
        obtain ⟨_, hs⟩ := step (h₂ / 2) h₂ (by linarith) (by linarith) (by linarith) (by linarith)
        obtain ⟨_, hr⟩ := ih h₁ (h₂ / 2) h1 (by linarith) (by linarith) (by
          rw [pow_succ] at hn
          linarith)
        have h4 := abs_sub_le (g t h₂) (g t (h₂ / 2)) (g t h₁)
        have h5 : 0 ≤ K * h₂ := mul_nonneg hK h02.le
        linarith
  have h0 : 0 < h₁ := lt_of_lt_of_le (by positivity) h1
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (h₂ / h₁) (one_lt_two : (1 : ℝ) < 2)
  refine main n h₁ h₂ h1 h12 h2 ?_
  rw [div_lt_iff₀ h0] at hn
  have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two n.le_succ
  exact hn.le.trans (mul_le_mul_of_nonneg_right this h0.le)

/-! ### A large slope on one side is impossible -/

/-- Some value of a function on an interval is at most its average plus one. -/
theorem exists_le_average_add_one {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : IntervalIntegrable f volume a b) :
    ∃ s ∈ Icc a b, (b - a) * f s ≤ (∫ u in a..b, f u) + (b - a) := by
  by_contra h
  push Not at h
  have hd : 0 < b - a := sub_pos.2 hab
  have h1 : ∫ _ in a..b, ((∫ u in a..b, f u) + (b - a)) / (b - a) ≤ ∫ u in a..b, f u := by
    refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hf fun s hs => ?_
    rw [div_le_iff₀ hd]
    linarith [h s hs, mul_comm (f s) (b - a)]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hd.ne'] at h1
  linarith

/-- The increment of the stream function along the graph of a Lipschitz height, piece by piece: if at every point
`s` the slope is at least `S - 2 K f s`, then the increment over `[a, e]` is at least
`(e - a) (S - 29 K) - 2 K ∫ f`. -/
theorem stream_increment {K b L c e S : ℝ} {A g : ℝ → ℝ → ℝ} {H f : ℝ → ℝ} {ω : ℝ}
    (hS : SlopeStream K b L A g) (hK : 0 ≤ K) (hb : 0 < b) (hω : ω = 1 ∨ ω = -1)
    (hIcc : ∀ u ∈ Icc c e, |u| ≤ 2 * L) (hH : ∀ u ∈ Icc c e, b / 2 ≤ H u ∧ H u ≤ L)
    (hLip : ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, H v ≤ H u + |u - v|)
    (hf : IntervalIntegrable f volume c e)
    (hslope : ∀ s ∈ Icc c e, S - 2 * K * f s ≤ ω * A s (H s)) :
    ∀ a ∈ Icc c e, H a / 10 ≤ e - a →
      (e - a) * (S - 29 * K) - 2 * K * ∫ u in a..e, f u ≤ ω * (g e (H e) - g a (H a)) := by
  have hsub : ∀ x y, x ∈ Icc c e → y ∈ Icc c e → x ≤ y → IntervalIntegrable f volume x y := by
    intro x y hx hy hxy
    refine hf.mono_set ?_
    rw [uIcc_of_le hxy, uIcc_of_le (hx.1.trans hx.2)]
    exact Icc_subset_Icc hx.1 hy.2
  have piece : ∀ x y, x ∈ Icc c e → y ∈ Icc c e → H x / 10 ≤ y - x → y - x ≤ H x / 4 →
      (y - x) * (S - 29 * K) - 2 * K * ∫ u in x..y, f u ≤ ω * (g y (H y) - g x (H x)) := by
    intro x y hx hy hlo hhi
    have hHx := hH x hx
    have hd : 0 < y - x := lt_of_lt_of_le (by linarith [hHx.1]) hlo
    have hxy : x < y := sub_pos.1 hd
    obtain ⟨s, hs, hfs⟩ := exists_le_average_add_one hxy (hsub x y hx hy hxy.le)
    have hsI : s ∈ Icc c e := ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
    have hHs := hH s hsI
    have hsx : |x - s| ≤ y - x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.1)]
      linarith [hs.2]
    have hsy : |y - s| ≤ y - x := by
      rw [abs_of_nonneg (sub_nonneg.2 hs.2)]
      linarith [hs.1]
    have hHsx : H x ≤ H s + (y - x) := by
      have := hLip s hsI x hx
      rw [abs_sub_comm] at this
      linarith
    have hHsup : H s ≤ H x + (y - x) := by
      have := hLip x hx s hsI
      have h1 : |x - s| ≤ y - x := hsx
      linarith
    have end_bound : ∀ z ∈ Icc c e, |z - s| ≤ y - x →
        |g z (H z) - g s (H s) - A s (H s) * (z - s)| ≤ K * H s := by
      intro z hz hzs
      have hHz1 : H z ≤ H s + (y - x) := by
        have := hLip s hsI z hz
        rw [abs_sub_comm] at this
        linarith
      have hHz2 : H s ≤ H z + (y - x) := by
        have := hLip z hz s hsI
        linarith
      exact (hS s (H s) z (H z) (hIcc s hsI) (by linarith [hHs.1]) hHs.2 (by linarith) (by linarith)
        (by linarith)).2
    have h1 := abs_le.1 (end_bound x hx hsx)
    have h2 := abs_le.1 (end_bound y hy hsy)
    have hbig : A s (H s) * (y - x) - 2 * (K * H s) ≤ g y (H y) - g x (H x) ∧
        g y (H y) - g x (H x) ≤ A s (H s) * (y - x) + 2 * (K * H s) := by
      have e3 : A s (H s) * (y - x) = A s (H s) * (y - s) - A s (H s) * (x - s) := by ring
      rw [e3]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hω' : (y - x) * (ω * A s (H s)) - 2 * (K * H s) ≤ ω * (g y (H y) - g x (H x)) := by
      rcases hω with rfl | rfl
      · linarith [hbig.1, mul_comm (A s (H s)) (y - x)]
      · linarith [hbig.2, mul_comm (A s (H s)) (y - x)]
    have hKH : K * H s ≤ K * (25 / 2 * (y - x)) := mul_le_mul_of_nonneg_left (by linarith) hK
    have hsl := mul_le_mul_of_nonneg_left (hslope s hsI) hd.le
    have hKf := mul_le_mul_of_nonneg_left hfs (show 0 ≤ 2 * K by positivity)
    nlinarith
  suffices main : ∀ n : ℕ, ∀ a ∈ Icc c e, H a / 10 ≤ e - a → e - a ≤ n * (b / 20) →
      (e - a) * (S - 29 * K) - 2 * K * ∫ u in a..e, f u ≤ ω * (g e (H e) - g a (H a)) by
    intro a ha hlen
    obtain ⟨n, hn⟩ := exists_nat_ge ((e - a) / (b / 20))
    exact main n a ha hlen ((div_le_iff₀ (by positivity)).1 hn)
  intro n
  induction n with
  | zero =>
    intro a ha hlen hn
    rw [Nat.cast_zero, zero_mul] at hn
    linarith [(hH a ha).1]
  | succ n ih =>
    intro a ha hlen hn
    have hHa := hH a ha
    have heI : e ∈ Icc c e := ⟨ha.1.trans ha.2, le_rfl⟩
    set m := a + H a / 10 with hm
    have hme : m ≤ e := by linarith
    have ham : a ≤ m := by linarith [hHa.1]
    have hmI : m ∈ Icc c e := ⟨ha.1.trans ham, hme⟩
    have hHm := hH m hmI
    have hHam : H m ≤ H a + H a / 10 := by
      have := hLip a ha m hmI
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ham)] at this
      linarith
    by_cases hlast : e - m < H m / 10
    · exact piece a e ha heI hlen (by linarith [hHa.1])
    · replace hlast := not_lt.1 hlast
      have h1 := piece a m ha hmI (by linarith) (by linarith [hHa.1])
      have h2 := ih m hmI hlast (by
        push_cast at hn
        linarith [hHa.1])
      have hadd := intervalIntegral.integral_add_adjacent_intervals (hsub a m ha hmI ham)
        (hsub m e hmI heI hme)
      rw [← hadd]
      linear_combination h1 + h2

theorem envelopeImpossible_holds : EnvelopeImpossible := by
  intro C₀ hC₀
  refine ⟨100 * C₀, by positivity, ?_⟩
  intro ε b L A g hε hb hbL hS ω hω F hF c hc1 hc2 hcover
  set K := C₀ * ε with hKdef
  have hK : 0 < K := mul_pos hC₀ hε
  have hb0 : 0 < b := by linarith
  have hL : 0 < L := hb0.trans_le hbL
  set e := c + L / 2 with he
  have hce : c ≤ e := by linarith
  have habs : ∀ u ∈ Icc c e, |u| ≤ L := fun u hu => abs_le.2 ⟨hc1.trans hu.1, hu.2.trans hc2⟩
  have hcov : ∀ u ∈ Icc c e, ∃ p ∈ F, b / 2 ≤ cone p u := by
    intro u hu
    obtain ⟨p, hp, h⟩ := hcover u hu
    refine ⟨p, hp, ?_⟩
    unfold cone
    linarith [(hF p hp).2.1]
  obtain ⟨i, hi, hfint, hfle⟩ := envelopeLog_holds F L c e
    (fun p hp => ⟨(hF p hp).1, by linarith [(hF p hp).2.1], (hF p hp).2.2.1⟩) hc1 hce hc2
    (fun u hu => by
      obtain ⟨p, hp, h⟩ := hcov u hu
      exact ⟨p, hp, by linarith⟩)
  set H : ℝ → ℝ := fun u => cone (i u) u with hHdef
  set f : ℝ → ℝ := fun u => Real.log ((i u).2 / cone (i u) u) with hfdef
  have hH : ∀ u ∈ Icc c e, b / 2 ≤ H u ∧ H u ≤ L := by
    intro u hu
    obtain ⟨p, hp, h⟩ := hcov u hu
    refine ⟨h.trans ((hi u hu).2 p hp), ?_⟩
    have := (hF _ (hi u hu).1).2.2.1
    simp only [hHdef, cone]
    linarith [abs_nonneg (u - (i u).1)]
  have hHi : ∀ u ∈ Icc c e, H u ≤ (i u).2 := fun u _ => by
    simp only [hHdef, cone]
    linarith [abs_nonneg (u - (i u).1)]
  have hLip : ∀ u ∈ Icc c e, ∀ v ∈ Icc c e, H v ≤ H u + |u - v| := by
    intro u hu v hv
    have h1 := cone_le_add (i v) v u
    have h2 := (hi u hu).2 _ (hi v hv).1
    rw [abs_sub_comm] at h1
    simp only [hHdef]
    linarith
  have hf0 : ∀ u ∈ Icc c e, 0 ≤ f u := by
    intro u hu
    have h0 : 0 < H u := lt_of_lt_of_le (by positivity) (hH u hu).1
    exact Real.log_nonneg ((one_le_div h0).2 (hHi u hu))
  have hslope : ∀ s ∈ Icc c e, ω * A 0 L + 100 * K - 2 * K - 2 * K * f s ≤ ω * A s (H s) := by
    intro s hs
    obtain ⟨hpF, _⟩ := hi s hs
    obtain ⟨hpt, hpb, hpL, hpJ⟩ := hF _ hpF
    have hHs := hH s hs
    have hs2 : |s| ≤ 2 * L := by linarith [habs s hs]
    have hdist : |s - (i s).1| ≤ (i s).2 := by
      have : 0 < H s := by linarith
      simp only [hHdef, cone] at this
      linarith
    have h1 := (hS (i s).1 (i s).2 s (i s).2 (by linarith) (by linarith) hpL (by linarith)
      (by linarith) (by linarith)).1
    have h2 := (vertical_chain hS hK.le hb0 hs2 (by linarith : b / 4 ≤ H s) (hHi s hs) hpL).1
    have hfs : Real.log ((i s).2 / H s) = f s := rfl
    rw [hfs] at h2
    have hl2 : f s / Real.log 2 ≤ 2 * f s := by
      have hl : 1 / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * f s by have := hf0 s hs; positivity)
      linarith
    have h3 : K * (1 + f s / Real.log 2) ≤ K * (1 + 2 * f s) :=
      mul_le_mul_of_nonneg_left (by linarith) hK.le
    have hJ : 100 * K ≤ ω * (A (i s).1 (i s).2 - A 0 L) := by
      rw [hKdef, ← mul_assoc]
      exact hpJ
    have h4 := abs_le.1 h1
    have h5 := abs_le.1 (h2.trans h3)
    rcases hω with rfl | rfl
    · linarith [h4.1, h4.2, h5.1, h5.2]
    · linarith [h4.1, h4.2, h5.1, h5.2]
  have hcI : c ∈ Icc c e := ⟨le_rfl, hce⟩
  have heI : e ∈ Icc c e := ⟨hce, le_rfl⟩
  have hinc := stream_increment (H := H) (f := f) hS hK.le hb0 hω
    (fun u hu => by linarith [habs u hu]) hH hLip hfint hslope c hcI
    (by
      have := (hH c hcI).2
      linarith)
  have hec : e - c = L / 2 := by rw [he]; ring
  rw [hec] at hinc
  -- the other path, through the height `L`
  have hbL4 : b / 4 ≤ L := by linarith
  have v1 := (vertical_chain hS hK.le hb0 (by linarith [habs c hcI] : |c| ≤ 2 * L)
    (by linarith [(hH c hcI).1] : b / 4 ≤ H c) (hH c hcI).2 le_rfl).2
  have v2 := (vertical_chain hS hK.le hb0 (by linarith [habs e heI] : |e| ≤ 2 * L)
    (by linarith [(hH e heI).1] : b / 4 ≤ H e) (hH e heI).2 le_rfl).2
  have w1 := (hS c L e L (by linarith [habs c hcI]) hbL4 le_rfl
    (by rw [hec, abs_of_pos (by positivity)]; linarith) (by linarith) (by linarith)).2
  have w2 := (hS 0 L c L (by rw [abs_zero]; positivity) hbL4 le_rfl
    (by rw [sub_zero]; linarith [habs c hcI]) (by linarith) (by linarith)).1
  rw [hec] at w1
  have w3 : |A c L * (L / 2) - A 0 L * (L / 2)| ≤ K * (L / 2) := by
    rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < L / 2)]
    exact mul_le_mul_of_nonneg_right w2 (by positivity)
  have hup : |g e (H e) - g c (H c) - A 0 L * (L / 2)| ≤ 6 * (K * L) := by
    have a1 := abs_le.1 v1
    have a2 := abs_le.1 v2
    have a3 := abs_le.1 w1
    have a4 := abs_le.1 w3
    have : 0 ≤ K * L := by positivity
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  have hint : 2 * K * ∫ u in c..e, f u ≤ 2 * K * (4 * L) :=
    mul_le_mul_of_nonneg_left hfle (by positivity)
  have hKL : 0 < K * L := mul_pos hK hL
  have a := abs_le.1 hup
  rcases hω with rfl | rfl
  · linarith [a.1, a.2]
  · linarith [a.1, a.2]

end AlignedRotor

