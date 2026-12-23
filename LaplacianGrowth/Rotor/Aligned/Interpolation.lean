/-
The interpolated fields: the bound for `B`, the weak equation, and the comparison of the averages of `B` and of `b`.
-/
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Interp

/-!
`ErrStarBound_holds`, `InterpWeakEquation_holds` and `InterpolationAverage_holds`.

Both interpolated fields are sums over lattice sites of one product kernel: a tent in one coordinate times the indicator of
a unit interval in the other. The current uses the tent along its own direction, the gradient of the bilinear interpolant
the tent across it, and the two kernels have the same mass and the same first moments.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory

namespace Interpolation

/-! ### The one-dimensional kernels -/

/-- The tent of half width one centred at `c`. -/
def hat (c s : ℝ) : ℝ := max 0 (1 - |s - c|)

/-- The indicator of `[a, a + 1)`. -/
noncomputable def box (a : ℝ) : ℝ → ℝ := (Ico a (a + 1)).indicator fun _ => 1

lemma hat_nonneg (c s : ℝ) : 0 ≤ hat c s := le_max_left _ _

lemma hat_le_one (c s : ℝ) : hat c s ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (s - c)])

lemma box_nonneg (a s : ℝ) : 0 ≤ box a s := indicator_nonneg (fun _ _ => zero_le_one) _

lemma box_le_one (a s : ℝ) : box a s ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _

lemma hat_continuous (c : ℝ) : Continuous (hat c) := by unfold hat; fun_prop

lemma box_measurable (a : ℝ) : Measurable (box a) := measurable_const.indicator measurableSet_Ico

lemma abs_lt_of_hat_ne_zero {c s : ℝ} (h : hat c s ≠ 0) : |s - c| < 1 := by
  by_contra hc
  exact h (max_eq_left (by linarith [not_lt.1 hc]))

lemma mem_of_box_ne_zero {a s : ℝ} (h : box a s ≠ 0) : s ∈ Ico a (a + 1) := mem_of_indicator_ne_zero h

lemma hat_sub (c s r : ℝ) : hat c (s - r) = hat (c + r) s := by
  unfold hat
  rw [show s - r - c = s - (c + r) by ring]

lemma box_sub (a s r : ℝ) : box a (s - r) = box (a + r) s := by
  unfold box
  by_cases h : s - r ∈ Ico a (a + 1)
  · have h' : s ∈ Ico (a + r) (a + r + 1) := ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [indicator_of_mem h, indicator_of_mem h']
  · have h' : s ∉ Ico (a + r) (a + r + 1) := fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
    rw [indicator_of_notMem h, indicator_of_notMem h']

lemma integral_box_mul (a : ℝ) (h : ℝ → ℝ) : ∫ s, box a s * h s = ∫ s in a..a + 1, h s := by
  have e : (fun s => box a s * h s) = (Ico a (a + 1)).indicator h := by
    funext s
    by_cases hs : s ∈ Ico a (a + 1) <;> simp [box, hs]
  rw [e, integral_indicator measurableSet_Ico, intervalIntegral.integral_of_le (by linarith),
    setIntegral_congr_set Ico_ae_eq_Ioc]

lemma integrable_box_mul (a : ℝ) {h : ℝ → ℝ} (hh : Continuous h) : Integrable fun s => box a s * h s := by
  have e : (fun s => box a s * h s) = (Ico a (a + 1)).indicator h := by
    funext s
    by_cases hs : s ∈ Ico a (a + 1) <;> simp [box, hs]
  rw [e, integrable_indicator_iff measurableSet_Ico]
  exact (hh.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self

lemma integral_box (a : ℝ) : ∫ s, box a s = 1 := by
  simpa using integral_box_mul a fun _ => 1

lemma integral_box_id (a : ℝ) : ∫ s, box a s * s = a + 1 / 2 := by
  rw [integral_box_mul a fun s => s, integral_id]
  ring

lemma integral_hat_mul (c : ℝ) (h : ℝ → ℝ) (hh : Continuous h) :
    ∫ s, hat c s * h s = (∫ s in c - 1..c, (s - (c - 1)) * h s) + ∫ s in c..c + 1, (c + 1 - s) * h s := by
  have hsupp : Function.support (fun s => hat c s * h s) ⊆ Ioc (c - 1) (c + 1) := by
    intro s hs
    have h1 := abs_lt.1 (abs_lt_of_hat_ne_zero (left_ne_zero_of_mul hs))
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hc : Continuous fun s => hat c s * h s := (hat_continuous c).mul hh
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupp,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (c - 1) c)
      (hc.intervalIntegrable c (c + 1))]
  congr 1
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    have h1 : hat c s = s - (c - 1) := by
      unfold hat
      rw [abs_of_nonpos (by linarith [hs.2]), max_eq_right (by linarith [hs.1])]
      ring
    simp only [h1]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le (by linarith)] at hs
    have h1 : hat c s = c + 1 - s := by
      unfold hat
      rw [abs_of_nonneg (by linarith [hs.1]), max_eq_right (by linarith [hs.2])]
      ring
    simp only [h1]

lemma integral_hat_zero : ∫ s, hat 0 s = 1 := by
  have h := integral_hat_mul 0 (fun _ => 1) continuous_const
  simp only [mul_one] at h
  rw [h, intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
  simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

lemma integral_hat_zero_id : ∫ s, hat 0 s * s = 0 := by
  have h := integral_neg_eq_self (fun s => hat 0 s * s) volume
  have e : (fun s => hat 0 (-s) * -s) = fun s => -(hat 0 s * s) := by
    funext s
    have : hat 0 (-s) = hat 0 s := by simp [hat]
    rw [this]
    ring
  rw [e, integral_neg] at h
  linarith

lemma integral_hat (c : ℝ) : ∫ s, hat c s = 1 := by
  have e : hat c = fun s => hat 0 (s - c) := by
    funext s
    rw [hat_sub, zero_add]
  rw [e, integral_sub_right_eq_self (hat 0) c, integral_hat_zero]

lemma hat_hasCompactSupport (c : ℝ) : HasCompactSupport (hat c) := by
  refine HasCompactSupport.intro (isCompact_Icc (a := c - 1) (b := c + 1)) fun s hs => ?_
  by_contra h
  have h1 := abs_lt.1 (abs_lt_of_hat_ne_zero h)
  exact hs ⟨by linarith [h1.1], by linarith [h1.2]⟩

lemma integral_hat_id (c : ℝ) : ∫ s, hat c s * s = c := by
  have e : (fun s => hat c s * s) = fun s => (fun r => hat 0 r * (r + c)) (s - c) := by
    funext s
    simp only [hat_sub, zero_add]
    ring
  have i1 : Integrable fun r => hat 0 r * r :=
    ((hat_continuous 0).mul continuous_id).integrable_of_hasCompactSupport (hat_hasCompactSupport 0).mul_right
  have i2 : Integrable fun r => hat 0 r * c :=
    ((hat_continuous 0).mul continuous_const).integrable_of_hasCompactSupport (hat_hasCompactSupport 0).mul_right
  rw [e, integral_sub_right_eq_self (fun r => hat 0 r * (r + c)) c]
  simp only [mul_add]
  rw [integral_add i1 i2, integral_hat_zero_id, integral_mul_const, integral_hat_zero]
  ring

/-- Integration by parts against the tent. -/
lemma hat_by_parts (c : ℝ) (h h' : ℝ → ℝ) (hd : ∀ s, HasDerivAt h (h' s) s) (hc : Continuous h') :
    ∫ s, hat c s * h' s = (∫ s, box c s * h s) - ∫ s, box (c - 1) s * h s := by
  have p1 : ∫ s in c - 1..c, (s - (c - 1)) * h' s =
      (c - (c - 1)) * h c - (c - 1 - (c - 1)) * h (c - 1) - ∫ s in c - 1..c, 1 * h s :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun s => s - (c - 1)) (u' := fun _ => 1)
      (fun s _ => (hasDerivAt_id s).sub_const (c - 1)) (fun s _ => hd s) intervalIntegrable_const
      (hc.intervalIntegrable _ _)
  have p2 : ∫ s in c..c + 1, (c + 1 - s) * h' s =
      (c + 1 - (c + 1)) * h (c + 1) - (c + 1 - c) * h c - ∫ s in c..c + 1, -1 * h s :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun s => c + 1 - s) (u' := fun _ => -1)
      (fun s _ => (hasDerivAt_id s).const_sub (c + 1)) (fun s _ => hd s) intervalIntegrable_const
      (hc.intervalIntegrable _ _)
  rw [integral_hat_mul c h' hc, integral_box_mul, integral_box_mul, p1, p2, show c - 1 + 1 = c by ring]
  simp only [one_mul, neg_mul, intervalIntegral.integral_neg]
  ring

/-! ### Coordinates in the plane -/

/-- The coordinate `k` of a point of the plane. -/
def coord (k : Fin 2) (z : ℂ) : ℝ := if k = 0 then z.re else z.im

/-- The unit vector of the coordinate `k`. -/
def dir (k : Fin 2) : ℂ := if k = 0 then 1 else Complex.I

/-- The point with coordinate `s` in direction `k` and `t` in the other. -/
def mk (k : Fin 2) (s t : ℝ) : ℂ := (s : ℂ) * dir k + (t : ℂ) * dir k.rev

lemma coord_mk (k : Fin 2) (s t : ℝ) : coord k (mk k s t) = s := by
  fin_cases k <;> simp [coord, mk, dir, Fin.rev]

lemma coord_rev_mk (k : Fin 2) (s t : ℝ) : coord k.rev (mk k s t) = t := by
  fin_cases k <;> simp [coord, mk, dir, Fin.rev]

lemma coord_sub_toC (k : Fin 2) (z : ℂ) (x : Z2) : coord k (z - toC x) = coord k z - x k := by
  fin_cases k <;> simp [coord, toC]

lemma coord_gradC (k : Fin 2) (f : ℂ → ℝ) (z : ℂ) : coord k (gradC f z) = fderiv ℝ f z (dir k) := by
  fin_cases k <;> simp [coord, gradC, dir]

lemma clm_coord (L : ℂ →L[ℝ] ℝ) (k : Fin 2) (w : ℂ) :
    L w = coord k w * L (dir k) + coord k.rev w * L (dir k.rev) := by
  have h : w = coord k w • dir k + coord k.rev w • dir k.rev := by
    apply Complex.ext <;> fin_cases k <;> simp [coord, dir, Fin.rev]
  conv_lhs => rw [h]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma norm_le_coord (k : Fin 2) (w : ℂ) : ‖w‖ ≤ |coord k w| + |coord k.rev w| := by
  refine (Complex.norm_le_abs_re_add_abs_im w).trans_eq ?_
  fin_cases k <;> simp [coord, Fin.rev, add_comm]

lemma abs_coord_le (k : Fin 2) (w : ℂ) : |coord k w| ≤ ‖w‖ := by
  unfold coord
  split
  · exact Complex.abs_re_le_norm w
  · exact Complex.abs_im_le_norm w

lemma integral_re_im (F : ℂ → ℝ) : ∫ z, F z = ∫ p : ℝ × ℝ, F ⟨p.1, p.2⟩ :=
  (Complex.volume_preserving_equiv_real_prod.symm.integral_comp' F).symm

lemma integral_coord_mul (k : Fin 2) (f g : ℝ → ℝ) :
    ∫ z, f (coord k z) * g (coord k.rev z) = (∫ s, f s) * ∫ t, g t := by
  rw [integral_re_im, Measure.volume_eq_prod]
  fin_cases k
  · simp only [coord, Fin.rev]
    exact integral_prod_mul f g
  · simp only [coord, Fin.rev]
    rw [mul_comm (∫ s, f s), ← integral_prod_mul g f]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [mul_comm])

lemma integral_mk (k : Fin 2) {F : ℂ → ℝ} (hF : Integrable F) : ∫ z, F z = ∫ t, ∫ s, F (mk k s t) := by
  have hi : Integrable (fun p : ℝ × ℝ => F ⟨p.1, p.2⟩) (volume.prod volume) :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [integral_re_im, Measure.volume_eq_prod]
  fin_cases k
  · rw [integral_prod_symm _ hi]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun s => ?_))
    refine congrArg F (Complex.ext ?_ ?_) <;> simp [mk, dir, Fin.rev]
  · rw [integral_prod _ hi]
    refine integral_congr_ae (ae_of_all _ fun t => integral_congr_ae (ae_of_all _ fun s => ?_))
    refine congrArg F (Complex.ext ?_ ?_) <;> simp [mk, dir, Fin.rev]

/-! ### The product kernel -/

/-- A tent around `c` in coordinate `k` times the indicator of `[a, a + 1)` in the other. -/
noncomputable def ker (k : Fin 2) (c a : ℝ) (w : ℂ) : ℝ := hat c (coord k w) * box a (coord k.rev w)

lemma ker_nonneg (k : Fin 2) (c a : ℝ) (w : ℂ) : 0 ≤ ker k c a w := mul_nonneg (hat_nonneg _ _) (box_nonneg _ _)

lemma ker_le_one (k : Fin 2) (c a : ℝ) (w : ℂ) : ker k c a w ≤ 1 :=
  mul_le_one₀ (hat_le_one _ _) (box_nonneg _ _) (box_le_one _ _)

lemma coord_measurable (k : Fin 2) : Measurable (coord k) := by
  unfold coord
  split
  · exact Complex.measurable_re
  · exact Complex.measurable_im

lemma ker_measurable (k : Fin 2) (c a : ℝ) : Measurable (ker k c a) :=
  ((hat_continuous c).measurable.comp (coord_measurable k)).mul ((box_measurable a).comp (coord_measurable k.rev))

lemma integrable_mul_ker {g : ℂ → ℝ} (hg : Integrable g) (k : Fin 2) (c a : ℝ) (v : ℂ) :
    Integrable fun y => g y * ker k c a (y - v) := by
  refine hg.mul_bdd (c := 1)
    ((ker_measurable k c a).comp (measurable_id.sub_const v)).aestronglyMeasurable (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ker_nonneg _ _ _ _)]
  exact ker_le_one _ _ _ _

lemma norm_le_of_ker_ne_zero {k : Fin 2} {c a : ℝ} (hc : |c| ≤ 1 / 2) (ha : |a| ≤ 1 / 2) {w : ℂ}
    (h : ker k c a w ≠ 0) : ‖w‖ ≤ 3 := by
  have h1 := abs_lt.1 (abs_lt_of_hat_ne_zero (left_ne_zero_of_mul h))
  have h2 := mem_of_box_ne_zero (right_ne_zero_of_mul h)
  have h3 := abs_le.1 hc
  have h4 := abs_le.1 ha
  have e1 : |coord k w| ≤ 3 / 2 := abs_le.2 ⟨by linarith [h1.1, h3.1], by linarith [h1.2, h3.2]⟩
  have e2 : |coord k.rev w| ≤ 3 / 2 := abs_le.2 ⟨by linarith [h2.1, h4.1], by linarith [h2.2, h4.2]⟩
  linarith [norm_le_coord k w]

lemma ker_hasCompactSupport (k : Fin 2) {c a : ℝ} (hc : |c| ≤ 1 / 2) (ha : |a| ≤ 1 / 2) :
    HasCompactSupport (ker k c a) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 3) fun w hw => ?_
  by_contra h
  exact hw (by simpa using norm_le_of_ker_ne_zero hc ha h)

lemma integrable_ker (k : Fin 2) {c a : ℝ} (hc : |c| ≤ 1 / 2) (ha : |a| ≤ 1 / 2) : Integrable (ker k c a) := by
  have h1 : IntegrableOn (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall 0 3) :=
    integrableOn_const (measure_closedBall_lt_top.ne)
  have h2 : Integrable ((Metric.closedBall (0 : ℂ) 3).indicator fun _ => (1 : ℝ)) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 h1
  refine h2.mono' (ker_measurable k c a).aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (ker_nonneg _ _ _ _)]
  by_cases h : ker k c a w = 0
  · rw [h]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  · rw [indicator_of_mem (by simpa using norm_le_of_ker_ne_zero hc ha h)]
    exact ker_le_one _ _ _ _

lemma integral_ker (k : Fin 2) (c a : ℝ) : ∫ w, ker k c a w = 1 := by
  unfold ker
  rw [integral_coord_mul k (hat c) (box a), integral_hat, integral_box, mul_one]

/-- The first moments of the kernel. -/
lemma integral_ker_mul_clm (k : Fin 2) {c a : ℝ} (hc : |c| ≤ 1 / 2) (ha : |a| ≤ 1 / 2) (L : ℂ →L[ℝ] ℝ) :
    ∫ w, ker k c a w * L w = c * L (dir k) + (a + 1 / 2) * L (dir k.rev) := by
  have hi : ∀ j : Fin 2, Integrable fun w => ker k c a w * coord j w := by
    intro j
    refine ((integrable_ker k hc ha).const_mul 3).mono'
      ((ker_measurable k c a).mul (coord_measurable j)).aestronglyMeasurable (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _ _ _)]
    by_cases h : ker k c a w = 0
    · simp [h]
    · rw [mul_comm 3]
      exact mul_le_mul_of_nonneg_left ((abs_coord_le j w).trans (norm_le_of_ker_ne_zero hc ha h)) (ker_nonneg _ _ _ _)
  have m1 : ∫ w, ker k c a w * coord k w = c := by
    have e : (fun w => ker k c a w * coord k w) =
        fun w => (fun s => hat c s * s) (coord k w) * box a (coord k.rev w) := by
      funext w; simp only [ker]; ring
    rw [e, integral_coord_mul k (fun s => hat c s * s) (box a), integral_hat_id, integral_box, mul_one]
  have m2 : ∫ w, ker k c a w * coord k.rev w = a + 1 / 2 := by
    have e : (fun w => ker k c a w * coord k.rev w) =
        fun w => hat c (coord k w) * (fun t => box a t * t) (coord k.rev w) := by
      funext w; simp only [ker]; ring
    rw [e, integral_coord_mul k (hat c) (fun t => box a t * t), integral_hat, integral_box_id, one_mul]
  have e : (fun w => ker k c a w * L w) = fun w =>
      ker k c a w * coord k w * L (dir k) + ker k c a w * coord k.rev w * L (dir k.rev) := by
    funext w
    rw [clm_coord L k w]
    ring
  rw [e, integral_add ((hi k).mul_const _) ((hi k.rev).mul_const _), integral_mul_const, integral_mul_const, m1, m2]

/-- At a point only two sites contribute to a sum against the kernel. -/
lemma sum_ker (F : Z2 → ℝ) (S : Finset Z2) (k : Fin 2) (c a : ℝ) (y : ℂ) (p : Z2) (hp : p k = ⌊coord k y - c⌋)
    (hp' : p k.rev = ⌊coord k.rev y - a⌋) (h1 : p ∈ S) (h2 : p + unitStep k ∈ S) :
    ∑ x ∈ S, F x * ker k c a (y - toC x) =
      (1 - Int.fract (coord k y - c)) * F p + Int.fract (coord k y - c) * F (p + unitStep k) := by
  have hk : k.rev ≠ k := by fin_cases k <;> decide
  have hsk : (p + unitStep k) k = p k + 1 := by simp [unitStep]
  have hsr : (p + unitStep k) k.rev = p k.rev := by simp [unitStep, hk]
  have hne : p ≠ p + unitStep k := by
    intro h
    have := congrFun h k
    rw [hsk] at this
    omega
  have hsub : ({p, p + unitStep k} : Finset Z2) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.1 hx with h | h
    · rwa [h]
    · rwa [Finset.mem_singleton.1 h]
  rw [← Finset.sum_subset hsub, Finset.sum_pair hne]
  · have hb : ∀ q : Z2, q k.rev = p k.rev → box a (coord k.rev (y - toC q)) = 1 := by
      intro q hq
      have h3 := Int.floor_le (coord k.rev y - a)
      have h4 := Int.lt_floor_add_one (coord k.rev y - a)
      rw [← hp'] at h3 h4
      refine indicator_of_mem ?_ _
      rw [coord_sub_toC, hq]
      exact ⟨by linarith, by linarith⟩
    have f0 := Int.fract_nonneg (coord k y - c)
    have f1 := (Int.fract_lt_one (coord k y - c)).le
    have hf : coord k y - c - (p k : ℝ) = Int.fract (coord k y - c) := by rw [Int.fract, hp]
    have v1 : hat c (coord k (y - toC p)) = 1 - Int.fract (coord k y - c) := by
      rw [coord_sub_toC, hat, show coord k y - (p k : ℝ) - c = Int.fract (coord k y - c) by rw [← hf]; ring,
        abs_of_nonneg f0, max_eq_right (by linarith)]
    have v2 : hat c (coord k (y - toC (p + unitStep k))) = Int.fract (coord k y - c) := by
      rw [coord_sub_toC, hat, hsk,
        show coord k y - ((p k + 1 : ℤ) : ℝ) - c = Int.fract (coord k y - c) - 1 by rw [← hf]; push_cast; ring,
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      ring
    simp only [ker, v1, v2, hb p rfl, hb _ hsr]
    ring
  · intro x _ hx
    refine mul_eq_zero_of_right _ ?_
    by_contra h
    have h3 := abs_lt.1 (abs_lt_of_hat_ne_zero (left_ne_zero_of_mul h))
    have h4 := mem_of_box_ne_zero (right_ne_zero_of_mul h)
    rw [coord_sub_toC] at h3 h4
    have hr : x k.rev = p k.rev := by
      rw [hp']
      symm
      rw [Int.floor_eq_iff]
      exact ⟨by linarith [h4.1], by linarith [h4.2]⟩
    have hf := Int.floor_le (coord k y - c)
    have hf' := Int.lt_floor_add_one (coord k y - c)
    rw [← hp] at hf hf'
    have l1 : p k - 1 < x k := by
      have : ((p k : ℝ) - 1) < (x k : ℝ) := by linarith [h3.2]
      exact_mod_cast this
    have l2 : x k < p k + 2 := by
      have : (x k : ℝ) < (p k : ℝ) + 2 := by linarith [h3.1]
      exact_mod_cast this
    have hcase : x k = p k ∨ x k = p k + 1 := by omega
    have hext : ∀ q : Z2, x k = q k → x k.rev = q k.rev → x = q := by
      intro q e1 e2
      funext i
      have : i = k ∨ i = k.rev := by fin_cases i <;> fin_cases k <;> decide
      rcases this with h | h <;> rw [h] <;> assumption
    apply hx
    rcases hcase with h5 | h5
    · exact Finset.mem_insert.2 (Or.inl (hext p h5 hr))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2 (hext _ (h5.trans hsk.symm) (hr.trans hsr.symm)))

/-! ### Sites near a point -/

lemma mem_latBall {z : ℂ} {R : ℝ} {x : Z2} : x ∈ latBall z R ↔ ‖toC x - z‖ ≤ R := by
  unfold latBall
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 := abs_le.1 ((abs_coord_le 0 (toC x - z)).trans h)
  have h2 := abs_le.1 ((abs_coord_le 1 (toC x - z)).trans h)
  simp only [coord, toC, Complex.sub_re, Complex.sub_im, if_true, one_ne_zero, if_false] at h1 h2
  rw [Finset.mem_Icc]
  constructor <;> intro i <;> fin_cases i
  · exact Int.floor_le_iff.2 (show z.re - R < (x 0 : ℝ) + 1 by linarith [h1.1])
  · exact Int.floor_le_iff.2 (show z.im - R < (x 1 : ℝ) + 1 by linarith [h2.1])
  · exact Int.le_ceil_iff.2 (show (x 0 : ℝ) - 1 < z.re + R by linarith [h1.2])
  · exact Int.le_ceil_iff.2 (show (x 1 : ℝ) - 1 < z.im + R by linarith [h2.2])

/-- The base site of the two sites of the current in direction `i` at `y`. -/
noncomputable def baseJ (i : Fin 2) (y : ℂ) : Z2 := ![⌊y.re + 1 / 2⌋, ⌊y.im + 1 / 2⌋] - unitStep i

/-- The corner of the unit square that contains `y`. -/
noncomputable def baseG (y : ℂ) : Z2 := ![⌊y.re⌋, ⌊y.im⌋]

lemma baseJ_apply (i : Fin 2) (y : ℂ) :
    baseJ i y i = ⌊coord i y - 1 / 2⌋ ∧ baseJ i y i.rev = ⌊coord i.rev y - -(1 / 2)⌋ := by
  have h : ∀ r : ℝ, ⌊r - 2⁻¹⌋ = ⌊r + 2⁻¹⌋ - 1 := fun r => by
    rw [show r - 2⁻¹ = r + 2⁻¹ - 1 by ring, Int.floor_sub_one]
  fin_cases i <;> constructor <;> simp [baseJ, coord, unitStep, Fin.rev, h, sub_neg_eq_add]

lemma baseG_apply (k : Fin 2) (y : ℂ) : baseG y k = ⌊coord k y - 0⌋ := by
  fin_cases k <;> simp [baseG, coord]

lemma norm_toC_sub_le {x : Z2} {y : ℂ} {a b : ℝ} (h0 : |(x 0 : ℝ) - y.re| ≤ a) (h1 : |(x 1 : ℝ) - y.im| ≤ b) :
    ‖toC x - y‖ ≤ a + b := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · simpa [toC] using h0
  · simpa [toC] using h1

lemma floor_close (r : ℝ) : |(⌊r⌋ : ℝ) - r| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [Int.floor_le r, Int.lt_floor_add_one r]

lemma near_baseG (y : ℂ) (i : Fin 2) : ‖toC (baseG y) - y‖ ≤ 4 ∧ ‖toC (baseG y + unitStep i) - y‖ ≤ 4 := by
  have h0 := abs_le.1 (floor_close y.re)
  have h1 := abs_le.1 (floor_close y.im)
  have key : ∀ x : Z2, |(x 0 : ℝ) - y.re| ≤ 2 → |(x 1 : ℝ) - y.im| ≤ 2 → ‖toC x - y‖ ≤ 4 :=
    fun x a b => (norm_toC_sub_le a b).trans (by norm_num)
  constructor
  · refine key _ (abs_le.2 ?_) (abs_le.2 ?_) <;> constructor <;> simp [baseG] <;> linarith [h0.1, h0.2, h1.1, h1.2]
  · fin_cases i <;> refine key _ (abs_le.2 ?_) (abs_le.2 ?_) <;> constructor <;> simp [baseG, unitStep] <;>
      linarith [h0.1, h0.2, h1.1, h1.2]

lemma near_baseJ (y : ℂ) (i : Fin 2) : ‖toC (baseJ i y) - y‖ ≤ 4 ∧ ‖toC (baseJ i y + unitStep i) - y‖ ≤ 4 := by
  have h0 := abs_le.1 (floor_close (y.re + 1 / 2))
  have h1 := abs_le.1 (floor_close (y.im + 1 / 2))
  have key : ∀ x : Z2, |(x 0 : ℝ) - y.re| ≤ 2 → |(x 1 : ℝ) - y.im| ≤ 2 → ‖toC x - y‖ ≤ 4 :=
    fun x a b => (norm_toC_sub_le a b).trans (by norm_num)
  have e : baseJ i y + unitStep i = ![⌊y.re + 1 / 2⌋, ⌊y.im + 1 / 2⌋] := by simp [baseJ]
  constructor
  · fin_cases i <;> refine key _ (abs_le.2 ?_) (abs_le.2 ?_) <;> constructor <;> simp [baseJ, unitStep] <;>
      linarith [h0.1, h0.2, h1.1, h1.2]
  · rw [e]
    refine key _ (abs_le.2 ?_) (abs_le.2 ?_) <;> constructor <;> simp <;> linarith [h0.1, h0.2, h1.1, h1.2]

lemma mem_of_near {S : Finset Z2} {y : ℂ} (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) (i : Fin 2) :
    baseJ i y ∈ S ∧ baseJ i y + unitStep i ∈ S ∧ baseG y ∈ S ∧ baseG y + unitStep i ∈ S :=
  ⟨hS _ (near_baseJ y i).1, hS _ (near_baseJ y i).2, hS _ (near_baseG y i).1, hS _ (near_baseG y i).2⟩

/-! ### The two fields as sums over sites -/

/-- `u/4`. -/
noncomputable def quarter (u : Z2 → ℤ) : Z2 → ℝ := fun y => (u y : ℝ) / 4

/-- The vector `c`. -/
noncomputable def drift : Fin 2 → ℝ := ![1 / 2, -1 / 2]

lemma errField_eq (u : Z2 → ℤ) (i : Fin 2) (x : Z2) :
    errField u i x = cur u i x + diff (quarter u) i x - drift i := rfl

lemma coord_curStar (u : Z2 → ℤ) (i : Fin 2) (y : ℂ) :
    coord i (curStar u y) =
      (1 - Int.fract (coord i y - 1 / 2)) * cur u i (baseJ i y) +
        Int.fract (coord i y - 1 / 2) * cur u i (baseJ i y + unitStep i) := by
  have h : ∀ r : ℝ, Int.fract (r - 1 / 2) = Int.fract (r + 1 / 2) := fun r => by
    rw [show r - 1 / 2 = r + 1 / 2 - 1 by ring, Int.fract_sub_one]
  have e : baseJ i y + unitStep i = ![⌊y.re + 1 / 2⌋, ⌊y.im + 1 / 2⌋] := by simp [baseJ]
  rw [e, h]
  fin_cases i <;> rfl

lemma curStar_sum (u : Z2 → ℤ) (i : Fin 2) (y : ℂ) (S : Finset Z2) (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) :
    coord i (curStar u y) = ∑ x ∈ S, (cur u i x : ℝ) * ker i (1 / 2) (-(1 / 2)) (y - toC x) := by
  have hm := mem_of_near hS i
  rw [sum_ker (fun x => (cur u i x : ℝ)) S i (1 / 2) (-(1 / 2)) y (baseJ i y) (baseJ_apply i y).1
    (baseJ_apply i y).2 hm.1 hm.2.1, coord_curStar]

lemma coord_gradC_interp (f : Z2 → ℝ) (i : Fin 2) (y : ℂ) (h0 : Int.fract y.re ≠ 0) (h1 : Int.fract y.im ≠ 0) :
    coord i (gradC (interp f) y) =
      (1 - Int.fract (coord i.rev y - 0)) * diff f i (baseG y) +
        Int.fract (coord i.rev y - 0) * diff f i (baseG y + unitStep i.rev) := by
  have io : ∀ r : ℝ, Int.fract r ≠ 0 → r ∈ Ioo (⌊r⌋ : ℝ) (⌊r⌋ + 1) := fun r hr => by
    refine ⟨lt_of_le_of_ne (Int.floor_le r) fun h => hr ?_, Int.lt_floor_add_one r⟩
    rw [Int.fract, h, sub_self]
  have hg := Interp.gradC_interp f (baseG y) y (by simpa [baseG] using io y.re h0)
    (by simpa [baseG] using io y.im h1)
  rw [hg, sub_zero]
  fin_cases i <;> simp [coord, Fin.rev, baseG, Int.self_sub_floor]

lemma gradC_sum (f : Z2 → ℝ) (i : Fin 2) (y : ℂ) (h0 : Int.fract y.re ≠ 0) (h1 : Int.fract y.im ≠ 0)
    (S : Finset Z2) (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) :
    coord i (gradC (interp f) y) = ∑ x ∈ S, diff f i x * ker i.rev 0 0 (y - toC x) := by
  have hm := mem_of_near hS i.rev
  rw [sum_ker (diff f i) S i.rev 0 0 y (baseG y) (baseG_apply _ y) (baseG_apply _ y) hm.2.2.1 hm.2.2.2,
    coord_gradC_interp f i y h0 h1]

lemma sum_kerJ_one (i : Fin 2) (y : ℂ) (S : Finset Z2) (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) :
    ∑ x ∈ S, ker i (1 / 2) (-(1 / 2)) (y - toC x) = 1 := by
  have hm := mem_of_near hS i
  have h := sum_ker (fun _ => 1) S i (1 / 2) (-(1 / 2)) y (baseJ i y) (baseJ_apply i y).1
    (baseJ_apply i y).2 hm.1 hm.2.1
  simpa using h

lemma sum_kerG_one (i : Fin 2) (y : ℂ) (S : Finset Z2) (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) :
    ∑ x ∈ S, ker i.rev 0 0 (y - toC x) = 1 := by
  have hm := mem_of_near hS i.rev
  have h := sum_ker (fun _ => 1) S i.rev 0 0 y (baseG y) (baseG_apply _ y) (baseG_apply _ y) hm.2.2.1 hm.2.2.2
  simpa using h

lemma coord_errStar (u : Z2 → ℤ) (i : Fin 2) (y : ℂ) :
    coord i (errStar u y) = coord i (curStar u y) + coord i (gradC (interp (quarter u)) y) - drift i := by
  unfold errStar quarter
  fin_cases i <;> simp [coord, drift]

lemma ae_off_grid : ∀ᵐ y : ℂ, Int.fract y.re ≠ 0 ∧ Int.fract y.im ≠ 0 := by
  have h : ∀ᵐ r : ℝ, Int.fract r ≠ 0 := by
    have hc : (range fun n : ℤ => (n : ℝ)).Countable := countable_range _
    filter_upwards [hc.ae_notMem volume] with r hr h0
    exact hr ⟨⌊r⌋, by rw [Int.fract, sub_eq_zero] at h0; exact h0.symm⟩
  have hp : ∀ᵐ p : ℝ × ℝ, Int.fract p.1 ≠ 0 ∧ Int.fract p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)
  exact Complex.volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hp

/-! ### The bound for `B` -/

lemma diff_single {u : Z2 → ℤ} {K : ℝ} {x : Z2} (h : SecondBound u K x) (i k : Fin 2) (a : ℤ) (ha : |a| ≤ 1) :
    |diff (quarter u) i (x + Pi.single k a) - diff (quarter u) i x| ≤ K := by
  have key : ∀ d : Fin 4, |diff (quarter u) i (x + step d) - diff (quarter u) i x| ≤ K := by
    intro d
    fin_cases i
    · simpa [sdiff, diff, quarter, step_zero] using h d 0
    · simpa [sdiff, diff, quarter, step_one] using h d 1
  have hK : 0 ≤ K := (abs_nonneg _).trans (key 0)
  have ha' : a = 0 ∨ a = 1 ∨ a = -1 := by
    rw [abs_le] at ha
    omega
  rcases ha' with h0 | h0 | h0 <;> subst h0
  · simpa using hK
  · fin_cases k
    · have := key 0; rwa [step_zero] at this
    · have := key 1; rwa [step_one] at this
  · fin_cases k
    · have := key 2; rwa [step_two, unitStep, ← Pi.single_neg] at this
    · have := key 3; rwa [step_three, unitStep, ← Pi.single_neg] at this

lemma diff_near {u : Z2 → ℤ} {K : ℝ} {y : Z2} (i : Fin 2) (a b : ℤ) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h0 : SecondBound u K y) (h1 : SecondBound u K (y + Pi.single 0 a)) :
    |diff (quarter u) i (y + Pi.single 0 a + Pi.single 1 b) - diff (quarter u) i y| ≤ 2 * K := by
  have e1 := diff_single h0 i 0 a ha
  have e2 := diff_single h1 i 1 b hb
  generalize diff (quarter u) i = D at e1 e2 ⊢
  have := abs_sub_le (D (y + Pi.single 0 a + Pi.single 1 b)) (D (y + Pi.single 0 a)) (D y)
  linarith

lemma bound_algebra {t s p q X Y W K : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1) (hp : |p| ≤ 3 / 4)
    (hq : |q| ≤ 3 / 4) (hX : |X| ≤ 2 * K) (hY : |Y| ≤ 2 * K) (hW : |W| ≤ K) :
    |(1 - t) * p + t * q - (1 - t) * X - t * Y + s * W| ≤ 3 / 4 + 3 * K := by
  have ht' : (0 : ℝ) ≤ 1 - t := by linarith
  have cvx : ∀ a b M : ℝ, |a| ≤ M → |b| ≤ M → |(1 - t) * a + t * b| ≤ M := by
    intro a b M ha hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ht', abs_of_nonneg ht]
    have := add_le_add (mul_le_mul_of_nonneg_left ha ht') (mul_le_mul_of_nonneg_left hb ht)
    linarith
  have hsW : |s * W| ≤ K := by
    rw [abs_mul, abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hW
  have h1 := cvx p q _ hp hq
  have h2 := cvx X Y _ hX hY
  have e : (1 - t) * p + t * q - (1 - t) * X - t * Y + s * W =
      ((1 - t) * p + t * q) - ((1 - t) * X + t * Y) + s * W := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := abs_sub ((1 - t) * p + t * q) ((1 - t) * X + t * Y)
  linarith

/-- One component of `B`. -/
lemma abs_coord_errStar {u : Z2 → ℤ} {K : ℝ} {z : ℂ} (i : Fin 2) (h0 : Int.fract z.re ≠ 0)
    (h1 : Int.fract z.im ≠ 0) (hs : ∀ x : Z2, ‖toC x - z‖ ≤ 4 → SecondBound u K x) :
    |coord i (errStar u z)| ≤ 3 / 4 + 3 * K := by
  set y := baseG z with hy
  have hfl : ∀ r : ℝ, ⌊r + 1 / 2⌋ - ⌊r⌋ = 0 ∨ ⌊r + 1 / 2⌋ - ⌊r⌋ = 1 := by
    intro r
    have l1 : ⌊r⌋ ≤ ⌊r + 1 / 2⌋ := Int.floor_le_floor (by linarith)
    have l2 : ⌊r + 1 / 2⌋ ≤ ⌊r⌋ + 1 := by
      rw [← Int.floor_add_one]
      exact Int.floor_le_floor (by linarith)
    omega
  set a := ⌊z.re + 1 / 2⌋ - ⌊z.re⌋ with ha
  set b := ⌊z.im + 1 / 2⌋ - ⌊z.im⌋ with hb
  have ha01 : a = 0 ∨ a = 1 := hfl z.re
  have hb01 : b = 0 ∨ b = 1 := hfl z.im
  clear_value a b
  -- the sites of the two currents
  have hx : baseJ i z + unitStep i = y + Pi.single 0 a + Pi.single 1 b := by
    have e0 : baseJ i z + unitStep i = ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] := by simp [baseJ]
    rw [e0]
    funext j
    fin_cases j <;> simp [hy, ha, hb, baseG, Matrix.vecHead, Matrix.vecTail]
  have near : ∀ m : ℤ, |m| ≤ 1 → SecondBound u K (y + Pi.single 0 m) := by
    intro m hm
    refine hs _ ((norm_toC_sub_le (a := 2) (b := 1) ?_ ?_).trans (by norm_num))
    · have h2 := abs_le.1 (floor_close z.re)
      have h3 : -1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1 := by exact_mod_cast abs_le.1 hm
      have e : ((y + Pi.single 0 m : Z2) 0 : ℝ) = ⌊z.re⌋ + m := by simp [hy, baseG]
      rw [e, abs_le]
      constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
    · have e : ((y + Pi.single 0 m : Z2) 1 : ℝ) = ⌊z.im⌋ := by simp [hy, baseG]
      rw [e]
      exact floor_close z.im
  have hy0 : SecondBound u K y := by simpa using near 0 (by simp)
  have ha1 : |a| ≤ 1 := by rcases ha01 with h | h <;> rw [h] <;> simp
  have hb1 : |b| ≤ 1 := by rcases hb01 with h | h <;> rw [h] <;> simp
  have hY : |diff (quarter u) i (baseJ i z + unitStep i) - diff (quarter u) i y| ≤ 2 * K := by
    rw [hx]
    exact diff_near i a b ha1 hb1 hy0 (near a ha1)
  have hX : |diff (quarter u) i (baseJ i z) - diff (quarter u) i y| ≤ 2 * K := by
    have e : baseJ i z = y + Pi.single 0 a + Pi.single 1 b - unitStep i := by
      rw [← hx, add_sub_cancel_right]
    fin_cases i
    · have ha' : |a - 1| ≤ 1 := by rcases ha01 with h | h <;> rw [h] <;> simp
      have e' : baseJ 0 z = y + Pi.single 0 (a - 1) + Pi.single 1 b := by
        refine e.trans ?_
        rw [unitStep, Pi.single_sub]
        abel
      have := diff_near (u := u) (K := K) (y := y) 0 (a - 1) b ha' hb1 hy0 (near _ ha')
      rwa [← e'] at this
    · have hb' : |b - 1| ≤ 1 := by rcases hb01 with h | h <;> rw [h] <;> simp
      have e' : baseJ 1 z = y + Pi.single 0 a + Pi.single 1 (b - 1) := by
        refine e.trans ?_
        rw [unitStep, Pi.single_sub]
        abel
      have := diff_near (u := u) (K := K) (y := y) 1 a (b - 1) ha1 hb' hy0 (near a ha1)
      rwa [← e'] at this
  have hW : |diff (quarter u) i (y + unitStep i.rev) - diff (quarter u) i y| ≤ K :=
    diff_single hy0 i i.rev 1 (by simp)
  have hp := abs_errField_le_three_quarters u i (baseJ i z)
  have hq := abs_errField_le_three_quarters u i (baseJ i z + unitStep i)
  have key : coord i (errStar u z) =
      (1 - Int.fract (coord i z - 1 / 2)) * errField u i (baseJ i z) +
        Int.fract (coord i z - 1 / 2) * errField u i (baseJ i z + unitStep i) -
        (1 - Int.fract (coord i z - 1 / 2)) * (diff (quarter u) i (baseJ i z) - diff (quarter u) i y) -
        Int.fract (coord i z - 1 / 2) * (diff (quarter u) i (baseJ i z + unitStep i) - diff (quarter u) i y) +
        Int.fract (coord i.rev z - 0) * (diff (quarter u) i (y + unitStep i.rev) - diff (quarter u) i y) := by
    rw [coord_errStar, coord_curStar, coord_gradC_interp _ i z h0 h1, errField_eq, errField_eq, ← hy]
    ring
  rw [key]
  exact bound_algebra (Int.fract_nonneg _) (Int.fract_lt_one _).le (Int.fract_nonneg _) (Int.fract_lt_one _).le
    hp hq hX hY hW

/-! ### The weak equation -/

/-- The indicator of the unit square centred at the origin. -/
noncomputable def usq (w : ℂ) : ℝ := box (-(1 / 2)) w.re * box (-(1 / 2)) w.im

lemma usq_eq (k : Fin 2) (w : ℂ) : usq w = box (-(1 / 2)) (coord k w) * box (-(1 / 2)) (coord k.rev w) := by
  fin_cases k
  · rfl
  · simp [usq, coord, Fin.rev, mul_comm]

lemma integrable_usq_mul {φ : ℂ → ℝ} (hφ : Integrable φ) (v : ℂ) : Integrable fun y => usq (y - v) * φ y := by
  have hm : Measurable fun y : ℂ => usq (y - v) := by
    have h1 : Measurable usq :=
      ((box_measurable _).comp Complex.measurable_re).mul ((box_measurable _).comp Complex.measurable_im)
    exact h1.comp (measurable_id.sub_const v)
  refine hφ.bdd_mul (c := 1) hm.aestronglyMeasurable (ae_of_all _ fun y => ?_)
  have h0 : 0 ≤ usq (y - v) := mul_nonneg (box_nonneg _ _) (box_nonneg _ _)
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  exact mul_le_one₀ (box_le_one _ _) (box_nonneg _ _) (box_le_one _ _)

lemma sum_usq_one (y : ℂ) (S : Finset Z2) (hS : ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S) :
    ∑ x ∈ S, usq (y - toC x) = 1 := by
  set p : Z2 := ![⌊y.re + 1 / 2⌋, ⌊y.im + 1 / 2⌋] with hp
  have near : ‖toC p - y‖ ≤ 4 := by
    have h1 := abs_le.1 (floor_close (y.re + 1 / 2))
    have h2 := abs_le.1 (floor_close (y.im + 1 / 2))
    refine (norm_toC_sub_le (a := 2) (b := 2) (abs_le.2 ?_) (abs_le.2 ?_)).trans (by norm_num) <;>
      constructor <;> simp [hp] <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have val : ∀ (r : ℝ) (n : ℤ), box (-(1 / 2)) (r - n) ≠ 0 ↔ n = ⌊r + 1 / 2⌋ := by
    intro r n
    rw [eq_comm, Int.floor_eq_iff]
    constructor
    · intro h
      have := mem_of_box_ne_zero h
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · intro h
      have hm : r - n ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [box, indicator_of_mem hm]
      exact one_ne_zero
  have one : ∀ r : ℝ, box (-(1 / 2)) r ≠ 0 → box (-(1 / 2)) r = 1 := fun r h =>
    indicator_of_mem (mem_of_box_ne_zero h) _
  rw [Finset.sum_eq_single p]
  · have h1 : box (-(1 / 2)) (y.re - p 0) ≠ 0 := (val _ _).2 (by simp [hp])
    have h2 : box (-(1 / 2)) (y.im - p 1) ≠ 0 := (val _ _).2 (by simp [hp])
    have e : usq (y - toC p) = box (-(1 / 2)) (y.re - p 0) * box (-(1 / 2)) (y.im - p 1) := by simp [usq, toC]
    rw [e, one _ h1, one _ h2, one_mul]
  · intro x _ hx
    have e : usq (y - toC x) = box (-(1 / 2)) (y.re - x 0) * box (-(1 / 2)) (y.im - x 1) := by simp [usq, toC]
    rw [e]
    by_contra h
    have h1 := (val _ _).1 (left_ne_zero_of_mul h)
    have h2 := (val _ _).1 (right_ne_zero_of_mul h)
    apply hx
    funext i
    fin_cases i
    · simpa [hp] using h1
    · simpa [hp] using h2
  · exact fun h => absurd (hS p near) h

/-- The derivative of the tent kernel is a difference of two squares. -/
lemma integral_ker_mul_fderiv (x : Z2) (k : Fin 2) (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    ∫ y, fderiv ℝ φ y (dir k) * ker k (1 / 2) (-(1 / 2)) (y - toC x) =
      (∫ y, usq (y - toC (x + unitStep k)) * φ y) - ∫ y, usq (y - toC x) * φ y := by
  have hd : Continuous fun y => fderiv ℝ φ y (dir k) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdc : HasCompactSupport fun y => fderiv ℝ φ y (dir k) := hc.fderiv_apply ℝ (dir k)
  have i1 := integrable_mul_ker (hd.integrable_of_hasCompactSupport hdc) k (1 / 2) (-(1 / 2)) (toC x)
  have hφi := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have i2 := (integrable_usq_mul hφi (toC (x + unitStep k))).sub (integrable_usq_mul hφi (toC x))
  rw [← integral_sub (integrable_usq_mul hφi _) (integrable_usq_mul hφi _), integral_mk k i1,
    integral_mk k (F := fun y => usq (y - toC (x + unitStep k)) * φ y - usq (y - toC x) * φ y) i2]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  set h : ℝ → ℝ := fun s => φ (mk k s t) with hh
  set h' : ℝ → ℝ := fun s => fderiv ℝ φ (mk k s t) (dir k) with hh'
  have hmk : ∀ s, HasDerivAt (fun s => mk k s t) (dir k) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * dir k) (1 * dir k) s := (hasDerivAt_id s).ofReal_comp.mul_const _
    rw [one_mul] at h1
    exact h1.add_const _
  have hmkc : Continuous fun s => mk k s t := by
    unfold mk
    fun_prop
  have hder : ∀ s, HasDerivAt h (h' s) s := fun s =>
    ((hφ.differentiable one_ne_zero) (mk k s t)).hasFDerivAt.comp_hasDerivAt s (hmk s)
  have hcont : Continuous h' := hd.comp hmkc
  have hhc : Continuous h := hφ.continuous.comp hmkc
  have hk : k.rev ≠ k := by fin_cases k <;> decide
  set B : ℝ := box (-(1 / 2) + x k.rev) t with hB
  have c1 : ∀ s, coord k (mk k s t - toC x) = s - x k := fun s => by rw [coord_sub_toC, coord_mk]
  have c2 : ∀ s, coord k.rev (mk k s t - toC x) = t - x k.rev := fun s => by rw [coord_sub_toC, coord_rev_mk]
  have lhs : (fun s => fderiv ℝ φ (mk k s t) (dir k) * ker k (1 / 2) (-(1 / 2)) (mk k s t - toC x)) =
      fun s => B * (hat (1 / 2 + x k) s * h' s) := by
    funext s
    rw [ker, c1, c2, hat_sub, box_sub, ← hB]
    ring
  have rhs : (fun s => usq (mk k s t - toC (x + unitStep k)) * φ (mk k s t) - usq (mk k s t - toC x) * φ (mk k s t)) =
      fun s => B * (box (1 / 2 + x k) s * h s) - B * (box (1 / 2 + x k - 1) s * h s) := by
    funext s
    have e1 : (x + unitStep k) k = x k + 1 := by simp [unitStep]
    have e2 : (x + unitStep k) k.rev = x k.rev := by simp [unitStep, hk]
    have s1 : usq (mk k s t - toC (x + unitStep k)) = box (1 / 2 + x k) s * B := by
      rw [usq_eq k, coord_sub_toC, coord_sub_toC, coord_mk, coord_rev_mk, e1, e2, box_sub, box_sub, ← hB,
        show (-(1 / 2) : ℝ) + ((x k + 1 : ℤ) : ℝ) = 1 / 2 + x k by push_cast; ring]
    have s2 : usq (mk k s t - toC x) = box (1 / 2 + x k - 1) s * B := by
      rw [usq_eq k, c1, c2, box_sub, box_sub, ← hB,
        show (-(1 / 2) : ℝ) + (x k : ℝ) = 1 / 2 + x k - 1 by ring]
    rw [s1, s2]
    ring
  simp only [lhs, rhs]
  rw [integral_const_mul, integral_sub ((integrable_box_mul _ hhc).const_mul B) ((integrable_box_mul _ hhc).const_mul B),
    integral_const_mul, integral_const_mul, hat_by_parts _ h h' hder hcont, mul_sub]

lemma integral_fderiv_dir (φ : ℂ → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) (v : ℂ) :
    ∫ y, fderiv ℝ φ y v = 0 := by
  have hd : Continuous fun y => fderiv ℝ φ y v := (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := (volume : Measure ℂ))
    (f := fun _ => (1 : ℝ)) (g := φ) (v := v)
    (by simp) (by simpa using hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v))
    (by simpa using hφ.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => (hφ.differentiable one_ne_zero) x)
  simpa using h

/-! ### The averaging kernel `ψ` -/

/-- The square `[-1/3, 1/3]²`. -/
def square : Set ℂ := {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3}

lemma square_measurable : MeasurableSet square :=
  ((isClosed_le Complex.continuous_re.abs continuous_const).inter
    (isClosed_le Complex.continuous_im.abs continuous_const)).measurableSet

lemma norm_le_of_mem_square {y : ℂ} (hy : y ∈ square) : ‖y‖ ≤ 2 / 3 :=
  (Complex.norm_le_abs_re_add_abs_im y).trans (by linarith [hy.1, hy.2])

/-- The bump of radius `1/4`. -/
noncomputable def theBump : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

lemma bump_eq : bump = theBump.normed volume := rfl

lemma integrable_square : Integrable (square.indicator fun _ => (1 : ℝ)) := by
  rw [integrable_indicator_iff square_measurable]
  refine integrableOn_const (ne_of_lt ?_)
  refine lt_of_le_of_lt (measure_mono fun y hy => ?_) (measure_closedBall_lt_top (x := (0 : ℂ)) (r := 2 / 3))
  simpa using norm_le_of_mem_square hy

lemma psi_eq_conv : psi = fun z =>
    9 / 4 * convolution (square.indicator fun _ => (1 : ℝ)) bump (ContinuousLinearMap.lsmul ℝ ℝ) volume z := by
  funext z
  unfold psi
  rw [convolution_def]
  congr 1
  rw [show {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3} = square from rfl, ← integral_indicator square_measurable]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hy : y ∈ square <;> simp [hy]

lemma psi_contDiff : ContDiff ℝ 2 psi := by
  rw [psi_eq_conv, bump_eq]
  exact contDiff_const.mul (theBump.hasCompactSupport_normed.contDiff_convolution_right _
    integrable_square.locallyIntegrable theBump.contDiff_normed)

lemma psi_eq_zero {z : ℂ} (hz : 1 < ‖z‖) : psi z = 0 := by
  unfold psi
  rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
  intro y hy
  have h1 := norm_le_of_mem_square (y := y) hy
  have h2 : z - y ∉ Function.support bump := by
    rw [bump_eq, theBump.support_normed_eq, Metric.mem_ball, dist_zero_right]
    have h3 := norm_sub_norm_le z y
    have h4 : theBump.rOut = 1 / 4 := rfl
    rw [h4]
    intro h5
    linarith
  exact Function.notMem_support.1 h2

lemma psi_hasCompactSupport : HasCompactSupport psi := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => psi_eq_zero ?_
  simpa using hz

lemma integral_psi : ∫ z, psi z = 1 := by
  have hb : Integrable bump := by
    rw [bump_eq]
    exact theBump.integrable_normed
  have h1 : ∫ z, square.indicator (fun _ => (1 : ℝ)) z = 4 / 9 := by
    set f : ℝ → ℝ := (Icc (-(1 / 3)) (1 / 3)).indicator fun _ => 1 with hf
    have e : (square.indicator fun _ => (1 : ℝ)) = fun z => f (coord 0 z) * f (coord (0 : Fin 2).rev z) := by
      funext z
      have c0 : coord 0 z = z.re := rfl
      have c1 : coord (0 : Fin 2).rev z = z.im := rfl
      have hm : z ∈ square ↔ z.re ∈ Icc (-(1 / 3) : ℝ) (1 / 3) ∧ z.im ∈ Icc (-(1 / 3) : ℝ) (1 / 3) :=
        and_congr abs_le abs_le
      rw [c0, c1, hf]
      by_cases a : z.re ∈ Icc (-(1 / 3) : ℝ) (1 / 3)
      · by_cases b : z.im ∈ Icc (-(1 / 3) : ℝ) (1 / 3)
        · rw [indicator_of_mem (hm.2 ⟨a, b⟩), indicator_of_mem a, indicator_of_mem b, one_mul]
        · rw [indicator_of_notMem (fun h => b (hm.1 h).2), indicator_of_notMem b, mul_zero]
      · rw [indicator_of_notMem (fun h => a (hm.1 h).1), indicator_of_notMem a, zero_mul]
    have i : ∫ s, f s = 2 / 3 := by
      rw [hf, integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
      norm_num
    rw [e, integral_coord_mul 0 f f, i]
    norm_num
  have h2 : ∫ z, bump z = 1 := by
    rw [bump_eq]
    exact theBump.integral_normed
  rw [psi_eq_conv]
  simp only
  rw [integral_const_mul, integral_convolution _ integrable_square hb, h1, h2]
  norm_num

lemma taylor_of (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 2 ψ) (hsupp : HasCompactSupport ψ) :
    ∃ M : ℝ, 0 < M ∧ (∀ a, ‖fderiv ℝ ψ a‖ ≤ M) ∧
      ∀ a h, |ψ (a + h) - ψ a - fderiv ℝ ψ a h| ≤ M * ‖h‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have d0 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  obtain ⟨M1, hM1⟩ := (hsupp.fderiv ℝ).exists_bound_of_continuous h1.continuous
  obtain ⟨C, hC⟩ := h1.lipschitzWith_of_hasCompactSupport (hsupp.fderiv ℝ) one_ne_zero
  refine ⟨max (max M1 C) 1, lt_max_of_lt_right one_pos,
    fun a => (hM1 a).trans ((le_max_left _ _).trans (le_max_left _ _)), fun a h => ?_⟩
  have hCM : (C : ℝ) ≤ max (max M1 C) 1 := (le_max_right _ _).trans (le_max_left _ _)
  have lip : ∀ x ∈ Metric.closedBall a ‖h‖, ‖fderiv ℝ ψ x - fderiv ℝ ψ a‖ ≤ C * ‖h‖ := by
    intro x hx
    refine (hC.norm_sub_le x a).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  have key := (convex_closedBall a ‖h‖).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) (f := ψ)
    (φ := fderiv ℝ ψ a) (fun x _ => d0 x) lip (Metric.mem_closedBall_self (norm_nonneg _))
    (y := a + h) (by simp [Metric.mem_closedBall, dist_eq_norm])
  rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, ← pow_two] at key
  exact key.trans (mul_le_mul_of_nonneg_right hCM (sq_nonneg _))

lemma psi_taylor : ∃ M : ℝ, 0 < M ∧ (∀ a, ‖fderiv ℝ psi a‖ ≤ M) ∧
    ∀ a h, |psi (a + h) - psi a - fderiv ℝ psi a h| ≤ M * ‖h‖ ^ 2 :=
  taylor_of psi psi_contDiff psi_hasCompactSupport

lemma div_eq_smul' (T : ℝ) (y : ℂ) : y / (T : ℂ) = T⁻¹ • y := by
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

lemma psiT_continuous (T : ℝ) : Continuous (psiT T) :=
  (psi_contDiff.continuous.comp (continuous_id.div_const _)).div_const _

lemma psiT_eq_zero {T : ℝ} (hT : 0 < T) {w : ℂ} (hw : T < ‖w‖) : psiT T w = 0 := by
  unfold psiT
  rw [psi_eq_zero, zero_div]
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, one_lt_div hT]

lemma psiT_integrable {T : ℝ} (hT : 0 < T) (z : ℂ) : Integrable fun y => psiT T (y - z) := by
  refine ((psiT_continuous T).comp (continuous_sub_right z)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_closedBall z T) fun y hy => psiT_eq_zero hT ?_
  simpa [Metric.mem_closedBall, dist_eq_norm] using hy

lemma integral_psiT {T : ℝ} (hT : 0 < T) (z : ℂ) : ∫ y, psiT T (y - z) = 1 := by
  have e : psiT T = fun y => (fun w => psi w / T ^ 2) (T⁻¹ • y) := by
    funext y
    simp only [psiT, div_eq_smul']
  rw [integral_sub_right_eq_self (psiT T) z, e,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun w => psi w / T ^ 2) hT.le, Complex.finrank_real_complex,
    integral_div, integral_psi, smul_eq_mul]
  field_simp

/-- The weight of a site under a kernel, to second order. -/
lemma weight_taylor {M : ℝ} (hM : 0 < M) (h1 : ∀ a, ‖fderiv ℝ psi a‖ ≤ M)
    (h2 : ∀ a h, |psi (a + h) - psi a - fderiv ℝ psi a h| ≤ M * ‖h‖ ^ 2) {T : ℝ} (hT : 0 < T) (z v : ℂ) :
    ∃ L : ℂ →L[ℝ] ℝ, (∀ h, ‖h‖ = 1 → |L h| ≤ M / T ^ 3) ∧
      ∀ (k : Fin 2) (c a : ℝ), |c| ≤ 1 / 2 → |a| ≤ 1 / 2 →
        |(∫ y, psiT T (y - z) * ker k c a (y - v)) - psiT T (v - z) -
          (c * L (dir k) + (a + 1 / 2) * L (dir k.rev))| ≤ 9 * M / T ^ 4 := by
  set A := v - z with hA
  refine ⟨(T ^ 3)⁻¹ • fderiv ℝ psi (A / T), fun h hh => ?_, fun k c a hc ha => ?_⟩
  · have := (fderiv ℝ psi (A / T)).le_opNorm h
    rw [hh, mul_one, Real.norm_eq_abs] at this
    rw [_root_.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (this.trans (h1 _)) (by positivity)
  set L : ℂ →L[ℝ] ℝ := (T ^ 3)⁻¹ • fderiv ℝ psi (A / T) with hL
  have taylor : ∀ w, |psiT T (A + w) - psiT T A - L w| ≤ M * ‖w‖ ^ 2 / T ^ 4 := by
    intro w
    have e1 : (A + w) / (T : ℂ) = A / T + T⁻¹ • w := by rw [add_div, div_eq_smul' T w]
    have e2 : psiT T (A + w) - psiT T A - L w =
        (psi (A / T + T⁻¹ • w) - psi (A / T) - fderiv ℝ psi (A / T) (T⁻¹ • w)) / T ^ 2 := by
      rw [psiT, psiT, e1, hL, _root_.smul_apply, map_smul, smul_eq_mul, smul_eq_mul]
      field_simp
    have e3 : ‖T⁻¹ • w‖ = ‖w‖ / T := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    rw [e2, abs_div, abs_of_pos (by positivity : (0 : ℝ) < T ^ 2), div_le_iff₀ (by positivity)]
    refine (h2 _ _).trans_eq ?_
    rw [e3]
    field_simp
  have hw : ∫ y, psiT T (y - z) * ker k c a (y - v) = ∫ w, psiT T (A + w) * ker k c a w := by
    rw [← integral_add_right_eq_self (fun y => psiT T (y - z) * ker k c a (y - v)) v]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hA, add_sub_cancel_right]
    rw [show w + v - z = v - z + w by ring]
  have ik := integrable_ker k hc ha
  have iP : Integrable fun w => psiT T (A + w) * ker k c a w := by
    have hi : Integrable fun w => psiT T (A + w) := by
      have := psiT_integrable hT (-A)
      simpa only [sub_neg_eq_add, add_comm] using this
    have := integrable_mul_ker hi k c a 0
    simpa only [sub_zero] using this
  have iL : Integrable fun w => ker k c a w * L w := by
    refine (ik.const_mul (‖L‖ * 3)).mono' ((ker_measurable k c a).aestronglyMeasurable.mul
      L.continuous.aestronglyMeasurable) (ae_of_all _ fun w => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ker_nonneg _ _ _ _), mul_comm]
    by_cases h : ker k c a w = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_right ?_ (ker_nonneg _ _ _ _)
      rw [← Real.norm_eq_abs]
      exact (L.le_opNorm w).trans (mul_le_mul_of_nonneg_left (norm_le_of_ker_ne_zero hc ha h) (norm_nonneg _))
  have split : (∫ w, psiT T (A + w) * ker k c a w) - psiT T A - (c * L (dir k) + (a + 1 / 2) * L (dir k.rev)) =
      ∫ w, (psiT T (A + w) * ker k c a w - psiT T A * ker k c a w - ker k c a w * L w) := by
    have i1 : Integrable fun w => psiT T (A + w) * ker k c a w - psiT T A * ker k c a w :=
      iP.sub (ik.const_mul _)
    rw [integral_sub i1 iL, integral_sub iP (ik.const_mul _), integral_const_mul, integral_ker,
      integral_ker_mul_clm k hc ha, mul_one]
  rw [hw, split, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (g := fun w => 9 * M / T ^ 4 * ker k c a w) (ik.const_mul _)
    (ae_of_all _ fun w => ?_)).trans_eq ?_
  · rw [show psiT T (A + w) * ker k c a w - psiT T A * ker k c a w - ker k c a w * L w =
        (psiT T (A + w) - psiT T A - L w) * ker k c a w by ring, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (ker_nonneg _ _ _ _)]
    by_cases h : ker k c a w = 0
    · simp [h]
    · refine mul_le_mul_of_nonneg_right ((taylor w).trans ?_) (ker_nonneg _ _ _ _)
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have h3 : ‖w‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg w, norm_le_of_ker_ne_zero hc ha h]
      exact (mul_le_mul_of_nonneg_left h3 hM.le).trans_eq (mul_comm _ _)
  · rw [integral_const_mul, integral_ker, mul_one]

/-! ### The oscillation of the first differences -/

lemma walk (g : ℤ → ℝ) (K : ℝ) (a b : ℤ) (h : ∀ n, min a b ≤ n → n < max a b → |g (n + 1) - g n| ≤ K) :
    |g b - g a| ≤ K * |(b : ℝ) - a| := by
  wlog hab : a ≤ b generalizing a b
  · have := this b a (by simpa only [min_comm, max_comm] using h) (le_of_not_ge hab)
    rwa [abs_sub_comm, abs_sub_comm (b : ℝ)]
  induction b, hab using Int.leInduction with
  | base => simp
  | succ n hn ih =>
    have h1 := ih fun m hm hm' => h m (by omega) (by omega)
    have h2 := h n (by omega) (by omega)
    have hn' : (a : ℝ) ≤ n := by exact_mod_cast hn
    have e1 : |(n : ℝ) - a| = n - a := abs_of_nonneg (by linarith)
    have e2 : |((n + 1 : ℤ) : ℝ) - a| = n - a + 1 := by
      push_cast
      rw [abs_of_nonneg (by linarith)]
      ring
    rw [e1] at h1
    rw [e2, mul_add, mul_one]
    exact (abs_sub_le _ (g n) _).trans (by linarith)

lemma osc_diff {u : Z2 → ℤ} {K T : ℝ} {z : ℂ} (hK : 0 ≤ K) (hT : 10 ≤ T)
    (hs : ∀ x ∈ latBall z (3 * T), SecondBound u K x) (i : Fin 2) {x : Z2} (hx : x ∈ latBall z (2 * T)) :
    |diff (quarter u) i x - diff (quarter u) i (baseG z)| ≤ K * (5 * T) := by
  have hx' := mem_latBall.1 hx
  have c0 : |(x 0 : ℝ) - z.re| ≤ 2 * T := by
    have := (abs_coord_le 0 (toC x - z)).trans hx'
    simpa [coord, toC] using this
  have c1 : |(x 1 : ℝ) - z.im| ≤ 2 * T := by
    have := (abs_coord_le 1 (toC x - z)).trans hx'
    simpa [coord, toC] using this
  set p : ℤ := ⌊z.re⌋ with hp
  set q : ℤ := ⌊z.im⌋ with hq
  have p1 := floor_close z.re
  have q1 := floor_close z.im
  rw [← hp] at p1
  rw [← hq] at q1
  have between : ∀ (a b n : ℤ) (r B : ℝ), |(a : ℝ) - r| ≤ B → |(b : ℝ) - r| ≤ B → min a b ≤ n → n ≤ max a b →
      |(n : ℝ) - r| ≤ B := by
    intro a b n r B ha hb h1 h2
    rw [abs_le] at ha hb ⊢
    rcases le_total a b with h | h
    · rw [min_eq_left h] at h1
      rw [max_eq_right h] at h2
      have e1 : (a : ℝ) ≤ n := by exact_mod_cast h1
      have e2 : (n : ℝ) ≤ b := by exact_mod_cast h2
      constructor <;> linarith [ha.1, hb.2]
    · rw [min_eq_right h] at h1
      rw [max_eq_left h] at h2
      have e1 : (b : ℝ) ≤ n := by exact_mod_cast h1
      have e2 : (n : ℝ) ≤ a := by exact_mod_cast h2
      constructor <;> linarith [hb.1, ha.2]
  have good : ∀ m n : ℤ, |(m : ℝ) - z.re| ≤ 2 * T → |(n : ℝ) - z.im| ≤ 2 * T → SecondBound u K ![m, n] := by
    intro m n hm hn
    refine hs _ (mem_latBall.2 ?_)
    have h1 : ‖toC ![m, n] - z‖ ^ 2 ≤ (3 * T) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have e1 : (toC ![m, n] - z).re = m - z.re := by simp [toC]
      have e2 : (toC ![m, n] - z).im = n - z.im := by simp [toC]
      rw [e1, e2]
      have a := abs_le.1 hm
      have b := abs_le.1 hn
      nlinarith [a.1, a.2, b.1, b.2]
    exact le_of_pow_le_pow_left₀ two_ne_zero (by linarith) h1
  have w0 : |diff (quarter u) i ![x 0, q] - diff (quarter u) i ![p, q]| ≤ K * |(x 0 : ℝ) - p| := by
    refine walk (fun n => diff (quarter u) i ![n, q]) K p (x 0) fun n h1 h2 => ?_
    have e : (![n + 1, q] : Z2) = ![n, q] + Pi.single 0 1 := by
      funext j; fin_cases j <;> simp
    have hg := good n q (between p (x 0) n z.re (2 * T) (p1.trans (by linarith)) c0 h1 h2.le) (q1.trans (by linarith))
    simp only [e]
    exact diff_single hg i 0 1 (by simp)
  have w1 : |diff (quarter u) i ![x 0, x 1] - diff (quarter u) i ![x 0, q]| ≤ K * |(x 1 : ℝ) - q| := by
    refine walk (fun n => diff (quarter u) i ![x 0, n]) K q (x 1) fun n h1 h2 => ?_
    have e : (![x 0, n + 1] : Z2) = ![x 0, n] + Pi.single 1 1 := by
      funext j; fin_cases j <;> simp
    have hg := good (x 0) n c0 (between q (x 1) n z.im (2 * T) (q1.trans (by linarith)) c1 h1 h2.le)
    simp only [e]
    exact diff_single hg i 1 1 (by simp)
  have ex : (![x 0, x 1] : Z2) = x := by
    funext j; fin_cases j <;> rfl
  rw [ex] at w1
  have d0 : |(x 0 : ℝ) - p| ≤ 2 * T + 1 := by
    have := abs_sub_le (x 0 : ℝ) z.re p
    rw [abs_sub_comm z.re] at this
    linarith
  have d1 : |(x 1 : ℝ) - q| ≤ 2 * T + 1 := by
    have := abs_sub_le (x 1 : ℝ) z.im q
    rw [abs_sub_comm z.im] at this
    linarith
  have hb : baseG z = ![p, q] := rfl
  rw [hb]
  refine (abs_sub_le _ (diff (quarter u) i ![x 0, q]) _).trans ((add_le_add w1 w0).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith) hK

lemma card_latBall_le (z : ℂ) {R : ℝ} (hR : 0 ≤ R) : ((latBall z R).card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  have side : ∀ r : ℝ, (((⌈r + R⌉ + 1 - ⌊r - R⌋).toNat : ℕ) : ℝ) ≤ 2 * R + 3 := by
    intro r
    have h1 := Int.ceil_lt_add_one (r + R)
    have h2 := Int.lt_floor_add_one (r - R)
    have h3 : 0 ≤ ⌈r + R⌉ + 1 - ⌊r - R⌋ := by
      have : ⌊r - R⌋ ≤ ⌈r + R⌉ := (Int.floor_le_floor (by linarith)).trans (Int.floor_le_ceil _)
      omega
    have h4 : (((⌈r + R⌉ + 1 - ⌊r - R⌋).toNat : ℕ) : ℝ) = ((⌈r + R⌉ + 1 - ⌊r - R⌋ : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h3
    rw [h4]
    push_cast
    linarith
  unfold latBall
  refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans ?_
  rw [Pi.card_Icc, Fin.prod_univ_two, Nat.cast_mul, sq]
  simp only [Int.card_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  exact mul_le_mul (side z.re) (side z.im) (Nat.cast_nonneg _) (by linarith)

end Interpolation

open Interpolation

/-- `B` is bounded where the second differences are. -/
theorem ErrStarBound_holds : ErrStarBound := by
  intro K hK
  refine ⟨6 * K + 2, by linarith, fun u z h0 h1 hs => ?_⟩
  have e0 := abs_coord_errStar (u := u) (K := K) 0 h0 h1 hs
  have e1 := abs_coord_errStar (u := u) (K := K) 1 h0 h1 hs
  simp only [coord, if_true, one_ne_zero, if_false] at e0 e1
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- The weak form of `Δ I(u/4) = 1 + div B` where the inflow is one. -/
theorem InterpWeakEquation_holds : InterpWeakEquation := by
  intro u z R hin φ hφ hc hsupp
  set S := latBall z (R + 6) with hS
  set Q : Z2 → ℝ := fun x => ∫ y, usq (y - toC x) * φ y with hQ
  have hφi := hφ.continuous.integrable_of_hasCompactSupport (μ := volume) hc
  have hdi : ∀ i : Fin 2, Integrable fun y => fderiv ℝ φ y (dir i) := fun i =>
    ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (dir i))
  have inS : ∀ y ∈ tsupport φ, ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S := by
    intro y hy x hx
    have h1 := hsupp hy
    rw [Metric.mem_ball, dist_eq_norm] at h1
    rw [hS, mem_latBall]
    linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) y z]
  -- the integrand as a finite sum
  set F : Fin 2 → ℂ → ℝ := fun i y => drift i * fderiv ℝ φ y (dir i) -
    ∑ x ∈ S, (cur u i x : ℝ) * (fderiv ℝ φ y (dir i) * ker i (1 / 2) (-(1 / 2)) (y - toC x)) with hF
  have point : ∀ y, (starRingEnd ℂ (gradC (interp fun x => (u x : ℝ) / 4) y - errStar u y) * gradC φ y).re =
      F 0 y + F 1 y := by
    intro y
    have e : gradC (interp fun x => (u x : ℝ) / 4) y - errStar u y = ⟨1 / 2, -1 / 2⟩ - curStar u y := by
      unfold errStar
      ring
    have part : ∀ i : Fin 2, (drift i - coord i (curStar u y)) * fderiv ℝ φ y (dir i) = F i y := by
      intro i
      by_cases hy : y ∈ tsupport φ
      · rw [curStar_sum u i y S (inS y hy), sub_mul, Finset.sum_mul]
        simp only [hF]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
      · have h0 : fderiv ℝ φ y = 0 := fderiv_of_notMem_tsupport ℝ hy
        simp [hF, h0]
    rw [e, ← part 0, ← part 1]
    simp [Complex.mul_re, coord, dir, drift, gradC]
    ring
  have iterm : ∀ (i : Fin 2) (x : Z2), Integrable fun y =>
      (cur u i x : ℝ) * (fderiv ℝ φ y (dir i) * ker i (1 / 2) (-(1 / 2)) (y - toC x)) := fun i x =>
    (integrable_mul_ker (hdi i) i _ _ _).const_mul _
  have isum : ∀ i : Fin 2, Integrable fun y =>
      ∑ x ∈ S, (cur u i x : ℝ) * (fderiv ℝ φ y (dir i) * ker i (1 / 2) (-(1 / 2)) (y - toC x)) := fun i =>
    integrable_finsetSum _ fun x _ => iterm i x
  have iF : ∀ i, Integrable (F i) := fun i => ((hdi i).const_mul _).sub (isum i)
  have intF : ∀ i : Fin 2, ∫ y, F i y = -∑ x ∈ S, (cur u i x : ℝ) * (Q (x + unitStep i) - Q x) := by
    intro i
    simp only [hF]
    rw [integral_sub ((hdi i).const_mul _) (isum i), integral_const_mul, integral_fderiv_dir φ hφ hc,
      integral_finsetSum _ fun x _ => iterm i x, mul_zero, zero_sub]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun x _ => ?_)
    rw [integral_const_mul, integral_ker_mul_fderiv x i φ hφ hc]
  -- a square that meets the support of `φ` has its centre near `z`
  have Qsupp : ∀ x, Q x ≠ 0 → ‖toC x - z‖ ≤ R + 2 := by
    intro x hx
    obtain ⟨y, hy⟩ : ∃ y, usq (y - toC x) * φ y ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by simp only [hQ, h, integral_zero])
    have h1 := hsupp (subset_tsupport φ (right_ne_zero_of_mul hy))
    rw [Metric.mem_ball, dist_eq_norm] at h1
    have h2 := mem_of_box_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have h3 := mem_of_box_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hy))
    have h4 : ‖y - toC x‖ ≤ 1 := by
      have a1 : |(y - toC x).re| ≤ 1 / 2 := abs_le.2 ⟨h2.1, by linarith [h2.2]⟩
      have a2 : |(y - toC x).im| ≤ 1 / 2 := abs_le.2 ⟨h3.1, by linarith [h3.2]⟩
      linarith [Complex.norm_le_abs_re_add_abs_im (y - toC x)]
    rw [norm_sub_rev] at h4
    linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) y z]
  have mS : ∀ x, ‖toC x - z‖ ≤ R + 6 → x ∈ S := fun x h => by rwa [hS, mem_latBall]
  have shift : ∀ i : Fin 2, ∑ x ∈ S, (cur u i x : ℝ) * (Q (x + unitStep i) - Q x) =
      ∑ x ∈ S, ((cur u i (x - unitStep i) : ℝ) - cur u i x) * Q x := by
    intro i
    have hstep : ∀ x : Z2, ‖toC x - toC (x + unitStep i)‖ ≤ 1 := by
      intro x
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      fin_cases i <;> simp [toC, unitStep]
    have s1 : (Function.support fun x => (cur u i x : ℝ) * Q (x + unitStep i)) ⊆ S := by
      intro x hx
      have h1 := Qsupp _ (right_ne_zero_of_mul hx)
      exact mS x (by linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) (toC (x + unitStep i)) z, hstep x])
    have s2 : (Function.support fun x => (cur u i x : ℝ) * Q x) ⊆ S := fun x hx =>
      mS x (by linarith [Qsupp x (right_ne_zero_of_mul hx)])
    have s3 : (Function.support fun x => (cur u i (x - unitStep i) : ℝ) * Q x) ⊆ S := fun x hx =>
      mS x (by linarith [Qsupp x (right_ne_zero_of_mul hx)])
    have r : ∑ x ∈ S, (cur u i x : ℝ) * Q (x + unitStep i) = ∑ x ∈ S, (cur u i (x - unitStep i) : ℝ) * Q x := by
      rw [← finsum_eq_sum_of_support_subset _ s1, ← finsum_eq_sum_of_support_subset _ s3]
      have h := finsum_comp_equiv (Equiv.addRight (unitStep i))
        (f := fun x => (cur u i (x - unitStep i) : ℝ) * Q x)
      simpa using h
    simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [r]
  have flux : ∑ i : Fin 2, ∑ x ∈ S, (cur u i x : ℝ) * (Q (x + unitStep i) - Q x) = ∑ x ∈ S, Q x := by
    simp only [shift]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : Q x = 0
    · simp [hx]
    · have h1 := hin x (by linarith [Qsupp x hx])
      have h2 := sum_cur_sub u x
      rw [h1] at h2
      have h3 : ∑ i, ((cur u i (x - unitStep i) : ℝ) - cur u i x) = 1 := by
        have h4 : ∑ i, (cur u i (x - unitStep i) - cur u i x) = 1 := by
          have : ∑ i, (cur u i (x - unitStep i) - cur u i x) = -∑ i, (cur u i x - cur u i (x - unitStep i)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, h2]
          ring
        exact_mod_cast h4
      rw [← Finset.sum_mul, h3, one_mul]
  have total : ∑ x ∈ S, Q x = ∫ y, φ y := by
    simp only [hQ]
    rw [← integral_finsetSum _ fun x _ => integrable_usq_mul hφi (toC x)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← Finset.sum_mul]
    by_cases hy : y ∈ tsupport φ
    · rw [sum_usq_one y S (inS y hy), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
  simp only [point]
  rw [integral_add (iF 0) (iF 1), intF 0, intF 1, ← total, ← flux, Fin.sum_univ_two, neg_add]


/-- The averages of `B` and of `b` differ by `C/T`. -/
theorem InterpolationAverage_holds : InterpolationAverage := by
  intro K hK
  obtain ⟨M, hM, hM1, hM2⟩ := psi_taylor
  refine ⟨50 * (2 + 90 * K) * M, by positivity, fun T z u hT hs => ?_⟩
  have hT0 : 0 < T := by linarith
  set S := latBall z (2 * T) with hS
  set ψ : ℂ → ℝ := fun y => psiT T (y - z) with hψ
  have iψ : Integrable ψ := psiT_integrable hT0 z
  have inS : ∀ y, ψ y ≠ 0 → ∀ x : Z2, ‖toC x - y‖ ≤ 4 → x ∈ S := by
    intro y hy x hx
    have h1 : ‖y - z‖ ≤ T := not_lt.1 fun h => hy (psiT_eq_zero hT0 h)
    rw [hS, mem_latBall]
    linarith [norm_sub_le_norm_sub_add_norm_sub (toC x) y z]
  set WJ : Fin 2 → Z2 → ℝ := fun i x => ∫ y, ψ y * ker i (1 / 2) (-(1 / 2)) (y - toC x) with hWJ
  set WG : Fin 2 → Z2 → ℝ := fun i x => ∫ y, ψ y * ker i.rev 0 0 (y - toC x) with hWG
  have iJ : ∀ (i : Fin 2) (x : Z2), Integrable fun y => ψ y * ker i (1 / 2) (-(1 / 2)) (y - toC x) :=
    fun i x => integrable_mul_ker iψ _ _ _ _
  have iG : ∀ (i : Fin 2) (x : Z2), Integrable fun y => ψ y * ker i.rev 0 0 (y - toC x) :=
    fun i x => integrable_mul_ker iψ _ _ _ _
  -- both systems of weights are partitions of unity
  have one : ∀ (W : Z2 → ℝ) (kk : Z2 → ℂ → ℝ), (∀ x, W x = ∫ y, ψ y * kk x y) →
      (∀ x, Integrable fun y => ψ y * kk x y) → (∀ y, ψ y ≠ 0 → ∑ x ∈ S, kk x y = 1) → ∑ x ∈ S, W x = 1 := by
    intro W kk hW hi h1
    simp only [hW]
    rw [← integral_finsetSum _ fun x _ => hi x, ← integral_psiT hT0 z]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only
    rw [← Finset.mul_sum]
    by_cases hy : ψ y = 0
    · have hy' : psiT T (y - z) = 0 := hy
      rw [hy, hy', zero_mul]
    · rw [h1 y hy, mul_one]
  have oneJ : ∀ i, ∑ x ∈ S, WJ i x = 1 := fun i =>
    one (WJ i) (fun x y => ker i (1 / 2) (-(1 / 2)) (y - toC x)) (fun _ => rfl) (iJ i)
      fun y hy => sum_kerJ_one i y S (inS y hy)
  have oneG : ∀ i, ∑ x ∈ S, WG i x = 1 := fun i =>
    one (WG i) (fun x y => ker i.rev 0 0 (y - toC x)) (fun _ => rfl) (iG i)
      fun y hy => sum_kerG_one i y S (inS y hy)
  -- the integrand as a finite sum
  set F : Fin 2 → ℂ → ℝ := fun i y => (∑ x ∈ S, ((cur u i x : ℝ) * (ψ y * ker i (1 / 2) (-(1 / 2)) (y - toC x)) +
      diff (quarter u) i x * (ψ y * ker i.rev 0 0 (y - toC x)))) - drift i * ψ y with hF
  have iterm : ∀ (i : Fin 2) (x : Z2), Integrable fun y =>
      (cur u i x : ℝ) * (ψ y * ker i (1 / 2) (-(1 / 2)) (y - toC x)) +
        diff (quarter u) i x * (ψ y * ker i.rev 0 0 (y - toC x)) := fun i x =>
    ((iJ i x).const_mul _).add ((iG i x).const_mul _)
  have isum : ∀ i : Fin 2, Integrable fun y => ∑ x ∈ S,
      ((cur u i x : ℝ) * (ψ y * ker i (1 / 2) (-(1 / 2)) (y - toC x)) +
        diff (quarter u) i x * (ψ y * ker i.rev 0 0 (y - toC x))) := fun i =>
    integrable_finsetSum _ fun x _ => iterm i x
  have iF : ∀ i, Integrable (F i) := fun i => (isum i).sub (iψ.const_mul _)
  have point : ∀ᵐ y : ℂ, psiT T (y - z) • errStar u y = (F 0 y : ℂ) + (F 1 y : ℂ) * Complex.I := by
    filter_upwards [ae_off_grid] with y hy
    have part : ∀ i : Fin 2, ψ y * coord i (errStar u y) = F i y := by
      intro i
      have e : F i y = ψ y * ((∑ x ∈ S, (cur u i x : ℝ) * ker i (1 / 2) (-(1 / 2)) (y - toC x)) +
          (∑ x ∈ S, diff (quarter u) i x * ker i.rev 0 0 (y - toC x)) - drift i) := by
        simp only [hF]
        rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, mul_comm (ψ y) (drift i)]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
      rw [e]
      by_cases h0 : ψ y = 0
      · rw [h0, zero_mul, zero_mul]
      · rw [coord_errStar, curStar_sum u i y S (inS y h0), gradC_sum _ i y hy.1 hy.2 S (inS y h0)]
    rw [← part 0, ← part 1]
    refine Complex.ext ?_ ?_ <;> simp [coord, hψ]
  have value : ∫ y, psiT T (y - z) • errStar u y =
      ((∫ y, F 0 y : ℝ) : ℂ) + ((∫ y, F 1 y : ℝ) : ℂ) * Complex.I := by
    have a0 : Integrable fun y => ((F 0 y : ℝ) : ℂ) := (iF 0).ofReal
    have a1 : Integrable fun y => ((F 1 y : ℝ) : ℂ) * Complex.I := (iF 1).ofReal.mul_const _
    rw [integral_congr_ae point, integral_add a0 a1, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal]
  have intF : ∀ i : Fin 2, ∫ y, F i y =
      (∑ x ∈ S, ((cur u i x : ℝ) * WJ i x + diff (quarter u) i x * WG i x)) - drift i := by
    intro i
    simp only [hF]
    rw [integral_sub (isum i) (iψ.const_mul _), integral_const_mul, integral_finsetSum _ fun x _ => iterm i x,
      show ∫ y, ψ y = 1 from integral_psiT hT0 z, mul_one]
    refine congrArg (· - drift i) (Finset.sum_congr rfl fun x _ => ?_)
    rw [integral_add ((iJ i x).const_mul _) ((iG i x).const_mul _), integral_const_mul, integral_const_mul]
  -- the error, component by component
  have error : ∀ i : Fin 2, |(∫ y, F i y) - ∑ x ∈ S, psiT T (toC x - z) * errField u i x| ≤
      25 * (2 + 90 * K) * M / T := by
    intro i
    set D0 := diff (quarter u) i (baseG z) with hD0
    set term : Z2 → ℝ := fun x => errField u i x * (WJ i x - psiT T (toC x - z)) +
      (diff (quarter u) i x - D0) * (WG i x - WJ i x) with hterm
    have eq : (∫ y, F i y) - ∑ x ∈ S, psiT T (toC x - z) * errField u i x = ∑ x ∈ S, term x := by
      have split : ∀ x ∈ S, (cur u i x : ℝ) * WJ i x + diff (quarter u) i x * WG i x =
          term x + psiT T (toC x - z) * errField u i x + drift i * WJ i x + D0 * (WG i x - WJ i x) := by
        intro x _
        simp only [hterm, errField_eq]
        ring
      rw [intF, Finset.sum_congr rfl split]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, oneJ, oneG]
      ring
    have bound : ∀ x ∈ S, |term x| ≤ (2 + 90 * K) * M / T ^ 3 := by
      intro x hx
      obtain ⟨L, hL, hW⟩ := weight_taylor hM hM1 hM2 hT0 z (toC x)
      have wj := hW i (1 / 2) (-(1 / 2)) (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]) (by rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
      have wg := hW i.rev 0 0 (by simp) (by simp)
      rw [Fin.rev_rev] at wg
      have mj : (1 / 2 : ℝ) * L (dir i) + (-(1 / 2) + 1 / 2) * L (dir i.rev) = 1 / 2 * L (dir i) := by ring
      have mg : (0 : ℝ) * L (dir i.rev) + (0 + 1 / 2) * L (dir i) = 1 / 2 * L (dir i) := by ring
      rw [mj] at wj
      rw [mg] at wg
      change |WJ i x - psiT T (toC x - z) - 1 / 2 * L (dir i)| ≤ 9 * M / T ^ 4 at wj
      change |WG i x - psiT T (toC x - z) - 1 / 2 * L (dir i)| ≤ 9 * M / T ^ 4 at wg
      have hd : ‖dir i‖ = 1 := by fin_cases i <;> simp [dir]
      have l1 := hL (dir i) hd
      have small : 9 * M / T ^ 4 ≤ M / T ^ 3 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ M * T ^ 3 * (T - 9) := mul_nonneg (by positivity) (by linarith)
        nlinarith [this]
      have j1 : |WJ i x - psiT T (toC x - z)| ≤ 2 * M / T ^ 3 := by
        have h1 := abs_sub_abs_le_abs_sub (WJ i x - psiT T (toC x - z)) (1 / 2 * L (dir i))
        have h2 : |1 / 2 * L (dir i)| ≤ M / T ^ 3 := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          linarith [abs_nonneg (L (dir i))]
        have e : 2 * M / T ^ 3 = M / T ^ 3 + M / T ^ 3 := by ring
        linarith
      have j2 : |WG i x - WJ i x| ≤ 18 * M / T ^ 4 := by
        have h1 := abs_sub_le (WG i x - psiT T (toC x - z)) (1 / 2 * L (dir i)) (WJ i x - psiT T (toC x - z))
        rw [abs_sub_comm (1 / 2 * L (dir i)), sub_sub_sub_cancel_right] at h1
        have e : 18 * M / T ^ 4 = 9 * M / T ^ 4 + 9 * M / T ^ 4 := by ring
        linarith
      have b1 : |errField u i x| ≤ 1 := (abs_errField_le_three_quarters u i x).trans (by norm_num)
      have o1 := osc_diff hK.le hT hs i hx
      rw [← hD0] at o1
      calc |term x| ≤ |errField u i x| * |WJ i x - psiT T (toC x - z)| +
            |diff (quarter u) i x - D0| * |WG i x - WJ i x| := by
            rw [← abs_mul, ← abs_mul]
            exact abs_add_le _ _
        _ ≤ 1 * (2 * M / T ^ 3) + K * (5 * T) * (18 * M / T ^ 4) :=
            add_le_add (mul_le_mul b1 j1 (abs_nonneg _) zero_le_one)
              (mul_le_mul o1 j2 (abs_nonneg _) (by positivity))
        _ = (2 + 90 * K) * M / T ^ 3 := by
            field_simp
            ring
    have card : (S.card : ℝ) ≤ 25 * T ^ 2 := by
      refine (card_latBall_le z (by linarith)).trans ?_
      nlinarith
    rw [eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum bound).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq ?_
    field_simp
  have e0 := error 0
  have e1 := error 1
  rw [value]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have re : ∀ (a b c d : ℝ), ((a : ℂ) + (b : ℂ) * Complex.I - ⟨c, d⟩).re = a - c := by
    intro a b c d; simp
  have im : ∀ (a b c d : ℝ), ((a : ℂ) + (b : ℂ) * Complex.I - ⟨c, d⟩).im = b - d := by
    intro a b c d; simp
  rw [re, im]
  have e : 50 * (2 + 90 * K) * M / T = 25 * (2 + 90 * K) * M / T + 25 * (2 + 90 * K) * M / T := by ring
  linarith

end AlignedRotor

