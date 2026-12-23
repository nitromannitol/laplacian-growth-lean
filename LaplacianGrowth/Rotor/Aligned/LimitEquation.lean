import LaplacianGrowth.Rotor.Aligned.LimitParts
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Comparison

/-!
# The equation in the limit

The lattice identity `Δ U = 1_A + div b` away from the source is summed against a test function in the rescaled coordinates.
Every lattice sum is an integral over unit squares, so no separate Riemann summation is needed.
-/

namespace AlignedRotor

open LaplacianGrowth Filter Set MeasureTheory Metric Topology Complex

namespace Equation

/-! ### Sums over the lattice -/

/-- Lattice points in a bounded disk form a finite set. -/
theorem finite_sites (M : ℝ) : {x : Z2 | ‖toC x‖ ≤ M}.Finite := by
  refine (Set.Finite.pi fun _ : Fin 2 => Set.finite_Icc (-⌈M⌉) ⌈M⌉).subset fun x hx i _ => ?_
  have h : |(x i : ℝ)| ≤ M := by
    fin_cases i
    · exact (abs_re_le_norm (toC x)).trans hx
    · exact (abs_im_le_norm (toC x)).trans hx
  have h1 : |x i| ≤ ⌈M⌉ := by
    exact_mod_cast h.trans (Int.le_ceil M)
  exact abs_le.1 h1

theorem siteOf_eq_iff (w : ℂ) (x : Z2) : siteOf w = x ↔
    w.re ∈ Ico ((x 0 : ℝ) - 1 / 2) ((x 0 : ℝ) + 1 / 2) ∧ w.im ∈ Ico ((x 1 : ℝ) - 1 / 2) ((x 1 : ℝ) + 1 / 2) := by
  have key : ∀ (s : ℝ) (n : ℤ), ⌊s + 1 / 2⌋ = n ↔ s ∈ Ico ((n : ℝ) - 1 / 2) ((n : ℝ) + 1 / 2) := by
    intro s n
    rw [Int.floor_eq_iff, mem_Ico]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [← key, ← key, funext_iff, Fin.forall_fin_two]
  rfl

theorem volume_square (x : Z2) : volume {w : ℂ | siteOf w = x} = 1 := by
  have e : {w : ℂ | siteOf w = x} = Complex.measurableEquivRealProd ⁻¹'
      (Ico ((x 0 : ℝ) - 1 / 2) ((x 0 : ℝ) + 1 / 2) ×ˢ Ico ((x 1 : ℝ) - 1 / 2) ((x 1 : ℝ) + 1 / 2)) := by
    ext w
    exact siteOf_eq_iff w x
  rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ico, Real.volume_Ico]
  have h : ∀ s : ℝ, s + 1 / 2 - (s - 1 / 2) = 1 := fun s => by ring
  rw [h, h, ENNReal.ofReal_one, one_mul]

/-- A finite sum over sites is the integral over the unit squares. -/
theorem tsum_eq_integral (g : Z2 → ℝ) (hg : g.support.Finite) : ∑' x, g x = ∫ w : ℂ, g (siteOf w) := by
  set S := hg.toFinset with hS
  have hm : ∀ x : Z2, MeasurableSet {w : ℂ | siteOf w = x} := fun x =>
    Limit.measurable_siteOf (measurableSet_singleton x)
  have h0 : ∀ x ∉ S, g x = 0 := fun x hx => by
    rw [hS, Finite.mem_toFinset] at hx
    exact Function.notMem_support.1 hx
  have e : (fun w => g (siteOf w)) = fun w => ∑ x ∈ S, {w : ℂ | siteOf w = x}.indicator (fun _ => g x) w := by
    funext w
    by_cases h : siteOf w ∈ S
    · rw [Finset.sum_eq_single_of_mem _ h]
      · rw [indicator_of_mem (show w ∈ {w' : ℂ | siteOf w' = siteOf w} from rfl)]
      · intro x _ hx
        rw [indicator_of_notMem (show w ∉ {w' : ℂ | siteOf w' = x} from fun hc => hx hc.symm)]
    · rw [h0 _ h, Finset.sum_eq_zero]
      intro x hx
      rw [indicator_of_notMem (show w ∉ {w' : ℂ | siteOf w' = x} from fun hc => h (by rw [mem_setOf_eq] at hc; rwa [hc]))]
  have hi : ∀ x ∈ S, Integrable ({w : ℂ | siteOf w = x}.indicator fun _ => g x) := fun x _ =>
    (integrable_indicator_iff (hm x)).2 (integrableOn_const (by rw [volume_square]; exact ENNReal.one_ne_top))
  rw [tsum_eq_sum h0, e, integral_finsetSum S hi]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (hm x), measureReal_def, volume_square, ENNReal.toReal_one, one_smul]

/-! ### The change of coordinates -/

/-- The coordinates of a point of the lattice plane. -/
noncomputable def unframe (r D : ℝ) (ν w : ℂ) : ℂ := (w / ν - r) / (I * D)

theorem frame_unframe {r D : ℝ} {ν : ℂ} (hν : ν ≠ 0) (hD : D ≠ 0) (w : ℂ) : frame r D ν (unframe r D ν w) = w := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hI := I_ne_zero
  unfold frame unframe
  field_simp
  ring

theorem unframe_frame {r D : ℝ} {ν : ℂ} (hν : ν ≠ 0) (hD : D ≠ 0) (z : ℂ) : unframe r D ν (frame r D ν z) = z := by
  have hD' : (D : ℂ) ≠ 0 := by exact_mod_cast hD
  have hI := I_ne_zero
  unfold frame unframe
  field_simp
  ring

theorem unframe_add (r D : ℝ) (ν w u : ℂ) : unframe r D ν (w + u) = unframe r D ν w + u / (ν * (I * D)) := by
  unfold unframe
  rw [← div_div]
  ring

theorem integral_frame {r D : ℝ} {ν : ℂ} (hν : ‖ν‖ = 1) (hD : 0 < D) (F : ℂ → ℝ) :
    ∫ w, F w = D ^ 2 * ∫ z, F (frame r D ν z) := by
  have h1 : ‖ν * I‖ = 1 := by rw [norm_mul, hν, norm_I, mul_one]
  set c : Circle := ⟨ν * I, mem_sphere_zero_iff_norm.2 h1⟩ with hc
  have e : ∀ z, frame r D ν z = ν * r + D • rotation c z := by
    intro z
    rw [rotation_apply, real_smul]
    show ν * ((r : ℂ) + I * D * z) = ν * r + D * (ν * I * z)
    ring
  have h2 : ∫ z, F (frame r D ν z) = ∫ z, F (ν * r + D • z) := by
    simp_rw [e]
    exact (rotation c).measurePreserving.integral_comp (rotation c).toHomeomorph.measurableEmbedding
      fun z => F (ν * r + D • z)
  rw [h2, Measure.integral_comp_smul volume (fun z => F (ν * r + z)), Complex.finrank_real_complex,
    integral_add_left_eq_self F, abs_of_nonneg (by positivity), smul_eq_mul, mul_inv_cancel_left₀ (by positivity)]

theorem norm_toC_siteOf (w : ℂ) : ‖toC (siteOf w) - w‖ ≤ 1 := by
  have h := (siteOf_eq_iff w (siteOf w)).1 rfl
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := h
  refine (norm_le_abs_re_add_abs_im _).trans ?_
  have h1 : |(toC (siteOf w) - w).re| ≤ 1 / 2 := by
    rw [sub_re, abs_le]
    show -(1 / 2 : ℝ) ≤ (siteOf w 0 : ℝ) - w.re ∧ (siteOf w 0 : ℝ) - w.re ≤ 1 / 2
    constructor <;> linarith
  have h2 : |(toC (siteOf w) - w).im| ≤ 1 / 2 := by
    rw [sub_im, abs_le]
    show -(1 / 2 : ℝ) ≤ (siteOf w 1 : ℝ) - w.im ∧ (siteOf w 1 : ℝ) - w.im ≤ 1 / 2
    constructor <;> linarith
  linarith

/-! ### The second difference of a test function -/

theorem trace_rot (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (h : ℂ) :
    B h h + B (I * h) (I * h) = ‖h‖ ^ 2 * (B 1 1 + B I I) := by
  have e1 : h = h.re • (1 : ℂ) + h.im • I := by
    apply Complex.ext <;> simp
  have e2 : I * h = (-h.im) • (1 : ℂ) + h.re • I := by
    apply Complex.ext <;> simp
  have hn : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have key : ∀ a b : ℝ, B (a • (1 : ℂ) + b • I) (a • (1 : ℂ) + b • I)
      = a * a * B 1 1 + a * b * B 1 I + b * a * B I 1 + b * b * B I I := by
    intro a b
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
    ring
  have k1 := key h.re h.im
  have k2 := key (-h.im) h.re
  rw [← e1] at k1
  rw [← e2] at k2
  rw [k1, k2, hn]
  ring

/-- The symmetric second difference against the second derivative. -/
theorem second_difference {φ : ℂ → ℝ} (hφ : ContDiff ℝ 3 φ) (hc : HasCompactSupport φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z h : ℂ,
      |φ (z + h) + φ (z - h) - 2 * φ z - fderiv ℝ (fderiv ℝ φ) z h h| ≤ L * ‖h‖ ^ 3 := by
  have h1 : ContDiff ℝ 2 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ φ)) := h1.fderiv_right (by norm_num)
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have h0 : ∀ z ∉ closedBall (0 : ℂ) R, fderiv ℝ (fderiv ℝ φ) z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h =>
      hz (hR (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h)))
  obtain ⟨K, hK⟩ := h2.lipschitzWith_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) h0) one_ne_zero
  refine ⟨2 * K, by positivity, fun z h => ?_⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ, B = fderiv ℝ (fderiv ℝ φ) := ⟨_, rfl⟩
  rw [← hB] at hK h2 ⊢
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hφ'd : Differentiable ℝ (fderiv ℝ φ) := h1.differentiable two_ne_zero
  have hline : ∀ (s t : ℝ), HasDerivAt (fun t : ℝ => z + (s * t) • h) (s • h) t := by
    intro s t
    simpa using (((hasDerivAt_id t).const_mul s).smul_const h).const_add z
  have hd1 : ∀ (s t : ℝ), HasDerivAt (fun t : ℝ => φ (z + (s * t) • h)) (s * fderiv ℝ φ (z + (s * t) • h) h) t := by
    intro s t
    have := (hφd _).hasFDerivAt.comp_hasDerivAt t (hline s t)
    rwa [map_smul, smul_eq_mul] at this
  have hd2 : ∀ (s t : ℝ), HasDerivAt (fun t : ℝ => fderiv ℝ φ (z + (s * t) • h) h)
      (s * B (z + (s * t) • h) h h) t := by
    intro s t
    have h3 := (hφ'd _).hasFDerivAt.comp_hasDerivAt t (hline s t)
    have h4 := h3.clm_apply (hasDerivAt_const t h)
    refine h4.congr_deriv ?_
    simp only [Function.comp_apply, map_zero, add_zero, map_smul, smul_apply, smul_eq_mul, hB]
  obtain ⟨k', hk'⟩ : ∃ k' : ℝ → ℝ, k' = fun t =>
      fderiv ℝ φ (z + (1 * t) • h) h - fderiv ℝ φ (z + (-1 * t) • h) h - 2 * t * B z h h := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t =>
      φ (z + (1 * t) • h) + φ (z + (-1 * t) • h) - 2 * φ z - t ^ 2 * B z h h := ⟨_, rfl⟩
  have hk1 : ∀ t : ℝ, HasDerivAt k (k' t) t := by
    intro t
    rw [hk]
    have := (((hd1 1 t).add (hd1 (-1) t)).sub_const (2 * φ z)).sub ((hasDerivAt_pow 2 t).mul_const (B z h h))
    refine this.congr_deriv ?_
    simp only [hk', Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have hk2 : ∀ t : ℝ, HasDerivAt k' (B (z + (1 * t) • h) h h + B (z + (-1 * t) • h) h h - 2 * B z h h) t := by
    intro t
    rw [hk']
    have := ((hd2 1 t).sub (hd2 (-1) t)).sub (((hasDerivAt_id t).const_mul 2).mul_const (B z h h))
    refine this.congr_deriv ?_
    ring
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s : ℝ, |s| = 1 → |B (z + (s * t) • h) h h - B z h h| ≤ K * ‖h‖ ^ 3 := by
    intro t ht s hs
    have h3 := hK.dist_le_mul (z + (s * t) • h) z
    rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, hs, one_mul,
      abs_of_nonneg ht.1] at h3
    have h4 : ‖B (z + (s * t) • h) - B z‖ ≤ K * ‖h‖ :=
      h3.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) K.coe_nonneg)
    have h5 := (B (z + (s * t) • h) - B z).le_opNorm₂ h h
    rw [sub_apply, sub_apply, Real.norm_eq_abs] at h5
    refine h5.trans ?_
    have h6 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (norm_nonneg h) (norm_nonneg h))
    nlinarith [h6]
  have hk'b : ∀ t ∈ Icc (0 : ℝ) 1, ‖k' t‖ ≤ 2 * K * ‖h‖ ^ 3 := by
    intro t ht
    have h0 : k' 0 = 0 := by simp [hk']
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := k') (C := 2 * K * ‖h‖ ^ 3) (a := 0) (b := 1)
      (fun t _ => (hk2 t).hasDerivWithinAt) (fun t ht => by
        have ht' := Ico_subset_Icc_self ht
        have a := hbound t ht' 1 (by norm_num)
        have b := hbound t ht' (-1) (by norm_num)
        rw [Real.norm_eq_abs, two_mul (B z h h), add_sub_add_comm]
        refine (abs_add_le _ _).trans ?_
        linarith) t ht
    rw [h0, sub_zero, sub_zero] at this
    exact this.trans (mul_le_of_le_one_right (by positivity) ht.2)
  have hfin := norm_image_sub_le_of_norm_deriv_le_segment' (f := k) (C := 2 * K * ‖h‖ ^ 3) (a := 0) (b := 1)
    (fun t _ => (hk1 t).hasDerivWithinAt) (fun t ht => hk'b t (Ico_subset_Icc_self ht)) 1 (by simp)
  have h0 : k 0 = 0 := by
    simp only [hk, mul_zero, zero_smul, add_zero]
    ring
  rw [h0, sub_zero, sub_zero, mul_one, Real.norm_eq_abs] at hfin
  have e : k 1 = φ (z + h) + φ (z - h) - 2 * φ z - B z h h := by
    simp only [hk, mul_one, one_smul, neg_one_smul, ← sub_eq_add_neg, one_pow, one_mul]
  rwa [e] at hfin

/-- The lattice Laplacian of a test function in the rescaled coordinates. -/
theorem lap_sample {φ : ℂ → ℝ} {L : ℝ} (hL : ∀ z h : ℂ,
    |φ (z + h) + φ (z - h) - 2 * φ z - fderiv ℝ (fderiv ℝ φ) z h h| ≤ L * ‖h‖ ^ 3)
    {r D : ℝ} {ν : ℂ} (hν : ‖ν‖ = 1) (hD : 0 < D) (x : Z2) :
    |D ^ 2 * lap (fun y => φ (unframe r D ν (toC y))) x - lapC φ (unframe r D ν (toC x))| ≤ 2 * L / D := by
  set z := unframe r D ν (toC x) with hz
  set h : ℂ := 1 / (ν * (I * D)) with hh
  have hs : ∀ d : Fin 4, unframe r D ν (toC (x + step d)) = z + (![1, I, -1, -I] : Fin 4 → ℂ) d * h := by
    intro d
    have e : toC (x + step d) = toC x + (![1, I, -1, -I] : Fin 4 → ℂ) d := by
      fin_cases d <;> apply Complex.ext <;> simp [toC, step]
    rw [e, unframe_add, hz, hh, mul_one_div]
  have hn : ‖h‖ = 1 / D := by
    rw [hh, norm_div, norm_one, norm_mul, norm_mul, hν, norm_I, norm_real, Real.norm_of_nonneg hD.le, one_mul,
      one_mul]
  have e : lap (fun y => φ (unframe r D ν (toC y))) x
      = (φ (z + h) + φ (z - h) - 2 * φ z) + (φ (z + I * h) + φ (z - I * h) - 2 * φ z) := by
    simp only [lap, Fin.sum_univ_four, hs, ← hz]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_mul, neg_mul, ← sub_eq_add_neg]
    ring
  have hI : ‖I * h‖ = 1 / D := by rw [norm_mul, norm_I, one_mul, hn]
  have a := hL z h
  have b := hL z (I * h)
  rw [hn] at a
  rw [hI] at b
  have t := trace_rot (fderiv ℝ (fderiv ℝ φ) z) h
  rw [hn] at t
  have el : lapC φ z = D ^ 2 * (fderiv ℝ (fderiv ℝ φ) z h h + fderiv ℝ (fderiv ℝ φ) z (I * h) (I * h)) := by
    rw [t, lapC]
    field_simp
  rw [e, el, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg D)]
  have c : |(φ (z + h) + φ (z - h) - 2 * φ z) + (φ (z + I * h) + φ (z - I * h) - 2 * φ z)
      - (fderiv ℝ (fderiv ℝ φ) z h h + fderiv ℝ (fderiv ℝ φ) z (I * h) (I * h))| ≤ 2 * (L * (1 / D) ^ 3) := by
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ?_
    linarith
  refine (mul_le_mul_of_nonneg_left c (sq_nonneg D)).trans_eq ?_
  field_simp

/-! ### Summation by parts -/

theorem tsum_shift_sub {f g : Z2 → ℝ} (hf : f.support.Finite) (e : Z2) :
    ∑' x, f x * (g x - g (x - e)) = ∑' x, g x * (f x - f (x + e)) := by
  have hfe : (fun x => f (x + e)).support.Finite := hf.preimage (add_left_injective e).injOn
  have s : ∀ a b : Z2 → ℝ, a.support.Finite → Summable fun x => a x * b x := fun a b ha =>
    summable_of_hasFiniteSupport (ha.subset (Function.support_mul_subset_left a b))
  have s' : ∀ a b : Z2 → ℝ, b.support.Finite → Summable fun x => a x * b x := fun a b hb =>
    summable_of_hasFiniteSupport (hb.subset (Function.support_mul_subset_right a b))
  have h1 : ∑' x, f x * g (x - e) = ∑' x, g x * f (x + e) := by
    rw [← (Equiv.addRight e).tsum_eq fun x => f x * g (x - e)]
    refine tsum_congr fun x => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right, mul_comm]
  simp only [mul_sub]
  rw [(s f g hf).tsum_sub (s f _ hf), (s' g f hf).tsum_sub (s' g _ hfe), h1]
  simp only [mul_comm]

theorem tsum_green {ψ U : Z2 → ℝ} (hψ : ψ.support.Finite) : ∑' x, ψ x * lap U x = ∑' x, U x * lap ψ x := by
  have s : ∀ a : Z2 → ℝ, Summable fun x => ψ x * a x := fun a =>
    summable_of_hasFiniteSupport (hψ.subset (Function.support_mul_subset_left ψ a))
  have hshift : ∀ e : Z2, (fun x => ψ (x + e)).support.Finite := fun e => hψ.preimage (add_left_injective e).injOn
  have s' : ∀ (a : Z2 → ℝ) (e : Z2), Summable fun x => a x * ψ (x + e) := fun a e =>
    summable_of_hasFiniteSupport ((hshift e).subset (Function.support_mul_subset_right a _))
  have s0 : ∀ a : Z2 → ℝ, Summable fun x => a x * ψ x := fun a => (s a).congr fun x => mul_comm _ _
  -- each direction turns into the opposite one
  have key : ∀ e : Z2, ∑' x, ψ x * (U (x + e) - U x) = ∑' x, U x * (ψ (x + -e) - ψ x) := by
    intro e
    have h1 : ∑' x, ψ x * U (x + e) = ∑' x, U x * ψ (x + -e) := by
      rw [← (Equiv.addRight (-e)).tsum_eq fun x => ψ x * U (x + e)]
      refine tsum_congr fun x => ?_
      simp only [Equiv.coe_addRight, neg_add_cancel_right, mul_comm]
    simp only [mul_sub]
    rw [(s _).tsum_sub (s _), (s' U (-e)).tsum_sub (s0 U), h1]
    simp only [mul_comm]
  have hop : ∀ d : Fin 4, -step d = step (d + 2) := by
    intro d
    fin_cases d <;> (funext i; fin_cases i <;> rfl)
  have e1 : ∑' x, ψ x * lap U x = ∑ d : Fin 4, ∑' x, ψ x * (U (x + step d) - U x) := by
    simp only [lap, Finset.mul_sum]
    exact Summable.tsum_finsetSum fun d _ => s _
  have e2 : ∑' x, U x * lap ψ x = ∑ d : Fin 4, ∑' x, U x * (ψ (x + step d) - ψ x) := by
    simp only [lap, Finset.mul_sum]
    refine Summable.tsum_finsetSum fun d _ => ?_
    exact ((s' U (step d)).sub (s0 U)).congr fun x => (mul_sub _ _ _).symm
  rw [e1, e2]
  simp_rw [key, hop]
  exact Equiv.sum_comp (Equiv.addRight (2 : Fin 4)) fun d => ∑' x, U x * (ψ (x + step d) - ψ x)

/-- The summed identity: `∑ U Δψ = ∑_A ψ + ∑ b · (-∇ψ)` for `ψ` of finite support vanishing at the source. -/
theorem identity (G : Agg) {ψ : Z2 → ℝ} (hψ : ψ.support.Finite) (h0 : ψ 0 = 0) :
    ∑' x, G.U x * lap ψ x = (∑' x, ψ x * G.A.indicator (fun _ => (1 : ℝ)) x)
      + ∑ i : Fin 2, ∑' x, errField (fun y => (G.v y : ℤ)) i x * (ψ x - ψ (x + unitStep i)) := by
  set u : Z2 → ℤ := fun y => (G.v y : ℤ) with hu
  have hU : G.U = fun y => (u y : ℝ) / 4 := by
    funext y
    simp [Agg.U, hu]
  have s : ∀ a : Z2 → ℝ, Summable fun x => ψ x * a x := fun a =>
    summable_of_hasFiniteSupport (hψ.subset (Function.support_mul_subset_left ψ a))
  have hpt : ∀ x, ψ x * lap G.U x = ψ x * G.A.indicator (fun _ => (1 : ℝ)) x
      + ∑ i : Fin 2, ψ x * (errField u i x - errField u i (x - unitStep i)) := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp [h0]
    have h1 := (StackField_holds u).2.2 x
    have h2 : inflow u x = G.A.indicator (fun _ => (1 : ℤ)) x := by
      have := AggregateInflow_holds G.n G.A G.v G.isAgg x
      rwa [if_neg hx, sub_zero] at this
    have h3 : (inflow u x : ℝ) = G.A.indicator (fun _ => (1 : ℝ)) x := by
      rw [h2]
      by_cases h : x ∈ G.A
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    rw [hU, h1, h3, divg, mul_add, Finset.mul_sum]
  rw [← tsum_green hψ, tsum_congr hpt]
  have s2 : ∀ i : Fin 2, Summable fun x => ψ x * (errField u i x - errField u i (x - unitStep i)) := fun i => s _
  rw [(s _).tsum_add (summable_sum fun i _ => s2 i), Summable.tsum_finsetSum fun i _ => s2 i]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => tsum_shift_sub hψ (unitStep i))

/-- The centre of the unit square of a point is within `1 / D` of the point, in the rescaled frame. -/
lemma norm_unframe_siteOf_sub_le {r D : ℝ} {ν : ℂ} (hν : ‖ν‖ = 1) (hD : 0 < D) (z : ℂ) :
    ‖unframe r D ν (toC (siteOf (frame r D ν z))) - z‖ ≤ 1 / D := by
  have hν0 : ν ≠ 0 := fun hc => by simp [hc] at hν
  have h1 : unframe r D ν (toC (siteOf (frame r D ν z))) - z
      = (toC (siteOf (frame r D ν z)) - frame r D ν z) / (ν * (I * D)) := by
    have h2 := unframe_add r D ν (frame r D ν z) (toC (siteOf (frame r D ν z)) - frame r D ν z)
    rw [add_sub_cancel, unframe_frame hν0 hD.ne'] at h2
    rw [h2, add_sub_cancel_left]
  rw [h1, norm_div, norm_mul, norm_mul, hν, norm_I, norm_real, Real.norm_of_nonneg hD.le, one_mul, one_mul]
  exact div_le_div_of_nonneg_right (norm_toC_siteOf _) hD.le

/-- A lattice step has length `1 / D` in the rescaled frame. -/
lemma norm_unframe_step_sub {r D : ℝ} {ν : ℂ} (hν : ‖ν‖ = 1) (hD : 0 < D) (x : Z2) (d : Fin 4) :
    ‖unframe r D ν (toC (x + step d)) - unframe r D ν (toC x)‖ = 1 / D := by
  have h1 : toC (x + step d) = toC x + toC (step d) := by
    apply Complex.ext <;> simp [toC]
  have h2 : ‖toC (step d)‖ = 1 := by
    have e : toC (step d) = (![1, I, -1, -I] : Fin 4 → ℂ) d := by
      fin_cases d <;> apply Complex.ext <;> simp [toC, step]
    rw [e]
    fin_cases d <;> simp
  rw [h1, unframe_add, add_sub_cancel_left, norm_div, norm_mul, norm_mul, hν, norm_I, norm_real,
    Real.norm_of_nonneg hD.le, one_mul, one_mul, h2]

/-- Green's identity for an aggregate, written with integrals in the rescaled frame. -/
lemma integral_identity (G : Agg) {ν : ℂ} (hν : ‖ν‖ = 1) {ψ : Z2 → ℝ} (hfin : ψ.support.Finite) (h0 : ψ 0 = 0) :
    ∫ z, G.U (siteOf (frame G.r G.D ν z)) * lap ψ (siteOf (frame G.r G.D ν z))
      = (∫ z, occ G ν z * ψ (siteOf (frame G.r G.D ν z)))
        + ∑ i : Fin 2, ∫ z, errField (fun y => (G.v y : ℤ)) i (siteOf (frame G.r G.D ν z))
          * (ψ (siteOf (frame G.r G.D ν z)) - ψ (siteOf (frame G.r G.D ν z) + unitStep i)) := by
  have hD0 : 0 < G.D := by linarith [Limit.hundred_le_D G]
  set s : ℂ → Z2 := fun z => siteOf (frame G.r G.D ν z) with hs
  change ∫ z, G.U (s z) * lap ψ (s z) = (∫ z, occ G ν z * ψ (s z))
    + ∑ i : Fin 2, ∫ z, errField (fun y => (G.v y : ℤ)) i (s z) * (ψ (s z) - ψ (s z + unitStep i))
  have hsum : ∀ g : Z2 → ℝ, g.support.Finite → ∑' x, g x = G.D ^ 2 * ∫ z, g (s z) := by
    intro g hg
    rw [tsum_eq_integral g hg, integral_frame (r := G.r) hν hD0]
  have h := identity G hfin h0
  have hlapfin : (lap (ψ)).support.Finite := by
    have h1 : ∀ e : Z2, (fun x => ψ (x + e)).support.Finite := fun e =>
      hfin.preimage (add_left_injective e).injOn
    refine (Set.Finite.union (Set.finite_iUnion fun d : Fin 4 => h1 (step d)) hfin).subset fun x hx => ?_
    by_contra hc'
    rw [mem_union, not_or, mem_iUnion, not_exists] at hc'
    refine hx (Finset.sum_eq_zero fun d _ => ?_)
    rw [Function.notMem_support.1 (hc'.1 d), Function.notMem_support.1 hc'.2, sub_zero]
  have hE : ∀ i : Fin 2, (fun x => errField (fun y => (G.v y : ℤ)) i x * (ψ x - ψ (x + unitStep i))).support.Finite := by
    intro i
    have h1 : (fun x => ψ (x + unitStep i)).support.Finite := hfin.preimage (add_left_injective _).injOn
    exact (hfin.union h1).subset ((Function.support_mul_subset_right _ _).trans (Function.support_sub _ _))
  rw [hsum (fun x => G.U x * lap (ψ) x) (hlapfin.subset (Function.support_mul_subset_right _ _)),
    hsum (fun x => ψ x * G.A.indicator (fun _ => (1 : ℝ)) x)
      (hfin.subset (Function.support_mul_subset_left _ _))] at h
  simp_rw [hsum _ (hE _)] at h
  rw [← Finset.mul_sum, ← mul_add] at h
  have h2 := mul_left_cancel₀ (pow_ne_zero 2 hD0.ne') h
  have e : ∫ z, occ G ν z * ψ (s z) = ∫ z, ψ (s z) * G.A.indicator (fun _ => (1 : ℝ)) (s z) :=
    integral_congr_ae (Eventually.of_forall fun z => mul_comm _ _)
  rw [e]
  exact h2

/-- The integrals of the odometer against the discrete Laplacian of samples converge to the integral of the limit. -/
lemma tendsto_integral_lap {G : ℕ → Agg} {ν : ℕ → ℂ} {f φ : ℂ → ℝ} {D : ℕ → ℝ} {s : ℕ → ℂ → Z2} {c : ℕ → Z2 → ℂ}
    {R Λ L : ℝ} (hfc : Continuous f) (hu : TendstoLocallyUniformly (fun k => rescaled (G k) (ν k)) f atTop)
    (hlc : Continuous (lapC φ)) (hΛ : ∀ z, ‖lapC φ z‖ ≤ Λ) (hL0 : 0 ≤ L) (hD100 : ∀ k, 100 ≤ D k)
    (hD0 : ∀ k, 0 < D k) (hD1 : Tendsto (fun k => 1 / D k) atTop (𝓝 0))
    (hsm : ∀ (k : ℕ) (g : Z2 → ℝ), Measurable fun z => g (s k z))
    (hclose : ∀ k z, ‖c k (s k z) - z‖ ≤ 1 / D k) (hz : ∀ z, Tendsto (fun k => c k (s k z)) atTop (𝓝 z))
    (hres : ∀ k x, rescaled (G k) (ν k) (c k x) = (G k).U x / D k ^ 2)
    (hlap : ∀ k x, |D k ^ 2 * lap (fun y => φ (c k y)) x - lapC φ (c k x)| ≤ 2 * L / D k)
    (hlap0 : ∀ k z, z ∉ closedBall (0 : ℂ) (R + 1) → lap (fun y => φ (c k y)) (s k z) = 0) :
    Tendsto (fun k => ∫ z, (G k).U (s k z) * lap (fun y => φ (c k y)) (s k z)) atTop (𝓝 (∫ z, f z * lapC φ z)) := by
  set ψ : ℕ → Z2 → ℝ := fun k x => φ (c k x) with hψ
  change ∀ k x, |D k ^ 2 * lap (ψ k) x - lapC φ (c k x)| ≤ 2 * L / D k at hlap
  change ∀ k z, z ∉ closedBall (0 : ℂ) (R + 1) → lap (ψ k) (s k z) = 0 at hlap0
  change Tendsto (fun k => ∫ z, (G k).U (s k z) * lap (ψ k) (s k z)) atTop (𝓝 (∫ z, f z * lapC φ z))
  have hsmall : ∀ k, 1 / D k ≤ 1 / 100 := fun k => one_div_le_one_div_of_le (by norm_num) (hD100 k)
  set box : Set ℂ := closedBall 0 (R + 1) with hbox
  have hboxi : ∀ a : ℝ, Integrable (box.indicator fun _ => a) := fun a =>
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) (R + 2)).exists_bound_of_continuousOn hfc.continuousOn
  have hunif : ∀ᶠ k in atTop, ∀ w ∈ closedBall (0 : ℂ) (R + 2), |rescaled (G k) (ν k) w - f w| ≤ 1 := by
    have h1 := (tendstoLocallyUniformly_iff_forall_isCompact.1 hu) _ (isCompact_closedBall (0 : ℂ) (R + 2))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos] with k hk w hw'
    have := hk w hw'
    rw [dist_comm, Real.dist_eq] at this
    exact this.le
  have hsplit : ∀ k z, (G k).U (s k z) * lap (ψ k) (s k z)
      = rescaled (G k) (ν k) (c k (s k z)) * (D k ^ 2 * lap (ψ k) (s k z)) := by
    intro k z
    rw [hres]
    have := (hD0 k).ne'
    field_simp
  refine tendsto_integral_filter_of_dominated_convergence (box.indicator fun _ => (F + 1) * (Λ + 2 * L))
    (Eventually.of_forall fun k => (hsm k fun x => (G k).U x * lap (ψ k) x).aestronglyMeasurable) ?_ (hboxi _)
    (Eventually.of_forall fun z => ?_)
  · filter_upwards [hunif] with k hk
    refine Eventually.of_forall fun z => ?_
    by_cases hzb : z ∈ box
    swap
    · rw [hlap0 k z hzb, mul_zero, norm_zero, indicator_of_notMem hzb]
    rw [indicator_of_mem hzb, hsplit, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcm : c k (s k z) ∈ closedBall (0 : ℂ) (R + 2) := by
      rw [hbox, mem_closedBall_zero_iff] at hzb
      rw [mem_closedBall_zero_iff]
      have h1 := hclose k z
      have h2 := hsmall k
      have h3 := norm_le_norm_add_norm_sub' (c k (s k z)) z
      linarith
    have h1 : |rescaled (G k) (ν k) (c k (s k z))| ≤ F + 1 := by
      have h2 := hk _ hcm
      have h3 := hF _ hcm
      rw [Real.norm_eq_abs] at h3
      have h4 := abs_sub_abs_le_abs_sub (rescaled (G k) (ν k) (c k (s k z))) (f (c k (s k z)))
      linarith
    have h5 : |D k ^ 2 * lap (ψ k) (s k z)| ≤ Λ + 2 * L := by
      have h2 := hlap k (s k z)
      have h3 := hΛ (c k (s k z))
      rw [Real.norm_eq_abs] at h3
      have h4 := abs_sub_abs_le_abs_sub (D k ^ 2 * lap (ψ k) (s k z)) (lapC φ (c k (s k z)))
      have h6 : 2 * L / D k ≤ 2 * L := div_le_self (by positivity) (by linarith [hD100 k])
      linarith
    exact mul_le_mul h1 h5 (abs_nonneg _) ((abs_nonneg _).trans h1)
  · have h1 : Tendsto (fun k => rescaled (G k) (ν k) (c k (s k z))) atTop (𝓝 (f z)) :=
      hu.tendsto_comp hfc.continuousAt (hz z)
    have h2 : Tendsto (fun k => D k ^ 2 * lap (ψ k) (s k z)) atTop (𝓝 (lapC φ z)) := by
      have h3 : Tendsto (fun k => D k ^ 2 * lap (ψ k) (s k z) - lapC φ (c k (s k z))) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k => hlap k (s k z)) ?_
        have := hD1.const_mul (2 * L)
        rw [mul_zero] at this
        simpa only [mul_one_div] using this
      have h4 := h3.add ((hlc.tendsto z).comp (hz z))
      rw [zero_add] at h4
      exact h4.congr fun k => by simp
    exact (h1.mul h2).congr fun k => (hsplit k z).symm

end Equation

open Equation in
theorem LimitEquation_holds : LimitEquation := by
  intro G ν hB f ρ hfc hρm hρ hu hw φ hφ
  obtain ⟨R, hR0, hRs⟩ : ∃ R : ℝ, 0 < R ∧ tsupport φ ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hφ.compact.isCompact.isBounded.subset_closedBall 0
    exact ⟨max R 1, lt_max_of_lt_right one_pos, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  have hφ0 : ∀ z : ℂ, R < ‖z‖ → φ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => not_le.2 hz (mem_closedBall_zero_iff.1 (hRs h))
  have hφ3 : ContDiff ℝ 3 φ := hφ.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hφ2 : ContDiff ℝ 2 φ := hφ3.of_le (by norm_num)
  have hlc : Continuous (lapC φ) := by
    have h : Continuous (fderiv ℝ (fderiv ℝ φ)) :=
      (hφ2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
    exact ((h.clm_apply continuous_const).clm_apply continuous_const).add
      ((h.clm_apply continuous_const).clm_apply continuous_const)
  have hl0 : ∀ z : ℂ, R < ‖z‖ → lapC φ z = 0 := by
    intro z hz
    have h : fderiv ℝ (fderiv ℝ φ) z = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      not_le.2 hz (mem_closedBall_zero_iff.1 (hRs (tsupport_fderiv_subset ℝ (tsupport_fderiv_subset ℝ h))))
    simp [lapC, h]
  obtain ⟨Λ, hΛ⟩ := hlc.bounded_above_of_compact_support
    (HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) R) fun z hz =>
      hl0 z (not_le.1 (mt mem_closedBall_zero_iff.2 hz)))
  obtain ⟨L, hL0, hL⟩ := second_difference hφ3 hφ.compact
  obtain ⟨K, hK⟩ := (hφ2.of_le (by norm_num) : ContDiff ℝ 1 φ).lipschitzWith_of_hasCompactSupport hφ.compact
    one_ne_zero
  -- the sites of the unit squares and their coordinates
  set D : ℕ → ℝ := fun k => (G k).D with hD
  have hD100 : ∀ k, 100 ≤ D k := fun k => Limit.hundred_le_D (G k)
  have hD0 : ∀ k, 0 < D k := fun k => by linarith [hD100 k]
  have hν0 : ∀ k, ν k ≠ 0 := fun k => by
    have h := hB.unit k
    exact fun hc => by simp [hc] at h
  set s : ℕ → ℂ → Z2 := fun k z => siteOf (frame (G k).r (D k) (ν k) z) with hs
  set c : ℕ → Z2 → ℂ := fun k x => unframe (G k).r (D k) (ν k) (toC x) with hc
  set ψ : ℕ → Z2 → ℝ := fun k x => φ (c k x) with hψ
  have hsm : ∀ (k : ℕ) (g : Z2 → ℝ), Measurable fun z => g (s k z) := by
    intro k g
    have h1 : Measurable fun z => frame (G k).r (D k) (ν k) z := by
      unfold frame
      fun_prop
    exact (measurable_of_countable g).comp (Limit.measurable_siteOf.comp h1)
  have hclose : ∀ k z, ‖c k (s k z) - z‖ ≤ 1 / D k := fun k z =>
    norm_unframe_siteOf_sub_le (hB.unit k) (hD0 k) z
  have hsmall : ∀ k, 1 / D k ≤ 1 / 100 := fun k => one_div_le_one_div_of_le (by norm_num) (hD100 k)
  have hD1 : Tendsto (fun k => 1 / D k) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp hB.large
  have hz : ∀ z, Tendsto (fun k => c k (s k z)) atTop (𝓝 z) := fun z =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => hclose k z) hD1)
  have hfin : ∀ k, (ψ k).support.Finite := by
    intro k
    refine (finite_sites (‖ν k‖ * (|(G k).r| + D k * R))).subset fun x hx => ?_
    have h1 : ‖c k x‖ ≤ R := not_lt.1 fun h => hx (hφ0 _ h)
    have h2 : toC x = frame (G k).r (D k) (ν k) (c k x) := (frame_unframe (hν0 k) (hD0 k).ne' _).symm
    show ‖toC x‖ ≤ ‖ν k‖ * (|(G k).r| + D k * R)
    rw [h2, frame, norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
    rw [norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_I, one_mul, norm_real,
      Real.norm_of_nonneg (hD0 k).le]
    have := mul_le_mul_of_nonneg_left h1 (hD0 k).le
    linarith
  -- the source lies outside the support
  have hsource : ∀ᶠ k in atTop, ψ k 0 = 0 := by
    filter_upwards [hB.small.eventually_lt_const (show (0 : ℝ) < 1 / (R + 1) by positivity)] with k hk
    refine hφ0 _ ?_
    have hr := Limit.r_pos (G k)
    have h1 : ‖c k 0‖ = (G k).r / D k := by
      have e : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
      rw [hc]
      simp only [unframe, e, zero_div, zero_sub]
      rw [norm_div, norm_neg, norm_mul, norm_I, one_mul, norm_real, norm_real, Real.norm_of_nonneg hr.le,
        Real.norm_of_nonneg (hD0 k).le]
    rw [h1, lt_div_iff₀ (hD0 k)]
    rw [div_lt_div_iff₀ hr (by positivity), one_mul] at hk
    have h2 : (G k).D * (R + 1) < (G k).r := by simpa only [one_mul, hD] using hk
    nlinarith [hD0 k, show D k = (G k).D from rfl]
  -- the three integrals
  set Lk : ℕ → ℝ := fun k => ∫ z, (G k).U (s k z) * lap (ψ k) (s k z) with hLk
  set Ok : ℕ → ℝ := fun k => ∫ z, occ (G k) (ν k) z * ψ k (s k z) with hOk
  set Ek : Fin 2 → ℕ → ℝ := fun i k => ∫ z, errField (fun y => ((G k).v y : ℤ)) i (s k z)
    * (ψ k (s k z) - ψ k (s k z + unitStep i)) with hEk
  have heq : ∀ᶠ k in atTop, Lk k = Ok k + ∑ i, Ek i k := by
    filter_upwards [hsource] with k hk
    exact integral_identity (G k) (hB.unit k) (hfin k) hk
  -- dominating function
  set box : Set ℂ := closedBall 0 (R + 1) with hbox
  have hboxi : ∀ a : ℝ, Integrable (box.indicator fun _ => a) := fun a =>
    (integrable_indicator_iff measurableSet_closedBall).2 (integrableOn_const measure_closedBall_lt_top.ne)
  have hfar : ∀ k z, z ∉ box → ∀ w : ℂ, ‖w - c k (s k z)‖ ≤ 1 / D k → R < ‖w‖ := by
    intro k z hzb w hw'
    rw [hbox, mem_closedBall_zero_iff, not_le] at hzb
    have h1 := hclose k z
    have h2 := hsmall k
    have h3 : ‖z - w‖ ≤ 1 / D k + 1 / D k := by
      refine (norm_sub_le_norm_sub_add_norm_sub z (c k (s k z)) w).trans (add_le_add ?_ ?_)
      · rwa [norm_sub_rev]
      · rwa [norm_sub_rev]
    have h4 := norm_le_norm_add_norm_sub' z w
    linarith
  have hstep : ∀ (k : ℕ) (x : Z2) (d : Fin 4), ‖c k (x + step d) - c k x‖ = 1 / D k := fun k x d =>
    norm_unframe_step_sub (hB.unit k) (hD0 k) x d
  -- the Laplacian side
  have hL_lim : Tendsto Lk atTop (𝓝 (∫ z, f z * lapC φ z)) := by
    have hres : ∀ k x, rescaled (G k) (ν k) (c k x) = (G k).U x / D k ^ 2 := by
      intro k x
      rw [rescaled, hc]
      simp only
      rw [frame_unframe (hν0 k) (hD0 k).ne', Limit.interp_site]
    have hlap : ∀ k x, |D k ^ 2 * lap (ψ k) x - lapC φ (c k x)| ≤ 2 * L / D k := fun k x =>
      lap_sample hL (hB.unit k) (hD0 k) x
    have hlap0 : ∀ k z, z ∉ box → lap (ψ k) (s k z) = 0 := by
      intro k z hzb
      refine Finset.sum_eq_zero fun d _ => ?_
      have h1 : ψ k (s k z + step d) = 0 := hφ0 _ (hfar k z hzb _ (hstep k _ d).le)
      have h2 : ψ k (s k z) = 0 := hφ0 _ (hfar k z hzb _ (by
        rw [sub_self, norm_zero]
        exact (one_div_pos.2 (hD0 k)).le))
      rw [h1, h2, sub_zero]
    exact tendsto_integral_lap (c := c) (s := s) hfc hu hlc hΛ hL0 hD100 hD0 hD1 hsm hclose hz hres hlap hlap0
  -- the occupancy side
  have hφi : Integrable φ := hφ2.continuous.integrable_of_hasCompactSupport hφ.compact
  have hψdiff : ∀ k z, |ψ k (s k z) - φ z| ≤ box.indicator (fun _ => (K : ℝ) * (1 / D k)) z := by
    intro k z
    by_cases hzb : z ∈ box
    · rw [indicator_of_mem hzb]
      have h1 := hK.dist_le_mul (c k (s k z)) z
      rw [Real.dist_eq, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (hclose k z) K.coe_nonneg)
    · rw [indicator_of_notMem hzb]
      have h1 : ψ k (s k z) = 0 := hφ0 _ (hfar k z hzb _ (by
        rw [sub_self, norm_zero]
        exact (one_div_pos.2 (hD0 k)).le))
      have h2 : φ z = 0 := by
        refine hφ0 _ ?_
        rw [hbox, mem_closedBall_zero_iff, not_le] at hzb
        linarith
      rw [h1, h2, sub_zero, abs_zero]
  have hint : ∀ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) → ∀ F : ℕ → ℂ → ℝ,
      (∀ k z, ‖F k z‖ ≤ box.indicator (fun _ => a k) z) → Tendsto (fun k => ∫ z, F k z) atTop (𝓝 0) := by
    intro a ha F hF
    have h1 : ∀ k, ‖∫ z, F k z‖ ≤ volume.real box * a k := by
      intro k
      refine (norm_integral_le_of_norm_le (hboxi (a k)) (Eventually.of_forall (hF k))).trans_eq ?_
      rw [integral_indicator_const _ (show MeasurableSet box from measurableSet_closedBall), smul_eq_mul]
    have h2 := ha.const_mul (volume.real box)
    rw [mul_zero] at h2
    exact squeeze_zero_norm h1 h2
  have hKD : Tendsto (fun k => (K : ℝ) * (1 / D k)) atTop (𝓝 0) := by
    simpa using hD1.const_mul (K : ℝ)
  have hocc : ∀ k z, ‖occ (G k) (ν k) z‖ ≤ 1 := fun k z => by
    have h := Limit.occ_mem (G k) (ν k) z
    rw [Real.norm_of_nonneg h.1]
    exact h.2
  have hO_lim : Tendsto Ok atTop (𝓝 (∫ z, ρ z * φ z)) := by
    have h1 : Tendsto (fun k => ∫ z, occ (G k) (ν k) z * (ψ k (s k z) - φ z)) atTop (𝓝 0) := by
      refine hint _ hKD _ fun k z => ?_
      rw [norm_mul, Real.norm_eq_abs (ψ k (s k z) - φ z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hocc k z)).trans (hψdiff k z)
    have h2 := (hw φ hφi).add h1
    rw [add_zero] at h2
    refine h2.congr fun k => ?_
    have i1 : Integrable fun z => occ (G k) (ν k) z * φ z :=
      hφi.bdd_mul (c := 1) (Limit.measurable_occ _ _).aestronglyMeasurable (Eventually.of_forall (hocc k))
    have i2 : Integrable fun z => occ (G k) (ν k) z * (ψ k (s k z) - φ z) := by
      refine (hboxi ((K : ℝ) * (1 / D k))).mono' ((Limit.measurable_occ _ _).aestronglyMeasurable.mul
        ((hsm k (ψ k)).aestronglyMeasurable.sub hφi.aestronglyMeasurable)) (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs (ψ k (s k z) - φ z)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hocc k z)).trans (hψdiff k z)
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    ring
  -- the error field
  have hE_lim : ∀ i, Tendsto (Ek i) atTop (𝓝 0) := by
    intro i
    refine hint _ hKD _ fun k z => ?_
    have hi : unitStep i = step (![0, 1] i) := by
      fin_cases i <;> (funext j; fin_cases j <;> rfl)
    rw [norm_mul]
    have hb := (StackField_holds (fun y => ((G k).v y : ℤ))).2.1 i (s k z)
    rw [← Real.norm_eq_abs] at hb
    refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
    by_cases hzb : z ∈ box
    · rw [indicator_of_mem hzb]
      have h1 := hK.dist_le_mul (c k (s k z)) (c k (s k z + unitStep i))
      rw [Real.dist_eq, dist_eq_norm, norm_sub_rev (c k (s k z)), hi, hstep] at h1
      rw [hi, Real.norm_eq_abs]
      exact h1
    · rw [indicator_of_notMem hzb]
      have h1 : ψ k (s k z) = 0 := hφ0 _ (hfar k z hzb _ (by
        rw [sub_self, norm_zero]
        exact (one_div_pos.2 (hD0 k)).le))
      have h2 : ψ k (s k z + unitStep i) = 0 := hφ0 _ (hfar k z hzb _ (by rw [hi, hstep]))
      rw [h1, h2, sub_zero, norm_zero]
  have hR_lim : Tendsto (fun k => Ok k + ∑ i, Ek i k) atTop (𝓝 ((∫ z, ρ z * φ z) + ∑ _i : Fin 2, (0 : ℝ))) :=
    hO_lim.add (tendsto_finsetSum _ fun i _ => hE_lim i)
  rw [Finset.sum_const_zero, add_zero] at hR_lim
  exact tendsto_nhds_unique hL_lim (hR_lim.congr' (heq.mono fun k hk => hk.symm))

end AlignedRotor

