/-
The mean of the error field in the middle of the slab is small. The Hessian of `Q` of the height is the projection on
the normal; a pigeonhole argument gives a short lattice vector whose image is close to, but not on, the lattice, and
the translation lemma applies with vanishing third derivative.
-/
import LaplacianGrowth.Rotor.Aligned.SlabLocal
import LaplacianGrowth.Rotor.Aligned.Translation
import LaplacianGrowth.Rotor.Aligned.Interpolation

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Metric

namespace SlabAverage

open SlabLocal

/-! ### `Q` of the height -/

/-- The linear part of the height. -/
noncomputable def lin (e : ℂ) : ℂ →L[ℝ] ℝ := e.re • Complex.reCLM + e.im • Complex.imCLM

theorem lin_apply (e w : ℂ) : lin e w = e.re * w.re + e.im * w.im := by
  simp [lin]

theorem hasFDerivAt_height (e x₀ z : ℂ) : HasFDerivAt (fun w => height e x₀ w) (lin e) z := by
  have h : (fun w => height e x₀ w) = fun w => lin e w - lin e x₀ := by
    funext w
    rw [height_eq, lin_apply, lin_apply]
    ring
  rw [h]
  exact (lin e).hasFDerivAt.sub_const _

theorem fderiv_quad (e x₀ : ℂ) (σ : ℝ) :
    fderiv ℝ (fun w => quad σ (height e x₀ w)) = fun z => (height e x₀ z + σ) • lin e := by
  funext z
  have h1 : HasDerivAt (fun s => quad σ s) (height e x₀ z + σ) (height e x₀ z) := by
    have := ((hasDerivAt_pow 2 (height e x₀ z)).div_const 2).add ((hasDerivAt_id (height e x₀ z)).const_mul σ)
    refine this.congr_deriv ?_
    push_cast; ring
  exact (h1.comp_hasFDerivAt z (hasFDerivAt_height e x₀ z)).fderiv

theorem fderiv_fderiv_quad (e x₀ : ℂ) (σ : ℝ) :
    fderiv ℝ (fderiv ℝ fun w => quad σ (height e x₀ w)) = fun _ => (lin e).smulRight (lin e) := by
  funext z
  rw [fderiv_quad]
  exact (((hasFDerivAt_height e x₀ z).add_const σ).smul_const (lin e)).fderiv

theorem contDiff_quad (e x₀ : ℂ) (σ : ℝ) : ContDiff ℝ 4 fun w => quad σ (height e x₀ w) := by
  have h : ContDiff ℝ 4 fun w => height e x₀ w := by
    have e1 : (fun w => height e x₀ w) = fun w => lin e w - lin e x₀ := by
      funext w
      rw [height_eq, lin_apply, lin_apply]
      ring
    rw [e1]
    exact (lin e).contDiff.sub contDiff_const
  unfold quad
  exact ((h.pow 2).div_const 2).add (contDiff_const.mul h)

theorem third_quad (e x₀ : ℂ) (σ : ℝ) (x : ℂ) : iteratedFDeriv ℝ 3 (fun w => quad σ (height e x₀ w)) x = 0 := by
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, fderiv_fderiv_quad,
    iteratedFDeriv_const_of_ne one_ne_zero, Pi.zero_apply, norm_zero]

theorem trace_quad {e : ℂ} (he : ‖e‖ = 1) (x₀ : ℂ) (σ : ℝ) (z : ℂ) :
    fderiv ℝ (fderiv ℝ fun w => quad σ (height e x₀ w)) z 1 1 +
      fderiv ℝ (fderiv ℝ fun w => quad σ (height e x₀ w)) z Complex.I Complex.I = 1 := by
  have h := sq_add_sq_of_norm he
  simp only [fderiv_fderiv_quad, ContinuousLinearMap.smulRight_apply, _root_.smul_apply, lin_apply,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul]
  linear_combination h

theorem hessVec_quad (e x₀ : ℂ) (σ : ℝ) (z w : ℂ) :
    hessVec (fun w => quad σ (height e x₀ w)) z w = ⟨lin e w * e.re, lin e w * e.im⟩ := by
  apply Complex.ext <;>
    simp [hessVec, fderiv_fderiv_quad, lin_apply]

/-! ### Pigeonholing -/

/-- A short nonzero vector at which two additive functions are both near integers. -/
theorem pigeonhole (f : Fin 2 → Z2 → ℝ) (hf : ∀ i v w, f i (v - w) = f i v - f i w) (N : ℕ) (hN : 0 < N) :
    ∃ w K : Z2, w ≠ 0 ∧ (∀ i, |(w i : ℝ)| ≤ N) ∧ ∀ i, |(K i : ℝ) - f i w| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set V : Fin (N + 1) × Fin (N + 1) → Z2 := fun a => ![((a.1 : ℕ) : ℤ), ((a.2 : ℕ) : ℤ)] with hV
  have hbox : ∀ t : ℝ, ⌊Int.fract t * N⌋₊ < N := by
    intro t
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg _) hN'.le)]
    exact mul_lt_of_lt_one_left hN' (Int.fract_lt_one _)
  set g : Fin (N + 1) × Fin (N + 1) → Fin N × Fin N := fun a => (⟨_, hbox (f 0 (V a))⟩, ⟨_, hbox (f 1 (V a))⟩) with hg
  obtain ⟨a, b, hab, h⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_self_lt_mul_self (Nat.lt_succ_self N))
  have hbx : ∀ i, ⌊Int.fract (f i (V a)) * N⌋₊ = ⌊Int.fract (f i (V b)) * N⌋₊ := by
    intro i
    fin_cases i
    · exact congrArg (fun q => (q.1 : ℕ)) h
    · exact congrArg (fun q => (q.2 : ℕ)) h
  refine ⟨V a - V b, fun i => ⌊f i (V a)⌋ - ⌊f i (V b)⌋, ?_, ?_, ?_⟩
  · intro h0
    rw [sub_eq_zero] at h0
    have e0 := congrFun h0 0
    have e1 := congrFun h0 1
    simp only [hV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_inj] at e0 e1
    exact hab (Prod.ext (Fin.ext e0) (Fin.ext e1))
  · intro i
    have key : ∀ m n : Fin (N + 1), |(((m : ℕ) : ℤ) : ℝ) - (((n : ℕ) : ℤ) : ℝ)| ≤ N := by
      intro m n
      have hm : ((m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 m.2
      have hn : ((n : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 n.2
      have hm0 : (0 : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_nonneg _
      have hn0 : (0 : ℝ) ≤ ((n : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [abs_le]
      push_cast
      constructor <;> linarith
    fin_cases i
    · simpa [hV] using key a.1 b.1
    · simpa [hV] using key a.2 b.2
  · intro i
    have e : ((⌊f i (V a)⌋ - ⌊f i (V b)⌋ : ℤ) : ℝ) - f i (V a - V b) =
        -(Int.fract (f i (V a)) - Int.fract (f i (V b))) := by
      rw [hf, ← Int.self_sub_floor, ← Int.self_sub_floor]
      push_cast; ring
    have h1 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (f i (V a))) hN'.le)
    have h2 := Nat.lt_floor_add_one (Int.fract (f i (V a)) * N)
    have h3 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (f i (V b))) hN'.le)
    have h4 := Nat.lt_floor_add_one (Int.fract (f i (V b)) * N)
    rw [hbx i] at h1 h2
    rw [e, abs_neg, le_div_iff₀ hN']
    have : |Int.fract (f i (V a)) * N - Int.fract (f i (V b)) * N| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    rwa [← sub_mul, abs_mul, abs_of_pos hN'] at this

/-- A short vector is never mapped to the lattice by the projection on the normal, and not closer than `p⁻²`. -/
theorem far_from_lattice {τ : Z2} (hτ : Int.gcd (τ 0) (τ 1) = 1) {w K : Z2} (hw : w ≠ 0)
    (hshort : ‖toC w‖ < ‖toC τ‖) :
    1 / ‖toC τ‖ ^ 2 ≤ ‖toC K - ⟨lin (normal τ) (toC w) * (normal τ).re, lin (normal τ) (toC w) * (normal τ).im⟩‖ := by
  have hp := (tau_facts hτ).1
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  have hn2 : p ^ 2 = (τ 0 : ℝ) ^ 2 + (τ 1 : ℝ) ^ 2 := by
    rw [hpd, Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
  set M : ℤ := τ 0 ^ 2 + τ 1 ^ 2 with hM
  have hMp : (M : ℝ) = p ^ 2 := by rw [hn2, hM]; push_cast; ring
  set m : ℤ := τ 0 * w 1 - τ 1 * w 0 with hm
  have hre : (normal τ).re = -(τ 1 : ℝ) / p := by
    rw [hpd]; simp [normal, toC, Complex.div_ofReal_re]
  have him : (normal τ).im = (τ 0 : ℝ) / p := by
    rw [hpd]; simp [normal, toC, Complex.div_ofReal_im]
  have hlin : lin (normal τ) (toC w) = (m : ℝ) / p := by
    rw [lin_apply, hre, him, hm]
    simp only [toC]
    push_cast; ring
  set δ := toC K - ⟨lin (normal τ) (toC w) * (normal τ).re, lin (normal τ) (toC w) * (normal τ).im⟩ with hδ
  set a : ℤ := K 0 * M + m * τ 1 with ha
  set b : ℤ := K 1 * M - m * τ 0 with hb
  have dre : δ.re = (a : ℝ) / p ^ 2 := by
    rw [hδ, Complex.sub_re, hlin, hre, ha]
    simp only [toC]
    push_cast
    rw [hMp]
    field_simp
    ring
  have dim : δ.im = (b : ℝ) / p ^ 2 := by
    rw [hδ, Complex.sub_im, hlin, him, hb]
    simp only [toC]
    push_cast
    rw [hMp]
    field_simp
  have hne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    rw [not_or, not_not, not_not] at h
    obtain ⟨h1, h2⟩ := h
    have hM0 : M ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hMp
      exact (pow_pos hp0 2).ne hMp
    have hdot : τ 0 * K 0 + τ 1 * K 1 = 0 := by
      have : M * (τ 0 * K 0 + τ 1 * K 1) = 0 := by
        linear_combination (τ 0) * h1 + (τ 1) * h2 - (τ 0) * ha - (τ 1) * hb
      exact (mul_eq_zero.1 this).resolve_left hM0
    -- `K` is a multiple of the normal direction
    set J : Z2 := ![-τ 1, τ 0] with hJ
    have hc : SlabEnergy.cross J K = SlabEnergy.cross J 0 := by
      simp only [SlabEnergy.cross, hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply, mul_zero, sub_zero]
      linear_combination -hdot
    have hJg : Int.gcd (J 0) (J 1) = 1 := by
      simp only [hJ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.neg_gcd]
      rwa [Int.gcd_comm]
    obtain ⟨t, ht⟩ := SlabEnergy.eq_add_zsmul hJg hc
    rw [zero_add] at ht
    have hK0 : K 0 = -(t * τ 1) := by rw [ht]; simp [hJ]
    have hmt : m = t * M := by
      have e : M * (t * M - m) = 0 := by
        have h3 : τ 0 * b - τ 1 * a = 0 := by rw [h1, h2]; ring
        have hK1 : K 1 = t * τ 0 := by rw [ht]; simp [hJ]
        rw [ha, hb, hK0, hK1] at h3
        linear_combination h3 - (t * M) * hM + m * hM
      have := (mul_eq_zero.1 e).resolve_left hM0
      omega
    have hc2 : SlabEnergy.cross τ w = SlabEnergy.cross τ (t • J) := by
      have e : SlabEnergy.cross τ (t • J) = t * M := by
        simp only [SlabEnergy.cross, hJ, hM, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        ring
      rw [e, ← hmt, hm, SlabEnergy.cross]
    obtain ⟨s, hs⟩ := SlabEnergy.eq_add_zsmul hτ hc2
    have hnorm : ‖toC w‖ ^ 2 = ((t : ℝ) ^ 2 + (s : ℝ) ^ 2) * p ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hn2, hs]
      simp only [toC, hJ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      push_cast; ring
    have hts : t ≠ 0 ∨ s ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hw (by rw [hs, h.1, h.2, zero_smul, zero_smul, add_zero])
    have h1le : (1 : ℝ) ≤ (t : ℝ) ^ 2 + (s : ℝ) ^ 2 := by
      have h : (1 : ℤ) ≤ t ^ 2 + s ^ 2 := by
        rcases hts with h | h
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg s]
        · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg t]
      exact_mod_cast h
    have h2 := pow_lt_pow_left₀ hshort (norm_nonneg _) two_ne_zero
    rw [hnorm] at h2
    have := le_mul_of_one_le_left (sq_nonneg p) h1le
    linarith
  have int1 : ∀ c : ℤ, c ≠ 0 → (1 : ℝ) / p ^ 2 ≤ |(c : ℝ) / p ^ 2| := by
    intro c hc
    rw [abs_div, abs_of_pos (pow_pos hp0 2)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg p)
    exact_mod_cast Int.one_le_abs hc
  rcases hne with h | h
  · exact ((int1 a h).trans (le_of_eq (by rw [dre]))).trans (Complex.abs_re_le_norm _)
  · exact ((int1 b h).trans (le_of_eq (by rw [dim]))).trans (Complex.abs_im_le_norm _)

theorem acyclic_mono {u : Z2 → ℤ} {S S' : Set Z2} (h : S ⊆ S') (hS : AcyclicOn u S') : AcyclicOn u S := fun x hx =>
  hS x (Relation.TransGen.mono (fun _ _ hab => ⟨h hab.1, h hab.2.1, hab.2.2⟩) x x hx)

end SlabAverage

open SlabAverage SlabLocal in
set_option maxHeartbeats 400000 in
/-- **The mean error is small** in the middle of the slab. -/
theorem SlabAverage_of (hSL : SlabLocal) : SlabAverage := by
  obtain ⟨CS, hCS, hS⟩ := hSL
  obtain ⟨CT, hCT, hT'⟩ := TranslationLemma_holds CS hCS
  obtain ⟨CA, hCA, hA⟩ := InterpolationAverage_holds CS hCS
  obtain ⟨B, hB⟩ := Interpolation.psi_contDiff.continuous.bounded_above_of_compact_support
    Interpolation.psi_hasCompactSupport
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨4 * CA + 10 * CT + 200 * B + 1, by positivity, fun τ hτ => ?_⟩
  obtain ⟨H₁, hS⟩ := hS τ hτ
  obtain ⟨hp, hzd⟩ := tau_facts hτ
  rw [hzd] at hS ⊢
  set p := ‖toC τ‖ with hpd
  have hp0 : 0 < p := by linarith
  have hn := norm_normal (τ := τ) hp0
  refine ⟨max H₁ (1000000 * p ^ 8), fun x₀ σ H v hH hv z hz => ?_⟩
  obtain ⟨hsec, hloc⟩ := hS x₀ σ H v ((le_max_left _ _).trans hH) hv
  set n := normal τ with hnd
  set T : ℝ := 100 * p ^ 6 with hT
  have hp6 : 1 ≤ p ^ 6 := one_le_pow₀ hp
  have hT100 : 100 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  have hHp : 1000000 * p ^ 8 ≤ H := (le_max_right _ _).trans hH
  set d := H / (200 * p ^ 2) with hd
  have hd1 : (1 - 1 / (100 * p ^ 2)) * H = H - 2 * d := by rw [hd]; field_simp; ring
  have hd2 : (1 - 1 / (200 * p ^ 2)) * H = H - d := by rw [hd]; field_simp
  have h10T : 10 * T < 2 * d := by
    have e : 2 * d = H / (100 * p ^ 2) := by rw [hd]; ring
    rw [e, lt_div_iff₀ (by positivity), hT]
    have e2 : 10 * (100 * p ^ 6) * (100 * p ^ 2) = 100000 * p ^ 8 := by ring
    have : 0 < p ^ 8 := pow_pos hp0 8
    linarith
  have h3T : 3 * T ≤ d := by
    rw [hd, le_div_iff₀ (by positivity), hT]
    have e2 : 3 * (100 * p ^ 6) * (200 * p ^ 2) = 60000 * p ^ 8 := by ring
    have : 0 < p ^ 8 := pow_pos hp0 8
    linarith
  have hz' : |height n x₀ z| ≤ H - 2 * d := hd1 ▸ hz
  have hnear : ∀ (ρ : ℝ) (x : Z2), ‖toC x - z‖ ≤ ρ → |height n x₀ (toC x)| ≤ H - 2 * d + ρ := by
    intro ρ x hx
    have := abs_height_le hn x₀ (toC x) z hx
    linarith
  -- the average of `B` and of `b`
  set S : Fin 2 → ℝ := fun i => ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField v i x with hSd
  have hIA : ‖∫ y, psiT T (y - z) • errStar v y‖ ≤ CA / T + (|S 0| + |S 1|) := by
    have h := hA T z v (by linarith) fun x hx => by
      refine hsec x ?_
      have := hnear _ x (Harmonic.mem_latBall.1 hx)
      rw [hd2]; linarith
    have h1 := norm_le_norm_sub_add (∫ y, psiT T (y - z) • errStar v y) ⟨S 0, S 1⟩
    have h2 := Complex.norm_le_abs_re_add_abs_im (⟨S 0, S 1⟩ : ℂ)
    exact h1.trans (add_le_add h h2)
  have hrpow : p ^ (-(1 / 2) : ℝ) = (Real.sqrt p)⁻¹ := by
    rw [Real.rpow_neg hp0.le, Real.sqrt_eq_rpow]
  rw [hrpow, ← div_eq_mul_inv]
  have hsq0 : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have hsq2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hsqp : Real.sqrt p ≤ p := by
    rw [Real.sqrt_le_left hp0.le]; nlinarith
  have hsqT : Real.sqrt p ≤ T := by
    have : p ≤ p ^ 6 := le_self_pow₀ hp (by norm_num)
    rw [hT]; linarith
  rw [le_div_iff₀ hsq0]
  refine (mul_le_mul_of_nonneg_right hIA hsq0.le).trans ?_
  have hCAT : CA / T * Real.sqrt p ≤ CA := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    exact mul_le_mul_of_nonneg_left hsqT hCA.le
  rw [add_mul]
  rcases lt_or_ge p 16 with hsmall | hlarge
  · -- a short tangent: the field is bounded
    have hS1 : ∀ i, |S i| ≤ 25 * B := by
      intro i
      have h1 : ∀ x ∈ latBall z (2 * T), |psiT T (toC x - z) * errField v i x| ≤ B / T ^ 2 := by
        intro x _
        rw [abs_mul, psiT, abs_div, abs_of_pos (pow_pos hT0 2)]
        have a := hB ((toC x - z) / T)
        rw [Real.norm_eq_abs] at a
        have b := (StackField_holds v).2.1 i x
        refine (mul_le_mul (div_le_div_of_nonneg_right a (sq_nonneg T)) b (abs_nonneg _)
          (div_nonneg hB0 (sq_nonneg T))).trans (by rw [mul_one])
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h1).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc := LatticeEnergyProof.card_latBall_le' z (R := 2 * T) (by positivity)
      have h25 : (2 * (2 * T) + 3) ^ 2 ≤ 25 * T ^ 2 := by nlinarith
      refine (mul_le_mul_of_nonneg_right (hc.trans h25) (div_nonneg hB0 (sq_nonneg T))).trans (le_of_eq ?_)
      field_simp
    have h4 : Real.sqrt p ≤ 4 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith
    have h5 : (|S 0| + |S 1|) * Real.sqrt p ≤ (50 * B) * 4 :=
      mul_le_mul (by linarith [hS1 0, hS1 1]) h4 hsq0.le (by positivity)
    linarith
  · -- pigeonholing
    set N : ℕ := ⌊Real.sqrt p⌋₊ with hNd
    have hsq4 : 4 ≤ Real.sqrt p := by
      rw [Real.le_sqrt (by norm_num) hp0.le]; linarith
    have hNle : (N : ℝ) ≤ Real.sqrt p := Nat.floor_le hsq0.le
    have hNge : Real.sqrt p / 2 ≤ N := by
      have := Nat.lt_floor_add_one (Real.sqrt p)
      rw [← hNd] at this
      linarith
    have hN0 : (0 : ℝ) < N := by linarith
    obtain ⟨w, K, hw0, hwN, hKw⟩ := pigeonhole
      (fun i y => lin n (toC y) * (![n.re, n.im] : Fin 2 → ℝ) i) (fun i a b => by
        rw [Harmonic.toC_sub', map_sub, sub_mul]) N (by exact_mod_cast hN0)
    set δ := toC K - ⟨lin n (toC w) * n.re, lin n (toC w) * n.im⟩ with hδ
    have hwnorm : ‖toC w‖ ≤ 2 * Real.sqrt p := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have a : |(toC w).re| ≤ N := hwN 0
      have b : |(toC w).im| ≤ N := hwN 1
      linarith
    have hshort : ‖toC w‖ < p := by
      refine hwnorm.trans_lt ?_
      nlinarith
    have hlow : 1 / p ^ 2 ≤ ‖δ‖ := far_from_lattice hτ hw0 hshort
    have hδ0 : 0 < ‖δ‖ := lt_of_lt_of_le (by positivity) hlow
    have hup : ‖δ‖ ≤ 4 / Real.sqrt p := by
      have hN1 : 1 / (N : ℝ) ≤ 2 / Real.sqrt p := by
        rw [div_le_div_iff₀ hN0 hsq0]; linarith
      have a : |δ.re| ≤ 1 / N := by
        have := hKw 0
        simpa [hδ, toC] using this
      have b : |δ.im| ≤ 1 / N := by
        have := hKw 1
        simpa [hδ, toC] using this
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have e : 4 / Real.sqrt p = 2 / Real.sqrt p + 2 / Real.sqrt p := by ring
      linarith
    have hδ1 : ‖δ‖ ≤ 1 := by
      refine hup.trans ?_
      rw [div_le_one hsq0]; exact hsq4
    set P : ℂ → ℝ := fun y => quad σ (height n x₀ y) with hP
    have hhess : hessVec P z (toC w) = ⟨lin n (toC w) * n.re, lin n (toC w) * n.im⟩ := hessVec_quad n x₀ σ z _
    obtain ⟨l, hl⟩ := hloc z hz
    have hzdw : zdNorm w = ‖toC w‖ := Harmonic.zdNorm_eq_norm w
    have hTL := hT' T 0 z v P l (by linarith) le_rfl
      (fun x hx => by
        refine hv.2.1 x ?_
        have := hnear _ x (Harmonic.mem_latBall.1 hx)
        rw [← hnd]; linarith)
      (acyclic_mono (fun x hx => by
        have := hnear _ x hx
        show |height (normal τ) x₀ (toC x)| < H
        rw [← hnd]; linarith) hv.2.2.2)
      (contDiff_quad n x₀ σ).contDiffOn
      (fun x _ => by rw [hP, third_quad, norm_zero])
      (trace_quad hn x₀ σ z) hl w K hw0
      (by
        rw [hzdw]
        have : p ≤ p ^ 6 := le_self_pow₀ hp (by norm_num)
        rw [hT]; linarith)
      (by rw [hhess, ← hδ]; exact hδ0)
      (by rw [hhess, ← hδ]; exact hδ1)
    rw [hhess, ← hδ, hzdw] at hTL
    have herr : ‖toC w‖ / (T * ‖δ‖) ≤ 1 / Real.sqrt p := by
      rw [div_le_div_iff₀ (mul_pos hT0 hδ0) hsq0, one_mul]
      have h1 : ‖toC w‖ * Real.sqrt p ≤ 2 * p := by
        have := mul_le_mul_of_nonneg_right hwnorm hsq0.le
        nlinarith
      have h2 : 100 * p ^ 4 ≤ T * ‖δ‖ := by
        have := mul_le_mul_of_nonneg_left hlow hT0.le
        refine le_trans (le_of_eq ?_) this
        rw [hT]; field_simp
      have h3 : p ≤ p ^ 4 := le_self_pow₀ hp (by norm_num)
      linarith
    have hS1 : ∀ i, |S i| ≤ CT * (5 / Real.sqrt p) := by
      intro i
      refine (hTL i).trans (mul_le_mul_of_nonneg_left ?_ hCT.le)
      have e : 5 / Real.sqrt p = 4 / Real.sqrt p + 1 / Real.sqrt p := by ring
      rw [zero_mul, zero_mul, zero_div, add_zero, e]
      exact add_le_add hup herr
    have h5 : (|S 0| + |S 1|) * Real.sqrt p ≤ 10 * CT := by
      have h := mul_le_mul_of_nonneg_right (add_le_add (hS1 0) (hS1 1)) hsq0.le
      have e : (CT * (5 / Real.sqrt p) + CT * (5 / Real.sqrt p)) * Real.sqrt p = 10 * CT := by
        field_simp
        ring
      linarith
    linarith

/-- **The mean error is small**, with no hypotheses. -/
theorem SlabAverage_holds : SlabAverage := SlabAverage_of SlabLocal_holds

end AlignedRotor
