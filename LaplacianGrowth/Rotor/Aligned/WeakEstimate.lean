import LaplacianGrowth.Rotor.Aligned.Circuit
import LaplacianGrowth.Rotor.Aligned.Comparison
import LaplacianGrowth.Rotor.Aligned.Interpolation
import LaplacianGrowth.Rotor.Aligned.Outer
import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import LaplacianGrowth.Rotor.Aligned.SlopeDefs
import LaplacianGrowth.Rotor.Aligned.Translation

/-! # The set of centres with no good translation, and the weak estimate for the error field -/

open Complex ComplexConjugate MeasureTheory LaplacianGrowth
open scoped Topology

namespace AlignedRotor.WeakEst

/-- The euclidean product on the plane, as a linear map into linear forms. -/
noncomputable def L : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) := reCLM.smulRight reCLM + imCLM.smulRight imCLM

theorem L_apply (w h : ℂ) : L w h = w.re * h.re + w.im * h.im := by
  simp [L]

/-- The squared modulus. -/
def Q (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem sq_norm (z : ℂ) : ‖z‖ ^ 2 = Q z := by
  rw [Complex.sq_norm, normSq_apply, Q]
  ring

theorem Q_pos {z : ℂ} (hz : z ≠ 0) : 0 < Q z := by
  rw [← sq_norm]
  have := norm_pos_iff.2 hz
  positivity

theorem hasFDerivAt_Q (w : ℂ) : HasFDerivAt Q ((2 : ℝ) • L w) w := by
  have h := (reCLM.hasFDerivAt.pow 2 (x := w)).add (imCLM.hasFDerivAt.pow 2 (x := w))
  refine h.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro u
  simp [L_apply]
  ring

noncomputable def coef (r : ℝ) (w : ℂ) : ℝ := 1 / 2 - r ^ 2 / 2 * (Q w)⁻¹

theorem hasFDerivAt_radial {r : ℝ} (hr : r ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    HasFDerivAt (radial r) (coef r w • L w) w := by
  have hQ := (Q_pos hw).ne'
  have h : HasFDerivAt (fun z => (Q z - r ^ 2) * (1 / 4) + r ^ 2 / 2 * (Real.log r - Real.log (Q z) * (1 / 2)))
      (coef r w • L w) w := by
    have h1 := ((hasFDerivAt_Q w).sub_const (r ^ 2)).mul_const (1 / 4 : ℝ)
    have h2 := ((((hasFDerivAt_Q w).log hQ).mul_const (1 / 2 : ℝ)).const_sub (Real.log r)).const_mul (r ^ 2 / 2)
    refine (h1.add h2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp [coef]
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hw] with z hz
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [radial, Real.log_div hr hz', ← sq_norm, Real.log_pow]
  push_cast
  ring

theorem hess_radial {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    hessVec (radial r) z v = v / 2 + ((r ^ 2 / 2 : ℝ) : ℂ) * (conj v / conj z ^ 2) := by
  have hQ := (Q_pos hz).ne'
  have ev : fderiv ℝ (radial r) =ᶠ[𝓝 z] fun w => coef r w • L w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    exact (hasFDerivAt_radial hr hw).fderiv
  have hc : HasFDerivAt (coef r) ((r ^ 2 / 2 * (Q z ^ 2)⁻¹ * 2) • L z) z := by
    have h1 := (hasDerivAt_inv hQ).comp_hasFDerivAt z (hasFDerivAt_Q z)
    refine ((h1.const_mul (r ^ 2 / 2)).const_sub (1 / 2 : ℝ)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    simp
    ring
  have h2 : HasFDerivAt (fun w => coef r w • L w)
      (coef r z • L + ((r ^ 2 / 2 * (Q z ^ 2)⁻¹ * 2) • L z).smulRight (L z)) z := hc.smul (L.hasFDerivAt (x := z))
  have e2 : ∀ h : ℂ, fderiv ℝ (fderiv ℝ (radial r)) z v h
      = coef r z * L v h + (r ^ 2 / 2 * (Q z ^ 2)⁻¹ * 2) * L z v * L z h := by
    intro h
    rw [ev.fderiv_eq, h2.fderiv]
    simp
  have zc : conj z ≠ 0 := by simpa using hz
  have e3 : conj v / conj z ^ 2 = conj v * z ^ 2 / ((Q z ^ 2 : ℝ) : ℂ) := by
    have m : z * conj z = (Q z : ℂ) := by
      rw [mul_conj, ← Complex.sq_norm, sq_norm]
    rw [div_eq_div_iff (pow_ne_zero _ zc) (ofReal_ne_zero.2 (pow_ne_zero _ hQ)), ofReal_pow, ← m]
    ring
  rw [e3]
  unfold hessVec
  rw [e2, e2]
  apply Complex.ext
  · rw [add_re, div_ofNat_re, re_ofReal_mul, div_ofReal_re, mul_re, conj_re, conj_im, sq z, mul_re, mul_im]
    simp only [L_apply, one_re, one_im, coef]
    unfold Q at hQ ⊢
    field_simp
    ring
  · rw [add_im, div_ofNat_im, im_ofReal_mul, div_ofReal_im, mul_im, conj_re, conj_im, sq z, mul_re, mul_im]
    simp only [L_apply, I_re, I_im, coef]
    unfold Q at hQ ⊢
    field_simp
    ring

/-- The difference of the Hessian at two points, applied to one vector. -/
theorem norm_hess_sub {r : ℝ} (hr : r ≠ 0) {z z' : ℂ} (hz : z ≠ 0) (hz' : z' ≠ 0) (v : ℂ) :
    ‖hessVec (radial r) z v - hessVec (radial r) z' v‖
      = r ^ 2 / 2 * ‖v‖ * ‖z - z'‖ * ‖z + z'‖ / (‖z‖ ^ 2 * ‖z'‖ ^ 2) := by
  have zc : conj z ≠ 0 := by simpa using hz
  have zc' : conj z' ≠ 0 := by simpa using hz'
  have e : hessVec (radial r) z v - hessVec (radial r) z' v
      = ((r ^ 2 / 2 : ℝ) : ℂ) * conj v * (conj (z' - z) * conj (z' + z)) / (conj z ^ 2 * conj z' ^ 2) := by
    rw [hess_radial hr hz, hess_radial hr hz', map_sub, map_add]
    field_simp
    ring
  rw [e, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, RCLike.norm_conj,
    RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), norm_sub_rev z', add_comm z']
  ring

theorem hess_le {r : ℝ} (hr : 0 < r) {z z' : ℂ} (h1 : r / 2 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2 * r) (h1' : r / 2 ≤ ‖z'‖)
    (h2' : ‖z'‖ ≤ 2 * r) (v : ℂ) :
    ‖hessVec (radial r) z v - hessVec (radial r) z' v‖ ≤ 32 * ‖v‖ * ‖z - z'‖ / r := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz' : z' ≠ 0 := norm_pos_iff.1 (by linarith)
  have s : ‖z + z'‖ ≤ 4 * r := (norm_add_le _ _).trans (by linarith)
  have d : r ^ 4 / 16 ≤ ‖z‖ ^ 2 * ‖z'‖ ^ 2 := by
    have a := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) h1 2
    have b := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ r / 2) h1' 2
    refine le_trans (le_of_eq (by ring)) (mul_le_mul a b (by positivity) (by positivity))
  rw [norm_hess_sub hr.ne' hz hz']
  refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left s (by positivity)) (by positivity) d).trans
    (le_of_eq ?_)
  field_simp
  ring

theorem le_hess {r : ℝ} (hr : 0 < r) {z z' : ℂ} (h1 : r / 2 ≤ ‖z‖) (h2 : ‖z‖ ≤ 2 * r) (h1' : r / 2 ≤ ‖z'‖)
    (h2' : ‖z'‖ ≤ 2 * r) (s : r ≤ ‖z + z'‖) (v : ℂ) :
    ‖v‖ * ‖z - z'‖ / (32 * r) ≤ ‖hessVec (radial r) z v - hessVec (radial r) z' v‖ := by
  have hz : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz' : z' ≠ 0 := norm_pos_iff.1 (by linarith)
  have d : ‖z‖ ^ 2 * ‖z'‖ ^ 2 ≤ 16 * r ^ 4 := by
    have a := pow_le_pow_left₀ (norm_nonneg z) h2 2
    have b := pow_le_pow_left₀ (norm_nonneg z') h2' 2
    refine (mul_le_mul a b (by positivity) (by positivity)).trans (le_of_eq (by ring))
  have d0 : 0 < ‖z‖ ^ 2 * ‖z'‖ ^ 2 := by
    have := norm_pos_iff.2 hz
    have := norm_pos_iff.2 hz'
    positivity
  rw [norm_hess_sub hr.ne' hz hz']
  refine le_trans (le_of_eq ?_) (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left s (by positivity)) d0 d)
  field_simp
  ring

/-- At the point of the circle the Hessian is the projection to the normal. -/
theorem hess_circle {r : ℝ} (hr : 0 < r) {ν : ℂ} (hν : ‖ν‖ = 1) (v : ℂ) :
    hessVec (radial r) ((r : ℂ) * ν) v = proj ν v := by
  have ν0 : ν ≠ 0 := norm_pos_iff.1 (by rw [hν]; exact one_pos)
  have rc : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  have m : ν * conj ν = 1 := by
    rw [mul_conj, ← Complex.sq_norm, hν]
    simp
  have cν : conj ν = ν⁻¹ := eq_inv_of_mul_eq_one_right m
  rw [hess_radial hr.ne' (mul_ne_zero rc ν0), proj, re_eq_add_conj]
  simp only [map_mul, conj_ofReal, cν, ofReal_div, ofReal_pow, ofReal_ofNat, map_inv₀, inv_inv]
  field_simp

theorem norm_toC (v : Z2) : ‖toC v‖ = zdNorm v := by
  rw [zdNorm, ← Real.sqrt_sq (norm_nonneg (toC v)), sq_norm, Fin.sum_univ_two]
  rfl

theorem one_le_norm_toC {v : Z2} (hv : v ≠ 0) : 1 ≤ ‖toC v‖ := by
  have h : ∃ i, v i ≠ 0 := Function.ne_iff.1 hv
  have one : ∀ a : ℤ, a ≠ 0 → (1 : ℝ) ≤ |(a : ℝ)| := fun a ha => by exact_mod_cast Int.one_le_abs ha
  obtain ⟨i, hi⟩ := h
  fin_cases i
  · exact (one _ hi).trans (abs_re_le_norm (toC v))
  · exact (one _ hi).trans (abs_im_le_norm (toC v))

theorem card_latBall (w : ℂ) {R : ℝ} (hR : 0 ≤ R) : ((latBall w R).card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  have one : ∀ a : ℝ, (((Finset.Icc ⌊a - R⌋ ⌈a + R⌉).card : ℕ) : ℝ) ≤ 2 * R + 3 := by
    intro a
    have h1 := Int.lt_floor_add_one (a - R)
    have h2 := Int.ceil_lt_add_one (a + R)
    have h3 : ⌊a - R⌋ ≤ ⌈a + R⌉ :=
      Int.cast_le.1 ((Int.floor_le _).trans ((by linarith : a - R ≤ a + R).trans (Int.le_ceil _)))
    have h4 : (((Finset.Icc ⌊a - R⌋ ⌈a + R⌉).card : ℕ) : ℤ) = ⌈a + R⌉ + 1 - ⌊a - R⌋ := by
      rw [Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    have h5 : (((Finset.Icc ⌊a - R⌋ ⌈a + R⌉).card : ℕ) : ℝ) = (⌈a + R⌉ : ℝ) + 1 - (⌊a - R⌋ : ℝ) := by
      exact_mod_cast h4
    rw [h5]
    linarith
  have h := Finset.card_filter_le (Finset.Icc ![⌊w.re - R⌋, ⌊w.im - R⌋] ![⌈w.re + R⌉, ⌈w.im + R⌉])
    (fun x => ‖toC x - w‖ ≤ R)
  rw [Pi.card_Icc, Fin.prod_univ_two] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  refine (Nat.cast_le.2 h).trans ?_
  rw [Nat.cast_mul, sq]
  exact mul_le_mul (one _) (one _) (Nat.cast_nonneg _) (by linarith)

theorem mem_latBall {w : ℂ} {R : ℝ} {x : Z2} (h : ‖toC x - w‖ ≤ R) : x ∈ latBall w R := by
  have hr := abs_le.1 ((abs_re_le_norm (toC x - w)).trans h)
  have hi := abs_le.1 ((abs_im_le_norm (toC x - w)).trans h)
  simp only [toC, sub_re, sub_im] at hr hi
  simp only [latBall, Finset.mem_filter, Finset.mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩
  · exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith [hr.1]))
  · exact Int.cast_le.1 ((Int.floor_le _).trans (by linarith [hi.1]))
  · exact Int.cast_le.1 ((show (x 0 : ℝ) ≤ w.re + R by linarith [hr.2]).trans (Int.le_ceil _))
  · exact Int.cast_le.1 ((show (x 1 : ℝ) ≤ w.im + R by linarith [hi.2]).trans (Int.le_ceil _))

/-- Box principle: some short nonzero translation brings a real linear map near the lattice. -/
theorem box (H : ℂ → ℂ) (hadd : ∀ a b, H (a - b) = H a - H b) {k : ℝ} (hk : 1 ≤ k) :
    ∃ v K : Z2, v ≠ 0 ∧ ‖toC v‖ ≤ 8 * k ∧ ‖toC K - H (toC v)‖ ≤ 2 / k := by
  set n := ⌈k⌉₊ with hn
  have nk : k ≤ (n : ℝ) := Nat.le_ceil k
  have nk' : (n : ℝ) ≤ 2 * k := by
    have := Nat.ceil_lt_add_one (by linarith : 0 ≤ k)
    rw [hn]
    linarith
  have n0 : (0 : ℝ) < n := by linarith
  set pt : ℕ × ℕ → ℂ := fun a => toC ![(a.1 : ℤ), (a.2 : ℤ)] with hpt
  set cell : ℕ × ℕ → ℤ × ℤ := fun a =>
    (⌊(n : ℝ) * Int.fract (H (pt a)).re⌋, ⌊(n : ℝ) * Int.fract (H (pt a)).im⌋) with hcell
  have maps : ∀ a ∈ Finset.range (n + 1) ×ˢ Finset.range (n + 1),
      cell a ∈ Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n := by
    intro a _
    have one : ∀ x : ℝ, ⌊(n : ℝ) * Int.fract x⌋ ∈ Finset.Ico (0 : ℤ) n := by
      intro x
      rw [Finset.mem_Ico, Int.floor_nonneg, Int.floor_lt]
      refine ⟨mul_nonneg n0.le (Int.fract_nonneg _), ?_⟩
      push_cast
      exact mul_lt_of_lt_one_right n0 (Int.fract_lt_one _)
    exact Finset.mem_product.2 ⟨one _, one _⟩
  have card : (Finset.Ico (0 : ℤ) n ×ˢ Finset.Ico (0 : ℤ) n).card
      < (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
    simp only [Finset.card_product, Int.card_Ico, sub_zero, Int.toNat_natCast, Finset.card_range]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  obtain ⟨a, ha, b, hb, ne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card maps
  simp only [Finset.mem_product, Finset.mem_range] at ha hb
  set v : Z2 := ![(a.1 : ℤ) - b.1, (a.2 : ℤ) - b.2] with hv
  have ev : toC v = pt a - pt b := by
    apply Complex.ext <;> simp [hv, hpt, toC]
  set K : Z2 := ![⌊(H (pt a)).re⌋ - ⌊(H (pt b)).re⌋, ⌊(H (pt a)).im⌋ - ⌊(H (pt b)).im⌋] with hK
  refine ⟨v, K, ?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    exact ne (Prod.ext (by omega) (by omega))
  · have c : ∀ x y : ℕ, x < n + 1 → y < n + 1 → |(x : ℝ) - y| ≤ n := by
      intro x y hx hy
      have hx' : (x : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hx
      have hy' : (y : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 hy
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) x, Nat.cast_nonneg (α := ℝ) y]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have r : (toC v).re = (a.1 : ℝ) - b.1 := by simp [hv, toC]
    have i : (toC v).im = (a.2 : ℝ) - b.2 := by simp [hv, toC]
    rw [r, i]
    linarith [c _ _ ha.1 hb.1, c _ _ ha.2 hb.2]
  · have close : ∀ x y : ℝ, ⌊(n : ℝ) * Int.fract x⌋ = ⌊(n : ℝ) * Int.fract y⌋ →
        |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) - (x - y)| ≤ 1 / k := by
      intro x y h
      have h' := Int.abs_sub_lt_one_of_floor_eq_floor h
      rw [← mul_sub, abs_mul, abs_of_pos n0] at h'
      have e : ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) - (x - y) = -(Int.fract x - Int.fract y) := by
        rw [Int.fract, Int.fract]
        push_cast
        ring
      rw [e, abs_neg, le_div_iff₀ (by linarith)]
      exact ((mul_le_mul_of_nonneg_left nk (abs_nonneg _)).trans (by rw [mul_comm]; exact h'.le))
    simp only [hcell, Prod.mk.injEq] at eq
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    rw [ev, hadd]
    have r : (toC K - (H (pt a) - H (pt b))).re
        = ((⌊(H (pt a)).re⌋ - ⌊(H (pt b)).re⌋ : ℤ) : ℝ) - ((H (pt a)).re - (H (pt b)).re) := by
      simp [hK, toC]
    have i : (toC K - (H (pt a) - H (pt b))).im
        = ((⌊(H (pt a)).im⌋ - ⌊(H (pt b)).im⌋ : ℤ) : ℝ) - ((H (pt a)).im - (H (pt b)).im) := by
      simp [hK, toC]
    rw [r, i, show (2 : ℝ) / k = 1 / k + 1 / k by ring]
    exact add_le_add (close _ _ eq.1) (close _ _ eq.2)

/-- Two points at which the same pair of vectors is bad are close. -/
theorem bad_diam {r D s k : ℝ} {ν : ℂ} (hν : ‖ν‖ = 1) (hD : 1 ≤ D) (hDs' : D ≤ s) (hsr : s ≤ 1 / 100 * r)
    (hk : 20 ≤ k) (km : k ^ 1000 = gain 2 r D ν s) {v : Z2} (hv : v ≠ 0) (nv : ‖toC v‖ ≤ 8 * k) (K : Z2)
    {z z' : ℂ} (hzs : ‖z - ((r - 2 * D : ℝ) : ℂ) * ν‖ ≤ 11 * s)
    (hz2 : ‖toC K - hessVec (radial r) z (toC v)‖ < k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * r)))
    (hz's : ‖z' - ((r - 2 * D : ℝ) : ℂ) * ν‖ ≤ 11 * s)
    (hz'2 : ‖toC K - hessVec (radial r) z' (toC v)‖ < k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * r))) :
    ‖z - z'‖ ≤ 500000 * s / k ^ 8 := by
  have s1 : 1 ≤ s := hD.trans hDs'
  have r100 : 100 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have s0 : 0 < s := by linarith
  have k1 : 1 ≤ k := by linarith
  have k0 : 0 < k := by linarith
  have pw : ∀ i j : ℕ, i ≤ j → k ^ i ≤ k ^ j := fun i j h => pow_le_pow_right₀ k1 h
  set m := gain 2 r D ν s with hm
  set z₀ : ℂ := ((r - 2 * D : ℝ) : ℂ) * ν with hz₀
  have nz₀ : ‖z₀‖ = r - 2 * D := by
    rw [hz₀, norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg (by linarith)]
  have nrν : ‖(r : ℂ) * ν‖ = r := by
    rw [norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg r0.le]
  have ann : ∀ z : ℂ, ‖z - z₀‖ ≤ 11 * s → r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * r := by
    intro z hz
    have a := norm_le_norm_add_norm_sub' z z₀
    have b := norm_le_norm_add_norm_sub' z₀ z
    rw [norm_sub_rev] at b
    constructor <;> linarith
  set δ : ℝ := k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * r)) with hδ
  have v1 := one_le_norm_toC hv
  have a := ann z hzs
  have a' := ann z' hz's
  have sum : r ≤ ‖z + z'‖ := by
    have h1 := norm_le_norm_add_norm_sub' ((2 : ℂ) * z₀) (z + z')
    have h2 : ‖(2 : ℂ) * z₀ - (z + z')‖ ≤ ‖z - z₀‖ + ‖z' - z₀‖ := by
      rw [show (2 : ℂ) * z₀ - (z + z') = -(z - z₀) + -(z' - z₀) by ring]
      exact (norm_add_le _ _).trans (by rw [norm_neg, norm_neg])
    rw [norm_mul, RCLike.norm_ofNat, nz₀] at h1
    linarith [hzs, hz's]
  have near : ‖hessVec (radial r) z (toC v) - hessVec (radial r) z' (toC v)‖ ≤ 2 * δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (hessVec (radial r) z (toC v)) (toC K)
      (hessVec (radial r) z' (toC v))
    rw [norm_sub_rev (hessVec (radial r) z (toC v)) (toC K)] at h
    linarith [hz2, hz'2]
  have low := le_hess r0 a.1 a.2 a'.1 a'.2 sum (toC v)
  have d1 : ‖z - z'‖ ≤ 64 * r * δ := by
    have h : ‖z - z'‖ / (32 * r) ≤ 2 * δ := by
      refine le_trans ?_ (low.trans near)
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) v1) (by positivity)
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  -- the translation shows that the box is large
  have a₁ : r / 2 ≤ ‖(r : ℂ) * ν‖ ∧ ‖(r : ℂ) * ν‖ ≤ 2 * r := by
    rw [nrν]
    constructor <;> linarith
  have zr : ‖z - (r : ℂ) * ν‖ ≤ 13 * s := by
    have h := norm_sub_le_norm_sub_add_norm_sub z z₀ ((r : ℂ) * ν)
    have e : ‖z₀ - (r : ℂ) * ν‖ = 2 * D := by
      rw [hz₀, ← sub_mul, ← ofReal_sub, norm_mul, Complex.norm_real, hν, mul_one,
        show r - 2 * D - r = -(2 * D) by ring, norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith [hzs]
  have dist : distZ (proj ν (toC v)) ≤ δ + 3328 * k * s / r := by
    have h0 : distZ (proj ν (toC v)) ≤ ‖proj ν (toC v) - toC K‖ :=
      ciInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ K
    have h1 := norm_sub_le_norm_sub_add_norm_sub (proj ν (toC v)) (hessVec (radial r) z (toC v)) (toC K)
    have h2 := hess_le r0 a.1 a.2 a₁.1 a₁.2 (toC v)
    rw [hess_circle r0 hν, norm_sub_rev] at h2
    have h3 : 32 * ‖toC v‖ * ‖z - (r : ℂ) * ν‖ / r ≤ 3328 * k * s / r := by
      refine div_le_div_of_nonneg_right ?_ r0.le
      refine (mul_le_mul (mul_le_mul_of_nonneg_left nv (by norm_num)) zr (norm_nonneg _)
        (by positivity)).trans (le_of_eq (by ring))
    rw [norm_sub_rev (hessVec (radial r) z (toC v)) (toC K)] at h1
    linarith [hz2]
  have mc : m ≤ s ^ 2 / r + (‖toC v‖ + s * distZ (proj ν (toC v))) := by
    refine (min_le_left _ _).trans ?_
    unfold cost
    refine add_le_add le_rfl ?_
    rw [norm_toC]
    refine ciInf_le ⟨0, ?_⟩ (⟨v, hv⟩ : {v : Z2 // v ≠ 0})
    rintro _ ⟨w, rfl⟩
    refine add_nonneg (by rw [← norm_toC]; positivity) (mul_nonneg s0.le ?_)
    exact Real.iInf_nonneg fun _ => norm_nonneg _
  have sδ : s * δ = k ^ 12 + s ^ 2 / r / k ^ 8 := by
    rw [hδ]
    field_simp
  have big : m ≤ 6660 * k * (s ^ 2 / r) := by
    set q := s ^ 2 / r with hq
    have q0 : 0 ≤ q := by positivity
    have h1 : s * distZ (proj ν (toC v)) ≤ k ^ 12 + q / k ^ 8 + 3328 * k * q := by
      refine (mul_le_mul_of_nonneg_left dist s0.le).trans (le_of_eq ?_)
      rw [mul_add, sδ, hq]
      field_simp
    have h2 : q / k ^ 8 ≤ q := div_le_self q0 (one_le_pow₀ k1)
    have h3 : 8 * k + k ^ 12 ≤ m / 2 := by
      have h4 : k ≤ k ^ 12 := by simpa using pw 1 12 (by norm_num)
      have h5 : 18 * k ^ 12 ≤ k ^ 13 := by
        rw [pow_succ k 12, mul_comm (k ^ 12)]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h6 : k ^ 13 ≤ m := km ▸ pw 13 1000 (by norm_num)
      linarith
    have h7 : q ≤ k * q := le_mul_of_one_le_left q0 k1
    nlinarith
  have d2 : r * δ ≤ 6661 * s / k ^ 8 := by
    have e : r * δ = r * k ^ 12 / s + s / k ^ 8 := by
      rw [hδ]
      field_simp
    have h : r * k ^ 12 / s ≤ 6660 * s / k ^ 8 := by
      rw [div_le_div_iff₀ s0 (by positivity)]
      have h1 : m * r ≤ 6660 * k * s ^ 2 := by
        have := mul_le_mul_of_nonneg_right big r0.le
        refine this.trans (le_of_eq ?_)
        field_simp
      have h2 : k ^ 21 ≤ m := km ▸ pw 21 1000 (by norm_num)
      have h3 : k ^ 21 * r ≤ 6660 * k * s ^ 2 := (mul_le_mul_of_nonneg_right h2 r0.le).trans h1
      have h4 : k ^ 20 * r ≤ 6660 * s ^ 2 := by
        refine le_of_mul_le_mul_left ?_ k0
        calc k * (k ^ 20 * r) = k ^ 21 * r := by ring
          _ ≤ 6660 * k * s ^ 2 := h3
          _ = k * (6660 * s ^ 2) := by ring
      calc r * k ^ 12 * k ^ 8 = k ^ 20 * r := by ring
        _ ≤ 6660 * s ^ 2 := h4
        _ = 6660 * s * s := by ring
    rw [e]
    refine (add_le_add h le_rfl).trans (le_of_eq ?_)
    ring
  refine d1.trans ?_
  have h : 64 * r * δ ≤ 64 * (6661 * s / k ^ 8) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left d2 (by norm_num)
  refine h.trans ?_
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end AlignedRotor.WeakEst

namespace AlignedRotor

open AlignedRotor.WeakEst

theorem ExceptionalSet_holds : ExceptionalSet := by
  set A : ℝ := 500000 with hA
  set C : ℝ := 361 * 6003 ^ 2 * 4 * A ^ 2 + 8 with hC
  refine ⟨C, 1 / 100, 20, by positivity, by norm_num, by norm_num,
    fun r D ν s k hν hD hDs hsr hk hk0 => ?_⟩
  have hDs' : D ≤ s := le_trans (by nlinarith) hDs
  have s1 : 1 ≤ s := hD.trans hDs'
  have r100 : 100 ≤ r := by linarith
  have r0 : 0 < r := by linarith
  have s0 : 0 < s := by linarith
  have k1 : 1 ≤ k := by linarith
  have k0 : 0 < k := by linarith
  set m := gain 2 r D ν s with hm
  have m0 : 0 ≤ m := by
    have i0 : 0 ≤ ⨅ v : {v : Z2 // v ≠ 0}, (zdNorm v.1 + s * distZ (proj ν (toC v.1))) := by
      refine Real.iInf_nonneg fun v => add_nonneg (by rw [← norm_toC]; positivity) (mul_nonneg s0.le ?_)
      exact Real.iInf_nonneg fun _ => norm_nonneg _
    exact le_min (add_nonneg (by positivity) i0) (le_min (by positivity) (by positivity))
  have km : k ^ 1000 = m := by
    rw [hk, one_div]
    exact_mod_cast Real.rpow_inv_natCast_pow m0 (n := 1000) (by norm_num)
  have pw : ∀ i j : ℕ, i ≤ j → k ^ i ≤ k ^ j := fun i j h => pow_le_pow_right₀ k1 h
  have kle : k ≤ m := by
    rw [← km]
    simpa using pw 1 1000 (by norm_num)
  have ksr : k * s ≤ r := by
    have h : m ≤ r / s := (min_le_right _ _).trans (min_le_right _ _)
    have := kle.trans h
    rwa [le_div_iff₀ s0] at this
  set z₀ : ℂ := ((r - 2 * D : ℝ) : ℂ) * ν with hz₀
  have nz₀ : ‖z₀‖ = r - 2 * D := by
    rw [hz₀, norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg (by linarith)]
  have nrν : ‖(r : ℂ) * ν‖ = r := by
    rw [norm_mul, Complex.norm_real, hν, mul_one, Real.norm_of_nonneg r0.le]
  have ann : ∀ z : ℂ, ‖z - z₀‖ ≤ 11 * s → r / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 * r := by
    intro z hz
    have a := norm_le_norm_add_norm_sub' z z₀
    have b := norm_le_norm_add_norm_sub' z₀ z
    rw [norm_sub_rev] at b
    constructor <;> linarith
  set δ : ℝ := k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * r)) with hδ
  set B : Z2 → Z2 → Set ℂ := fun v K => {z | ‖z - z₀‖ ≤ 11 * s ∧ ‖toC K - hessVec (radial r) z (toC v)‖ ≤ 2 / k ∧
    ‖toC K - hessVec (radial r) z (toC v)‖ < δ} with hB
  set V : Finset Z2 := (latBall 0 (8 * k)).filter (· ≠ 0) with hV
  set W : Z2 → Finset Z2 := fun v => latBall (hessVec (radial r) z₀ (toC v)) 3000 with hW
  set E₀ : Set ℂ := ⋃ v ∈ V, ⋃ K ∈ W v, B v K with hE₀
  have two : (2 : ℝ) / k ≤ 1 := by
    rw [div_le_one k0]
    linarith
  have z₀ann := ann z₀ (by rw [sub_self, norm_zero]; positivity)
  -- the diameter of one bad set
  have diam : ∀ v ∈ V, ∀ K, ∀ z ∈ B v K, ∀ z' ∈ B v K, ‖z - z'‖ ≤ A * s / k ^ 8 := by
    intro v hv K z hz z' hz'
    rw [hV, Finset.mem_filter] at hv
    have nv : ‖toC v‖ ≤ 8 * k := by
      have := (Finset.mem_filter.1 hv.1).2
      rwa [sub_zero] at this
    exact bad_diam hν hD hDs' hsr hk0 km hv.2 nv K hz.1 hz.2.2 hz'.1 hz'.2.2
  have meas : ∀ v K, MeasurableSet (B v K) := by
    intro v K
    have : Measurable fun z => ‖toC K - hessVec (radial r) z (toC v)‖ := by
      have h : Measurable fun z => hessVec (radial r) z (toC v) := by
        have m1 : ∀ w : ℂ, Measurable fun z => fderiv ℝ (fderiv ℝ (radial r)) z (toC v) w := fun w =>
          ((ContinuousLinearMap.apply ℝ ℝ w).continuous.measurable.comp
            ((ContinuousLinearMap.apply ℝ (ℂ →L[ℝ] ℝ) (toC v)).continuous.measurable.comp
              (measurable_fderiv ℝ (fderiv ℝ (radial r)))))
        have e : (fun z => hessVec (radial r) z (toC v)) = fun z =>
            Complex.measurableEquivRealProd.symm (fderiv ℝ (fderiv ℝ (radial r)) z (toC v) 1,
              fderiv ℝ (fderiv ℝ (radial r)) z (toC v) I) := rfl
        rw [e]
        exact Complex.measurableEquivRealProd.symm.measurable.comp ((m1 1).prodMk (m1 I))
      exact (measurable_const.sub h).norm
    exact (measurableSet_le ((measurable_id.sub_const z₀).norm) measurable_const).inter
      ((measurableSet_le this measurable_const).inter (measurableSet_lt this measurable_const))
  have volB : ∀ v ∈ V, ∀ K, volume (B v K) ≤ ENNReal.ofReal (4 * (A * s / k ^ 8) ^ 2) := by
    intro v hv K
    rcases (B v K).eq_empty_or_nonempty with h | ⟨z', hz'⟩
    · rw [h, measure_empty]
      exact zero_le
    have sub : B v K ⊆ Metric.closedBall z' (A * s / k ^ 8) := fun z hz => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact diam v hv K z hz z' hz'
    refine (measure_mono sub).trans ?_
    have ρ0 : 0 ≤ A * s / k ^ 8 := by positivity
    rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow ρ0, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity), NNReal.coe_real_pi, mul_comm]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity))
  refine ⟨E₀, ?_, ?_, ?_⟩
  · exact V.measurableSet_biUnion fun v _ => (W v).measurableSet_biUnion fun K _ => meas v K
  · set β : ℝ := 4 * (A * s / k ^ 8) ^ 2 with hβ
    have h1 : volume E₀ ≤ ∑ v ∈ V, ∑ K ∈ W v, ENNReal.ofReal β := by
      refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun K _ => volB v hv K)
    have β0 : 0 ≤ β := by positivity
    have h2 : ∑ v ∈ V, ∑ K ∈ W v, ENNReal.ofReal β = ENNReal.ofReal (∑ v ∈ V, ∑ K ∈ W v, β) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => β0]
      exact Finset.sum_congr rfl fun _ _ => (ENNReal.ofReal_sum_of_nonneg fun _ _ => β0).symm
    refine h1.trans (h2 ▸ ENNReal.ofReal_le_ofReal ?_)
    have cW : ∀ v, ((W v).card : ℝ) ≤ 6003 ^ 2 := fun v => by
      refine (card_latBall _ (by norm_num)).trans (le_of_eq ?_)
      norm_num
    have cV : (V.card : ℝ) ≤ 361 * k ^ 2 := by
      have h := card_latBall 0 (R := 8 * k) (by positivity)
      refine (Nat.cast_le.2 (Finset.card_filter_le _ _)).trans (h.trans ?_)
      rw [show (361 : ℝ) * k ^ 2 = (19 * k) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : ∑ v ∈ V, ∑ K ∈ W v, β ≤ (361 * k ^ 2) * (6003 ^ 2 * β) := by
      refine (Finset.sum_le_card_nsmul V _ (6003 ^ 2 * β) fun v _ => ?_).trans ?_
      · rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (cW v) β0
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right cV (by positivity)
    refine h3.trans ?_
    have e : 361 * k ^ 2 * (6003 ^ 2 * β) = (361 * 6003 ^ 2 * 4 * A ^ 2) * (s ^ 2 / k ^ 14) := by
      rw [hβ]
      field_simp
    rw [e, mul_div_assoc C]
    refine mul_le_mul (by rw [hC]; linarith) ?_ (by positivity) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) k0 (by simpa using pw 1 14 (by norm_num))
  · intro z hz hzE
    have a := ann z hz
    have z0 : z ≠ 0 := norm_pos_iff.1 (by linarith [a.1])
    set H : ℂ → ℂ := fun v => hessVec (radial r) z v with hH
    have hadd : ∀ x y, H (x - y) = H x - H y := by
      intro x y
      simp only [hH, hess_radial r0.ne' z0, map_sub]
      ring
    obtain ⟨v, K, v0, nv, close⟩ := box H hadd k1
    have C8 : 8 ≤ C := by
      rw [hC]
      exact le_add_of_nonneg_left (by positivity)
    refine ⟨v, K, v0, ?_, ?_, ?_⟩
    · rw [← norm_toC]
      exact nv.trans (mul_le_mul_of_nonneg_right C8 k0.le)
    · exact close.trans (div_le_div_of_nonneg_right (le_trans (by norm_num) C8) k0.le)
    · by_contra hlt
      rw [not_le] at hlt
      refine hzE (Set.mem_biUnion (x := v) ?_ (Set.mem_biUnion (x := K) ?_ ⟨hz, close, hlt⟩))
      · rw [Finset.mem_coe, Finset.mem_filter]
        exact ⟨mem_latBall (by rwa [sub_zero]), v0⟩
      · refine Finset.mem_coe.2 (mem_latBall ?_)
        have h := norm_sub_le_norm_sub_add_norm_sub (toC K) (H (toC v)) (hessVec (radial r) z₀ (toC v))
        have h2 := hess_le r0 a.1 a.2 z₀ann.1 z₀ann.2 (toC v)
        have h3 : 32 * ‖toC v‖ * ‖z - z₀‖ / r ≤ 2816 := by
          rw [div_le_iff₀ r0]
          have := mul_le_mul nv hz (norm_nonneg _) (by positivity)
          nlinarith only [this, ksr]
        linarith [show ‖toC K - H (toC v)‖ ≤ 1 from close.trans two]

end AlignedRotor

/-! ### The weak estimate -/

namespace AlignedRotor.WeakEst

open AlignedRotor.Circuit Set Metric
open scoped Convolution

/-- The square whose normalized indicator is smoothed in `ψ`. -/
def S : Set ℂ := {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3}

theorem S_eq : S = holding (1 / 3) 0 := by
  ext y
  simp [S, holding, toC]

theorem measurableSet_S : MeasurableSet S := S_eq ▸ measurableSet_holding _ _

theorem volume_S : volume.real S = 4 / 9 := by
  rw [S_eq, volume_holding (by norm_num)]
  norm_num

theorem integrable_S : Integrable (S.indicator fun _ => (1 : ℝ)) := by
  refine (integrable_indicator_iff measurableSet_S).2 (integrableOn_const fun h => ?_)
  have := volume_S
  rw [measureReal_def, h, ENNReal.toReal_top] at this
  norm_num at this

theorem bump_facts : Continuous bump ∧ HasCompactSupport bump ∧ (∀ w, 0 ≤ bump w) ∧ (∀ w, bump w ≠ 0 → ‖w‖ < 1 / 4)
    ∧ ∫ w, bump w = 1 := by
  set β : ContDiffBump (0 : ℂ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩ with hβ
  have e : bump = β.normed volume := rfl
  refine ⟨e ▸ β.continuous_normed, e ▸ β.hasCompactSupport_normed, fun w => e ▸ β.nonneg_normed _,
    fun w hw => ?_, e ▸ β.integral_normed⟩
  have : w ∈ Function.support (β.normed volume) := hw
  rw [β.support_normed_eq, mem_ball_zero_iff] at this
  exact this

theorem psi_eq : psi = fun z => 9 / 4 *
    ((S.indicator fun _ => (1 : ℝ)) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] bump) z := by
  funext z
  unfold psi
  rw [show {y : ℂ | |y.re| ≤ 1 / 3 ∧ |y.im| ≤ 1 / 3} = S from rfl, convolution_def,
    ← integral_indicator measurableSet_S]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases h : y ∈ S <;> simp [h]

theorem continuous_psi : Continuous psi := by
  obtain ⟨c, cs, -⟩ := bump_facts
  rw [psi_eq]
  exact continuous_const.mul (cs.continuous_convolution_right _ integrable_S.locallyIntegrable c)

theorem integral_psi : ∫ z, psi z = 1 := by
  obtain ⟨c, cs, -, -, i⟩ := bump_facts
  rw [psi_eq, integral_const_mul, integral_convolution _ integrable_S (c.integrable_of_hasCompactSupport cs),
    integral_indicator_const _ measurableSet_S, volume_S, i]
  norm_num

theorem psi_nonneg (z : ℂ) : 0 ≤ psi z :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ => bump_facts.2.2.1 _)

theorem norm_le_of_psi {z : ℂ} (h : psi z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra hz
  refine h ?_
  unfold psi
  rw [setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_, mul_zero]
  by_contra hb
  have h1 := bump_facts.2.2.2.1 _ hb
  have h2 : ‖y‖ ≤ 1 / 3 + 1 / 3 := (norm_le_abs_re_add_abs_im _).trans (add_le_add hy.1 hy.2)
  have h3 := norm_le_norm_add_norm_sub' z y
  exact hz (by linarith)

theorem psiT_nonneg (T : ℝ) (z : ℂ) : 0 ≤ psiT T z := div_nonneg (psi_nonneg _) (sq_nonneg _)

theorem continuous_psiT (T : ℝ) : Continuous (psiT T) :=
  (continuous_psi.comp (continuous_id.div_const _)).div_const _

theorem norm_le_of_psiT {T : ℝ} (hT : 0 < T) {z : ℂ} (h : psiT T z ≠ 0) : ‖z‖ ≤ T := by
  have h' : psi (z / T) ≠ 0 := fun e => h (by rw [psiT, e, zero_div])
  have := norm_le_of_psi h'
  rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hT.le, div_le_one hT] at this

theorem integral_psiT {T : ℝ} (hT : 0 < T) : ∫ z, psiT T z = 1 := by
  have e : (fun z : ℂ => psiT T z) = fun z => psi (T⁻¹ • z) / T ^ 2 := by
    funext z
    rw [psiT, Complex.real_smul, ofReal_inv, inv_mul_eq_div]
  rw [e, integral_div, Measure.integral_comp_inv_smul volume psi T, Complex.finrank_real_complex, integral_psi,
    abs_of_pos (by positivity), smul_eq_mul, mul_one, div_self (by positivity)]

theorem integrable_psiT {T : ℝ} (hT : 0 < T) : Integrable (psiT T) := by
  by_contra h
  have := integral_psiT hT
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem psiT_le (T : ℝ) : ∃ M, ∀ z, psiT T z ≤ M := by
  have cs : HasCompactSupport psi :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
      by_contra h
      exact hz (mem_closedBall_zero_iff.2 (norm_le_of_psi h))
  obtain ⟨M, hM⟩ := continuous_psi.bounded_above_of_compact_support cs
  exact ⟨M / T ^ 2, fun z => div_le_div_of_nonneg_right ((le_abs_self _).trans (hM _)) (sq_nonneg _)⟩

theorem measurable_errStar (u : Z2 → ℤ) : Measurable (errStar u) := by
  have pair : ∀ f g : ℂ → ℝ, Measurable f → Measurable g → Measurable fun z => (⟨f z, g z⟩ : ℂ) :=
    fun f g hf hg => Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk hg)
  have fl : Measurable fun z : ℂ => (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : Z2) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact (measurable_re.add_const _).floor
    · exact (measurable_im.add_const _).floor
  have c : ∀ f : Z2 → ℝ, Measurable fun z : ℂ => f ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] :=
    fun f => (measurable_of_countable f).comp fl
  have cur' : Measurable (curStar u) := by
    refine pair _ _ ?_ ?_
    · have fr : Measurable fun z : ℂ => Int.fract (z.re + 1 / 2) := (measurable_re.add_const _).fract
      exact ((measurable_const.sub fr).mul (c fun x => (cur u 0 (x - unitStep 0) : ℝ))).add
        (fr.mul (c fun x => (cur u 0 x : ℝ)))
    · have fr : Measurable fun z : ℂ => Int.fract (z.im + 1 / 2) := (measurable_im.add_const _).fract
      exact ((measurable_const.sub fr).mul (c fun x => (cur u 1 (x - unitStep 1) : ℝ))).add
        (fr.mul (c fun x => (cur u 1 x : ℝ)))
  have grad : Measurable fun z => gradC (interp fun y => (u y : ℝ) / 4) z :=
    pair _ _ (measurable_fderiv_apply_const ℝ _ 1) (measurable_fderiv_apply_const ℝ _ I)
  exact (cur'.add grad).sub_const _

theorem ae_off_lines : ∀ᵐ z : ℂ, Int.fract z.re ≠ 0 ∧ Int.fract z.im ≠ 0 := by
  have line : ∀ (f : ℝ × ℝ → ℝ), (∀ n : ℤ, volume (f ⁻¹' {(n : ℝ)}) = 0) →
      ∀ g : ℂ → ℝ, (∀ z, g z = f (Complex.measurableEquivRealProd z)) → (∀ n : ℤ, MeasurableSet (f ⁻¹' {(n : ℝ)})) →
        ∀ᵐ z : ℂ, Int.fract (g z) ≠ 0 := by
    intro f hf g hg mf
    have h : ∀ n : ℤ, ∀ᵐ z : ℂ, g z ≠ n := by
      intro n
      rw [ae_iff]
      have e : {z : ℂ | ¬g z ≠ n} = Complex.measurableEquivRealProd ⁻¹' (f ⁻¹' {(n : ℝ)}) := by
        ext z
        simp [hg]
      rw [e, Complex.volume_preserving_equiv_real_prod.measure_preimage (mf n).nullMeasurableSet]
      exact hf n
    filter_upwards [ae_all_iff.2 h] with z hz e
    obtain ⟨n, hn⟩ := Int.fract_eq_zero_iff.1 e
    exact hz n hn.symm
  have h1 := line Prod.fst (fun n => by
    rw [show (Prod.fst ⁻¹' {(n : ℝ)} : Set (ℝ × ℝ)) = {(n : ℝ)} ×ˢ univ by ext; simp, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, zero_mul]) Complex.re (fun _ => rfl)
    (fun n => measurable_fst (measurableSet_singleton _))
  have h2 := line Prod.snd (fun n => by
    rw [show (Prod.snd ⁻¹' {(n : ℝ)} : Set (ℝ × ℝ)) = univ ×ˢ {(n : ℝ)} by ext; simp, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_singleton, mul_zero]) Complex.im (fun _ => rfl)
    (fun n => measurable_snd (measurableSet_singleton _))
  exact h1.and h2

theorem volume_disk {R : ℝ} (hR : 0 ≤ R) (c : ℂ) : volume.real (closedBall c R) ≤ 4 * R ^ 2 := by
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR,
    ENNReal.coe_toReal, NNReal.coe_real_pi, mul_comm]
  exact mul_le_mul_of_nonneg_right Real.pi_le_four (sq_nonneg _)

/-- The part of a disk about a point of the circle within `w` of the circle has area at most `4 R w`. -/
theorem volume_strip {a R w : ℝ} (hR : 0 ≤ R) (hw : 0 ≤ w) (hRa : R ≤ a / 4) (hwa : w ≤ a / 4) {ν : ℂ}
    (hν : ‖ν‖ = 1) : volume {y : ℂ | ‖y - a * ν‖ ≤ R ∧ a - w < ‖y‖ ∧ ‖y‖ < a} ≤ ENNReal.ofReal (4 * R * w) := by
  have a0 : 0 ≤ a := by linarith
  set ρ : Circle := ⟨conj ν, mem_sphere_zero_iff_norm.2 (by rw [RCLike.norm_conj, hν])⟩ with hρ
  set S' : Set ℂ := {y : ℂ | ‖y - a‖ ≤ R ∧ a - w < ‖y‖ ∧ ‖y‖ < a} with hS'
  have mS' : MeasurableSet S' :=
    (measurableSet_le (measurable_id.sub_const _).norm measurable_const).inter
      ((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))
  have cν : conj ν * ν = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hν]
    norm_num
  have e : {y : ℂ | ‖y - a * ν‖ ≤ R ∧ a - w < ‖y‖ ∧ ‖y‖ < a} = rotation ρ ⁻¹' S' := by
    ext y
    have h1 : rotation ρ y = conj ν * y := rfl
    have h2 : conj ν * y - a = conj ν * (y - a * ν) := by linear_combination (a : ℂ) * cν
    simp only [hS', mem_preimage, mem_setOf_eq, h1, h2, norm_mul, RCLike.norm_conj, hν, one_mul]
  rw [e, (rotation ρ).measurePreserving.measure_preimage mS'.nullMeasurableSet]
  set P : Set (ℝ × ℝ) := {p | |p.2| ≤ R ∧ √((a - w) ^ 2 - p.2 ^ 2) < p.1 ∧ p.1 < √(a ^ 2 - p.2 ^ 2)} with hP
  have mP : MeasurableSet P :=
    (measurableSet_le measurable_snd.abs measurable_const).inter
      ((measurableSet_lt ((measurable_const.sub (measurable_snd.pow_const 2)).sqrt) measurable_fst).inter
        (measurableSet_lt measurable_fst ((measurable_const.sub (measurable_snd.pow_const 2)).sqrt)))
  have sub : S' ⊆ Complex.measurableEquivRealProd ⁻¹' P := by
    rintro y ⟨h1, h2, h3⟩
    have i : |y.im| ≤ R := by
      have := abs_im_le_norm (y - a)
      rw [sub_im, ofReal_im, sub_zero] at this
      exact this.trans h1
    have re : 0 < y.re := by
      have := (abs_le.1 ((abs_re_le_norm (y - a)).trans h1)).1
      rw [sub_re, ofReal_re] at this
      rcases eq_or_lt_of_le a0 with h | h
      · exact absurd h3 (by rw [← h]; exact not_lt.2 (norm_nonneg _))
      · linarith
    have n : ‖y‖ ^ 2 = y.re ^ 2 + y.im ^ 2 := sq_norm y
    refine ⟨i, ?_, ?_⟩
    · change √((a - w) ^ 2 - y.im ^ 2) < y.re
      refine (Real.sqrt_lt' re).2 ?_
      have := pow_lt_pow_left₀ h2 (by linarith) two_ne_zero
      linarith
    · change y.re < √(a ^ 2 - y.im ^ 2)
      refine (Real.lt_sqrt re.le).2 ?_
      have := pow_lt_pow_left₀ h3 (norm_nonneg _) two_ne_zero
      linarith
  refine (measure_mono sub).trans ?_
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage mP.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm mP]
  have fib : ∀ t : ℝ, volume ((fun x : ℝ => (x, t)) ⁻¹' P) ≤
      (Icc (-R) R).indicator (fun _ => ENNReal.ofReal (2 * w)) t := by
    intro t
    by_cases ht : |t| ≤ R
    · rw [indicator_of_mem (show t ∈ Icc (-R) R from abs_le.1 ht)]
      have sub' : (fun x : ℝ => (x, t)) ⁻¹' P ⊆ Ioo (√((a - w) ^ 2 - t ^ 2)) (√(a ^ 2 - t ^ 2)) := fun x hx => hx.2
      refine (measure_mono sub').trans ?_
      rw [Real.volume_Ioo]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases eq_or_lt_of_le a0 with h | h
      · have w0 : w = 0 := by linarith
        rw [w0, sub_zero, sub_self, mul_zero]
      have t2 : t ^ 2 ≤ (a / 4) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ht.trans hRa) 2
      have aw : (3 * a / 4) ^ 2 ≤ (a - w) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      set x := √(a ^ 2 - t ^ 2) with hx
      set y := √((a - w) ^ 2 - t ^ 2) with hy
      have x2 : x ^ 2 = a ^ 2 - t ^ 2 := Real.sq_sqrt (by nlinarith only [t2, h])
      have y2 : y ^ 2 = (a - w) ^ 2 - t ^ 2 := Real.sq_sqrt (by nlinarith only [t2, aw, h])
      have xl : 9 / 10 * a ≤ x := Real.le_sqrt_of_sq_le (by nlinarith only [t2, h])
      have yl : 7 / 10 * a ≤ y := Real.le_sqrt_of_sq_le (by nlinarith only [t2, aw, h])
      have prod : (x - y) * (x + y) ≤ 2 * a * w := by
        have : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by ring
        rw [this, x2, y2]
        nlinarith only [sq_nonneg w]
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.1 hc) (show 0 < x + y by linarith)
      have := mul_le_mul_of_nonneg_left (show a ≤ x + y by linarith) (show 0 ≤ 2 * w by linarith)
      linarith
    · have : (fun x : ℝ => (x, t)) ⁻¹' P = ∅ := eq_empty_of_forall_notMem fun x hx => ht hx.1
      rw [this, measure_empty]
      exact zero_le
  refine (lintegral_mono fib).trans ?_
  rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-! #### The potential of the disk -/

theorem contDiffAt_radial {r : ℝ} (hr : r ≠ 0) {y : ℂ} (hy : y ≠ 0) : ContDiffAt ℝ 4 (radial r) y := by
  have n : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  exact (((contDiff_norm_sq ℝ).contDiffAt.sub contDiffAt_const).div_const _).add
    (contDiffAt_const.mul ((contDiffAt_const.div (contDiffAt_norm ℝ hy) n).log (div_ne_zero hr n)))

theorem second_radial {r : ℝ} (hr : r ≠ 0) {y : ℂ} (hy : y ≠ 0) (v w : ℂ) :
    fderiv ℝ (fderiv ℝ (radial r)) y v w =
      (v.re * w.re + v.im * w.im) / 2 + r ^ 2 / 2 * (v * w * (y ^ 2)⁻¹).re := by
  have lin : fderiv ℝ (fderiv ℝ (radial r)) y v w =
      w.re * (hessVec (radial r) y v).re + w.im * (hessVec (radial r) y v).im := by
    have e : w = w.re • (1 : ℂ) + w.im • I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
    conv_lhs => rw [e, map_add, map_smul, map_smul]
    rfl
  have key : w.re * (conj v / conj y ^ 2).re + w.im * (conj v / conj y ^ 2).im = (v * w * (y ^ 2)⁻¹).re := by
    have : conj v / conj y ^ 2 = conj (v * (y ^ 2)⁻¹) := by
      rw [map_mul, map_inv₀, map_pow, div_eq_mul_inv]
    rw [this, show v * w * (y ^ 2)⁻¹ = v * (y ^ 2)⁻¹ * w by ring, conj_re, conj_im, mul_re (v * (y ^ 2)⁻¹)]
    ring
  rw [lin, hess_radial hr hy, add_re, add_im, div_ofNat_re, div_ofNat_im, re_ofReal_mul, im_ofReal_mul, ← key]
  ring

theorem lap_radial {r : ℝ} (hr : r ≠ 0) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℝ (fderiv ℝ (radial r)) z 1 1 + fderiv ℝ (fderiv ℝ (radial r)) z I I = 1 := by
  rw [second_radial hr hz, second_radial hr hz]
  simp only [one_re, one_im, I_re, I_im, I_mul_I, one_mul, mul_one, neg_mul, neg_re]
  ring

theorem third_radial {r : ℝ} (hr : 0 < r) {x : ℂ} (hx : r / 2 ≤ ‖x‖) :
    ‖iteratedFDeriv ℝ 3 (radial r) x‖ ≤ 8 / r := by
  have x0 : 0 < ‖x‖ := by linarith
  have xne : x ≠ 0 := norm_pos_iff.1 x0
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
  set D2 := fderiv ℝ (fderiv ℝ (radial r)) with hD2
  have diff : DifferentiableAt ℝ D2 x :=
    (((contDiffAt_radial hr.ne' xne).fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2)
      (by norm_num)).differentiableAt two_ne_zero
  have bound : ∀ h v w : ℂ, |fderiv ℝ D2 x h v w| ≤ 8 / r * ‖h‖ * ‖v‖ * ‖w‖ := by
    intro h v w
    have ha : HasFDerivAt (fun y => D2 y v) ((fderiv ℝ D2 x).flip v) x := by
      simpa using diff.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
    have h1 : HasFDerivAt (fun y => D2 y v w) (((fderiv ℝ D2 x).flip v).flip w) x := by
      simpa using ha.clm_apply (hasFDerivAt_const w x)
    have d := (((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 xne)).const_mul (v * w)).hasFDerivAt.restrictScalars ℝ
    have h2 := ((reCLM.hasFDerivAt.comp x d).const_mul (r ^ 2 / 2)).const_add ((v.re * w.re + v.im * w.im) / 2)
    have ev : (fun y => D2 y v w) =ᶠ[𝓝 x]
        fun y => (v.re * w.re + v.im * w.im) / 2 + r ^ 2 / 2 * (reCLM ∘ fun y => v * w * (y ^ 2)⁻¹) y := by
      filter_upwards [isOpen_ne.mem_nhds xne] with y hy
      exact second_radial hr.ne' hy v w
    have u := h1.unique (h2.congr_of_eventuallyEq ev)
    have val := DFunLike.congr_fun u h
    change fderiv ℝ D2 x h v w =
      r ^ 2 / 2 * (h * (v * w * (-(((2 : ℕ) : ℂ) * x ^ (2 - 1)) / (x ^ 2) ^ 2))).re at val
    rw [val, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / 2)]
    refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) (by positivity)).trans ?_
    have n : ‖h * (v * w * (-(((2 : ℕ) : ℂ) * x ^ (2 - 1)) / (x ^ 2) ^ 2))‖ = 2 / ‖x‖ ^ 3 * (‖h‖ * ‖v‖ * ‖w‖) := by
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_neg, norm_mul, norm_pow, norm_pow, norm_pow,
        Complex.norm_natCast, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 from rfl, pow_one]
      field_simp
    have x3 : (r / 2) ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
    have c : r ^ 2 / 2 * (2 / ‖x‖ ^ 3) ≤ 8 / r := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hr]
      nlinarith only [x3]
    rw [n, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right c (by positivity)).trans (le_of_eq (by ring))
  have pos : (0 : ℝ) ≤ 8 / r := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ pos fun h => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [Real.norm_eq_abs]
  exact bound h v w

end AlignedRotor.WeakEst

namespace AlignedRotor.WeakEst

open AlignedRotor.Circuit Set Metric

theorem integrable_ind {S : Set ℂ} (m : MeasurableSet S) (h : volume S < ⊤) (M : ℝ) :
    Integrable (S.indicator fun _ => M) :=
  (integrable_indicator_iff m).2 (integrableOn_const h.ne)

/-- A function at most `M` on a disk of radius `R` and zero outside has integral at most `4 R² M`. -/
theorem norm_integral_le_disk {h : ℂ → ℂ} {p : ℂ} {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (b : ∀ᵐ x, ‖h x‖ ≤ (closedBall p R).indicator (fun _ => M) x) : ‖∫ x, h x‖ ≤ 4 * R ^ 2 * M := by
  refine (norm_integral_le_of_norm_le (integrable_ind measurableSet_closedBall measure_closedBall_lt_top M) b).trans ?_
  rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (volume_disk hR p) hM

theorem lipschitz_of_grad {φ : ℂ → ℝ} {s : ℝ} (hφ : ContDiff ℝ 1 φ) (h : ∀ x, ‖gradC φ x‖ ≤ 1 / s) (x z : ℂ) :
    |φ z - φ x| ≤ 1 / s * ‖z - x‖ := by
  have s0 : 0 ≤ 1 / s := (norm_nonneg _).trans (h 0)
  have d : ∀ y, ‖fderiv ℝ φ y‖ ≤ 1 / s := by
    intro y
    refine ContinuousLinearMap.opNorm_le_bound _ s0 fun v => ?_
    have e : fderiv ℝ φ y v = (conj (gradC φ y) * v).re := by
      have ev : v = v.re • (1 : ℂ) + v.im • I := by
        rw [Complex.real_smul, Complex.real_smul, mul_one, re_add_im]
      conv_lhs => rw [ev, map_add, map_smul, map_smul]
      rw [mul_re, conj_re, conj_im]
      change v.re * (gradC φ y).re + v.im * (gradC φ y).im = _
      ring
    rw [e, Real.norm_eq_abs]
    refine (abs_re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (h y) (norm_nonneg _)
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ) (C := 1 / s)
    (fun y _ => (hφ.differentiable one_ne_zero).differentiableAt) (fun y _ => d y) (mem_univ x) (mem_univ z)
  rwa [Real.norm_eq_abs] at this

/-- Outside the exceptional set the local average of the error field is small, at distance `101 T` inside the
circle. -/
theorem local_average_le {G : Agg} {ν : ℂ} {s k T c co cL Co Ce CL CT CI Cg : ℝ} {E : Set ℂ} (hν : ‖ν‖ = 1)
    (_s0 : 0 < s) (D100 : 100 ≤ G.D) (Dcr : G.D ≤ c * G.r) (cr3 : c * G.r ≤ 1 / 1000 * G.r) (_cr4 : 4 ≤ c * G.r)
    (scr : s ≤ c * G.r) (cor : 30 * (c * G.r) ≤ co * G.r) (cLr : 30 * (c * G.r) ≤ cL * G.r) (k1 : 1 ≤ k)
    (kCe : 10 * Ce ≤ k) (hCe : 0 < Ce) (hCT : 0 < CT) (hCI : 0 < CI) (hCg : Cg = 20 * CT * Ce + CI)
    (hTdef : T = s / k ^ 10) (_Ts : T ≤ s) (D2T : G.D ^ 2 ≤ T) (T10 : 10 ≤ T) (kT : k ≤ T) (vT : 10 * (Ce * k) ≤ T)
    (outer : ∀ x : Z2, (1 - co) * G.r ≤ zdNorm x → zdNorm x ≤ G.a + 10 → inflow G.u x = 1 ∧ SecondBound G.u Co x)
    (hv : ∀ z : ℂ, ‖z - G.a * ν‖ ≤ 11 * s → z ∉ E → ∃ v K : Z2, v ≠ 0 ∧ zdNorm v ≤ Ce * k ∧
      ‖toC K - hessVec (radial G.r) z (toC v)‖ ≤ Ce / k ∧
      k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * G.r)) ≤ ‖toC K - hessVec (radial G.r) z (toC v)‖)
    (energy : ∀ (z : ℂ) (T : ℝ), G.D ^ 2 ≤ T → (1 - cL) * G.r ≤ ‖z‖ → ‖z‖ ≤ G.a - 50 * T →
      ∃ l : Fin 2 → ℝ, localEnergy G.u (radial G.r) l z T ≤ CL)
    (hT : ∀ (T κ : ℝ) (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ), 10 ≤ T → 0 ≤ κ →
      (∀ x ∈ latBall z (10 * T), inflow u x = 1) → AcyclicOn u {x | ‖toC x - z‖ ≤ 10 * T} →
      ContDiffOn ℝ 4 P (Metric.ball z (10 * T)) → (∀ x ∈ Metric.ball z (10 * T), ‖iteratedFDeriv ℝ 3 P x‖ ≤ κ) →
      fderiv ℝ (fderiv ℝ P) z 1 1 + fderiv ℝ (fderiv ℝ P) z Complex.I Complex.I = 1 →
      localEnergy u P l z T ≤ CL → ∀ v K : Z2, v ≠ 0 → zdNorm v ≤ T / 10 →
        0 < ‖toC K - hessVec P z (toC v)‖ → ‖toC K - hessVec P z (toC v)‖ ≤ 1 →
          ∀ i, |∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u i x| ≤
            CT * (‖toC K - hessVec P z (toC v)‖ + zdNorm v / (T * ‖toC K - hessVec P z (toC v)‖) +
              κ * zdNorm v * T / ‖toC K - hessVec P z (toC v)‖))
    (hI : ∀ (T : ℝ) (z : ℂ) (u : Z2 → ℤ), 10 ≤ T → (∀ x ∈ latBall z (3 * T), SecondBound u Co x) →
      ‖(∫ y, psiT T (y - z) • errStar u y) - ⟨∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u 0 x,
        ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u 1 x⟩‖ ≤ CI / T)
    {z : ℂ} (hz : ‖z - G.a * ν‖ ≤ 11 * s) (hza : ‖z‖ ≤ G.a - 101 * T) (hzE : z ∉ E) :
    ‖∫ y, psiT T (y - z) • errStar G.u y‖ ≤ Cg / k := by
  have r0 : 0 ≤ G.r := Real.sqrt_nonneg _
  have k0' : 0 < k := by linarith
  have T0 : 0 < T := by linarith
  have ha : G.a = G.r - 2 * G.D := rfl
  have a998 : 998 / 1000 * G.r ≤ G.a := by linarith
  have a0 : 0 < G.a := by linarith
  have naν : ‖(G.a : ℂ) * ν‖ = G.a := by rw [norm_mul, norm_real, Real.norm_of_nonneg a0.le, hν, mul_one]
  have za : G.a - 11 * s ≤ ‖z‖ := by
    have h2 := norm_sub_norm_le (G.a * ν : ℂ) z
    rw [naν, norm_sub_rev] at h2
    linarith
  obtain ⟨v, K, v0, vk, δup, δlow⟩ := hv z hz hzE
  set δ : ℝ := ‖toC K - hessVec (radial G.r) z (toC v)‖ with hδ
  have low : k ^ 2 * (1 / T + T / G.r) ≤ δ := by
    have e : k ^ 2 * (1 / T + T / G.r) = k ^ 2 * (k ^ 10 / s + s / (k ^ 10 * G.r)) := by
      rw [hTdef, one_div_div, div_div]
    exact e ▸ δlow
  have r0' : 0 < G.r := by linarith
  have low1 : k ^ 2 / T ≤ δ := by
    refine le_trans ?_ low
    rw [mul_add, mul_one_div]
    exact le_add_of_nonneg_right (by positivity)
  have low2 : k ^ 2 * T / G.r ≤ δ := by
    refine le_trans ?_ low
    rw [mul_add, mul_div_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have δ0 : 0 < δ := lt_of_lt_of_le (by positivity) low1
  have δ1 : δ ≤ 1 := δup.trans ((div_le_one k0').2 (by linarith))
  obtain ⟨l, hl⟩ := energy z T D2T (by linarith) (by linarith)
  have lat : ∀ y : Z2, ‖toC y - z‖ ≤ 10 * T → inflow G.u y = 1 ∧ SecondBound G.u Co y ∧ 0 < G.v y := by
    intro y hy
    have h1 := norm_sub_norm_le z (toC y)
    rw [norm_sub_rev] at h1
    have h2 := norm_le_norm_add_norm_sub' (toC y) z
    have up : zdNorm y ≤ G.a := by
      rw [← norm_toC]
      linarith
    have o := outer y (by rw [← norm_toC]; linarith) (by linarith)
    exact ⟨o.1, o.2, Outer.fired G (by linarith)⟩
  have acy : AcyclicOn G.u {x | ‖toC x - z‖ ≤ 10 * T} := by
    intro x hx
    refine AggregateAcyclic_holds G.n G.A G.v G.isAgg x (Relation.TransGen.mono ?_ x x hx)
    rintro p q ⟨hp, hq, hpq⟩
    exact ⟨(lat p hp).2.2, (lat q hq).2.2, hpq⟩
  have ballr : ∀ x ∈ ball z (10 * T), G.r / 2 ≤ ‖x‖ := by
    intro x hx
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx
    have := norm_sub_norm_le z x
    linarith
  have zr : G.r / 2 ≤ ‖z‖ := by linarith
  have zne : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have smooth : ContDiffOn ℝ 4 (radial G.r) (ball z (10 * T)) := fun x hx =>
    (contDiffAt_radial r0'.ne' (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (ballr x hx)))).contDiffWithinAt
  have nv : zdNorm v ≤ T / 10 := by linarith
  have sums := hT T (8 / G.r) z G.u (radial G.r) l T10 (by positivity)
    (fun x hx => (lat x (Finset.mem_filter.1 hx).2).1) acy smooth (fun x hx => third_radial r0' (ballr x hx))
    (lap_radial r0'.ne' zne) hl v K v0 nv δ0 δ1
  have interp' := hI T z G.u T10 fun x hx => (lat x ((Finset.mem_filter.1 hx).2.trans (by linarith))).2.1
  have nv0 : 0 ≤ zdNorm v := by
    rw [← norm_toC]
    exact norm_nonneg _
  have e1 : zdNorm v / (T * δ) ≤ Ce / k := by
    rw [div_le_div_iff₀ (by positivity) k0']
    have h1 : k ^ 2 ≤ T * δ := by
      rw [div_le_iff₀ T0] at low1
      linarith
    have h2 := mul_le_mul_of_nonneg_right vk k0'.le
    have h3 := mul_le_mul_of_nonneg_left h1 hCe.le
    nlinarith only [h2, h3]
  have e2 : 8 / G.r * zdNorm v * T / δ ≤ 8 * (Ce / k) := by
    have h1 : k ^ 2 * T ≤ δ * G.r := by
      rwa [div_le_iff₀ r0'] at low2
    have e : 8 / G.r * zdNorm v * T / δ = 8 * (zdNorm v * T / (δ * G.r)) := by
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_div_iff₀ (by positivity) k0']
    have h2 := mul_le_mul_of_nonneg_right vk (mul_nonneg T0.le k0'.le)
    have h3 := mul_le_mul_of_nonneg_left h1 hCe.le
    nlinarith only [h2, h3]
  have each : ∀ i, |∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField G.u i x| ≤ 10 * CT * Ce / k := by
    intro i
    refine (sums i).trans ?_
    have : δ + zdNorm v / (T * δ) + 8 / G.r * zdNorm v * T / δ ≤ 10 * (Ce / k) := by linarith
    exact (mul_le_mul_of_nonneg_left this hCT.le).trans (le_of_eq (by ring))
  set S : ℂ := ⟨∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField G.u 0 x,
    ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField G.u 1 x⟩ with hS
  have nS : ‖S‖ ≤ 20 * CT * Ce / k := by
    refine (norm_le_abs_re_add_abs_im S).trans ?_
    refine (add_le_add (each 0) (each 1)).trans (le_of_eq (by ring))
  have ci : CI / T ≤ CI / k := div_le_div_of_nonneg_left hCI.le k0' kT
  have := norm_le_norm_add_norm_sub' (∫ y, psiT T (y - z) • errStar G.u y) S
  refine this.trans ?_
  rw [hCg, add_div]
  exact add_le_add nS (interp'.trans ci)

/-- The integral of the cut-off against the averaged field: the disk, the exceptional set and a thin strip at the
circle. -/
theorem cutoff_integral_le {φ : ℂ → ℝ} {F : ℂ → ℂ} {E : Set ℂ} {ν : ℂ} {a s T k Cg Ce CE : ℝ} (hν : ‖ν‖ = 1)
    (s0 : 0 < s) (T0 : 0 < T) (Ts : T ≤ s) (hsa : 500 * s ≤ a) (k0' : 0 < k) (Cg0 : 0 ≤ Cg) (hCE : 0 < CE)
    (hCe : 0 < Ce) (mE : MeasurableSet E) (volE : volume E ≤ ENNReal.ofReal (Ce * s ^ 2 / k))
    (φ0 : ∀ x, φ x ≠ 0 → ‖x - a * ν‖ ≤ 10 * s) (hφ1 : ∀ x, |φ x| ≤ 1)
    (Fle : ∀ z, ‖z - a * ν‖ ≤ 11 * s → ‖F z‖ ≤ CE) (Fzero : ∀ z : ℂ, a + T ≤ ‖z‖ → F z = 0)
    (Fnear : ∀ z : ℂ, ‖z - a * ν‖ ≤ 11 * s → ‖z‖ ≤ a - 101 * T → z ∉ E → ‖F z‖ ≤ Cg / k) :
    ‖∫ z, φ z • F z‖ ≤ 400 * s ^ 2 * (Cg / k) + Ce * s ^ 2 / k * CE + 4896 * (s * T) * CE := by
  set B : Set ℂ := closedBall (a * ν : ℂ) (10 * s) with hB
  set St : Set ℂ := {y : ℂ | ‖y - ((a + T : ℝ) : ℂ) * ν‖ ≤ 12 * s ∧ (a + T) - 102 * T < ‖y‖ ∧
    ‖y‖ < a + T} with hSt
  have mSt : MeasurableSet St :=
    (measurableSet_le (measurable_id.sub_const _).norm measurable_const).inter
      ((measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const))
  have vSt : volume St ≤ ENNReal.ofReal (4 * (12 * s) * (102 * T)) :=
    volume_strip (by positivity) (by positivity) (by linarith) (by linarith) hν
  have iB := integrable_ind (S := B) measurableSet_closedBall measure_closedBall_lt_top (Cg / k)
  have iE := integrable_ind mE (volE.trans_lt ENNReal.ofReal_lt_top) CE
  have iS := integrable_ind mSt (vSt.trans_lt ENNReal.ofReal_lt_top) CE
  have g0 : 0 ≤ Cg / k := div_nonneg Cg0 k0'.le
  have b : ∀ z, ‖φ z • F z‖ ≤ B.indicator (fun _ => Cg / k) z + E.indicator (fun _ => CE) z +
      St.indicator (fun _ => CE) z := by
    intro z
    have n1 : 0 ≤ B.indicator (fun _ => Cg / k) z := indicator_nonneg (fun _ _ => g0) _
    have n2 : 0 ≤ E.indicator (fun _ => CE) z := indicator_nonneg (fun _ _ => hCE.le) _
    have n3 : 0 ≤ St.indicator (fun _ => CE) z := indicator_nonneg (fun _ _ => hCE.le) _
    by_cases h : φ z = 0
    · rw [h, zero_smul, norm_zero]
      linarith
    have h1 := φ0 z h
    have le : ‖φ z • F z‖ ≤ ‖F z‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 z)
    refine le.trans ?_
    by_cases hzE : z ∈ E
    · rw [indicator_of_mem hzE] at *
      linarith [Fle z (by linarith)]
    by_cases hz1 : ‖z‖ ≤ a - 101 * T
    · rw [indicator_of_mem (show z ∈ B by rwa [hB, mem_closedBall, dist_eq_norm])]
      linarith [Fnear z (by linarith) hz1 hzE]
    by_cases hz2 : ‖z‖ < a + T
    · have hzS : z ∈ St := by
        refine ⟨?_, by linarith [not_le.1 hz1], hz2⟩
        have e : z - ((a + T : ℝ) : ℂ) * ν = (z - a * ν) - (T : ℂ) * ν := by push_cast; ring
        have := norm_sub_le (z - a * ν) ((T : ℂ) * ν)
        rw [norm_mul, norm_real, Real.norm_of_nonneg T0.le, hν, mul_one, ← e] at this
        linarith
      rw [indicator_of_mem hzS] at *
      linarith [Fle z (by linarith)]
    rw [Fzero z (not_lt.1 hz2), norm_zero]
    linarith
  have iBE : Integrable fun z => B.indicator (fun _ => Cg / k) z + E.indicator (fun _ => CE) z := iB.add iE
  have iall : Integrable fun z => B.indicator (fun _ => Cg / k) z + E.indicator (fun _ => CE) z +
      St.indicator (fun _ => CE) z := iBE.add iS
  refine (norm_integral_le_of_norm_le iall (Filter.Eventually.of_forall b)).trans ?_
  rw [integral_add iBE iS, integral_add iB iE, integral_indicator_const _ measurableSet_closedBall,
    integral_indicator_const _ mE, integral_indicator_const _ mSt, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have v1 : volume.real B ≤ 400 * s ^ 2 := (volume_disk (by positivity) _).trans (le_of_eq (by ring))
  have v2 : volume.real E ≤ Ce * s ^ 2 / k := ENNReal.toReal_le_of_le_ofReal (by positivity) volE
  have v3 : volume.real St ≤ 4896 * (s * T) :=
    (ENNReal.toReal_le_of_le_ofReal (by positivity) vSt).trans (le_of_eq (by ring))
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right v1 g0) (mul_le_mul_of_nonneg_right v2 hCE.le))
    (mul_le_mul_of_nonneg_right v3 hCE.le)

/-- A field which is bounded near the circle, vanishes outside it, and has small local averages inside it away from
an exceptional set, has a small integral against the cut-off. -/
theorem average_bound {φ : ℂ → ℝ} {f g : ℂ → ℂ} {E : Set ℂ} {ν : ℂ} {a s T k Cg Ce CE : ℝ} (hν : ‖ν‖ = 1)
    (s0 : 0 < s) (k1 : 1 ≤ k) (hTdef : T = s / k ^ 10) (T0 : 0 < T) (Ts : T ≤ s) (hsa : 500 * s ≤ a)
    (Cg0 : 0 ≤ Cg) (hCE : 0 < CE) (hCe : 0 < Ce) (mE : MeasurableSet E)
    (volE : volume E ≤ ENNReal.ofReal (Ce * s ^ 2 / k)) (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ closedBall (a * ν : ℂ) (10 * s)) (hφ1 : ∀ x, |φ x| ≤ 1)
    (hgrad : ∀ x, ‖gradC φ x‖ ≤ 1 / s) (fm : Measurable f)
    (field : ∀ᵐ x : ℂ, ‖x - a * ν‖ ≤ 13 * s → ‖f x‖ ≤ CE)
    (hfg : ∀ x ∈ ball (0 : ℂ) a, f x = g x) (f0 : ∀ x ∉ ball (0 : ℂ) a, f x = 0)
    (near : ∀ z : ℂ, ‖z - a * ν‖ ≤ 11 * s → ‖z‖ ≤ a - 101 * T → z ∉ E →
      ‖∫ y, psiT T (y - z) • g y‖ ≤ Cg / k) :
    ‖∫ x, φ x • f x‖ ≤ 400 * s ^ 2 * (Cg / k) + Ce * s ^ 2 / k * CE + 5380 * CE * (s ^ 2 / k) := by
  have k0' : 0 < k := by linarith
  have φ0 : ∀ x, φ x ≠ 0 → ‖x - a * ν‖ ≤ 10 * s := fun x hx => by
    have := hsupp (subset_tsupport φ hx)
    rwa [mem_closedBall, dist_eq_norm] at this
  set F : ℂ → ℂ := fun z => ∫ x, psiT T (x - z) • f x with hF
  have Fle : ∀ z, ‖z - a * ν‖ ≤ 11 * s → ‖F z‖ ≤ CE := by
    intro z hz
    have i : Integrable fun x => CE * psiT T (x - z) := ((integrable_psiT T0).comp_sub_right z).const_mul _
    refine (norm_integral_le_of_norm_le i ?_).trans (le_of_eq ?_)
    · filter_upwards [field] with x hx
      rw [norm_smul, Real.norm_of_nonneg (psiT_nonneg _ _), mul_comm]
      by_cases h : psiT T (x - z) = 0
      · rw [h, mul_zero, mul_zero]
      refine mul_le_mul_of_nonneg_right (hx ?_) (psiT_nonneg _ _)
      have h1 := norm_le_of_psiT T0 h
      have h2 := norm_sub_le_norm_sub_add_norm_sub x z (a * ν)
      linarith
    · rw [integral_const_mul, integral_sub_right_eq_self (psiT T) z, integral_psiT T0, mul_one]
  have Fzero : ∀ z : ℂ, a + T ≤ ‖z‖ → F z = 0 := by
    intro z hz
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases h : psiT T (x - z) = 0
    · simp [h]
    have h1 := norm_le_of_psiT T0 h
    have h2 := norm_sub_norm_le z x
    rw [norm_sub_rev] at h2
    have : x ∉ ball (0 : ℂ) a := by
      rw [mem_ball_zero_iff, not_lt]
      linarith
    simp [f0 x this]
  have Fin : ∀ z : ℂ, ‖z‖ ≤ a - 101 * T → F z = ∫ y, psiT T (y - z) • g y := by
    intro z hz
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases h : psiT T (x - z) = 0
    · simp [h]
    have h1 := norm_le_of_psiT T0 h
    have h2 := norm_le_norm_add_norm_sub' x z
    have : x ∈ ball (0 : ℂ) a := by
      rw [mem_ball_zero_iff]
      linarith
    simp only [hfg x this]
  set Φ : ℂ → ℝ := fun x => ∫ z, psiT T (x - z) * φ z with hΦ
  set H : ℂ → ℂ → ℂ := fun z x => (φ z * psiT T (x - z)) • f x with hH
  have iH : Integrable (Function.uncurry H) (volume.prod volume) := by
    obtain ⟨M, hM⟩ := psiT_le T
    have M0 : 0 ≤ M := (psiT_nonneg T 0).trans (hM 0)
    have ib := (integrable_ind (S := closedBall (a * ν : ℂ) (10 * s)) measurableSet_closedBall
      measure_closedBall_lt_top 1).mul_prod (integrable_ind (S := closedBall (a * ν : ℂ) (11 * s))
      measurableSet_closedBall measure_closedBall_lt_top (M * CE))
    refine ib.mono' ?_ ?_
    · exact (((hφ.continuous.comp continuous_fst).mul
        ((continuous_psiT T).comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable).smul
        (fm.comp measurable_snd).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_snd.ae field] with p hp
      have nn : 0 ≤ (closedBall (a * ν : ℂ) (10 * s)).indicator (fun _ => (1 : ℝ)) p.1 *
          (closedBall (a * ν : ℂ) (11 * s)).indicator (fun _ => M * CE) p.2 :=
        mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (indicator_nonneg (fun _ _ => mul_nonneg M0 hCE.le) _)
      by_cases h1 : φ p.1 = 0
      · simpa [Function.uncurry, hH, h1] using nn
      by_cases h2 : psiT T (p.2 - p.1) = 0
      · simpa [Function.uncurry, hH, h2] using nn
      have a1 := φ0 _ h1
      have a2 := norm_le_of_psiT T0 h2
      have a3 := norm_sub_le_norm_sub_add_norm_sub p.2 p.1 (a * ν)
      rw [indicator_of_mem (show p.1 ∈ closedBall (a * ν : ℂ) (10 * s) by rwa [mem_closedBall, dist_eq_norm]),
        indicator_of_mem (show p.2 ∈ closedBall (a * ν : ℂ) (11 * s) by
          rw [mem_closedBall, dist_eq_norm]; linarith), one_mul]
      change ‖(φ p.1 * psiT T (p.2 - p.1)) • f p.2‖ ≤ M * CE
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (psiT_nonneg _ _), Real.norm_eq_abs]
      refine mul_le_mul ?_ (hp (by linarith)) (norm_nonneg _) M0
      exact (mul_le_mul (hφ1 _) (hM _) (psiT_nonneg _ _) zero_le_one).trans (one_mul _).le
  set J : ℂ := ∫ z, φ z • F z with hJ
  have swapJ : J = ∫ x, Φ x • f x := by
    have h1 : J = ∫ z, ∫ x, H z x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hF, hH]
      rw [← integral_smul]
      simp only [smul_smul]
    rw [h1, integral_integral_swap iH]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hH, hΦ]
    rw [← integral_smul_const]
    simp only [mul_comm]
  have Jle : ‖J‖ ≤ 400 * s ^ 2 * (Cg / k) + Ce * s ^ 2 / k * CE + 4896 * (s * T) * CE :=
    cutoff_integral_le hν s0 T0 Ts hsa k0' Cg0 hCE hCe mE volE φ0 hφ1 Fle Fzero
      fun z hz hz1 hzE => by
        rw [Fin z hz1]
        exact near z hz hz1 hzE
  have ic : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) ((subset_tsupport φ).trans hsupp)
  have Φφ : ∀ x, |Φ x - φ x| ≤ T / s := by
    intro x
    have i1 : Integrable fun z => psiT T (x - z) := (integrable_psiT T0).comp_sub_left x
    have i2 : Integrable fun z => psiT T (x - z) * φ z :=
      Continuous.integrable_of_hasCompactSupport
        (((continuous_psiT T).comp (continuous_const.sub continuous_id)).mul hφ.continuous) ic.mul_left
    have one : ∫ z, psiT T (x - z) = 1 := by
      rw [integral_sub_left_eq_self (psiT T) volume x, integral_psiT T0]
    have e : Φ x - φ x = ∫ z, (psiT T (x - z) * φ z - psiT T (x - z) * φ x) := by
      rw [integral_sub i2 (i1.mul_const _), integral_mul_const, one, one_mul]
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i1.mul_const (T / s)) (Filter.Eventually.of_forall fun z => ?_)).trans
      (le_of_eq (by rw [integral_mul_const, one, one_mul]))
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (psiT_nonneg _ _), Real.norm_eq_abs]
    by_cases h : psiT T (x - z) = 0
    · rw [h, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (psiT_nonneg _ _)
    have h1 := norm_le_of_psiT T0 h
    rw [norm_sub_rev] at h1
    refine (lipschitz_of_grad hφ hgrad x z).trans ?_
    rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right h1 s0.le
  have Φ0 : ∀ x, x ∉ closedBall (a * ν : ℂ) (11 * s) → Φ x = 0 ∧ φ x = 0 := by
    intro x hx
    rw [mem_closedBall, dist_eq_norm, not_le] at hx
    constructor
    · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases h : psiT T (x - z) = 0
      · simp [h]
      by_cases h' : φ z = 0
      · simp [h']
      have a1 := norm_le_of_psiT T0 h
      have a2 := φ0 z h'
      have a3 := norm_sub_le_norm_sub_add_norm_sub x z (a * ν)
      linarith
    · by_contra h
      linarith [φ0 x h]
  have iΦ : Integrable fun x => Φ x • f x := by
    refine iH.integral_prod_right.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.uncurry, hH, hΦ]
    rw [← integral_smul_const]
    simp only [mul_comm]
  have iφ : Integrable fun x => φ x • f x := by
    refine (integrable_ind (S := closedBall (a * ν : ℂ) (11 * s)) measurableSet_closedBall
      measure_closedBall_lt_top CE).mono' (hφ.continuous.aestronglyMeasurable.smul fm.aestronglyMeasurable) ?_
    filter_upwards [field] with x hx
    by_cases h : x ∈ closedBall (a * ν : ℂ) (11 * s)
    · rw [indicator_of_mem h, norm_smul, Real.norm_eq_abs]
      rw [mem_closedBall, dist_eq_norm] at h
      exact (mul_le_mul (hφ1 x) (hx (by linarith)) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    · rw [indicator_of_notMem h, (Φ0 x h).2, zero_smul, norm_zero]
  have diffJ : ‖(∫ x, φ x • f x) - J‖ ≤ 4 * (11 * s) ^ 2 * (T / s * CE) := by
    rw [swapJ, ← integral_sub iφ iΦ]
    refine norm_integral_le_disk (p := a * ν) (by positivity) (by positivity) ?_
    filter_upwards [field] with x hx
    by_cases h : x ∈ closedBall (a * ν : ℂ) (11 * s)
    · rw [indicator_of_mem h, ← sub_smul, norm_smul, Real.norm_eq_abs, abs_sub_comm]
      rw [mem_closedBall, dist_eq_norm] at h
      exact mul_le_mul (Φφ x) (hx (by linarith)) (norm_nonneg _) (by positivity)
    · rw [indicator_of_notMem h, (Φ0 x h).1, (Φ0 x h).2, zero_smul, sub_zero, norm_zero]
  have sT : s * T ≤ s ^ 2 / k := by
    have h1 : T ≤ s / k := by
      rw [hTdef]
      exact div_le_div_of_nonneg_left s0.le k0' (le_self_pow₀ k1 (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left h1 s0.le
    exact h2.trans (le_of_eq (by ring))
  have e11 : 4 * (11 * s) ^ 2 * (T / s * CE) = 484 * (s * T) * CE := by
    field_simp
    ring
  have tri := norm_le_norm_add_norm_sub' (∫ x, φ x • f x) J
  have h5 := mul_le_mul_of_nonneg_left sT (show 0 ≤ 5380 * CE by positivity)
  linarith

end AlignedRotor.WeakEst

namespace AlignedRotor

open AlignedRotor.WeakEst AlignedRotor.Circuit Set Metric

set_option maxHeartbeats 400000 in
/-- **Weak estimate for the error field**, from the bound for the local energy. -/
theorem WeakEstimate_of (hL : LocalEnergy) : WeakEstimate := by
  obtain ⟨Co, co, Do, hCo, hco, ho⟩ := OuterSecond_holds
  obtain ⟨Ce, ce, k0, hCe, hce, hk0, he⟩ := ExceptionalSet_holds
  obtain ⟨CL, cL, DL, hCL, hcL, hL⟩ := hL
  obtain ⟨CT, hCT, hT⟩ := TranslationLemma_holds CL hCL
  obtain ⟨CI, hCI, hI⟩ := InterpolationAverage_holds Co hCo
  obtain ⟨CE, hCE, hE⟩ := ErrStarBound_holds Co hCo
  set K0 : ℝ := k0 + 10 * Ce + 1 with hK0
  set Cg : ℝ := 20 * CT * Ce + CI with hCg
  set c : ℝ := min (min (co / 30) (cL / 30)) (min ce (1 / 1000)) with hc
  have c0 : 0 < c := lt_min (lt_min (by positivity) (by positivity)) (lt_min hce (by norm_num))
  have cco : c ≤ co / 30 := (min_le_left _ _).trans (min_le_left _ _)
  have ccL : c ≤ cL / 30 := (min_le_left _ _).trans (min_le_right _ _)
  have cce : c ≤ ce := (min_le_right _ _).trans (min_le_left _ _)
  have c3 : c ≤ 1 / 1000 := (min_le_right _ _).trans (min_le_right _ _)
  have K01 : 1 ≤ K0 := by linarith
  have Cg0 : 0 ≤ Cg := by positivity
  refine ⟨400 * CE * K0 + 400 * Cg + CE * Ce + 5380 * CE, c, max Do DL, by positivity, c0, ?_⟩
  intro G hD hD6 ν s hν hDs hsr φ hφ hsupp hφ1 hgrad
  have D100 : 100 ≤ G.D := Outer.D_ge G
  have r0 : 0 ≤ G.r := Real.sqrt_nonneg _
  have D2 : (10000 : ℝ) ≤ G.D ^ 2 := by nlinarith only [D100]
  have s1 : 10000 ≤ s := D2.trans hDs
  have s0 : 0 < s := by linarith
  have D16 : G.D ≤ G.D ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have Dcr : G.D ≤ c * G.r := D16.trans hD6
  have cr3 : c * G.r ≤ 1 / 1000 * G.r := mul_le_mul_of_nonneg_right c3 r0
  have cr4 : 4 ≤ c * G.r := by linarith
  have scr : s ≤ c * G.r := hsr
  have ha : G.a = G.r - 2 * G.D := rfl
  have a998 : 998 / 1000 * G.r ≤ G.a := by linarith
  have a0 : 0 < G.a := by linarith
  have naν : ‖(G.a : ℂ) * ν‖ = G.a := by rw [norm_mul, norm_real, Real.norm_of_nonneg a0.le, hν, mul_one]
  have near_a : ∀ x : ℂ, ‖x‖ - G.a ≤ ‖x - G.a * ν‖ ∧ G.a - ‖x‖ ≤ ‖x - G.a * ν‖ := by
    intro x
    have h1 := norm_sub_norm_le x (G.a * ν)
    have h2 := norm_sub_norm_le (G.a * ν : ℂ) x
    rw [naν] at h1 h2
    rw [norm_sub_rev] at h2
    exact ⟨h1, h2⟩
  set m : ℝ := gain 2 G.r G.D ν s with hm
  have cost1 : 1 ≤ cost G.r ν s := by
    have : 1 ≤ ⨅ v : {v : Z2 // v ≠ 0}, (zdNorm v.1 + s * distZ (proj ν (toC v.1))) := by
      have : Nonempty {v : Z2 // v ≠ 0} := ⟨⟨unitStep 0, fun h => by simpa [unitStep] using congrFun h 0⟩⟩
      refine le_ciInf fun v => ?_
      have h1 := one_le_norm_toC v.2
      rw [norm_toC] at h1
      have h2 : 0 ≤ distZ (proj ν (toC v.1)) := Real.iInf_nonneg fun _ => norm_nonneg _
      have h3 := mul_nonneg s0.le h2
      linarith
    have q : 0 ≤ s ^ 2 / G.r := div_nonneg (sq_nonneg _) r0
    unfold cost
    linarith
  have sD : 1 ≤ s / G.D ^ 2 := (one_le_div (by positivity)).2 hDs
  have rs : 1 ≤ G.r / s := (one_le_div s0).2 (by linarith)
  have m1 : 1 ≤ m := le_min cost1 (le_min sD rs)
  set k : ℝ := m ^ (1 / 1000 : ℝ) with hk
  have k1 : 1 ≤ k := Real.one_le_rpow m1 (by norm_num)
  have k0' : 0 < k := by linarith
  have k1000 : k ^ 1000 = m := by
    rw [hk, show (1 / 1000 : ℝ) = ((1000 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
  have msD : m ≤ s / G.D ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have ms : m ≤ s := msD.trans (div_le_self s0.le (by linarith))
  have rhs : m ^ (-(1 / 1000) : ℝ) = k⁻¹ := by rw [hk, Real.rpow_neg (by linarith)]
  rw [rhs, ← div_eq_mul_inv]
  set f : ℂ → ℂ := (ball (0 : ℂ) G.a).indicator (errStar G.u) with hf
  have lhs : ∫ x in ball (0 : ℂ) G.a, (φ x : ℂ) * errStar G.u x = ∫ x, φ x • f x := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases h : x ∈ ball (0 : ℂ) G.a <;> simp [hf, h, Complex.real_smul]
  rw [lhs]
  have fm : Measurable f := (measurable_errStar _).indicator measurableSet_ball
  have outer := ho G ((le_max_left _ _).trans hD) (hD6.trans (mul_le_mul_of_nonneg_right (by linarith) r0))
  have cor : 30 * (c * G.r) ≤ co * G.r := by
    have := mul_le_mul_of_nonneg_right (show 30 * c ≤ co by linarith) r0
    linarith
  have cLr : 30 * (c * G.r) ≤ cL * G.r := by
    have := mul_le_mul_of_nonneg_right (show 30 * c ≤ cL by linarith) r0
    linarith
  have field : ∀ᵐ x : ℂ, ‖x - G.a * ν‖ ≤ 13 * s → ‖f x‖ ≤ CE := by
    filter_upwards [ae_off_lines] with x hx h
    by_cases hb : x ∈ ball (0 : ℂ) G.a
    · rw [hf, indicator_of_mem hb]
      rw [mem_ball_zero_iff] at hb
      refine hE G.u x hx.1 hx.2 fun y hy => (outer y ?_ ?_).2
      · have h1 := norm_sub_norm_le x (toC y)
        rw [norm_sub_rev] at h1
        have h2 := (near_a x).2
        rw [← norm_toC]
        linarith
      · have h1 := norm_le_norm_add_norm_sub' (toC y) x
        rw [← norm_toC]
        linarith
    · rw [hf, indicator_of_notMem hb, norm_zero]
      exact hCE.le
  have φ0 : ∀ x, φ x ≠ 0 → ‖x - G.a * ν‖ ≤ 10 * s := fun x hx => by
    have := hsupp (subset_tsupport φ hx)
    rwa [mem_closedBall, dist_eq_norm] at this
  by_cases hkK : K0 ≤ k
  swap
  · have b : ‖∫ x, φ x • f x‖ ≤ 4 * (10 * s) ^ 2 * CE := by
      refine norm_integral_le_disk (p := G.a * ν) (by positivity) hCE.le ?_
      filter_upwards [field] with x hx
      by_cases h : φ x = 0
      · rw [h, zero_smul, norm_zero]
        exact indicator_nonneg (fun _ _ => hCE.le) _
      have h1 := φ0 x h
      rw [indicator_of_mem (show x ∈ closedBall (G.a * ν : ℂ) (10 * s) by rwa [mem_closedBall, dist_eq_norm]),
        norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul (hφ1 x) (hx (by linarith)) (norm_nonneg _) zero_le_one).trans (one_mul _).le
    refine b.trans ((le_div_iff₀ k0').2 ?_)
    have h1 := mul_le_mul_of_nonneg_left (le_of_lt (not_le.1 hkK)) (show 0 ≤ 4 * (10 * s) ^ 2 * CE by positivity)
    have h2 : 0 ≤ (400 * Cg + CE * Ce + 5380 * CE) * s ^ 2 := by positivity
    nlinarith only [h1, h2]
  set T : ℝ := s / k ^ 10 with hTdef
  have k10 : 1 ≤ k ^ 10 := one_le_pow₀ k1
  have T0 : 0 < T := by positivity
  have Ts : T ≤ s := div_le_self s0.le k10
  have k1011 : k ^ 10 ≤ k ^ 1000 := pow_le_pow_right₀ k1 (by norm_num)
  have D2T : G.D ^ 2 ≤ T := by
    have h1 : k ^ 10 ≤ s / G.D ^ 2 := k1011.trans (k1000 ▸ msD)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hTdef, le_div_iff₀ (by positivity)]
    linarith
  have T10 : 10 ≤ T := by linarith
  have TkS : T * k ^ 10 = s := div_mul_cancel₀ s (by positivity)
  have kk0 : k0 ≤ k := by linarith
  have kCe : 10 * Ce ≤ k := by linarith
  have k12 : k ^ 12 ≤ s := (pow_le_pow_right₀ k1 (by norm_num : 12 ≤ 1000)).trans (k1000 ▸ ms)
  have kT : k ≤ T := by
    rw [hTdef, le_div_iff₀ (by positivity), ← pow_succ']
    exact (pow_le_pow_right₀ k1 (by norm_num : 10 + 1 ≤ 12)).trans k12
  have vT : 10 * (Ce * k) ≤ T := by
    have h1 : 10 * Ce * k ≤ k ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right kCe k0'.le
    rw [hTdef, le_div_iff₀ (by positivity)]
    calc 10 * (Ce * k) * k ^ 10 = (10 * Ce * k) * k ^ 10 := by ring
      _ ≤ k ^ 2 * k ^ 10 := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = k ^ 12 := by rw [← pow_add]
      _ ≤ s := k12
  obtain ⟨E, mE, volE, hv⟩ := he G.r G.D ν s k hν (by linarith) hDs
    (hsr.trans (mul_le_mul_of_nonneg_right cce r0)) rfl kk0
  have energy := hL G ((le_max_right _ _).trans hD) (hD6.trans (mul_le_mul_of_nonneg_right (by linarith) r0))
  have near : ∀ z : ℂ, ‖z - G.a * ν‖ ≤ 11 * s → ‖z‖ ≤ G.a - 101 * T → z ∉ E →
      ‖∫ y, psiT T (y - z) • errStar G.u y‖ ≤ Cg / k := fun z hz hza hzE =>
    local_average_le hν s0 D100 Dcr cr3 cr4 scr cor cLr k1 kCe hCe hCT hCI hCg hTdef Ts D2T T10 kT vT
      (fun x h1 h2 => outer x h1 h2) hv energy hT hI hz hza hzE
  have main := average_bound (g := errStar G.u) hν s0 k1 hTdef T0 Ts (by linarith) Cg0 hCE hCe mE volE hφ
    hsupp hφ1 hgrad fm field (fun x hx => indicator_of_mem hx _) (fun x hx => indicator_of_notMem hx _) near
  have h6 : 0 ≤ 400 * CE * K0 * s ^ 2 / k := by positivity
  have e : (400 * CE * K0 + 400 * Cg + CE * Ce + 5380 * CE) * s ^ 2 / k =
      400 * CE * K0 * s ^ 2 / k + 400 * s ^ 2 * (Cg / k) + Ce * s ^ 2 / k * CE + 5380 * CE * (s ^ 2 / k) := by ring
  rw [e]
  linarith

end AlignedRotor
