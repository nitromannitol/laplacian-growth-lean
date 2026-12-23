/-
The equation in the chart near a circle: with `w = (I U - P) ∘ X` one has `Δ w = div β` weakly in a half disk, with the bounds
on `w` and `β`.
-/
import LaplacianGrowth.Rotor.Aligned.SlopeDefs
import LaplacianGrowth.Rotor.Aligned.Outer
import LaplacianGrowth.Rotor.Aligned.Interpolation

/-!
`ChartEquation_holds`.

The chart is `X(ζ) = y exp(i ζ / a)`, a holomorphic map. The weak equation for the interpolant holds where the inflow is 1;
a partition of unity carries it from small disks to any compact set near the circle. It is moved to the chart by the change
of variables. There `I U ∘ X` is Lipschitz, so it may be integrated by parts, and `P ∘ X` is smooth with Laplacian `|X'|²`.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory Filter Topology Metric

namespace Chart

open scoped ComplexConjugate

/-! ### The chart -/

/-- The chart as a function of one complex variable. -/
noncomputable def X (a : ℝ) (y ζ : ℂ) : ℂ := y * Complex.exp (Complex.I * ζ / a)

/-- The derivative of the chart. -/
noncomputable def X' (a : ℝ) (y ζ : ℂ) : ℂ := Complex.I / a * X a y ζ

/-- The inverse of the chart. -/
noncomputable def L (a : ℝ) (y w : ℂ) : ℂ := -Complex.I * a * Complex.log (w / y)

lemma chart_eq (a : ℝ) (y ζ : ℂ) : chart a y ζ.re ζ.im = X a y ζ := by
  unfold chart X
  have e : Complex.I * (ζ.re : ℂ) - (ζ.im : ℂ) = Complex.I * ζ := by apply Complex.ext <;> simp
  rw [e]

lemma hasDerivAt_X (a : ℝ) (y ζ : ℂ) : HasDerivAt (X a y) (X' a y ζ) ζ := by
  have h := ((((hasDerivAt_id ζ).const_mul Complex.I).div_const (a : ℂ)).cexp).const_mul y
  refine h.congr_deriv ?_
  unfold X' X
  simp only [id_eq]
  ring

lemma contDiff_X (a : ℝ) (y : ℂ) {n : WithTop ℕ∞} : ContDiff ℝ n (X a y) := by
  have h : ContDiff ℂ n (X a y) := by unfold X; fun_prop
  exact h.restrict_scalars ℝ

lemma continuous_X (a : ℝ) (y : ℂ) : Continuous (X a y) := (contDiff_X a y (n := 0)).continuous

lemma norm_X (a : ℝ) (y ζ : ℂ) : ‖X a y ζ‖ = ‖y‖ * Real.exp (-ζ.im / a) := by
  unfold X
  rw [norm_mul, Complex.norm_exp]
  congr 2
  simp [Complex.div_ofReal_re, Complex.mul_re]

lemma norm_X' {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : ‖y‖ = a) (ζ : ℂ) : ‖X' a y ζ‖ = Real.exp (-ζ.im / a) := by
  unfold X'
  rw [norm_mul, norm_X, hy, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg ha.le]
  field_simp

lemma exp_slit {s : ℂ} (h : |s.im| < 1) : Complex.exp s ∈ Complex.slitPlane := by
  refine Or.inl ?_
  rw [Complex.exp_re]
  have h1 := abs_lt.1 h
  have h2 := Real.pi_gt_three
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)

lemma im_arg (a : ℝ) (ζ : ℂ) : (Complex.I * ζ / a).im = ζ.re / a := by
  simp [Complex.div_ofReal_im, Complex.mul_im]

lemma X_div {a : ℝ} {y : ℂ} (hy : y ≠ 0) (ζ : ℂ) : X a y ζ / y = Complex.exp (Complex.I * ζ / a) := by
  unfold X
  rw [mul_div_cancel_left₀ _ hy]

lemma X_slit {a : ℝ} (ha : 0 < a) {y ζ : ℂ} (hy : y ≠ 0) (h : |ζ.re| < a) : X a y ζ / y ∈ Complex.slitPlane := by
  rw [X_div hy]
  refine exp_slit ?_
  rw [im_arg, abs_div, abs_of_pos ha, div_lt_one ha]
  exact h

lemma L_X {a : ℝ} (ha : 0 < a) {y ζ : ℂ} (hy : y ≠ 0) (h : |ζ.re| < a) : L a y (X a y ζ) = ζ := by
  have h1 := abs_lt.1 h
  have h2 := Real.pi_gt_three
  have h3 : |ζ.re / a| < 1 := by rw [abs_div, abs_of_pos ha, div_lt_one ha]; exact h
  have h4 := abs_lt.1 h3
  unfold L
  rw [X_div hy, Complex.log_exp (by rw [im_arg]; linarith) (by rw [im_arg]; linarith)]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  field_simp
  rw [Complex.I_sq]
  ring

lemma X_L {a : ℝ} (ha : 0 < a) {y w : ℂ} (hy : y ≠ 0) (hw : w / y ∈ Complex.slitPlane) : X a y (L a y w) = w := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have e : Complex.I * L a y w / a = Complex.log (w / y) := by
    unfold L
    field_simp
    rw [Complex.I_sq]
    ring
  unfold X
  rw [e, Complex.exp_log (Complex.slitPlane_ne_zero hw), mul_div_cancel₀ _ hy]

lemma norm_X_sub_le {a : ℝ} (ha : 0 < a) {y ζ : ℂ} (hy : ‖y‖ = a) (h : ‖ζ‖ ≤ a) : ‖X a y ζ - y‖ ≤ 2 * ‖ζ‖ := by
  have e : X a y ζ - y = y * (Complex.exp (Complex.I * ζ / a) - 1) := by unfold X; ring
  have hn : ‖Complex.I * ζ / a‖ = ‖ζ‖ / a := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have h1 := Complex.norm_exp_sub_one_le (x := Complex.I * ζ / a) (by rw [hn, div_le_one ha]; exact h)
  rw [e, norm_mul, hy]
  refine (mul_le_mul_of_nonneg_left h1 ha.le).trans_eq ?_
  rw [hn]
  field_simp

/-- The preimage of a null set under the chart is null. -/
lemma ae_chart {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : y ≠ 0) {P : ℂ → Prop} (hP : ∀ᵐ w : ℂ, P w) :
    ∀ᵐ ζ : ℂ, P (X a y ζ) := by
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  set N : Set ℂ := {w | ¬P w} with hN
  have hN0 : volume N = 0 := ae_iff.1 hP
  set g : ℤ → ℂ → ℂ := fun k w => -Complex.I * a * (Complex.log (w / y) + k * (2 * Real.pi * Complex.I)) with hg
  set g' : ℤ → ℂ → ℂ := fun k w =>
    -Complex.I * a * (Complex.log (-(w / y)) + Real.pi * Complex.I + k * (2 * Real.pi * Complex.I)) with hg'
  set S : Set ℂ := {w | w / y ∈ Complex.slitPlane} with hS
  set S' : Set ℂ := {w | -(w / y) ∈ Complex.slitPlane} with hS'
  have dlog : ∀ h : ℂ → ℂ, Differentiable ℂ h → ∀ w, h w ∈ Complex.slitPlane →
      DifferentiableAt ℝ (fun w => Complex.log (h w)) w := fun h hh w hw =>
    ((hh w).clog hw).restrictScalars ℝ
  have d1 : ∀ k, DifferentiableOn ℝ (g k) (N ∩ S) := by
    intro k w hw
    exact (((dlog (fun w => w / y) (differentiable_id.div_const y) w hw.2).add_const _).const_mul _).differentiableWithinAt
  have d2 : ∀ k, DifferentiableOn ℝ (g' k) (N ∩ S') := by
    intro k w hw
    exact ((((dlog (fun w => -(w / y)) (differentiable_id.div_const y).neg w hw.2).add_const _).add_const _).const_mul
      _).differentiableWithinAt
  have z1 : ∀ k, volume (g k '' (N ∩ S)) = 0 := fun k =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (d1 k) (measure_mono_null inter_subset_left hN0)
  have z2 : ∀ k, volume (g' k '' (N ∩ S')) = 0 := fun k =>
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (d2 k) (measure_mono_null inter_subset_left hN0)
  have sub : {ζ | ¬P (X a y ζ)} ⊆ ⋃ k : ℤ, (g k '' (N ∩ S)) ∪ (g' k '' (N ∩ S')) := by
    intro ζ hζ
    set w := X a y ζ with hw
    have hwy : w / y = Complex.exp (Complex.I * ζ / a) := X_div hy ζ
    have hne : w / y ≠ 0 := hwy ▸ Complex.exp_ne_zero _
    have back : ∀ (v : ℂ) (n : ℤ), Complex.I * ζ / a = v + n * (2 * Real.pi * Complex.I) →
        -Complex.I * a * (v + ((n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = ζ := by
      intro v n h
      rw [← h]
      field_simp
      rw [Complex.I_sq]
      ring
    by_cases hs : w / y ∈ Complex.slitPlane
    · have e : Complex.exp (Complex.I * ζ / a) = Complex.exp (Complex.log (w / y)) := by
        rw [Complex.exp_log hne, hwy]
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
      exact mem_iUnion.2 ⟨n, Or.inl ⟨w, ⟨hζ, hs⟩, back _ n hn⟩⟩
    · have hs' : -(w / y) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff] at hs ⊢
        rw [not_or, not_lt, ne_eq, not_not] at hs
        refine Or.inl ?_
        rw [Complex.neg_re, neg_pos]
        refine lt_of_le_of_ne hs.1 fun h => hne ?_
        exact Complex.ext h hs.2
      have e : Complex.exp (Complex.I * ζ / a) = Complex.exp (Complex.log (-(w / y)) + Real.pi * Complex.I) := by
        rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.2 hne), Complex.exp_pi_mul_I, hwy]
        ring
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e
      exact mem_iUnion.2 ⟨n, Or.inr ⟨w, ⟨hζ, hs'⟩, back _ n hn⟩⟩
  rw [ae_iff]
  exact measure_mono_null sub (measure_iUnion_null fun k => measure_union_null (z1 k) (z2 k))

/-! ### The interpolant -/

lemma norm_toC_zd (x : Z2) : zdNorm x = ‖toC x‖ := by
  rw [zdNorm, Fin.sum_univ_two, Complex.norm_def, Complex.normSq_apply]
  congr 1
  simp [toC, sq]

lemma fract_weights (z : ℂ) : 0 ≤ Int.fract z.re ∧ Int.fract z.re ≤ 1 ∧ 0 ≤ Int.fract z.im ∧ Int.fract z.im ≤ 1 :=
  ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma corner_near (z : ℂ) (i j : ℤ) (hi : i = 0 ∨ i = 1) (hj : j = 0 ∨ j = 1) :
    ‖toC ![⌊z.re⌋ + i, ⌊z.im⌋ + j] - z‖ ≤ 2 := by
  have key : ∀ (r : ℝ) (k : ℤ), k = 0 ∨ k = 1 → |((⌊r⌋ + k : ℤ) : ℝ) - r| ≤ 1 := by
    intro r k hk
    have h1 := Int.floor_le r
    have h2 := Int.lt_floor_add_one r
    rw [abs_le]
    rcases hk with rfl | rfl <;> push_cast <;> constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 := key z.re i hi
  have e2 := key z.im j hj
  have c1 : (toC ![⌊z.re⌋ + i, ⌊z.im⌋ + j] - z).re = ((⌊z.re⌋ + i : ℤ) : ℝ) - z.re := by simp [toC]
  have c2 : (toC ![⌊z.re⌋ + i, ⌊z.im⌋ + j] - z).im = ((⌊z.im⌋ + j : ℤ) : ℝ) - z.im := by simp [toC]
  rw [c1, c2]
  linarith

/-- The interpolant is as close to a number as the values at the corners are. -/
lemma abs_interp_sub_le (f : Z2 → ℝ) (z : ℂ) (m M : ℝ) (h : ∀ x : Z2, ‖toC x - z‖ ≤ 2 → |f x - m| ≤ M) :
    |interp f z - m| ≤ M := by
  have h00 := abs_le.1 (h _ (corner_near z 0 0 (Or.inl rfl) (Or.inl rfl)))
  have h10 := abs_le.1 (h _ (corner_near z 1 0 (Or.inr rfl) (Or.inl rfl)))
  have h01 := abs_le.1 (h _ (corner_near z 0 1 (Or.inl rfl) (Or.inr rfl)))
  have h11 := abs_le.1 (h _ (corner_near z 1 1 (Or.inr rfl) (Or.inr rfl)))
  simp only [add_zero] at h00 h10 h01
  obtain ⟨p0, p1, q0, q1⟩ := fract_weights z
  unfold interp
  set p := Int.fract z.re
  set q := Int.fract z.im
  have w00 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have w10 : 0 ≤ p * (1 - q) := mul_nonneg p0 (by linarith)
  have w01 : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) q0
  have w11 : 0 ≤ p * q := mul_nonneg p0 q0
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h00.1 w00, mul_le_mul_of_nonneg_left h10.1 w10,
      mul_le_mul_of_nonneg_left h01.1 w01, mul_le_mul_of_nonneg_left h11.1 w11]
  · nlinarith [mul_le_mul_of_nonneg_left h00.2 w00, mul_le_mul_of_nonneg_left h10.2 w10,
      mul_le_mul_of_nonneg_left h01.2 w01, mul_le_mul_of_nonneg_left h11.2 w11]

/-- The tent of half width one. -/
def tent (c s : ℝ) : ℝ := max 0 (1 - |s - c|)

lemma tent_nonneg (c s : ℝ) : 0 ≤ tent c s := le_max_left _ _

lemma tent_le_one (c s : ℝ) : tent c s ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (s - c)])

lemma abs_tent_sub_le (c s s' : ℝ) : |tent c s - tent c s'| ≤ |s - s'| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show 1 - |s - c| - (1 - |s' - c|) = |s' - c| - |s - c| by ring]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show s' - c - (s - c) = -(s - s') by ring, abs_neg]

lemma tent_floor (r : ℝ) : tent (⌊r⌋ : ℝ) r = 1 - Int.fract r ∧ tent ((⌊r⌋ : ℝ) + 1) r = Int.fract r := by
  have h1 := Int.fract_nonneg r
  have h2 := (Int.fract_lt_one r).le
  have e1 : r - ⌊r⌋ = Int.fract r := rfl
  have e2 : r - (⌊r⌋ + 1) = Int.fract r - 1 := by rw [← e1]; ring
  unfold tent
  rw [e1, e2, abs_of_nonneg h1, abs_of_nonpos (by linarith)]
  constructor
  · exact max_eq_right (by linarith)
  · rw [show 1 - -(Int.fract r - 1) = Int.fract r by ring]
    exact max_eq_right h1

lemma tent_eq_zero (r : ℝ) (k : ℤ) (h0 : k ≠ ⌊r⌋) (h1 : k ≠ ⌊r⌋ + 1) : tent (k : ℝ) r = 0 := by
  refine max_eq_left ?_
  have h2 := Int.floor_le r
  have h3 := Int.lt_floor_add_one r
  have : 1 ≤ |r - k| := by
    rcases lt_or_gt_of_ne h0 with h | h
    · have : (k : ℝ) + 1 ≤ ⌊r⌋ := by exact_mod_cast Int.add_one_le_iff.2 h
      exact le_abs.2 (Or.inl (by linarith))
    · have h4 : ⌊r⌋ + 2 ≤ k := by omega
      have : (⌊r⌋ : ℝ) + 2 ≤ k := by exact_mod_cast h4
      exact le_abs.2 (Or.inr (by linarith))
  linarith

/-- The interpolant written with tents over a finite set of sites. -/
noncomputable def H (f : Z2 → ℝ) (S : Finset Z2) (z : ℂ) : ℝ :=
  ∑ x ∈ S, f x * (tent (x 0) z.re * tent (x 1) z.im)

lemma interp_eq_H (f : Z2 → ℝ) (S : Finset Z2) (z : ℂ) (hS : ∀ x : Z2, ‖toC x - z‖ ≤ 2 → x ∈ S) :
    interp f z = H f S z := by
  set m := ⌊z.re⌋ with hm
  set n := ⌊z.im⌋ with hn
  set T : Finset Z2 := {![m, n], ![m + 1, n], ![m, n + 1], ![m + 1, n + 1]} with hT
  have ne : ∀ a b c d : ℤ, (a ≠ c ∨ b ≠ d) → (![a, b] : Z2) ≠ ![c, d] := by
    intro a b c d h e
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    simp at e0 e1
    omega
  have sub : T ⊆ S := by
    intro x hx
    simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx
    apply hS
    rcases hx with rfl | rfl | rfl | rfl
    · simpa using corner_near z 0 0 (Or.inl rfl) (Or.inl rfl)
    · simpa using corner_near z 1 0 (Or.inr rfl) (Or.inl rfl)
    · simpa using corner_near z 0 1 (Or.inl rfl) (Or.inr rfl)
    · simpa using corner_near z 1 1 (Or.inr rfl) (Or.inr rfl)
  have zero : ∀ x ∈ S, x ∉ T → f x * (tent (x 0) z.re * tent (x 1) z.im) = 0 := by
    intro x _ hx
    by_cases h0 : x 0 = m ∨ x 0 = m + 1
    · by_cases h1 : x 1 = n ∨ x 1 = n + 1
      · exfalso
        apply hx
        have ex : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        rw [ex, hT]
        rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rw [h0, h1] <;> simp
      · rw [not_or] at h1
        rw [tent_eq_zero z.im (x 1) h1.1 h1.2, mul_zero, mul_zero]
    · rw [not_or] at h0
      rw [tent_eq_zero z.re (x 0) h0.1 h0.2, zero_mul, mul_zero]
  unfold H
  rw [← Finset.sum_subset sub zero, hT]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · obtain ⟨a0, a1⟩ := tent_floor z.re
    obtain ⟨b0, b1⟩ := tent_floor z.im
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add, Int.cast_one, hm, hn]
    rw [a0, a1, b0, b1]
    unfold interp
    ring
  · rw [Finset.mem_singleton]; exact ne _ _ _ _ (Or.inl (by omega))
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨ne _ _ _ _ (Or.inl (by omega)), ne _ _ _ _ (Or.inr (by omega))⟩
  · rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
    exact ⟨ne _ _ _ _ (Or.inl (by omega)), ne _ _ _ _ (Or.inr (by omega)), ne _ _ _ _ (Or.inl (by omega))⟩

lemma lipschitz_H (f : Z2 → ℝ) (S : Finset Z2) : ∃ K, LipschitzWith K (H f S) := by
  set K : ℝ := ∑ x ∈ S, 2 * |f x| with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun x _ => by positivity
  refine ⟨⟨K, hK0⟩, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  change |H f S z - H f S z'| ≤ K * ‖z - z'‖
  unfold H
  rw [← Finset.sum_sub_distrib, hK, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [← mul_sub, abs_mul]
  have h1 : |tent (x 0) z.re - tent (x 0) z'.re| ≤ ‖z - z'‖ :=
    (abs_tent_sub_le _ _ _).trans (by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _)
  have h2 : |tent (x 1) z.im - tent (x 1) z'.im| ≤ ‖z - z'‖ :=
    (abs_tent_sub_le _ _ _).trans (by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _)
  have h3 : |tent (x 0) z.re * tent (x 1) z.im - tent (x 0) z'.re * tent (x 1) z'.im| ≤ 2 * ‖z - z'‖ := by
    rw [show tent (x 0) z.re * tent (x 1) z.im - tent (x 0) z'.re * tent (x 1) z'.im
        = (tent (x 0) z.re - tent (x 0) z'.re) * tent (x 1) z.im
          + tent (x 0) z'.re * (tent (x 1) z.im - tent (x 1) z'.im) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (tent_nonneg _ z.im), abs_of_nonneg (tent_nonneg _ z'.re), two_mul]
    refine add_le_add ?_ ?_
    · exact (mul_le_of_le_one_right (abs_nonneg _) (tent_le_one _ _)).trans h1
    · exact (mul_le_of_le_one_left (abs_nonneg _) (tent_le_one _ _)).trans h2
  calc |f x| * |tent (x 0) z.re * tent (x 1) z.im - tent (x 0) z'.re * tent (x 1) z'.im|
      ≤ |f x| * (2 * ‖z - z'‖) := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    _ = 2 * |f x| * ‖z - z'‖ := by ring

/-- On a disk the interpolant is a finite sum of tents. -/
lemma interp_eq_H_ball (f : Z2 → ℝ) (M : ℝ) (z : ℂ) (hz : ‖z‖ ≤ M) : interp f z = H f (latBall 0 (M + 2)) z := by
  refine interp_eq_H f _ z fun x hx => Interpolation.mem_latBall.2 ?_
  rw [sub_zero]
  have h := norm_le_norm_add_norm_sub' (toC x) z
  linarith

lemma continuous_interp (f : Z2 → ℝ) : Continuous (interp f) := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨K, hK⟩ := lipschitz_H f (latBall 0 (‖z‖ + 1 + 2))
  refine hK.continuous.continuousAt.congr ?_
  filter_upwards [ball_mem_nhds z one_pos] with w hw
  refine (interp_eq_H_ball f (‖z‖ + 1) w ?_).symm
  have h := norm_le_norm_add_norm_sub' w z
  rw [mem_ball, dist_eq_norm] at hw
  linarith

/-! ### Gradients -/

lemma dotC_gradC (g : ℂ → ℝ) (w v : ℂ) : dotC (gradC g w) v = fderiv ℝ g w v := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [dotC, gradC, Complex.mul_re, Complex.conj_re, Complex.conj_im, smul_eq_mul]
  ring

lemma gradC_add {g h : ℂ → ℝ} {w : ℂ} (hg : DifferentiableAt ℝ g w) (hh : DifferentiableAt ℝ h w) :
    gradC (fun z => g z + h z) w = gradC g w + gradC h w := by
  have e : fderiv ℝ (fun z => g z + h z) w = fderiv ℝ g w + fderiv ℝ h w := fderiv_add hg hh
  apply Complex.ext <;> simp [gradC, e]

lemma gradC_comp (g : ℂ → ℝ) {F : ℂ → ℂ} {d ζ : ℂ} (hF : HasDerivAt F d ζ) (hg : DifferentiableAt ℝ g (F ζ)) :
    gradC (fun z => g (F z)) ζ = conj d * gradC g (F ζ) := by
  have h := hg.hasFDerivAt.comp ζ (hF.hasFDerivAt.restrictScalars ℝ)
  have e : ∀ v : ℂ, fderiv ℝ (fun z => g (F z)) ζ v = fderiv ℝ g (F ζ) (v * d) := by
    intro v
    rw [show (fun z => g (F z)) = g ∘ F from rfl, h.fderiv]
    simp
  have split : ∀ v : ℂ, fderiv ℝ g (F ζ) v = dotC (gradC g (F ζ)) v := fun v => (dotC_gradC _ _ _).symm
  apply Complex.ext
  · change fderiv ℝ (fun z => g (F z)) ζ 1 = _
    rw [e, split, one_mul]
    simp only [dotC, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · change fderiv ℝ (fun z => g (F z)) ζ Complex.I = _
    rw [e, split]
    simp only [dotC, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
    ring

lemma measurable_gradC (g : ℂ → ℝ) : Measurable (gradC g) := by
  have h : Measurable fun w => (fderiv ℝ g w 1, fderiv ℝ g w Complex.I) :=
    (measurable_fderiv_apply_const ℝ g 1).prodMk (measurable_fderiv_apply_const ℝ g Complex.I)
  exact Complex.measurableEquivRealProd.symm.measurable.comp h

lemma continuous_gradC {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradC g) := by
  have h := hg.continuous_fderiv one_ne_zero
  have e : gradC g = fun w => (fderiv ℝ g w 1 : ℂ) + (fderiv ℝ g w Complex.I : ℂ) * Complex.I := by
    funext w
    apply Complex.ext <;> simp [gradC]
  rw [e]
  exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
    ((Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).mul continuous_const)

lemma gradC_eq_zero {g : ℂ → ℝ} {w : ℂ} (h : w ∉ tsupport g) : gradC g w = 0 := by
  have e : fderiv ℝ g w = 0 := by
    by_contra c
    exact h (support_fderiv_subset ℝ (f := g) c)
  apply Complex.ext <;> simp [gradC, e]

/-! ### The weak equation on a compact set -/

lemma measurable_curStar (u : Z2 → ℤ) : Measurable (curStar u) := by
  have hx : Measurable fun z : ℂ => (![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] : Z2) := by
    refine measurable_pi_lambda _ fun i => ?_
    fin_cases i
    · exact Int.measurable_floor.comp (Complex.measurable_re.add_const _)
    · exact Int.measurable_floor.comp (Complex.measurable_im.add_const _)
  have c : ∀ (i : Fin 2) (g : Z2 → Z2), Measurable fun z : ℂ => (cur u i (g ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋]) : ℝ) :=
    fun i g => (measurable_of_countable fun x => (cur u i (g x) : ℝ)).comp hx
  have fr : Measurable fun z : ℂ => Int.fract (z.re + 1 / 2) :=
    measurable_fract.comp (Complex.measurable_re.add_const _)
  have fi : Measurable fun z : ℂ => Int.fract (z.im + 1 / 2) :=
    measurable_fract.comp (Complex.measurable_im.add_const _)
  have h1 : Measurable fun z : ℂ => (curStar u z).re :=
    ((measurable_const.sub fr).mul (c 0 fun x => x - unitStep 0)).add (fr.mul (c 0 id))
  have h2 : Measurable fun z : ℂ => (curStar u z).im :=
    ((measurable_const.sub fi).mul (c 1 fun x => x - unitStep 1)).add (fi.mul (c 1 id))
  exact Complex.measurableEquivRealProd.symm.measurable.comp (h1.prodMk h2)

lemma bounded_curStar (u : Z2 → ℤ) (M : ℝ) : ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖curStar u z‖ ≤ B := by
  set S : Finset Z2 := latBall 0 (M + 2) with hS
  set b : Z2 → ℝ := fun x => |(cur u 0 (x - unitStep 0) : ℝ)| + |(cur u 0 x : ℝ)|
    + |(cur u 1 (x - unitStep 1) : ℝ)| + |(cur u 1 x : ℝ)| with hb
  refine ⟨∑ x ∈ S, b x, fun z hz => ?_⟩
  set x : Z2 := ![⌊z.re + 1 / 2⌋, ⌊z.im + 1 / 2⌋] with hx
  have mem : x ∈ S := by
    refine Interpolation.mem_latBall.2 ?_
    rw [sub_zero]
    have h1 : |((⌊z.re + 1 / 2⌋ : ℤ) : ℝ) - z.re| ≤ 1 := by
      have := Int.floor_le (z.re + 1 / 2)
      have := Int.lt_floor_add_one (z.re + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have h2 : |((⌊z.im + 1 / 2⌋ : ℤ) : ℝ) - z.im| ≤ 1 := by
      have := Int.floor_le (z.im + 1 / 2)
      have := Int.lt_floor_add_one (z.im + 1 / 2)
      rw [abs_le]; constructor <;> linarith
    have h3 : ‖toC x - z‖ ≤ 2 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have c1 : (toC x - z).re = ((⌊z.re + 1 / 2⌋ : ℤ) : ℝ) - z.re := by simp [toC, hx]
      have c2 : (toC x - z).im = ((⌊z.im + 1 / 2⌋ : ℤ) : ℝ) - z.im := by simp [toC, hx]
      rw [c1, c2]; linarith
    have h := norm_le_norm_add_norm_sub' (toC x) z
    linarith
  have bound : ∀ t a c : ℝ, 0 ≤ t → t ≤ 1 → |(1 - t) * a + t * c| ≤ |a| + |c| := by
    intro t a c h0 h1
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - t)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    · rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have r1 := bound (Int.fract (z.re + 1 / 2)) (cur u 0 (x - unitStep 0)) (cur u 0 x) (Int.fract_nonneg _)
    (Int.fract_lt_one _).le
  have r2 := bound (Int.fract (z.im + 1 / 2)) (cur u 1 (x - unitStep 1)) (cur u 1 x) (Int.fract_nonneg _)
    (Int.fract_lt_one _).le
  have single : b x ≤ ∑ y ∈ S, b y :=
    Finset.single_le_sum (fun y _ => by simp only [hb]; positivity) mem
  refine le_trans ?_ single
  have e : b x = (|(cur u 0 (x - unitStep 0) : ℝ)| + |(cur u 0 x : ℝ)|)
      + (|(cur u 1 (x - unitStep 1) : ℝ)| + |(cur u 1 x : ℝ)|) := by simp only [hb]; ring
  rw [e]
  exact add_le_add r1 r2

/-- The two terms of the weak equation for a field `F`. -/
noncomputable def E (F : ℂ → ℂ) (ψ : ℂ → ℝ) : ℝ := ∫ w, ((conj (F w) * gradC ψ w).re + ψ w)

lemma integrable_pair {F : ℂ → ℂ} (hF : AEStronglyMeasurable F volume)
    (hb : ∀ M : ℝ, ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖F z‖ ≤ B) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ 1 ψ)
    (hc : HasCompactSupport ψ) : Integrable fun w => (conj (F w) * gradC ψ w).re := by
  obtain ⟨M, hM⟩ := hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨B, hB⟩ := hb M
  have hG : HasCompactSupport (gradC ψ) :=
    HasCompactSupport.intro hc.isCompact fun w hw => gradC_eq_zero hw
  have hi : Integrable fun w => B * ‖gradC ψ w‖ :=
    (((continuous_gradC hψ).integrable_of_hasCompactSupport hG).norm).const_mul B
  refine hi.mono' ?_ (Eventually.of_forall fun w => ?_)
  · exact Complex.continuous_re.comp_aestronglyMeasurable
      ((Complex.continuous_conj.comp_aestronglyMeasurable hF).mul (continuous_gradC hψ).aestronglyMeasurable)
  · by_cases hw : w ∈ tsupport ψ
    · have hn : ‖w‖ ≤ M := by
        have := hM hw
        rwa [mem_closedBall, dist_zero_right] at this
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (hB w hn) (norm_nonneg _)
    · rw [gradC_eq_zero hw]
      simp

lemma E_add {F : ℂ → ℂ} (hF : AEStronglyMeasurable F volume) (hb : ∀ M : ℝ, ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖F z‖ ≤ B)
    {g h : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (gc : HasCompactSupport g) (hh : ContDiff ℝ 1 h) (hc : HasCompactSupport h) :
    E F (fun z => g z + h z) = E F g + E F h := by
  have ig := (integrable_pair hF hb hg gc).add (hg.continuous.integrable_of_hasCompactSupport gc)
  have ih := (integrable_pair hF hb hh hc).add (hh.continuous.integrable_of_hasCompactSupport hc)
  unfold E
  rw [← integral_add (by exact ig) (by exact ih)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only []
  rw [gradC_add ((hg.differentiable one_ne_zero) w) ((hh.differentiable one_ne_zero) w), mul_add, Complex.add_re]
  ring

/-- **Partition of unity.** An identity that holds for tests in small disks holds for tests supported in the set of the
centres. -/
lemma E_eq_zero_of_local {F : ℂ → ℂ} (hF : AEStronglyMeasurable F volume)
    (hb : ∀ M : ℝ, ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖F z‖ ≤ B) (K : Set ℂ)
    (loc : ∀ z ∈ K, ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ ball z 3 → E F ψ = 0)
    (ψ : ℂ → ℝ) (hψ : ContDiff ℝ 1 ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ K) : E F ψ = 0 := by
  have main : ∀ s : Finset ℂ, (↑s : Set ℂ) ⊆ K → ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ ⋃ z ∈ s, ball z 1 → E F ψ = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ ψ _ _ h
      have h0 : ψ = 0 := by
        have : tsupport ψ = ∅ := by
          refine subset_empty_iff.1 (h.trans ?_)
          simp
        exact tsupport_eq_empty_iff.1 this
      have g0 : ∀ w, gradC ψ w = 0 := fun w => gradC_eq_zero (by rw [h0]; simp [tsupport])
      unfold E
      refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
      simp [g0 w, show ψ w = 0 by rw [h0]; rfl]
    | insert z s hz ih =>
      intro hsub ψ hψ hc h
      set b : ContDiffBump z := ⟨1, 2, one_pos, one_lt_two⟩ with hbd
      set g : ℂ → ℝ := fun w => b w * ψ w with hg
      set k : ℂ → ℝ := fun w => (1 - b w) * ψ w with hk
      have gd : ContDiff ℝ 1 g := (b.contDiff).mul hψ
      have kd : ContDiff ℝ 1 k := (contDiff_const.sub b.contDiff).mul hψ
      have gc : HasCompactSupport g := hc.mul_left
      have kc : HasCompactSupport k := hc.mul_left
      have e : ψ = fun w => g w + k w := by funext w; simp only [hg, hk]; ring
      rw [e, E_add hF hb gd gc kd kc]
      have h1 : E F g = 0 := by
        refine loc z (hsub (by simp)) g gd gc ?_
        have t : tsupport g ⊆ closedBall z 2 := by
          refine (tsupport_mul_subset_left (f := fun w => b w) (g := ψ)).trans ?_
          rw [b.tsupport_eq]
        exact t.trans (closedBall_subset_ball (by norm_num))
      have h2 : E F k = 0 := by
        refine ih (fun w hw => hsub (by simp [Finset.mem_coe.1 hw])) k kd kc ?_
        have t1 : tsupport k ⊆ tsupport ψ := tsupport_mul_subset_right (f := fun w => 1 - b w) (g := ψ)
        have t2 : tsupport k ⊆ (ball z 1)ᶜ := by
          refine closure_minimal (fun w hw hb1 => hw ?_) isOpen_ball.isClosed_compl
          have : b w = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hb1)
          simp [hk, this]
        intro w hw
        have := h (t1 hw)
        rw [Finset.set_biUnion_insert] at this
        rcases this with h' | h'
        · exact absurd h' (t2 hw)
        · exact h'
      rw [h1, h2, add_zero]
  obtain ⟨t, ht, tf, cov⟩ := finite_cover_balls_of_compact hc.isCompact one_pos
  refine main tf.toFinset ?_ ψ hψ hc ?_
  · rw [Set.Finite.coe_toFinset]
    exact ht.trans hs
  · simpa only [Set.Finite.mem_toFinset] using cov

/-! ### The radial solution -/

/-- The radial solution changes by at most four times the distance to the circle, plus two, per unit length near the
circle. -/
lemma abs_radial_sub_le {r : ℝ} (hr : 0 < r) {z z' : ℂ} (h : r / 2 ≤ ‖z‖) (h' : r / 2 ≤ ‖z'‖) (d : ‖z' - z‖ ≤ 2) :
    |radial r z' - radial r z| ≤ 4 * (|‖z‖ - r| + 2) := by
  set ρ := ‖z‖ with hρ
  set ρ' := ‖z'‖ with hρ'
  have dρ : |ρ' - ρ| ≤ 2 := (abs_norm_sub_norm_le z' z).trans d
  set q : ℝ → ℝ := fun s => (s ^ 2 - r ^ 2) / 4 + r ^ 2 / 2 * (Real.log r - Real.log s) with hq
  have eq : ∀ v : ℂ, 0 < ‖v‖ → radial r v = q ‖v‖ := by
    intro v hv
    unfold radial
    simp only [hq]
    rw [Real.log_div hr.ne' hv.ne']
  rw [eq z' (by rw [← hρ']; linarith), eq z (by rw [← hρ]; linarith), ← hρ, ← hρ']
  have key : ∀ s ∈ uIcc ρ ρ', HasDerivAt q (s / 2 - r ^ 2 / 2 / s) s ∧ ‖s / 2 - r ^ 2 / 2 / s‖ ≤ 2 * (|ρ - r| + 2) := by
    intro s hs
    have hsb : r / 2 ≤ s := le_trans (le_min h h') hs.1
    have hs0 : 0 < s := by linarith
    have hd : |s - ρ| ≤ |ρ' - ρ| := abs_sub_left_of_mem_uIcc hs
    have hsr : |s - r| ≤ |ρ - r| + 2 := by
      have := abs_sub_le s ρ r
      linarith
    refine ⟨?_, ?_⟩
    · have h1 := (((hasDerivAt_pow 2 s).sub_const (r ^ 2)).div_const 4).add
        (((Real.hasDerivAt_log hs0.ne').const_sub (Real.log r)).const_mul (r ^ 2 / 2))
      refine h1.congr_deriv ?_
      push_cast
      field_simp
      ring
    · have e : s / 2 - r ^ 2 / 2 / s = (s - r) * ((s + r) / (2 * s)) := by field_simp; ring
      have f : (s + r) / (2 * s) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have f0 : 0 ≤ (s + r) / (2 * s) := div_nonneg (by linarith) (by linarith)
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg f0, mul_comm (2 : ℝ) (|ρ - r| + 2)]
      exact mul_le_mul hsr f f0 (by positivity)
  have mv := (convex_uIcc ρ ρ').norm_image_sub_le_of_norm_hasDerivWithin_le (f := q)
    (f' := fun s => s / 2 - r ^ 2 / 2 / s) (C := 2 * (|ρ - r| + 2))
    (fun s hs => (key s hs).1.hasDerivWithinAt) (fun s hs => (key s hs).2) left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at mv
  have := mul_le_mul_of_nonneg_left dρ (by positivity : (0 : ℝ) ≤ 2 * (|ρ - r| + 2))
  linarith

/-- The radial solution in the chart. -/
noncomputable def q (r a h : ℝ) : ℝ :=
  (a ^ 2 * Real.exp (-2 * h / a) - r ^ 2) / 4 + r ^ 2 / 2 * (Real.log r - Real.log a + h / a)

lemma radial_X {r a : ℝ} (hr : 0 < r) (ha : 0 < a) {y : ℂ} (hy : ‖y‖ = a) (ζ : ℂ) :
    radial r (X a y ζ) = q r a ζ.im := by
  have hn : ‖X a y ζ‖ = a * Real.exp (-ζ.im / a) := by rw [norm_X, hy]
  have hsq : Real.exp (-ζ.im / a) ^ 2 = Real.exp (-2 * ζ.im / a) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  unfold radial q
  rw [hn, mul_pow, hsq, Real.log_div hr.ne' (mul_ne_zero ha.ne' (Real.exp_ne_zero _)),
    Real.log_mul ha.ne' (Real.exp_ne_zero _), Real.log_exp]
  ring

lemma hasDerivAt_q (r : ℝ) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    HasDerivAt (q r a) (-(a / 2) * Real.exp (-2 * h / a) + r ^ 2 / 2 / a) h := by
  have h1 := (((hasDerivAt_id h).const_mul (-2)).div_const a).exp
  have h2 := ((h1.const_mul (a ^ 2)).sub_const (r ^ 2)).div_const 4
  have h3 := (((hasDerivAt_id h).div_const a).const_add (Real.log r - Real.log a)).const_mul (r ^ 2 / 2)
  refine (h2.add h3).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

lemma hasDerivAt_q' (r : ℝ) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    HasDerivAt (fun h => -(a / 2) * Real.exp (-2 * h / a) + r ^ 2 / 2 / a) (Real.exp (-2 * h / a)) h := by
  have h1 := (((hasDerivAt_id h).const_mul (-2)).div_const a).exp
  refine ((h1.const_mul (-(a / 2))).add_const (r ^ 2 / 2 / a)).congr_deriv ?_
  simp only [id_eq]
  field_simp

/-- Integration by parts against a function of the second coordinate. -/
lemma integral_im_parts {g g' : ℝ → ℝ} (hg : ∀ h, HasDerivAt g (g' h) h) (hg' : Continuous g') {χ : ℂ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ) (v : ℂ) :
    ∫ ζ : ℂ, g ζ.im * fderiv ℝ χ ζ v = -∫ ζ : ℂ, g' ζ.im * v.im * χ ζ := by
  have gc : Continuous g := continuous_iff_continuousAt.2 fun h => (hg h).continuousAt
  have d : ∀ ζ : ℂ, HasFDerivAt (fun z : ℂ => g z.im) (g' ζ.im • Complex.imCLM) ζ := fun ζ =>
    (hg ζ.im).comp_hasFDerivAt ζ Complex.imCLM.hasFDerivAt
  have dv : ∀ ζ : ℂ, fderiv ℝ (fun z : ℂ => g z.im) ζ v = g' ζ.im * v.im := by
    intro ζ
    rw [(d ζ).fderiv]
    simp
  have c1 : Continuous fun ζ : ℂ => g ζ.im := gc.comp Complex.continuous_im
  have c2 : Continuous fun ζ : ℂ => g' ζ.im * v.im := (hg'.comp Complex.continuous_im).mul continuous_const
  have c3 : Continuous fun ζ => fderiv ℝ χ ζ v := (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i1 : Integrable fun ζ : ℂ => fderiv ℝ (fun z : ℂ => g z.im) ζ v * χ ζ := by
    simp only [dv]
    exact (c2.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have i2 : Integrable fun ζ : ℂ => g ζ.im * fderiv ℝ χ ζ v :=
    (c1.mul c3).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).mul_left
  have i3 : Integrable fun ζ : ℂ => g ζ.im * χ ζ :=
    (c1.mul hχ.continuous).integrable_of_hasCompactSupport hc.mul_left
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun z : ℂ => g z.im) (g := χ) (v := v)
    i1 i2 i3 (fun x _ => (d x).differentiableAt) (fun x _ => (hχ.differentiable one_ne_zero) x)
  rw [this]
  simp only [dv]

/-! ### The change of variables -/

lemma integral_chart {a : ℝ} (ha : 0 < a) {y : ℂ} (hy : y ≠ 0) {S : Set ℂ} (hS : MeasurableSet S)
    (hre : ∀ ζ ∈ S, |ζ.re| < a) (g : ℂ → ℝ) (hg : ∀ w, w ∉ X a y '' S → g w = 0) :
    ∫ w, g w = ∫ ζ in S, Complex.normSq (X' a y ζ) * g (X a y ζ) := by
  have inj : InjOn (X a y) S := by
    intro u hu v hv h
    rw [← L_X ha hy (hre u hu), h, L_X ha hy (hre v hv)]
  have der : ∀ ζ ∈ S, HasFDerivWithinAt (X a y) (ContinuousLinearMap.mul ℝ ℂ (X' a y ζ)) S ζ := by
    intro ζ _
    refine (((hasDerivAt_X a y ζ).hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_).hasFDerivWithinAt
    ext v
    simp [mul_comm]
  have det : ∀ d : ℂ, (ContinuousLinearMap.mul ℝ ℂ d).det = Complex.normSq d := by
    intro d
    change LinearMap.det (Algebra.lmul ℝ ℂ d) = _
    rw [← Algebra.norm_apply, Algebra.norm_complex_apply]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hg,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS der inj]
  refine setIntegral_congr_fun hS fun ζ _ => ?_
  simp only [det, abs_of_nonneg (Complex.normSq_nonneg _), smul_eq_mul]

lemma differentiableAt_interp (f : Z2 → ℝ) (z : ℂ) (h0 : Int.fract z.re ≠ 0) (h1 : Int.fract z.im ≠ 0) :
    DifferentiableAt ℝ (interp f) z := by
  set x : Z2 := ![⌊z.re⌋, ⌊z.im⌋] with hx
  have io : ∀ r : ℝ, Int.fract r ≠ 0 → r ∈ Ioo (⌊r⌋ : ℝ) (⌊r⌋ + 1) := fun r h =>
    ⟨lt_of_le_of_ne (Int.floor_le r) fun e => h (by rw [Int.fract, e, sub_self]), Int.lt_floor_add_one r⟩
  have near : ∀ᶠ w in 𝓝 z, w.re ∈ Ioo (⌊z.re⌋ : ℝ) (⌊z.re⌋ + 1) ∧ w.im ∈ Ioo (⌊z.im⌋ : ℝ) (⌊z.im⌋ + 1) :=
    (Complex.continuous_re.continuousAt.eventually (Ioo_mem_nhds (io _ h0).1 (io _ h0).2)).and
      (Complex.continuous_im.continuousAt.eventually (Ioo_mem_nhds (io _ h1).1 (io _ h1).2))
  have e : interp f =ᶠ[𝓝 z] Interp.bilin f x := by
    filter_upwards [near] with w hw
    refine Interp.interp_eq_bilin f x w ?_ ?_
    · exact Int.floor_eq_iff.2 ⟨hw.1.1.le, hw.1.2⟩
    · exact Int.floor_eq_iff.2 ⟨hw.2.1.le, hw.2.2⟩
  have d : DifferentiableAt ℝ (Interp.bilin f x) z := by
    have hr : DifferentiableAt ℝ (fun w : ℂ => w.re) z := Complex.reCLM.differentiableAt
    have hi : DifferentiableAt ℝ (fun w : ℂ => w.im) z := Complex.imCLM.differentiableAt
    unfold Interp.bilin
    fun_prop
  exact d.congr_of_eventuallyEq e

/-! ### Integration by parts in the chart -/

lemma contDiff_two {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : ContDiff ℝ 2 φ :=
  hφ.of_le (show ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top)

lemma contDiff_partial {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : ℂ) :
    ContDiff ℝ 1 fun z => fderiv ℝ φ z v :=
  ((contDiff_two hφ).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma fderiv_partial {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v w z : ℂ) :
    fderiv ℝ (fun z => fderiv ℝ φ z v) z w = fderiv ℝ (fderiv ℝ φ) z w v := by
  have h : DifferentiableAt ℝ (fderiv ℝ φ) z :=
    (((contDiff_two hφ).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) z
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma lapC_eq_zero {φ : ℂ → ℝ} {z : ℂ} (h : z ∉ tsupport φ) : lapC φ z = 0 := by
  have h1 : fderiv ℝ (fderiv ℝ φ) z = 0 := by
    by_contra c
    exact h (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ (f := fderiv ℝ φ) c))
  unfold lapC
  rw [h1]
  simp

lemma continuous_partial2 {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (v : ℂ) :
    Continuous fun z => fderiv ℝ (fderiv ℝ φ) z v v := by
  have h := (contDiff_partial hφ v).continuous_fderiv one_ne_zero
  have e : (fun z => fderiv ℝ (fderiv ℝ φ) z v v) = fun z => fderiv ℝ (fun z => fderiv ℝ φ z v) z v := by
    funext z; rw [fderiv_partial hφ]
  rw [e]
  exact h.clm_apply continuous_const

lemma compact_partial2 {φ : ℂ → ℝ} (hc : HasCompactSupport φ) (v : ℂ) :
    HasCompactSupport fun z => fderiv ℝ (fderiv ℝ φ) z v v := by
  refine HasCompactSupport.intro hc.isCompact fun z hz => ?_
  have h1 : fderiv ℝ (fderiv ℝ φ) z = 0 := by
    by_contra c
    exact hz (tsupport_fderiv_subset ℝ (support_fderiv_subset ℝ (f := fderiv ℝ φ) c))
  rw [h1]
  simp

/-- A Lipschitz function may be integrated by parts against a test function. -/
lemma lipschitz_parts {f φ : ℂ → ℝ} {K : NNReal} (hf : LipschitzWith K f) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) : ∫ z, f z * lapC φ z = -∫ z, dotC (gradC f z) (gradC φ z) := by
  have one : ∀ v : ℂ, Integrable (fun z => fderiv ℝ f z v * fderiv ℝ φ z v) ∧
      Integrable (fun z => f z * fderiv ℝ (fderiv ℝ φ) z v v) ∧
      ∫ z, fderiv ℝ f z v * fderiv ℝ φ z v = -∫ z, f z * fderiv ℝ (fderiv ℝ φ) z v v := by
    intro v
    set g : ℂ → ℝ := fun z => fderiv ℝ φ z v with hg
    have gd : ContDiff ℝ 1 g := contDiff_partial hφ v
    have gc : HasCompactSupport g := hc.fderiv_apply ℝ v
    obtain ⟨D, hD⟩ := gd.lipschitzWith_of_hasCompactSupport gc one_ne_zero
    have i1 : Integrable fun z => fderiv ℝ f z v * g z := by
      refine Integrable.bdd_mul (c := K * ‖v‖) (gd.continuous.integrable_of_hasCompactSupport gc)
        (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      exact ((fderiv ℝ f z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
    have i2 : Integrable fun z => f z * fderiv ℝ (fderiv ℝ φ) z v v :=
      (hf.continuous.mul (continuous_partial2 hφ v)).integrable_of_hasCompactSupport
        (compact_partial2 hc v).mul_left
    refine ⟨i1, i2, ?_⟩
    have key := hf.integral_lineDeriv_mul_eq (μ := volume) hD gc v
    have l : (fun z => lineDeriv ℝ f z v * g z) =ᵐ[volume] fun z => fderiv ℝ f z v * g z := by
      filter_upwards [hf.ae_differentiableAt (μ := volume)] with z hz
      rw [hz.lineDeriv_eq_fderiv]
    have r : (fun z => lineDeriv ℝ g z (-v) * f z) = fun z => -(f z * fderiv ℝ (fderiv ℝ φ) z v v) := by
      funext z
      rw [((gd.differentiable one_ne_zero) z).lineDeriv_eq_fderiv, hg, fderiv_partial hφ, map_neg,
        neg_apply]
      ring
    rw [integral_congr_ae l, r, integral_neg] at key
    exact key
  obtain ⟨a1, b1, e1⟩ := one 1
  obtain ⟨a2, b2, e2⟩ := one Complex.I
  have l : ∫ z, f z * lapC φ z
      = (∫ z, f z * fderiv ℝ (fderiv ℝ φ) z 1 1) + ∫ z, f z * fderiv ℝ (fderiv ℝ φ) z Complex.I Complex.I := by
    rw [← integral_add b1 b2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [lapC]
    ring
  have r : ∫ z, dotC (gradC f z) (gradC φ z)
      = (∫ z, fderiv ℝ f z 1 * fderiv ℝ φ z 1) + ∫ z, fderiv ℝ f z Complex.I * fderiv ℝ φ z Complex.I := by
    rw [← integral_add a1 a2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [dotC, gradC, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [l, r, e1, e2]
  ring

/-- The radial solution in the chart has Laplacian `|X'|²`. -/
lemma integral_q_lapC (r : ℝ) {a : ℝ} (ha : 0 < a) {φ : ℂ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hc : HasCompactSupport φ) :
    ∫ ζ : ℂ, q r a ζ.im * lapC φ ζ = ∫ ζ : ℂ, Real.exp (-2 * ζ.im / a) * φ ζ := by
  have qc : Continuous (q r a) := continuous_iff_continuousAt.2 fun h => (hasDerivAt_q r ha h).continuousAt
  have q'c : Continuous fun h => -(a / 2) * Real.exp (-2 * h / a) + r ^ 2 / 2 / a := by fun_prop
  have ec : Continuous fun h => Real.exp (-2 * h / a) := by fun_prop
  have one : ∀ v : ℂ, Integrable (fun ζ : ℂ => q r a ζ.im * fderiv ℝ (fderiv ℝ φ) ζ v v) ∧
      ∫ ζ : ℂ, q r a ζ.im * fderiv ℝ (fderiv ℝ φ) ζ v v
        = v.im * v.im * ∫ ζ : ℂ, Real.exp (-2 * ζ.im / a) * φ ζ := by
    intro v
    refine ⟨((qc.comp Complex.continuous_im).mul (continuous_partial2 hφ v)).integrable_of_hasCompactSupport
      (compact_partial2 hc v).mul_left, ?_⟩
    have h1 := integral_im_parts (hasDerivAt_q r ha) q'c (contDiff_partial hφ v) (hc.fderiv_apply ℝ v) v
    have h2 := integral_im_parts (hasDerivAt_q' r ha) ec (hφ.of_le (by exact_mod_cast le_top)) hc v
    simp only [fderiv_partial hφ] at h1
    rw [h1]
    have e1 : (fun ζ : ℂ => (-(a / 2) * Real.exp (-2 * ζ.im / a) + r ^ 2 / 2 / a) * v.im * fderiv ℝ φ ζ v)
        = fun ζ : ℂ => v.im * ((-(a / 2) * Real.exp (-2 * ζ.im / a) + r ^ 2 / 2 / a) * fderiv ℝ φ ζ v) := by
      funext ζ; ring
    have e2 : (fun ζ : ℂ => Real.exp (-2 * ζ.im / a) * v.im * φ ζ)
        = fun ζ : ℂ => v.im * (Real.exp (-2 * ζ.im / a) * φ ζ) := by
      funext ζ; ring
    rw [e1, integral_const_mul, h2, e2, integral_const_mul]
    ring
  obtain ⟨a1, e1⟩ := one 1
  obtain ⟨a2, e2⟩ := one Complex.I
  have l : ∫ ζ : ℂ, q r a ζ.im * lapC φ ζ = (∫ ζ : ℂ, q r a ζ.im * fderiv ℝ (fderiv ℝ φ) ζ 1 1)
      + ∫ ζ : ℂ, q r a ζ.im * fderiv ℝ (fderiv ℝ φ) ζ Complex.I Complex.I := by
    rw [← integral_add a1 a2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [lapC]
    ring
  rw [l, e1, e2]
  simp

/-! ### The weak equation in the chart -/

lemma measurable_errStar (u : Z2 → ℤ) : Measurable (errStar u) :=
  ((measurable_curStar u).add (measurable_gradC _)).sub_const _

lemma dotC_conj_mul (d u v : ℂ) : dotC (conj d * u) (conj d * v) = Complex.normSq d * (conj u * v).re := by
  simp only [dotC, Complex.normSq_apply, map_mul, Complex.conj_conj, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- Integration by parts for the interpolant composed with the chart, against a test function on a half disk. -/
lemma integral_interp_mul_lapC (f : Z2 → ℝ) (a : ℝ) (y : ℂ) {ρ : ℝ} {φ : ℂ → ℝ} (hφ : IsTest (halfDisk ρ) φ) :
    ∫ ζ, interp f (X a y ζ) * lapC φ ζ = -∫ ζ, dotC (gradC (fun z => interp f (X a y z)) ζ) (gradC φ ζ) := by
  have ρ0 : ∀ ζ ∈ tsupport φ, ‖ζ‖ < ρ := fun ζ h => (hφ.support h).1
  set χ : ContDiffBump (0 : ℂ) := ⟨|ρ| + 1, |ρ| + 2, by positivity, by linarith⟩ with hχ
  set Y : ℂ → ℂ := fun ζ => χ ζ • X a y ζ with hY
  have Yd : ContDiff ℝ 1 Y := χ.contDiff.smul (contDiff_X a y)
  have Yc : HasCompactSupport Y := χ.hasCompactSupport.smul_right
  obtain ⟨M, hM⟩ := Yc.exists_bound_of_continuous Yd.continuous
  obtain ⟨K1, hK1⟩ := Yd.lipschitzWith_of_hasCompactSupport Yc one_ne_zero
  obtain ⟨K2, hK2⟩ := lipschitz_H f (latBall 0 (M + 2))
  have lip : LipschitzWith (K2 * K1) fun ζ => H f (latBall 0 (M + 2)) (Y ζ) := hK2.comp hK1
  have same : ∀ ζ ∈ tsupport φ, (fun z => H f (latBall 0 (M + 2)) (Y z)) =ᶠ[𝓝 ζ] fun z => interp f (X a y z) := by
    intro ζ hζ
    have hb : ζ ∈ ball (0 : ℂ) (|ρ| + 1) := by
      rw [mem_ball_zero_iff]
      exact (ρ0 ζ hζ).trans_le (by linarith [le_abs_self ρ])
    filter_upwards [isOpen_ball.mem_nhds hb] with z hz
    have e : Y z = X a y z := by
      simp only [hY]
      rw [χ.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
    rw [← interp_eq_H_ball f M (Y z) (hM z), e]
  have h := lipschitz_parts lip hφ.smooth hφ.compact
  have l : (fun ζ => H f (latBall 0 (M + 2)) (Y ζ) * lapC φ ζ) = fun ζ => interp f (X a y ζ) * lapC φ ζ := by
    funext ζ
    by_cases hζ : ζ ∈ tsupport φ
    · rw [(same ζ hζ).eq_of_nhds]
    · rw [lapC_eq_zero hζ, mul_zero, mul_zero]
  have r' : (fun ζ => dotC (gradC (fun z => H f (latBall 0 (M + 2)) (Y z)) ζ) (gradC φ ζ))
      = fun ζ => dotC (gradC (fun z => interp f (X a y z)) ζ) (gradC φ ζ) := by
    funext ζ
    by_cases hζ : ζ ∈ tsupport φ
    · simp only [gradC, (same ζ hζ).fderiv_eq]
    · simp [dotC, gradC_eq_zero hζ]
  rw [l, r'] at h
  exact h

/-- **The weak equation in the chart.** It uses only that the inflow is 1 near the annulus `a - ρ ≤ |z| ≤ a`. -/
lemma chart_weak (u : Z2 → ℤ) (r a ρ : ℝ) (y : ℂ) (ha : 0 < a) (hr : 0 < r) (hy : ‖y‖ = a) (hρ : ρ < a)
    (hin : ∀ z : ℂ, a - ρ ≤ ‖z‖ → ‖z‖ ≤ a → ∀ x : Z2, ‖toC x - z‖ ≤ 7 → inflow u x = 1)
    (φ : ℂ → ℝ) (hφ : IsTest (halfDisk ρ) φ) :
    ∫ ζ : ℂ, (interp (fun x => (u x : ℝ) / 4) (X a y ζ) - radial r (X a y ζ)) * lapC φ ζ
      = -∫ ζ, dotC (conj (X' a y ζ) * errStar u (X a y ζ)) (gradC φ ζ) := by
  set f : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hf
  have y0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ ha)
  have φd : ContDiff ℝ 1 φ := hφ.smooth.of_le (by exact_mod_cast le_top)
  set S : Set ℂ := halfDisk ρ with hS
  have Sopen : IsOpen S :=
    (isOpen_lt continuous_norm continuous_const).inter (isOpen_lt continuous_const Complex.continuous_im)
  have Sre : ∀ ζ ∈ S, |ζ.re| < a := fun ζ hζ => (Complex.abs_re_le_norm ζ).trans_lt (hζ.1.trans hρ)
  have gφ0 : ∀ ζ, ζ ∉ S → gradC φ ζ = 0 := fun ζ hζ => gradC_eq_zero fun h => hζ (hφ.support h)
  -- the test function in the plane
  set V : Set ℂ := {w | w / y ∈ Complex.slitPlane} with hV
  have Vopen : IsOpen V := Complex.isOpen_slitPlane.preimage (continuous_id.div_const y)
  set ψ : ℂ → ℝ := V.indicator fun w => φ (L a y w) with hψ
  set T : Set ℂ := X a y '' tsupport φ with hT
  have Tc : IsCompact T := hφ.compact.isCompact.image (continuous_X a y)
  have TV : T ⊆ V := by
    rintro w ⟨ζ, hζ, rfl⟩
    exact X_slit ha y0 (Sre ζ (hφ.support hζ))
  have TS : T ⊆ X a y '' S := image_mono hφ.support
  have ψsupp : tsupport ψ ⊆ T := by
    refine closure_minimal (fun w hw => ?_) Tc.isClosed
    have hwV : w ∈ V := mem_of_indicator_ne_zero hw
    rw [Function.mem_support, hψ, indicator_of_mem hwV] at hw
    exact ⟨L a y w, subset_closure hw, X_L ha y0 hwV⟩
  have ψ0 : ∀ w, w ∉ T → ψ w = 0 := fun w hw => image_eq_zero_of_notMem_tsupport fun h => hw (ψsupp h)
  have gψ0 : ∀ w, w ∉ T → gradC ψ w = 0 := fun w hw => gradC_eq_zero fun h => hw (ψsupp h)
  have ψc : HasCompactSupport ψ := HasCompactSupport.intro Tc ψ0
  have ψd : ContDiff ℝ 1 ψ := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : w ∈ V
    · have hl : ContDiffAt ℝ 1 (L a y) w := by
        have h1 : ContDiffAt ℂ 1 (fun w => Complex.log (w / y)) w :=
          (Complex.contDiffAt_log hw).comp w (contDiffAt_id.div_const y)
        exact (contDiffAt_const.mul h1).restrict_scalars ℝ
      refine (φd.contDiffAt.comp w hl).congr_of_eventuallyEq ?_
      filter_upwards [Vopen.mem_nhds hw] with v hv
      rw [hψ, indicator_of_mem hv]
      rfl
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Tc.isClosed.isOpen_compl.mem_nhds fun h => hw (TV h)] with v hv
      exact ψ0 v hv
  have ψX : ∀ ζ ∈ S, (fun z => ψ (X a y z)) =ᶠ[𝓝 ζ] φ := by
    intro ζ hζ
    filter_upwards [Sopen.mem_nhds hζ] with z hz
    have hz' : X a y z ∈ V := X_slit ha y0 (Sre z hz)
    rw [hψ, indicator_of_mem hz', L_X ha y0 (Sre z hz)]
  -- the weak equation in the plane
  set F : ℂ → ℂ := fun w => gradC (interp f) w - errStar u w with hF
  have Fe : ∀ w, F w = ⟨1 / 2, -1 / 2⟩ - curStar u w := fun w => by
    simp only [hF, errStar, ← hf]
    ring
  have Fm : AEStronglyMeasurable F volume :=
    ((measurable_gradC _).sub (measurable_errStar u)).aestronglyMeasurable
  have Fb : ∀ M : ℝ, ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖F z‖ ≤ B := by
    intro M
    obtain ⟨B, hB⟩ := bounded_curStar u M
    refine ⟨‖(⟨1 / 2, -1 / 2⟩ : ℂ)‖ + B, fun z hz => ?_⟩
    rw [Fe]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hB z hz))
  have plane : E F ψ = 0 := by
    refine E_eq_zero_of_local Fm Fb {z | a - ρ ≤ ‖z‖ ∧ ‖z‖ ≤ a} (fun z hz χ χd χc χs => ?_) ψ ψd ψc ?_
    · have h := InterpWeakEquation_holds u z 3 (fun x hx => hin z hz.1 hz.2 x (by linarith)) χ χd χc χs
      unfold E
      rw [integral_add (integrable_pair Fm Fb χd χc) (χd.continuous.integrable_of_hasCompactSupport χc)]
      change (∫ w, (conj (F w) * gradC χ w).re) + ∫ w, χ w = 0
      rw [show (∫ w, (conj (F w) * gradC χ w).re) = -∫ w, χ w from h, neg_add_cancel]
    · refine ψsupp.trans ?_
      rintro w ⟨ζ, hζ, rfl⟩
      have h := hφ.support hζ
      have hn : ‖X a y ζ‖ = a * Real.exp (-ζ.im / a) := by rw [norm_X, hy]
      have low := Real.add_one_le_exp (-ζ.im / a)
      have up : Real.exp (-ζ.im / a) ≤ 1 :=
        Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 h.2.le) ha.le)
      have im : ζ.im < ρ := (le_abs_self _).trans (Complex.abs_im_le_norm ζ) |>.trans_lt h.1
      have m := mul_le_mul_of_nonneg_left low ha.le
      have e : a * (-ζ.im / a + 1) = a - ζ.im := by field_simp; ring
      refine ⟨?_, ?_⟩
      · rw [hn]; linarith
      · rw [hn]; exact mul_le_of_le_one_right ha.le up
  -- the three integrals in the chart
  set J : ℂ → ℝ := fun ζ => Complex.normSq (X' a y ζ) with hJ
  have Je : ∀ ζ, J ζ = Real.exp (-2 * ζ.im / a) := fun ζ => by
    simp only [hJ]
    rw [Complex.normSq_eq_norm_sq, norm_X' ha hy, sq, ← Real.exp_add]
    congr 1; ring
  have whole : ∀ g : ℂ → ℝ, (∀ ζ, ζ ∉ S → g ζ = 0) → ∫ ζ in S, g ζ = ∫ ζ, g ζ := fun g hg =>
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have gradφ : ∀ ζ ∈ S, gradC φ ζ = conj (X' a y ζ) * gradC ψ (X a y ζ) := by
    intro ζ hζ
    have e : gradC φ ζ = gradC (fun z => ψ (X a y z)) ζ := by
      simp only [gradC, (ψX ζ hζ).fderiv_eq]
    rw [e, gradC_comp ψ (hasDerivAt_X a y ζ) ((ψd.differentiable one_ne_zero) _)]
  have cov : ∀ g : ℂ → ℝ, (∀ w, w ∉ T → g w = 0) → ∫ w, g w = ∫ ζ in S, J ζ * g (X a y ζ) := fun g hg =>
    integral_chart ha y0 Sopen.measurableSet Sre g fun w hw => hg w fun h => hw (TS h)
  have mass : ∫ w, ψ w = ∫ ζ : ℂ, Real.exp (-2 * ζ.im / a) * φ ζ := by
    rw [cov ψ ψ0, ← whole (fun ζ => Real.exp (-2 * ζ.im / a) * φ ζ)]
    · refine setIntegral_congr_fun Sopen.measurableSet fun ζ hζ => ?_
      simp only [Je, (ψX ζ hζ).eq_of_nhds]
    · intro ζ hζ
      rw [image_eq_zero_of_notMem_tsupport fun h => hζ (hφ.support h), mul_zero]
  have field : ∫ w, (conj (errStar u w) * gradC ψ w).re
      = ∫ ζ, dotC (conj (X' a y ζ) * errStar u (X a y ζ)) (gradC φ ζ) := by
    rw [cov _ fun w hw => by rw [gψ0 w hw, mul_zero, Complex.zero_re],
      ← whole (fun ζ => dotC (conj (X' a y ζ) * errStar u (X a y ζ)) (gradC φ ζ))]
    · refine setIntegral_congr_fun Sopen.measurableSet fun ζ hζ => ?_
      simp only [gradφ ζ hζ, dotC_conj_mul, hJ]
    · intro ζ hζ
      simp [dotC, gφ0 ζ hζ]
  have inter : ∫ w, (conj (gradC (interp f) w) * gradC ψ w).re
      = ∫ ζ, dotC (gradC (fun z => interp f (X a y z)) ζ) (gradC φ ζ) := by
    rw [cov _ fun w hw => by rw [gψ0 w hw, mul_zero, Complex.zero_re],
      ← whole (fun ζ => dotC (gradC (fun z => interp f (X a y z)) ζ) (gradC φ ζ))]
    · refine setIntegral_congr_ae Sopen.measurableSet ?_
      filter_upwards [ae_chart ha y0 Interpolation.ae_off_grid] with ζ hg hζ
      rw [gradC_comp (interp f) (hasDerivAt_X a y ζ) (differentiableAt_interp f _ hg.1 hg.2), gradφ ζ hζ,
        dotC_conj_mul]
    · intro ζ hζ
      simp [dotC, gφ0 ζ hζ]
  -- integration by parts for the interpolant
  have parts : ∫ ζ, interp f (X a y ζ) * lapC φ ζ
      = -∫ ζ, dotC (gradC (fun z => interp f (X a y z)) ζ) (gradC φ ζ) :=
    integral_interp_mul_lapC f a y hφ
  -- sum
  have split : ∫ w, (conj (gradC (interp f) w) * gradC ψ w).re
      = (∫ w, (conj (F w) * gradC ψ w).re) + ∫ w, (conj (errStar u w) * gradC ψ w).re := by
    have Bb : ∀ M : ℝ, ∃ B, ∀ z : ℂ, ‖z‖ ≤ M → ‖gradC (interp f) z - F z‖ ≤ B := by
      intro M
      obtain ⟨K, hK⟩ := lipschitz_H f (latBall 0 (M + 1 + 2))
      obtain ⟨B, hB⟩ := Fb M
      refine ⟨2 * K + B, fun z hz => (norm_sub_le _ _).trans (add_le_add ?_ (hB z hz))⟩
      have e : interp f =ᶠ[𝓝 z] H f (latBall 0 (M + 1 + 2)) := by
        filter_upwards [ball_mem_nhds z one_pos] with w hw
        refine interp_eq_H_ball f (M + 1) w ?_
        have h := norm_le_norm_add_norm_sub' w z
        rw [mem_ball, dist_eq_norm] at hw
        linarith
      have d : ∀ v : ℂ, ‖v‖ = 1 → |fderiv ℝ (interp f) z v| ≤ K := by
        intro v hv
        rw [e.fderiv_eq, ← Real.norm_eq_abs]
        refine ((fderiv ℝ _ z).le_opNorm v).trans ?_
        rw [hv, mul_one]
        exact norm_fderiv_le_of_lipschitz ℝ hK
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have d1 := d 1 norm_one
      have d2 := d Complex.I Complex.norm_I
      change |fderiv ℝ (interp f) z 1| + |fderiv ℝ (interp f) z Complex.I| ≤ 2 * K
      linarith
    have Bm : AEStronglyMeasurable (fun z => gradC (interp f) z - F z) volume :=
      (measurable_gradC _).aestronglyMeasurable.sub Fm
    have i1 := integrable_pair Fm Fb ψd ψc
    have i2 := integrable_pair Bm Bb ψd ψc
    have eB : ∀ z, gradC (interp f) z - F z = errStar u z := fun z => by simp only [hF]; ring
    simp only [eB] at i2
    rw [← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [← Complex.add_re, ← add_mul, ← map_add]
    congr 3
    simp only [hF]
    ring
  have plane' : (∫ w, (conj (F w) * gradC ψ w).re) + ∫ w, ψ w = 0 := by
    have h := plane
    unfold E at h
    rwa [integral_add (integrable_pair Fm Fb ψd ψc) (ψd.continuous.integrable_of_hasCompactSupport ψc)] at h
  have radialPart : ∫ ζ, radial r (X a y ζ) * lapC φ ζ = ∫ w, ψ w := by
    rw [mass, ← integral_q_lapC r ha hφ.smooth hφ.compact]
    simp only [radial_X hr ha hy]
  have compactLap : HasCompactSupport (lapC φ) :=
    HasCompactSupport.intro hφ.compact.isCompact fun z hz => lapC_eq_zero hz
  have contLap : Continuous (lapC φ) := (continuous_partial2 hφ.smooth 1).add (continuous_partial2 hφ.smooth _)
  have i1 : Integrable fun ζ => interp f (X a y ζ) * lapC φ ζ :=
    (((continuous_interp f).comp (continuous_X a y)).mul contLap).integrable_of_hasCompactSupport compactLap.mul_left
  have i2 : Integrable fun ζ => radial r (X a y ζ) * lapC φ ζ := by
    have qc : Continuous (q r a) := continuous_iff_continuousAt.2 fun h => (hasDerivAt_q r ha h).continuousAt
    have e : (fun ζ => radial r (X a y ζ) * lapC φ ζ) = fun ζ => q r a ζ.im * lapC φ ζ := by
      funext ζ; rw [radial_X hr ha hy]
    rw [e]
    exact ((qc.comp Complex.continuous_im).mul contLap).integrable_of_hasCompactSupport compactLap.mul_left
  simp only [sub_mul]
  rw [integral_sub i1 i2, parts, radialPart, ← inter, split, field]
  linarith

/-! ### The sizes of one aggregate -/

lemma sizes (G : Agg) {c : ℝ} (c0 : 0 < c) (c16 : c ≤ 1 / 16) (h : G.D ^ 6 ≤ c * G.r) :
    100 ≤ G.D ∧ G.D * 10 ^ 10 ≤ c * G.r ∧ 0 < G.r ∧ c * G.r ≤ G.r / 16 := by
  have h100 : 100 ≤ G.D := by
    unfold Agg.D
    linarith [le_max_left (0 : ℝ) (max (sSup ((fun x => zdNorm x - G.r) '' G.A)) (G.r - sInf (zdNorm '' {x | G.v x = 0})))]
  have h6 : G.D * 10 ^ 10 ≤ G.D ^ 6 := by
    have h5 : (100 : ℝ) ^ 5 ≤ G.D ^ 5 := by gcongr
    rw [pow_succ' G.D 5]
    refine mul_le_mul_of_nonneg_left (le_trans (by norm_num) h5) (by linarith)
  have hcr : G.D * 10 ^ 10 ≤ c * G.r := h6.trans h
  have r0 : 0 ≤ G.r := Real.sqrt_nonneg _
  have rpos : 0 < G.r := by
    refine lt_of_le_of_ne r0 fun e => ?_
    rw [← e, mul_zero] at hcr
    nlinarith
  refine ⟨h100, hcr, rpos, ?_⟩
  have := mul_le_mul_of_nonneg_right c16 r0
  linarith

end Chart

open Chart in
open scoped ComplexConjugate in
/-- **The equation in the chart.** -/
theorem ChartEquation_holds : ChartEquation := by
  obtain ⟨C1, c1, D1, C1pos, c1pos, h1⟩ := OuterSecond_holds
  obtain ⟨C2, c2, D2, C2pos, c2pos, h2⟩ := OuterSize_holds
  obtain ⟨C3, C3pos, h3⟩ := ErrStarBound_holds C1 C1pos
  set c : ℝ := min (min c1 c2 / 8) (1 / 16) with hc
  have cpos : 0 < c := lt_min (by have := lt_min c1pos c2pos; positivity) (by norm_num)
  have c16 : c ≤ 1 / 16 := min_le_right _ _
  have cc1 : c ≤ c1 / 8 := (min_le_left _ _).trans (by linarith [min_le_left c1 c2])
  have cc2 : c ≤ c2 / 8 := (min_le_left _ _).trans (by linarith [min_le_right c1 c2])
  refine ⟨C2 + 5 + C3, c, max D1 D2, by positivity, cpos, fun G hD hr y hy => ?_⟩
  obtain ⟨D100, Dcr, rpos, cr16⟩ := sizes G cpos c16 hr
  have r0 := rpos.le
  have c1r : c * G.r ≤ c1 / 8 * G.r := mul_le_mul_of_nonneg_right cc1 r0
  have c2r : c * G.r ≤ c2 / 8 * G.r := mul_le_mul_of_nonneg_right cc2 r0
  have c1r0 : 0 ≤ c1 * G.r := mul_nonneg c1pos.le r0
  have c2r0 : 0 ≤ c2 * G.r := mul_nonneg c2pos.le r0
  have out1 := h1 G ((le_max_left _ _).trans hD) (hr.trans (by linarith))
  have out2 := h2 G ((le_max_right _ _).trans hD) (hr.trans (by linarith))
  have ae : G.a = G.r - 2 * G.D := rfl
  have crbig : (10 : ℝ) ^ 12 ≤ c * G.r := le_trans (by nlinarith) Dcr
  have apos : 0 < G.a := by rw [ae]; linarith
  have cra : c * G.r < G.a := by rw [ae]; linarith
  have y0 : y ≠ 0 := norm_pos_iff.1 (hy ▸ apos)
  -- the sites near the annulus
  have near : ∀ w : ℂ, G.a - c * G.r ≤ ‖w‖ → ‖w‖ ≤ G.a → ∀ x : Z2, ‖toC x - w‖ ≤ 8 →
      (1 - c1) * G.r ≤ zdNorm x ∧ (1 - c2) * G.r ≤ zdNorm x ∧ zdNorm x ≤ G.a + 10 ∧ G.r / 2 ≤ ‖toC x‖ ∧
        ‖w‖ - 8 ≤ ‖toC x‖ := by
    intro w low up x hx
    have h4 := norm_le_norm_add_norm_sub' (toC x) w
    have h5 := norm_le_norm_add_norm_sub' w (toC x)
    rw [norm_sub_rev] at h5
    rw [ae] at low
    have big : G.r - 2 * (c * G.r) ≤ ‖toC x‖ := by linarith
    rw [norm_toC_zd]
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have normX : ∀ ζ : ℂ, ‖ζ‖ < c * G.r → 0 ≤ ζ.im → G.a - c * G.r ≤ ‖X G.a y ζ‖ ∧ ‖X G.a y ζ‖ ≤ G.a := by
    intro ζ hζ him
    have hn : ‖X G.a y ζ‖ = G.a * Real.exp (-ζ.im / G.a) := by rw [norm_X, hy]
    have low := Real.add_one_le_exp (-ζ.im / G.a)
    have up : Real.exp (-ζ.im / G.a) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 him) apos.le)
    have im : ζ.im < c * G.r := (le_abs_self _).trans (Complex.abs_im_le_norm ζ) |>.trans_lt hζ
    have m := mul_le_mul_of_nonneg_left low apos.le
    have e : G.a * (-ζ.im / G.a + 1) = G.a - ζ.im := by field_simp; ring
    refine ⟨?_, ?_⟩
    · rw [hn]; linarith
    · rw [hn]; exact mul_le_of_le_one_right apos.le up
  have we : ∀ t h : ℝ, G.w y t h = interp G.U (X G.a y ⟨t, h⟩) - radial G.r (X G.a y ⟨t, h⟩) := by
    intro t h
    rw [← chart_eq]
    rfl
  have half : ∀ z : ℂ, G.a - c * G.r ≤ ‖z‖ → G.r / 2 ≤ ‖z‖ := fun z h => by rw [ae] at h; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (fun ζ : ℂ => G.w y ζ.re ζ.im) = fun ζ => interp G.U (X G.a y ζ) - q G.r G.a ζ.im := by
      funext ζ
      rw [we, radial_X rpos apos hy]
    have qc : Continuous (q G.r G.a) :=
      continuous_iff_continuousAt.2 fun h => (hasDerivAt_q G.r apos h).continuousAt
    rw [e]
    exact (((continuous_interp _).comp (continuous_X _ _)).sub (qc.comp Complex.continuous_im)).continuousOn
  · intro ζ hζ him
    obtain ⟨low, up⟩ := normX ζ hζ him
    rw [we]
    refine abs_interp_sub_le _ _ _ _ fun x hx => ?_
    obtain ⟨n1, n2, n3, n4, -⟩ := near _ low up x (hx.trans (by norm_num))
    have s := (out2 x n2 n3).1
    have l := Chart.abs_radial_sub_le rpos (half _ low) n4 hx
    have d : |‖X G.a y ⟨ζ.re, ζ.im⟩‖ - G.r| ≤ G.r / 2 := by
      have := half _ low
      rw [abs_le]
      have au : G.a ≤ G.r := by rw [ae]; linarith
      exact ⟨by linarith, by linarith⟩
    have t := abs_sub_le (G.U x) (radial G.r (toC x)) (radial G.r (X G.a y ⟨ζ.re, ζ.im⟩))
    have pos : 0 ≤ C3 * G.r := mul_nonneg C3pos.le r0
    have e : (C2 + 5 + C3) * G.r = C2 * G.r + 5 * G.r + C3 * G.r := by ring
    have rbig : 8 ≤ G.r := by linarith
    change |G.U x - radial G.r (X G.a y ⟨ζ.re, ζ.im⟩)| ≤ _
    linarith
  · intro t ht
    have hn : ‖(⟨t, 0⟩ : ℂ)‖ < c * G.r := by
      have e : (⟨t, 0⟩ : ℂ) = (t : ℂ) := rfl
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact ht
    obtain ⟨low, up⟩ := normX ⟨t, 0⟩ hn le_rfl
    have onc : ‖X G.a y ⟨t, 0⟩‖ = G.a := by
      rw [norm_X, hy]
      simp
    rw [we]
    refine abs_interp_sub_le _ _ _ _ fun x hx => ?_
    obtain ⟨n1, n2, n3, n4, n5⟩ := near _ low up x (hx.trans (by norm_num))
    have h10 : G.a - 10 ≤ zdNorm x := by
      have h6 := norm_le_norm_add_norm_sub' (X G.a y ⟨t, 0⟩) (toC x)
      rw [norm_sub_rev, onc] at h6
      rw [norm_toC_zd]
      linarith
    have s := (out2 x n2 n3).2 h10
    have l := Chart.abs_radial_sub_le rpos (half _ low) n4 hx
    have d : |‖X G.a y ⟨t, 0⟩‖ - G.r| = 2 * G.D := by
      rw [onc, ae, show G.r - 2 * G.D - G.r = -(2 * G.D) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [d] at l
    have t' := abs_sub_le (G.U x) (radial G.r (toC x)) (radial G.r (X G.a y ⟨t, 0⟩))
    have D2 : 4 * (2 * G.D + 2) ≤ G.D ^ 2 := by nlinarith
    have pos : 0 ≤ (C3 + 4) * G.D ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have e : (C2 + 5 + C3) * G.D ^ 2 = C2 * G.D ^ 2 + G.D ^ 2 + (C3 + 4) * G.D ^ 2 := by ring
    change |G.U x - radial G.r (X G.a y ⟨t, 0⟩)| ≤ _
    linarith
  all_goals
    have fe : G.chartField y = fun ζ => conj (X' G.a y ζ) * errStar G.u (X G.a y ζ) := by
      funext ζ
      unfold Agg.chartField X'
      rw [chart_eq]
  · rw [fe]
    exact ((Complex.continuous_conj.measurable.comp
      ((continuous_const.mul (continuous_X _ _)).measurable)).mul
      ((measurable_errStar _).comp (continuous_X _ _).measurable)).aestronglyMeasurable
  · filter_upwards [ae_chart apos y0 Interpolation.ae_off_grid] with ζ hg hζ
    have him : 0 ≤ ζ.im := hζ.2.le
    obtain ⟨low, up⟩ := normX ζ hζ.1 him
    have b := h3 G.u (X G.a y ζ) hg.1 hg.2 fun x hx => by
      obtain ⟨n1, -, n3, -, -⟩ := near _ low up x (hx.trans (by norm_num))
      exact (out1 x n1 n3).2
    have d : ‖X' G.a y ζ‖ ≤ 1 := by
      rw [norm_X' apos hy]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 him) apos.le)
    rw [fe]
    simp only [norm_mul, Complex.norm_conj]
    have := mul_le_mul d b (norm_nonneg _) zero_le_one
    linarith
  · intro φ hφ
    have h := chart_weak G.u G.r G.a (c * G.r) y apos rpos hy cra
      (fun z low up x hx => by
        obtain ⟨n1, -, n3, -, -⟩ := near z low up x (hx.trans (by norm_num))
        exact (out1 x n1 n3).1) φ hφ
    have eU : (fun x => (G.u x : ℝ) / 4) = G.U := by
      funext x
      unfold Agg.u Agg.U
      push_cast
      rfl
    rw [eU] at h
    rw [fe]
    simp only [we, Complex.eta]
    exact h

end AlignedRotor

