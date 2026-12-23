import LaplacianGrowth.Rotor.Aligned.PlaneDefs
import LaplacianGrowth.Rotor.Aligned.Harmonic

/-!
# The energy inequality on the lattice

Test the equation `Δ f = div b + e` with `η² f` for a Lipschitz cutoff `η` and sum by parts.
-/

namespace AlignedRotor

open LaplacianGrowth Set

namespace LatticeEnergyProof

open Harmonic

/-- The cutoff: `1` within `5R/4` of `z`, `0` beyond `7R/4`, linear in between. -/
noncomputable def eta (z : ℂ) (R : ℝ) (x : Z2) : ℝ := min 1 (max 0 ((7 * R / 4 - ‖toC x - z‖) / (R / 2)))

theorem eta_nonneg (z : ℂ) (R : ℝ) (x : Z2) : 0 ≤ eta z R x := le_min zero_le_one (le_max_left _ _)

theorem eta_le_one (z : ℂ) (R : ℝ) (x : Z2) : eta z R x ≤ 1 := min_le_left _ _

theorem eta_one {z : ℂ} {R : ℝ} {x : Z2} (hR : 0 < R) (h : ‖toC x - z‖ ≤ 5 * R / 4) : eta z R x = 1 := by
  have : 1 ≤ (7 * R / 4 - ‖toC x - z‖) / (R / 2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  unfold eta
  rw [max_eq_right (zero_le_one.trans this), min_eq_left this]

theorem eta_zero {z : ℂ} {R : ℝ} {x : Z2} (hR : 0 < R) (h : 7 * R / 4 ≤ ‖toC x - z‖) : eta z R x = 0 := by
  have : (7 * R / 4 - ‖toC x - z‖) / (R / 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold eta
  rw [max_eq_left this, min_eq_right zero_le_one]

theorem norm_toC_unitStep (i : Fin 2) : ‖toC (unitStep i)‖ = 1 := by
  have h0 : toC (unitStep 0) = 1 := by
    apply Complex.ext <;> simp [toC, unitStep]
  have h1 : toC (unitStep 1) = Complex.I := by
    apply Complex.ext <;> simp [toC, unitStep]
  fin_cases i
  · simp [h0]
  · simp [h1]

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem norm_step_le (z : ℂ) (x : Z2) (i : Fin 2) :
    |‖toC (x + unitStep i) - z‖ - ‖toC x - z‖| ≤ 1 := by
  refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
  rw [toC_add]
  rw [show toC x + toC (unitStep i) - z - (toC x - z) = toC (unitStep i) by ring]
  exact norm_toC_unitStep i

theorem eta_lip {z : ℂ} {R : ℝ} (hR : 0 < R) (x : Z2) (i : Fin 2) :
    |eta z R (x + unitStep i) - eta z R x| ≤ 2 / R := by
  have key : ∀ a b : ℝ, |min 1 (max 0 a) - min 1 (max 0 b)| ≤ |a - b| := by
    intro a b
    have h1 := abs_min_sub_min_le_max 1 (max 0 a) 1 (max 0 b)
    have h2 := abs_max_sub_max_le_max 0 a 0 b
    simp only [sub_self, abs_zero] at h1 h2
    exact h1.trans (by rw [max_eq_right (abs_nonneg _)]; exact h2.trans (le_of_eq (max_eq_right (abs_nonneg _))))
  refine (key _ _).trans ?_
  rw [div_sub_div_same, abs_div, abs_of_pos (by positivity : (0 : ℝ) < R / 2)]
  rw [div_le_div_iff₀ (by positivity) hR]
  have h := norm_step_le z x i
  rw [show 7 * R / 4 - ‖toC (x + unitStep i) - z‖ - (7 * R / 4 - ‖toC x - z‖)
      = -(‖toC (x + unitStep i) - z‖ - ‖toC x - z‖) by ring, abs_neg]
  nlinarith

/-- The Laplacian is the divergence of the field of first differences. -/
theorem lap_eq_divg (f : Z2 → ℝ) (x : Z2) : lap f x = divg (diff f) x := by
  have h2 : x + step 2 = x - unitStep 0 := by
    ext j; fin_cases j <;> simp [step, unitStep, sub_eq_add_neg]
  have h3 : x + step 3 = x - unitStep 1 := by
    ext j; fin_cases j <;> simp [step, unitStep, sub_eq_add_neg]
  have h0 : step 0 = unitStep 0 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  have h1 : step 1 = unitStep 1 := by
    ext j; fin_cases j <;> simp [step, unitStep]
  simp only [lap, divg, diff, Fin.sum_univ_four, Fin.sum_univ_two, h2, h3, h0, h1, sub_add_cancel]
  ring

/-- Summation by parts for a test function of finite support. -/
theorem sum_by_parts (g F : Z2 → ℝ) (S : Finset Z2) (hg : ∀ x ∉ S, g x = 0) (i : Fin 2) :
    ∑' x, g x * (F x - F (x - unitStep i)) = -∑' x, diff g i x * F x := by
  have s1 : Summable fun x => g x * F x :=
    summable_of_zero_off S fun x hx => by rw [hg x hx, zero_mul]
  have s2 : Summable fun x => g x * F (x - unitStep i) :=
    summable_of_zero_off S fun x hx => by rw [hg x hx, zero_mul]
  have s3 : Summable fun x => g (x + unitStep i) * F x := by
    have := (Equiv.addRight (unitStep i)).summable_iff.2 s2
    refine this.congr fun x => ?_
    simp
  have e : ∑' x, g x * F (x - unitStep i) = ∑' x, g (x + unitStep i) * F x := by
    rw [← tsum_shift (fun x => g x * F (x - unitStep i)) (unitStep i)]
    simp only [add_sub_cancel_right]
  have d : ∑' x, diff g i x * F x = ∑' x, g (x + unitStep i) * F x - ∑' x, g x * F x := by
    rw [← s3.tsum_sub s1]
    exact tsum_congr fun x => by simp only [diff]; ring
  simp only [mul_sub]
  rw [s1.tsum_sub s2, e, d]
  ring

/-- The inequality on one edge. -/
theorem edge_bound {η₀ η₁ f₀ f₁ β : ℝ} :
    (η₀ ^ 2 + η₁ ^ 2) / 2 * (f₁ - f₀) ^ 2 / 2 ≤
      (η₁ ^ 2 * f₁ - η₀ ^ 2 * f₀) * ((f₁ - f₀) - β) +
        (4 * (η₁ - η₀) ^ 2 * ((f₀ + f₁) / 2) ^ 2 + (η₀ ^ 2 + η₁ ^ 2) / 2 * β ^ 2 +
          (η₁ - η₀) * (η₀ + η₁) * ((f₀ + f₁) / 2) * β) := by
  set m := (η₀ ^ 2 + η₁ ^ 2) / 2 with hm
  set s := (f₀ + f₁) / 2 with hs
  set δ := f₁ - f₀ with hδ
  set Δ := η₁ - η₀ with hΔ
  set σ := η₀ + η₁ with hσ
  have key : η₁ ^ 2 * f₁ - η₀ ^ 2 * f₀ = m * δ + Δ * σ * s := by
    simp only [hm, hs, hδ, hΔ, hσ]; ring
  have hσm : σ ^ 2 ≤ 4 * m := by
    simp only [hm, hσ]; nlinarith [sq_nonneg (η₀ - η₁)]
  have hm0 : 0 ≤ m := by positivity
  have a1 : -(Δ * σ * s * δ) ≤ m * δ ^ 2 / 4 + 4 * Δ ^ 2 * s ^ 2 := by
    have : σ ^ 2 * δ ^ 2 ≤ 4 * m * δ ^ 2 := mul_le_mul_of_nonneg_right hσm (sq_nonneg _)
    nlinarith [sq_nonneg (σ * δ / 4 + 2 * Δ * s)]
  have a2 : m * δ * β ≤ m * δ ^ 2 / 4 + m * β ^ 2 := by
    nlinarith [mul_nonneg hm0 (sq_nonneg (δ / 2 - β))]
  rw [key]
  nlinarith

/-- A lattice point within distance `2` of `z`. -/
theorem exists_near (z : ℂ) : ∃ x : Z2, ‖toC x - z‖ ≤ 2 := by
  refine ⟨![⌊z.re⌋, ⌊z.im⌋], ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h0 := Int.floor_le z.re
  have h1 := Int.lt_floor_add_one z.re
  have h2 := Int.floor_le z.im
  have h3 := Int.lt_floor_add_one z.im
  have a : |(toC ![⌊z.re⌋, ⌊z.im⌋] - z).re| ≤ 1 := by
    rw [abs_le]; simp [toC]; constructor <;> linarith
  have b : |(toC ![⌊z.re⌋, ⌊z.im⌋] - z).im| ≤ 1 := by
    rw [abs_le]; simp [toC]; constructor <;> linarith
  linarith

theorem card_latBall_le' (z : ℂ) {R : ℝ} (hR : 0 ≤ R) : ((latBall z R).card : ℝ) ≤ (2 * R + 3) ^ 2 := by
  have h1 : (latBall z R).card ≤ (Finset.Icc ![⌊z.re - R⌋, ⌊z.im - R⌋] ![⌈z.re + R⌉, ⌈z.im + R⌉]).card :=
    Finset.card_filter_le _ _
  have len : ∀ t : ℝ, (((⌈t + R⌉ + 1 - ⌊t - R⌋).toNat : ℕ) : ℝ) ≤ 2 * R + 3 := by
    intro t
    have a := Int.ceil_lt_add_one (t + R)
    have b := Int.lt_floor_add_one (t - R)
    have nn : (0 : ℤ) ≤ ⌈t + R⌉ + 1 - ⌊t - R⌋ := by
      have : ⌊t - R⌋ ≤ ⌈t + R⌉ :=
        (Int.floor_le_floor (by linarith : t - R ≤ t + R)).trans (Int.floor_le_ceil _)
      omega
    have c : (((⌈t + R⌉ + 1 - ⌊t - R⌋).toNat : ℕ) : ℝ) = ((⌈t + R⌉ + 1 - ⌊t - R⌋ : ℤ) : ℝ) := by
      have := Int.toNat_of_nonneg nn
      exact_mod_cast this
    rw [c]
    push_cast
    linarith
  rw [Pi.card_Icc, Fin.prod_univ_two] at h1
  simp only [Int.card_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
  refine (Nat.cast_le.2 h1).trans ?_
  push_cast
  rw [sq]
  exact mul_le_mul (len z.re) (len z.im) (Nat.cast_nonneg _) (by linarith)

end LatticeEnergyProof

open LatticeEnergyProof Harmonic in
theorem LatticeEnergy_holds : LatticeEnergy := by
  refine ⟨5000, by norm_num, fun K R z f e b hR heq hbd => ?_⟩
  have hR0 : 0 < R := by linarith
  have hK : 0 ≤ K := by
    obtain ⟨x, hx⟩ := exists_near z
    have := (hbd x (mem_latBall.2 (by linarith))).2 0
    exact (abs_nonneg _).trans this
  set η := eta z R with hη
  set g : Z2 → ℝ := fun x => η x ^ 2 * f x with hg
  set S := latBall z (2 * R) with hS
  -- the support of the cutoff
  have far : ∀ x, x ∉ S → η x = 0 ∧ ∀ i, η (x + unitStep i) = 0 := by
    intro x hx
    rw [hS, mem_latBall, not_le] at hx
    refine ⟨eta_zero hR0 (by linarith), fun i => eta_zero hR0 ?_⟩
    have := (abs_le.1 (norm_step_le z x i)).1
    linarith
  have gS : ∀ x ∉ S, g x = 0 := fun x hx => by simp [hg, (far x hx).1]
  have dgS : ∀ x ∉ S, ∀ i, diff g i x = 0 := fun x hx i => by
    simp [diff, hg, (far x hx).1, (far x hx).2 i]
  -- the weak form of the equation
  have weak : -∑ i, ∑ x ∈ S, diff g i x * (diff f i x - b i x) = ∑ x ∈ S, g x * e x := by
    have l : ∑ x ∈ S, g x * e x = ∑' x, g x * divg (fun i y => diff f i y - b i y) x := by
      rw [tsum_eq_sum (s := S) fun x hx => by rw [gS x hx, zero_mul]]
      refine Finset.sum_congr rfl fun x hx => ?_
      have h := (heq x hx).1
      rw [lap_eq_divg] at h
      have : divg (fun i y => diff f i y - b i y) x = divg (diff f) x - divg b x := by
        simp only [divg, Fin.sum_univ_two]; ring
      rw [this, h]
      ring
    have r : ∑' x, g x * divg (fun i y => diff f i y - b i y) x
        = ∑ i, ∑' x, g x * ((diff f i x - b i x) - (diff f i (x - unitStep i) - b i (x - unitStep i))) := by
      rw [← Summable.tsum_finsetSum fun i _ => summable_of_zero_off S fun x hx => by rw [gS x hx, zero_mul]]
      exact tsum_congr fun x => by rw [divg, Finset.mul_sum]
    rw [l, r, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_by_parts g (fun x => diff f i x - b i x) S gS i]
    rw [tsum_eq_sum (s := S) fun x hx => by rw [dgS x hx i, zero_mul]]
  -- bounds at the sites of the support
  have near : ∀ x ∈ S, ∀ i, |f x| ≤ K * R ∧ |f (x + unitStep i)| ≤ K * R ∧ |b i x| ≤ K := by
    intro x hx i
    rw [hS, mem_latBall] at hx
    have h1 := hbd x (mem_latBall.2 (by linarith))
    have h2 := hbd (x + unitStep i) (mem_latBall.2 (by
      have := (abs_le.1 (norm_step_le z x i)).2
      linarith))
    exact ⟨h1.1, h2.1, h1.2 i⟩
  set m : Fin 2 → Z2 → ℝ := fun i x => (η x ^ 2 + η (x + unitStep i) ^ 2) / 2 with hm
  have edge : ∀ x ∈ S, ∀ i, m i x * diff f i x ^ 2 / 2 ≤
      diff g i x * (diff f i x - b i x) + 21 * K ^ 2 := by
    intro x hx i
    obtain ⟨hf0, hf1, hb⟩ := near x hx i
    have h := edge_bound (η₀ := η x) (η₁ := η (x + unitStep i)) (f₀ := f x) (f₁ := f (x + unitStep i))
      (β := b i x)
    refine h.trans (add_le_add le_rfl ?_)
    set Δ := η (x + unitStep i) - η x with hΔ
    set σ := η x + η (x + unitStep i) with hσ
    set s := (f x + f (x + unitStep i)) / 2 with hs
    have hΔb : |Δ| ≤ 2 / R := eta_lip hR0 x i
    have hsb : |s| ≤ K * R := by
      have a := abs_le.1 hf0
      have c := abs_le.1 hf1
      rw [hs, abs_le]
      constructor <;> linarith [a.1, a.2, c.1, c.2]
    have hσb : |σ| ≤ 2 := by
      rw [abs_of_nonneg (add_nonneg (eta_nonneg _ _ _) (eta_nonneg _ _ _))]
      have a : η x ≤ 1 := eta_le_one _ _ _
      have c : η (x + unitStep i) ≤ 1 := eta_le_one _ _ _
      linarith
    have hΔs : |Δ| * |s| ≤ 2 * K := by
      refine (mul_le_mul hΔb hsb (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      field_simp
    have t1 : 4 * Δ ^ 2 * s ^ 2 ≤ 16 * K ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hΔs 2
      rw [mul_pow, sq_abs, sq_abs] at this
      linarith
    have t2 : (η x ^ 2 + η (x + unitStep i) ^ 2) / 2 * b i x ^ 2 ≤ K ^ 2 := by
      have a : η x ^ 2 ≤ 1 := pow_le_one₀ (eta_nonneg _ _ _) (eta_le_one _ _ _)
      have c : η (x + unitStep i) ^ 2 ≤ 1 := pow_le_one₀ (eta_nonneg _ _ _) (eta_le_one _ _ _)
      have d : b i x ^ 2 ≤ K ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      calc _ ≤ 1 * K ^ 2 := mul_le_mul (by linarith) d (sq_nonneg _) zero_le_one
        _ = K ^ 2 := one_mul _
    have t3 : Δ * σ * s * b i x ≤ 4 * K ^ 2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul]
      have : |Δ| * |σ| * |s| = (|Δ| * |s|) * |σ| := by ring
      rw [this]
      calc |Δ| * |s| * |σ| * |b i x| ≤ 2 * K * 2 * K := by
            gcongr
        _ = 4 * K ^ 2 := by ring
    linarith
  have site : ∀ x ∈ S, -(g x * e x) ≤ K ^ 2 := by
    intro x hx
    have he := (heq x hx).2
    have hf := (near x hx 0).1
    have hη2 : η x ^ 2 ≤ 1 := pow_le_one₀ (eta_nonneg _ _ _) (eta_le_one _ _ _)
    refine (neg_le_abs _).trans ?_
    rw [hg]
    simp only []
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (η x))]
    calc η x ^ 2 * |f x| * |e x| ≤ 1 * (K * R) * (K / R) := by
          gcongr
      _ = K ^ 2 := by field_simp
  have total : ∑ i, ∑ x ∈ S, m i x * diff f i x ^ 2 / 2 ≤ 43 * K ^ 2 * S.card := by
    have h1 : ∑ i, ∑ x ∈ S, m i x * diff f i x ^ 2 / 2 ≤
        ∑ i, ∑ x ∈ S, (diff g i x * (diff f i x - b i x) + 21 * K ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => edge x hx i
    have h2 : ∑ i : Fin 2, ∑ x ∈ S, (diff g i x * (diff f i x - b i x) + 21 * K ^ 2)
        = (∑ x ∈ S, -(g x * e x)) + 42 * K ^ 2 * S.card := by
      rw [Finset.sum_neg_distrib, ← weak, neg_neg]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
    have h3 : ∑ x ∈ S, -(g x * e x) ≤ K ^ 2 * S.card := by
      refine (Finset.sum_le_sum site).trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have sub : latBall z R ⊆ S := latBall_mono z (by linarith)
  have lower : ∑ x ∈ latBall z R, ∑ i, diff f i x ^ 2 / 2 ≤ ∑ i, ∑ x ∈ S, m i x * diff f i x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (Finset.sum_le_sum fun x hx => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg sub fun x _ _ => by
        have : 0 ≤ m i x := by simp only [hm]; positivity
        positivity)
    rw [mem_latBall] at hx
    have a : η x = 1 := eta_one hR0 (by linarith)
    have c : η (x + unitStep i) = 1 := eta_one hR0 (by
      have := (abs_le.1 (norm_step_le z x i)).2
      linarith)
    have : m i x = 1 := by simp only [hm, a, c]; norm_num
    rw [this, one_mul]
  have card : (S.card : ℝ) ≤ 25 * R ^ 2 := by
    refine (card_latBall_le' z (by linarith : (0 : ℝ) ≤ 2 * R)).trans ?_
    nlinarith
  have half : ∑ x ∈ latBall z R, ∑ i, diff f i x ^ 2 / 2
      = (∑ x ∈ latBall z R, ∑ i, diff f i x ^ 2) / 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => (Finset.sum_div _ _ _).symm
  have := mul_le_mul_of_nonneg_left card (show (0 : ℝ) ≤ 43 * K ^ 2 by positivity)
  nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg R)]

end AlignedRotor

