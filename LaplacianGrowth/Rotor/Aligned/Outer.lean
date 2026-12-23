/-
The annulus outside the inner circle. Every site there has fired, so the equation holds, and the quadratic bound from a
nearby site without departures gives the second differences and the size of `U - P` near the circle. Further in, `U` is
compared with the potential kernel and the lattice maximum principle.
-/
import LaplacianGrowth.Rotor.Aligned.SlopeDefs
import LaplacianGrowth.Rotor.Aligned.Process
import LaplacianGrowth.Rotor.Aligned.Comparison
import LaplacianGrowth.Rotor.Aligned.Deviation
import LaplacianGrowth.Rotor.Aligned.Growth
import LaplacianGrowth.Rotor.Aligned.Harmonic
import LaplacianGrowth.Rotor.Aligned.KernelValue
import LaplacianGrowth.Potential.FiniteMaximum

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

namespace Outer

open Harmonic

/-! ### The quarter square -/

/-- `|w - x|²/4`. -/
noncomputable def quarter (x w : Z2) : ℝ := ‖toC w - toC x‖ ^ 2 / 4

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem lap_quarter_sq (x w : Z2) : lap (quarter x) w = 1 := by
  simp only [lap, Fin.sum_univ_four, quarter, toC_add, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.sub_im, Complex.add_re, Complex.add_im]
  simp [toC, step]
  ring

theorem abs_second_quarter (x w : Z2) (d e : Fin 4) : |sdiff d (sdiff e (quarter x)) w| ≤ 1 / 2 := by
  have h : sdiff d (sdiff e (quarter x)) w = ((toC (step d)).re * (toC (step e)).re +
      (toC (step d)).im * (toC (step e)).im) / 2 := by
    simp only [sdiff, quarter, toC_add, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im]
    ring
  rw [h]
  fin_cases d <;> fin_cases e <;> simp [toC, step] <;> norm_num

theorem lap_sub (f g : Z2 → ℝ) (w : Z2) : lap (fun y => f y - g y) w = lap f w - lap g w := by
  simp only [lap, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

theorem sdiff_second_add (f g : Z2 → ℝ) (d e : Fin 4) (w : Z2) :
    sdiff d (sdiff e fun y => f y + g y) w = sdiff d (sdiff e f) w + sdiff d (sdiff e g) w := by
  simp only [sdiff]; ring

/-! ### The aggregate in the annulus -/

/-- A site closer to the origin than `r - D + 100` has fired. -/
theorem fired (G : Agg) {w : Z2} (hw : zdNorm w ≤ G.r - G.D + 99) : 0 < G.v w := by
  refine Nat.pos_of_ne_zero fun h => ?_
  have := (deviationBasic_holds G).2.1 w h
  linarith

theorem inflow_eq (G : Agg) {w : Z2} (hw : zdNorm w ≤ G.r - G.D + 99) :
    inflow G.u w = 1 - if w = 0 then (G.n : ℤ) else 0 := by
  have h := AggregateInflow_holds G.n G.A G.v G.isAgg w
  have hA : w ∈ G.A := (deviationBasic_holds G).2.2.1 w (fired G hw)
  rw [Set.indicator_of_mem hA] at h
  exact h

theorem cast_u (G : Agg) (w : Z2) : (G.u w : ℝ) / 4 = G.U w := by
  simp [Agg.u, Agg.U]

theorem D_ge (G : Agg) : 100 ≤ G.D := le_add_of_nonneg_right (le_max_left _ _)

/-- What the two conditions of `ForLarge` give. -/
structure Large (n₀ : ℕ) (G : Agg) : Prop where
  D_ge : 200 ≤ G.D
  D_le : 1000 * G.D ≤ G.r
  sq_le : G.D ^ 2 ≤ G.r
  n_ge : n₀ ≤ G.n

theorem large_of (n₀ : ℕ) (G : Agg) (h1 : max 200 (n₀ : ℝ) ≤ G.D) (h2 : G.D ^ 6 ≤ 1 / 100 * G.r) : Large n₀ G := by
  have h200 : 200 ≤ G.D := (le_max_left _ _).trans h1
  have hD1 : 1 ≤ G.D := by linarith
  have h6 : G.D ≤ G.D ^ 6 := le_self_pow₀ hD1 (by norm_num)
  have h26 : G.D ^ 2 ≤ G.D ^ 6 := pow_le_pow_right₀ hD1 (by norm_num)
  have hr0 : 0 ≤ G.r := Real.sqrt_nonneg _
  have h2D : 200 * G.D ≤ G.D ^ 2 := by nlinarith
  refine ⟨h200, by linarith, by linarith, ?_⟩
  have hn : (G.n : ℝ) = Real.pi * G.r ^ 2 := by
    rw [Agg.r, Real.sq_sqrt (by positivity)]
    field_simp
  have hr1 : 1 ≤ G.r := by linarith
  have hrn : G.r ≤ (G.n : ℝ) := by
    rw [hn]
    have h3 : G.r ≤ G.r ^ 2 := le_self_pow₀ hr1 (by norm_num)
    have h4 : G.r ^ 2 ≤ Real.pi * G.r ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) (by linarith [Real.pi_gt_three])
    linarith
  have : (n₀ : ℝ) ≤ G.n := by
    have := (le_max_right _ _).trans h1
    linarith
  exact_mod_cast this

/-- Within a fifth of the depth `δ = r - |x|` of a site of the annulus, all sites have fired and `U ≤ 4 C δ²`. -/
theorem U_le {Cq : ℝ} {n₀ : ℕ} (hCq : 0 ≤ Cq)
    (hq : ∀ n : ℕ, n₀ ≤ n → ∀ (A : Set Z2) (v : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x y : Z2, v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (v x : ℝ) / 4 ≤ Cq * zdNorm (x - y) ^ 2)
    {G : Agg} (hG : Large n₀ G) {x w : Z2} (h1 : 2 * G.D - 10 ≤ G.r - zdNorm x) (h2 : G.r - zdNorm x ≤ G.r / 100)
    (hw : ‖toC w - toC x‖ ≤ (G.r - zdNorm x) / 5) :
    zdNorm w ≤ G.r - G.D + 99 ∧ G.U w ≤ 4 * Cq * (G.r - zdNorm x) ^ 2 := by
  set δ := G.r - zdNorm x with hδ
  have hD := hG.D_ge
  have hr := hG.D_le
  have hx : ‖toC x‖ = G.r - δ := by rw [← zdNorm_eq_norm, hδ]; ring
  have hwn : zdNorm w ≤ G.r - 4 / 5 * δ := by
    rw [zdNorm_eq_norm]
    have := norm_le_norm_add_norm_sub' (toC w) (toC x)
    linarith
  have hwD : zdNorm w ≤ G.r - G.D + 99 := by linarith
  refine ⟨hwD, ?_⟩
  -- a site without departures, radially outwards
  have hx0 : 0 < ‖toC x‖ := by rw [hx]; linarith
  set ρ : ℝ := G.r + G.D with hρ
  set z : ℂ := ((ρ / ‖toC x‖ : ℝ) : ℂ) * toC x with hz
  have hzn : ‖z‖ = ρ := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith : 0 ≤ ρ) hx0.le), div_mul_cancel₀ _ hx0.ne']
  have hzx : ‖z - toC x‖ = ρ - ‖toC x‖ := by
    have e : z - toC x = ((ρ / ‖toC x‖ - 1 : ℝ) : ℂ) * toC x := by
      rw [hz]; push_cast; ring
    have h0 : 0 ≤ ρ / ‖toC x‖ - 1 := by
      rw [sub_nonneg, one_le_div hx0]; linarith
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, sub_mul, one_mul, div_mul_cancel₀ _ hx0.ne']
  set y : Z2 := ![⌊z.re⌋, ⌊z.im⌋] with hy
  have hyz : ‖toC y - z‖ ≤ 2 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have a : |(toC y - z).re| ≤ 1 := by
      have h3 := Int.floor_le z.re
      have h4 := Int.lt_floor_add_one z.re
      simp only [toC, hy, Matrix.cons_val_zero, Complex.sub_re]
      rw [abs_le]; constructor <;> linarith
    have b : |(toC y - z).im| ≤ 1 := by
      have h3 := Int.floor_le z.im
      have h4 := Int.lt_floor_add_one z.im
      simp only [toC, hy, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.sub_im]
      rw [abs_le]; constructor <;> linarith
    linarith
  have hyn : ρ - 2 ≤ zdNorm y := by
    rw [zdNorm_eq_norm]
    have := norm_le_norm_add_norm_sub (toC y) z
    linarith
  have hyv : G.v y = 0 := by
    by_contra h
    have h3 := (deviationBasic_holds G).1 y ((deviationBasic_holds G).2.2.1 y (Nat.pos_of_ne_zero h))
    linarith
  have hwy : zdNorm (w - y) ≤ 2 * δ := by
    rw [zdNorm_eq_norm, toC_sub']
    have h3 := norm_sub_le_norm_sub_add_norm_sub (toC w) (toC x) (toC y)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (toC x) z (toC y)
    rw [norm_sub_rev (toC x) z, norm_sub_rev z (toC y), hzx] at h4
    linarith
  have hfar : 3 * zdNorm (w - y) + 10 < zdNorm y := by linarith
  have h := hq G.n hG.n_ge G.A G.v G.isAgg w y hyv hfar
  have h0 : 0 ≤ zdNorm (w - y) := by rw [zdNorm_eq_norm]; exact norm_nonneg _
  calc G.U w ≤ Cq * zdNorm (w - y) ^ 2 := h
    _ ≤ Cq * (2 * δ) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hwy 2) hCq
    _ = 4 * Cq * δ ^ 2 := by ring

/-- `0 ≤ P ≤ 2 δ²` at depth `δ ≤ r/2`. -/
theorem radial_bounds {r : ℝ} (hr : 0 < r) {z : ℂ} (h0 : 0 ≤ r - ‖z‖) (h1 : r - ‖z‖ ≤ r / 2) :
    0 ≤ radial r z ∧ radial r z ≤ 2 * (r - ‖z‖) ^ 2 := by
  set t : ℝ := (r - ‖z‖) / r with ht
  have hz : ‖z‖ = r * (1 - t) := by rw [ht]; field_simp; ring
  have hδ : r - ‖z‖ = r * t := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := div_nonneg h0 hr.le
  have ht1 : t ≤ 1 / 2 := by rw [ht, div_le_iff₀ hr]; linarith
  have h1t : 0 < 1 - t := by linarith
  have e : r / ‖z‖ = (1 - t)⁻¹ := by
    rw [hz]; field_simp
  have hlo : t ≤ Real.log (r / ‖z‖) := by
    have h := Real.one_sub_inv_le_log_of_pos (inv_pos.2 h1t)
    rw [inv_inv, sub_sub_cancel] at h
    rwa [e]
  have hhi : Real.log (r / ‖z‖) ≤ t + 2 * t ^ 2 := by
    rw [e]
    refine (Real.log_le_sub_one_of_pos (inv_pos.2 h1t)).trans ?_
    rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ h1t]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 - 2 * t by linarith)]
  have hr2 : 0 ≤ r ^ 2 / 2 := by positivity
  have a := mul_le_mul_of_nonneg_left hlo hr2
  have b := mul_le_mul_of_nonneg_left hhi hr2
  unfold radial
  rw [hδ]
  rw [hz] at a b ⊢
  constructor
  · nlinarith [sq_nonneg (r * t)]
  · nlinarith [sq_nonneg (r * t)]

/-! ### The maximum principle -/

theorem exists_step_of_adj {x y : Z2} (h : (zd 2).Adj x y) : ∃ d : Fin 4, y = x + step d := by
  rw [zd_adj_iff, Fin.sum_univ_two] at h
  have h4 : (y 0 - x 0 = 1 ∧ y 1 - x 1 = 0) ∨ (y 0 - x 0 = 0 ∧ y 1 - x 1 = 1) ∨
      (y 0 - x 0 = -1 ∧ y 1 - x 1 = 0) ∨ (y 0 - x 0 = 0 ∧ y 1 - x 1 = -1) := by
    rcases abs_cases (x 0 - y 0) with a | a <;> rcases abs_cases (x 1 - y 1) with b | b <;> omega
  have key : ∀ d : Fin 4, y 0 - x 0 = step d 0 → y 1 - x 1 = step d 1 → y = x + step d := fun d a b => by
    funext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply] <;> omega
  rcases h4 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨0, key 0 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨1, key 1 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨2, key 2 (by simpa [step] using a) (by simpa [step] using b)⟩
  · exact ⟨3, key 3 (by simpa [step] using a) (by simpa [step] using b)⟩

/-- A harmonic function on a finite set is bounded by its values outside next to the set. -/
theorem abs_le_of_harmonic (Ω : Finset Z2) (f : Z2 → ℝ) (M : ℝ) (h0 : ∀ w ∈ Ω, lap f w = 0)
    (hb : ∀ w ∈ Ω, ∀ d, w + step d ∉ Ω → |f (w + step d)| ≤ M) : ∀ w ∈ Ω, |f w| ≤ M := by
  intro w hw
  have hne : (Ω : Set Z2) ≠ Set.univ := fun h => by
    have : Infinite Z2 := zd_infinite 2 (by norm_num)
    exact Set.infinite_univ (h ▸ Ω.finite_toSet)
  have one : ∀ g : Z2 → ℝ, (∀ w ∈ Ω, lap g w = 0) →
      (∀ w ∈ Ω, ∀ d, w + step d ∉ Ω → g (w + step d) ≤ M) → g w ≤ M := by
    intro g g0 gb
    obtain ⟨y, hy, hle⟩ := (zd 2).exists_mem_outerBoundary_le (zd_isSimple 2) (zd_isSymmetric 2)
      (zd_isStronglyConnected 2) (Ω : Set Z2) Ω.finite_toSet ⟨w, hw⟩ hne g
      (fun x hx => by rw [← LapEq_holds, g0 x hx]) w hw
    obtain ⟨hyn, x, hx, hadj⟩ := hy
    obtain ⟨d, rfl⟩ := exists_step_of_adj hadj
    exact hle.trans (gb x hx d hyn)
  rw [abs_le]
  constructor
  · have := one (fun y => -f y) (fun x hx => by
      have : lap (fun y => -f y) x = -lap f x := by
        simp only [lap, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [this, h0 x hx, neg_zero]) (fun x hx d hd => (neg_le_abs _).trans (hb x hx d hd))
    linarith
  · exact one f h0 fun x hx d hd => (le_abs_self _).trans (hb x hx d hd)

/-! ### The convolution of the divergence with the kernel -/

/-- `K₀ * div (b 1_S)`, after summation by parts. -/
noncomputable def conv (S : Finset Z2) (b : Fin 2 → Z2 → ℝ) (w : Z2) : ℝ :=
  ∑ i, ∑ y ∈ S, b i y * (potentialKernel 2 (w - y) - potentialKernel 2 (w - y - unitStep i))

theorem lap_kernel_translate (y w : Z2) :
    lap (fun x => potentialKernel 2 (x - y)) w = if w = y then 1 else 0 := by
  have h := lap_kernel_sub w y
  unfold lap
  simp only [add_sub_right_comm w]
  exact h

theorem lap_conv (S : Finset Z2) (b : Fin 2 → Z2 → ℝ) (w : Z2) (hw : w ∈ S) (hw' : ∀ i, w - unitStep i ∈ S) :
    lap (conv S b) w = divg b w := by
  have h1 : lap (conv S b) w = ∑ i, ∑ y ∈ S, b i y * (lap (fun x => potentialKernel 2 (x - y)) w -
      lap (fun x => potentialKernel 2 (x - (y + unitStep i))) w) := by
    simp only [lap, conv, ← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by simp only [sub_sub]; ring
  rw [h1]
  unfold divg
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ y : Z2, (w = y + unitStep i) = (w - unitStep i = y) := fun y => by
    rw [sub_eq_iff_eq_add]
  simp only [lap_kernel_translate, e, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, if_pos hw, if_pos (hw' i)]

theorem abs_conv_le {C1 : ℝ} (hC1 : 0 ≤ C1)
    (hk : ∀ (i : Fin 2) (x : Z2), |potentialKernel 2 (x + unitStep i) - potentialKernel 2 x| ≤ C1 / (1 + zdNorm x))
    (S : Finset Z2) (b : Fin 2 → Z2 → ℝ) (hb : ∀ i y, |b i y| ≤ 1) (w : Z2) (N : ℕ)
    (hN : ∀ i, ∀ y ∈ S, w - y - unitStep i ∈ square 0 N) : |conv S b w| ≤ 2 * C1 * (1 + 8 * N) := by
  have hrow : ∀ i, |∑ y ∈ S, b i y * (potentialKernel 2 (w - y) - potentialKernel 2 (w - y - unitStep i))| ≤
      C1 * (1 + 8 * N) := by
    intro i
    have hterm : ∀ y ∈ S, |b i y * (potentialKernel 2 (w - y) - potentialKernel 2 (w - y - unitStep i))| ≤
        C1 * (1 + zdNorm (w - y - unitStep i))⁻¹ := by
      intro y _
      have h := hk i (w - y - unitStep i)
      rw [sub_add_cancel, div_eq_mul_inv] at h
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hb i y)).trans h
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC1
    have hinj : Set.InjOn (fun y => w - y - unitStep i) S := fun p _ q _ h =>
      sub_right_injective (sub_left_injective h)
    rw [← Finset.sum_image (f := fun u => (1 + zdNorm u)⁻¹) hinj]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 (hN i)) fun u _ _ => ?_).trans
      (sum_inv_square_le N)
    rw [zdNorm_eq_norm]
    positivity
  unfold conv
  rw [Fin.sum_univ_two]
  refine (abs_add_le _ _).trans ((add_le_add (hrow 0) (hrow 1)).trans (le_of_eq (by ring)))

end Outer

open Outer Harmonic

theorem OuterSecond_holds : OuterSecond := by
  obtain ⟨Cq0, n₀, hq0⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  set Cq := max Cq0 0 with hCqdef
  have hCq : 0 ≤ Cq := le_max_right _ _
  have hq : ∀ n : ℕ, n₀ ≤ n → ∀ (A : Set Z2) (v : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x y : Z2, v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (v x : ℝ) / 4 ≤ Cq * zdNorm (x - y) ^ 2 :=
    fun n hn A v h x y h1 h2 => (hq0 n hn A v h x y h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨Cs, hCs, hsec⟩ := secondDifferences_holds 1 one_pos
  refine ⟨Cs * (1 + 100 * (4 * Cq + 1)) + 1, 1 / 100, max 200 (n₀ : ℝ), by positivity, by norm_num,
    fun G h1 h2 x hx1 hx2 => ?_⟩
  have hG := large_of n₀ G h1 h2
  have hD := hG.D_ge
  have hr := hG.D_le
  set δ := G.r - zdNorm x with hδ
  have hδ1 : 2 * G.D - 10 ≤ δ := by
    unfold Agg.a at hx2; linarith
  have hδ2 : δ ≤ G.r / 100 := by linarith
  have hU := fun w hw => U_le hCq hq hG (x := x) (w := w) (hδ ▸ hδ1) (hδ ▸ hδ2) (hδ ▸ hw)
  have hx0 : ∀ w : Z2, ‖toC w - toC x‖ ≤ δ / 5 → w ≠ 0 := by
    rintro w hw rfl
    have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, zero_sub, norm_neg, ← zdNorm_eq_norm] at hw
    linarith
  have hin : ∀ w : Z2, ‖toC w - toC x‖ ≤ δ / 5 → inflow G.u w = 1 := fun w hw => by
    rw [inflow_eq G (hU w hw).1, if_neg (hx0 w hw), sub_zero]
  have hxx : ‖toC x - toC x‖ ≤ δ / 5 := by
    rw [sub_self, norm_zero]; linarith
  refine ⟨hin x hxx, fun d e => ?_⟩
  set f : Z2 → ℝ := fun w => (G.u w : ℝ) / 4 - quarter x w with hf
  set R : ℝ := δ / 10 with hR
  have hR20 : 20 ≤ R := by rw [hR]; linarith
  have hball : ∀ w ∈ latBall (toC x) (2 * R), ‖toC w - toC x‖ ≤ δ / 5 := fun w hw => by
    have := mem_latBall.1 hw
    rw [hR] at this; linarith
  have h := hsec R x f (errField G.u) hR20 (fun w hw => ⟨by
    have h3 := (StackField_holds G.u).2.2 w
    rw [hin w (hball w hw)] at h3
    rw [hf, lap_sub, h3, lap_quarter_sq]
    push_cast; ring, fun i => (StackField_holds G.u).2.1 i w⟩) 0 d e
  have hfb : ∀ w ∈ latBall (toC x) (2 * R), |f w - 0| ≤ (4 * Cq + 1) * δ ^ 2 := fun w hw => by
    have hw' := hball w hw
    have h3 := (hU w hw').2
    have h4 : 0 ≤ G.U w := by unfold Agg.U; positivity
    have h5 : quarter x w ≤ δ ^ 2 := by
      unfold quarter
      have := pow_le_pow_left₀ (norm_nonneg _) hw' 2
      nlinarith [sq_nonneg δ]
    have h6 : 0 ≤ quarter x w := by unfold quarter; positivity
    rw [sub_zero, hf]
    simp only [cast_u]
    rw [abs_le]
    have h7 := mul_nonneg hCq (sq_nonneg δ)
    constructor <;> nlinarith [sq_nonneg δ]
  have hmean : latMean (fun w => |f w - 0|) (toC x) (2 * R) ≤ (4 * Cq + 1) * δ ^ 2 := by
    have h0 : (0 : ℝ) ≤ (4 * Cq + 1) * δ ^ 2 := by positivity
    have hs := Finset.sum_le_sum hfb
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    exact div_le_of_le_mul₀ (Nat.cast_nonneg _) h0 (hs.trans_eq (mul_comm _ _))
  have hratio : latMean (fun w => |f w - 0|) (toC x) (2 * R) / R ^ 2 ≤ 100 * (4 * Cq + 1) := by
    rw [div_le_iff₀ (by positivity)]
    refine hmean.trans (le_of_eq ?_)
    rw [hR]; ring
  have h' : |sdiff d (sdiff e f) x| ≤ Cs * (1 + 100 * (4 * Cq + 1)) :=
    h.trans (mul_le_mul_of_nonneg_left (by linarith) hCs.le)
  have hsplit : (fun y => (G.u y : ℝ) / 4) = fun y => f y + quarter x y := by
    funext y; simp only [hf]; ring
  rw [hsplit, sdiff_second_add]
  refine (abs_add_le _ _).trans (add_le_add h' ((abs_second_quarter x x d e).trans (by norm_num)))

theorem OuterSize_holds : OuterSize := by
  obtain ⟨Cq0, n₀, hq0⟩ := quadraticGrowth_holds alignedStack_isRotorStack_holds
  set Cq := max Cq0 0 with hCqdef
  have hCq : 0 ≤ Cq := le_max_right _ _
  have hq : ∀ n : ℕ, n₀ ≤ n → ∀ (A : Set Z2) (v : Z2 → ℕ), IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
      ∀ x y : Z2, v y = 0 → 3 * zdNorm (x - y) + 10 < zdNorm y → (v x : ℝ) / 4 ≤ Cq * zdNorm (x - y) ^ 2 :=
    fun n hn A v h x y h1 h2 => (hq0 n hn A v h x y h1 h2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  obtain ⟨κ, C0', hk0⟩ := kernelAsymptotics_holds
  set C0 := max C0' 0 with hC0def
  have hC0 : 0 ≤ C0 := le_max_right _ _
  obtain ⟨C1', hk1⟩ := kernelDifferences_holds 1 le_rfl
  set C1 := max C1' 0 with hC1def
  have hC1 : 0 ≤ C1 := le_max_right _ _
  have hdiff : ∀ (i : Fin 2) (x : Z2),
      |potentialKernel 2 (x + unitStep i) - potentialKernel 2 x| ≤ C1 / (1 + zdNorm x) := by
    intro i x
    have hu : zdNorm (unitStep i) = 1 := by
      rw [zdNorm, unitStep]
      fin_cases i <;> simp
    have h := hk1 [unitStep i] rfl (fun e he => by rwa [List.mem_singleton.1 he]) x
    rw [pow_one] at h
    refine h.trans (div_le_div_of_nonneg_right (le_max_left _ _) ?_)
    rw [zdNorm_eq_norm]; positivity
  have hπ := Real.pi_pos
  set Cn : ℝ := 36 * Cq + 18 with hCn
  set Cf : ℝ := Cn + 8 * Real.pi * C0 + 100 * C1 * 2 with hCf
  have hCn0 : 0 ≤ Cn := by positivity
  have hCf0 : 0 ≤ 8 * Real.pi * C0 := by positivity
  refine ⟨Cn + Cf, 1 / 100, max 200 (n₀ : ℝ), by positivity, by norm_num, fun G h1 h2 x hx1 hx2 => ?_⟩
  have hG := large_of n₀ G h1 h2
  have hD := hG.D_ge
  have hr := hG.D_le
  have hsq := hG.sq_le
  have hr0 : 0 < G.r := by linarith
  have hr1 : 1 ≤ G.r := by linarith
  have ha : G.a = G.r - 2 * G.D := rfl
  have hUP : ∀ w : Z2, G.U w - radial G.r (toC w) = (G.u w : ℝ) / 4 - radial G.r (toC w) := fun w => by rw [cast_u]
  -- near the circle
  have near : ∀ w : Z2, G.a - 10 ≤ zdNorm w → zdNorm w ≤ G.a + 10 →
      |G.U w - radial G.r (toC w)| ≤ Cn * G.D ^ 2 := by
    intro w w1 w2
    set δ := G.r - zdNorm w with hδ
    have hδ1 : 2 * G.D - 10 ≤ δ := by linarith
    have hδ2 : δ ≤ 3 * G.D := by linarith
    have hδ0 : 0 ≤ δ := by linarith
    have hww : ‖toC w - toC w‖ ≤ δ / 5 := by
      rw [sub_self, norm_zero]; linarith
    have hU := (U_le hCq hq hG (x := w) (w := w) (hδ ▸ hδ1) (hδ ▸ (by linarith : δ ≤ G.r / 100)) (hδ ▸ hww)).2
    rw [← hδ] at hU
    have hU0 : 0 ≤ G.U w := by unfold Agg.U; positivity
    have hP := radial_bounds hr0 (z := toC w) (by rw [← zdNorm_eq_norm]; linarith)
      (by rw [← zdNorm_eq_norm]; linarith)
    rw [← zdNorm_eq_norm, ← hδ] at hP
    have hδ9 : δ ^ 2 ≤ 9 * G.D ^ 2 := by
      have := pow_le_pow_left₀ hδ0 hδ2 2
      nlinarith
    have h3 : G.U w ≤ 36 * Cq * G.D ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδ9 (show 0 ≤ 4 * Cq by positivity)
      linarith
    have h4 : 0 ≤ 36 * Cq * G.D ^ 2 := by positivity
    rw [abs_le, hCn]
    constructor <;> nlinarith [sq_nonneg G.D, hP.1, hP.2]
  have hnear_r : ∀ w : Z2, G.a - 10 ≤ zdNorm w → zdNorm w ≤ G.a + 10 →
      |G.U w - radial G.r (toC w)| ≤ Cn * G.r := fun w w1 w2 =>
    (near w w1 w2).trans (mul_le_mul_of_nonneg_left hsq hCn0)
  refine ⟨?_, fun h => (near x h hx2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
    (sq_nonneg _))⟩
  by_cases hxn : G.a - 10 ≤ zdNorm x
  · exact (hnear_r x hxn hx2).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hr0.le)
  -- further in
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCn0) hr0.le)
  set Cc : ℝ := G.n * κ - G.r ^ 2 / 4 + G.r ^ 2 / 2 * Real.log G.r with hCc
  set φ : Z2 → ℝ := fun w => quarter 0 w - G.n * potentialKernel 2 w + Cc with hφ
  have h00 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
  have hn : (G.n : ℝ) = Real.pi * G.r ^ 2 := by
    rw [Agg.r, Real.sq_sqrt (by positivity)]
    field_simp
  have hφP : ∀ w : Z2, G.r / 2 ≤ zdNorm w → |φ w - radial G.r (toC w)| ≤ 4 * Real.pi * C0 := by
    intro w hw
    have hw0 : 0 < zdNorm w := lt_of_lt_of_le (by linarith) hw
    have hwne : w ≠ 0 := by
      rintro rfl
      rw [zdNorm_eq_norm, h00, norm_zero] at hw0
      exact lt_irrefl _ hw0
    have e : φ w - radial G.r (toC w) =
        -(G.n * (potentialKernel 2 w - (1 / (2 * Real.pi) * Real.log (zdNorm w) + κ))) := by
      simp only [hφ, hCc, quarter, h00, sub_zero, radial, ← zdNorm_eq_norm]
      rw [Real.log_div hr0.ne' hw0.ne', hn]
      field_simp
      ring
    rw [e, abs_neg, abs_mul, Nat.abs_cast]
    have h3 : |potentialKernel 2 w - (1 / (2 * Real.pi) * Real.log (zdNorm w) + κ)| ≤ C0 / (G.r / 2) ^ 2 :=
      (hk0 w hwne).trans ((div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hC0 (by positivity) (pow_le_pow_left₀ (by positivity) hw 2)))
    refine (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [hn]; field_simp; ring
  set Ω : Finset Z2 := latBall 0 G.a with hΩ
  set S : Finset Z2 := latBall 0 (G.a + 2) with hS
  have hmemΩ : ∀ w, w ∈ Ω ↔ zdNorm w ≤ G.a := fun w => by rw [hΩ, mem_latBall, sub_zero, zdNorm_eq_norm]
  have hmemS : ∀ w, w ∈ S ↔ zdNorm w ≤ G.a + 2 := fun w => by rw [hS, mem_latBall, sub_zero, zdNorm_eq_norm]
  have hunit : ∀ i : Fin 2, ‖toC (unitStep i)‖ = 1 := fun i => by
    fin_cases i
    · have : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
      simp [this]
    · have : toC (unitStep 1) = Complex.I := by apply Complex.ext <;> simp [toC, unitStep]
      simp [this]
  set h : Z2 → ℝ := conv S (errField G.u) with hh
  set F : Z2 → ℝ := fun w => (G.u w : ℝ) / 4 - φ w - h w with hF
  have hharm : ∀ w ∈ Ω, lap F w = 0 := by
    intro w hw
    have hwa := (hmemΩ w).1 hw
    have h3 := (StackField_holds G.u).2.2 w
    rw [inflow_eq G (by linarith : zdNorm w ≤ G.r - G.D + 99)] at h3
    have h4 : lap φ w = 1 - if w = 0 then (G.n : ℝ) else 0 := by
      have e : lap φ w = lap (quarter 0) w - G.n * lap (potentialKernel 2) w := by
        simp only [lap, hφ, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ => by ring
      rw [e, lap_quarter_sq, lap_kernel, mul_ite, mul_one, mul_zero]
    have h5 : lap h w = divg (errField G.u) w := by
      refine lap_conv S _ w ((hmemS w).2 (by linarith)) fun i => (hmemS _).2 ?_
      rw [zdNorm_eq_norm, toC_sub']
      refine (norm_sub_le _ _).trans ?_
      rw [hunit, ← zdNorm_eq_norm]; linarith
    rw [hF, lap_sub, lap_sub, h3, h4, h5]
    push_cast
    ring
  have hhb : ∀ w : Z2, zdNorm w ≤ G.a + 1 → |h w| ≤ 2 * C1 * (50 * G.r) := by
    intro w hw
    set N : ℕ := ⌊2 * G.a + 4⌋₊ with hN
    have hNle : (N : ℝ) ≤ 2 * G.a + 4 := Nat.floor_le (by linarith)
    refine (abs_conv_le hC1 hdiff S _ (StackField_holds G.u).2.1 w N fun i y hy => ?_).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hbound : ‖toC (w - y - unitStep i) - toC 0‖ ≤ 2 * G.a + 4 := by
      rw [h00, sub_zero, toC_sub', toC_sub']
      refine (norm_sub_le _ _).trans ?_
      have h3 := norm_sub_le (toC w) (toC y)
      have h4 := (hmemS y).1 hy
      rw [zdNorm_eq_norm] at h4 hw
      rw [hunit]
      linarith
    refine mem_square.2 fun j => abs_coord_le_floor (by linarith) ?_
    exact (coord_le_norm _ 0 j).trans hbound
  have hbdry : ∀ w ∈ Ω, ∀ d, w + step d ∉ Ω → |F (w + step d)| ≤
      Cn * G.r + 4 * Real.pi * C0 * G.r + 2 * C1 * (50 * G.r) := by
    intro w hw d hd
    set w' := w + step d with hw'
    have hwa := (hmemΩ w).1 hw
    have h1' : G.a < zdNorm w' := not_le.1 fun h => hd ((hmemΩ _).2 h)
    have h2' : zdNorm w' ≤ G.a + 1 := by
      have hs : ‖toC (step d)‖ = 1 := by
        have : toC (step d) = ![1, Complex.I, -1, -Complex.I] d := by
          fin_cases d <;> apply Complex.ext <;> simp [toC, step]
        rw [this]; fin_cases d <;> simp
      rw [zdNorm_eq_norm, hw', toC_add]
      refine (norm_add_le _ _).trans ?_
      rw [hs, ← zdNorm_eq_norm]; linarith
    have h3 := hnear_r w' (by linarith) (by linarith)
    rw [hUP] at h3
    have h4 := (hφP w' (by linarith)).trans (le_mul_of_one_le_right (by positivity) hr1)
    have h5 := hhb w' h2'
    have e : F w' = ((G.u w' : ℝ) / 4 - radial G.r (toC w')) - (φ w' - radial G.r (toC w')) - h w' := by
      simp only [hF]; ring
    rw [e]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add h3 h4)) h5)
  have hxa : zdNorm x ≤ G.a := by linarith [not_le.1 hxn]
  have h3 := abs_le_of_harmonic Ω F _ hharm hbdry x ((hmemΩ x).2 hxa)
  have h4 := (hφP x (by linarith)).trans (le_mul_of_one_le_right (by positivity) hr1)
  have h5 := hhb x (by linarith)
  have e : G.U x - radial G.r (toC x) = F x + (φ x - radial G.r (toC x)) + h x := by
    rw [hUP]; simp only [hF]; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h3 h4)) h5).trans (le_of_eq ?_))
  rw [hCf]; ring

end AlignedRotor
