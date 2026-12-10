import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Lattice.Properties
import LaplacianGrowth.Walk.FirstStep
import LaplacianGrowth.Walk.FirstStepIntegral
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The potential kernel along the diagonal (`l.diagonal-potential`)

`chapter-discrete-potential-theory.tex`, lines 590-662, with the rotated walks `U = X_1 + X_2`, `V = X_1 - X_2` of `eq:rotated-walks` (lines 448-455)
and the truncations `eq:rotated-truncation` (lines 578-586).
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.DiagonalPotential

/-! ### The rotated walks, `eq:rotated-walks` -/

/-- `srw k u = P{S_k = u}` for one-dimensional simple random walk `S` started at `0`. -/
noncomputable def srw : ℕ → ℤ → ℝ
  | 0, u => if u = 0 then 1 else 0
  | k + 1, u => (srw k (u - 1) + srw k (u + 1)) / 2

/-- `P{X_k = z}` for simple random walk on `ℤ²` started at `0`, as the product of two one-dimensional laws:
`P{U_k = z₁ + z₂} P{V_k = z₁ - z₂}` (`eq:rotated-walks`). -/
noncomputable def rot (k : ℕ) (z : Fin 2 → ℤ) : ℝ := srw k (z 0 + z 1) * srw k (z 0 - z 1)

theorem sum_head_apply (d : ℕ) (f : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) :
    ∑ k : Fin ((zd d).deg y), f ((zd d).head y k) = ∑ i : Fin d, (f (y + Pi.single i 1) + f (y - Pi.single i 1)) := by
  refine (zdAux_sum_two d ((zd d).deg y) rfl (fun k => f ((zd d).head y k))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]

theorem rot_succ (k : ℕ) (z : Fin 2 → ℤ) :
    rot (k + 1) z = (rot k (z - Pi.single 0 1) + rot k (z + Pi.single 0 1) +
      (rot k (z - Pi.single 1 1) + rot k (z + Pi.single 1 1))) / 4 := by
  simp only [rot, srw]
  simp
  ring_nf

theorem rot_zero (z : Fin 2 → ℤ) : rot 0 z = if z = 0 then 1 else 0 := by
  simp only [rot, srw]
  by_cases h : z = 0
  · simp [h]
  · have : ¬ (z 0 + z 1 = 0 ∧ z 0 - z 1 = 0) := by
      rintro ⟨h1, h2⟩
      apply h
      funext i
      fin_cases i <;> simp <;> omega
    by_cases h1 : z 0 + z 1 = 0
    · have : z 0 - z 1 ≠ 0 := fun h2 => this ⟨h1, h2⟩
      simp [h, h1, this]
    · simp [h, h1]

theorem measurableSet_walk_eq (y x : Fin 2 → ℤ) (k : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | (zd 2).walkPath y ω k = x} :=
  (Digraph.measurable_walkPath_apply (zd 2) y k) (measurableSet_singleton x)

/-- `P_y{X_k = x} = P{U_k = x₁ + x₂ - y₁ - y₂} P{V_k = x₁ - x₂ - y₁ + y₂}` (`eq:rotated-walks`). -/
theorem walk_prob (k : ℕ) : ∀ y x : Fin 2 → ℤ,
    (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath y ω k = x}).toReal = rot k (x - y) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero =>
    intro y x
    rw [rot_zero]
    by_cases h : y = x
    · have : {ω : ℕ → ℝ | (zd 2).walkPath y ω 0 = x} = Set.univ := by
        ext ω; simpa [Digraph.walkPath] using h
      rw [this, measure_univ, if_pos (by rw [h]; simp)]
      simp
    · have : {ω : ℕ → ℝ | (zd 2).walkPath y ω 0 = x} = ∅ := by
        ext ω; simpa [Digraph.walkPath] using h
      rw [this, if_neg (fun h' => h (by rw [sub_eq_zero] at h'; exact h'.symm))]
      simp
  | succ k ih =>
    intro y x
    have hdeg : 0 < (zd 2).deg y := by simp [zd]
    have h1 := Digraph.driverLaw_walkPath_firstStep (zd 2) y hdeg (fun p => p (k + 1) = x)
      (fun y' => measurableSet_walk_eq y' x k)
    have h2 : (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath y ω (k + 1) = x}).toReal =
        ((zd 2).deg y : ℝ)⁻¹ * ∑ i : Fin ((zd 2).deg y),
          (driverLaw {ω : ℕ → ℝ | (zd 2).walkPath ((zd 2).head y i) ω k = x}).toReal := by
      have hd0 : ((zd 2).deg y : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')
      rw [h1, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hd0 (measure_ne_top _ _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rfl
    rw [h2]
    simp only [ih]
    rw [sum_head_apply 2 (fun w => rot k (x - w)) y, rot_succ]
    simp only [Fin.sum_univ_two]
    have e1 : ((zd 2).deg y : ℝ) = 4 := by simp [zd]
    rw [e1]
    simp only [sub_sub_eq_add_sub, sub_add_eq_sub_sub]
    ring_nf

/-! ### Support, symmetry and parity of `P{S_k = u}` -/

theorem srw_nonneg (k : ℕ) : ∀ u : ℤ, 0 ≤ srw k u := by
  induction k with
  | zero => intro u; simp only [srw]; split_ifs <;> norm_num
  | succ k ih => intro u; simp only [srw]; have := ih (u - 1); have := ih (u + 1); positivity

theorem srw_eq_zero_of_out (k : ℕ) : ∀ u : ℤ, (u < -(k : ℤ) ∨ (k : ℤ) < u) → srw k u = 0 := by
  induction k with
  | zero =>
    intro u hu
    have : u ≠ 0 := by rintro rfl; simp at hu
    simp [srw, this]
  | succ k ih =>
    intro u hu
    simp only [srw]
    rw [ih (u - 1) (by push_cast at hu ⊢; omega), ih (u + 1) (by push_cast at hu ⊢; omega)]
    simp

theorem srw_neg (k : ℕ) : ∀ u : ℤ, srw k (-u) = srw k u := by
  induction k with
  | zero => intro u; simp [srw]
  | succ k ih =>
    intro u
    simp only [srw]
    have h1 : -u - 1 = -(u + 1) := by ring
    have h2 : -u + 1 = -(u - 1) := by ring
    rw [h1, h2, ih, ih]
    ring

theorem srw_parity (k : ℕ) : ∀ u : ℤ, ((k : ℤ) + u) % 2 = 1 → srw k u = 0 := by
  induction k with
  | zero =>
    intro u hu
    have : u ≠ 0 := by rintro rfl; simp at hu
    simp [srw, this]
  | succ k ih =>
    intro u hu
    simp only [srw]
    rw [ih (u - 1) (by push_cast at hu ⊢; omega), ih (u + 1) (by push_cast at hu ⊢; omega)]
    simp

/-- `b_m = 4^{-m} binom(2m, m)`, the probability that one-dimensional simple random walk is back at `0` at time `2m`. -/
noncomputable def bb (m : ℕ) : ℝ := srw (2 * m) 0

theorem bb_nonneg (m : ℕ) : 0 ≤ bb m := srw_nonneg _ _

theorem bb_zero : bb 0 = 1 := by simp [bb, srw]

/-- `p_m(j) = P{S_{2m} = 2j}` (book lines 571-573). -/
noncomputable def pp (m : ℕ) (j : ℤ) : ℝ := srw (2 * m) (2 * j)

theorem bb_eq_pp (m : ℕ) : bb m = pp m 0 := by simp [bb, pp]

theorem pp_neg (m : ℕ) (j : ℤ) : pp m (-j) = pp m j := by
  unfold pp; rw [mul_neg, srw_neg]

theorem pp_eq_zero (m : ℕ) (j : ℤ) (h : j < -(m : ℤ) ∨ (m : ℤ) < j) : pp m j = 0 :=
  srw_eq_zero_of_out _ _ (by push_cast; omega)

/-! ### (i) `E[cos(θ S_k)] = (cos θ)^k` by conditioning on successive steps (book lines 612-614) -/

theorem summable_srw_mul (k : ℕ) (g : ℤ → ℝ) : Summable fun u : ℤ => srw k u * g u := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(k : ℤ)) k) fun u hu => ?_
  rw [srw_eq_zero_of_out k u (by simp at hu; omega), zero_mul]

theorem summable_srw_sub (k : ℕ) (g : ℤ → ℝ) : Summable fun u : ℤ => srw k (u - 1) * g u := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(k : ℤ) - 1) (k + 1)) fun u hu => ?_
  rw [srw_eq_zero_of_out k (u - 1) (by simp at hu; omega), zero_mul]

theorem summable_srw_add (k : ℕ) (g : ℤ → ℝ) : Summable fun u : ℤ => srw k (u + 1) * g u := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(k : ℤ) - 1) (k + 1)) fun u hu => ?_
  rw [srw_eq_zero_of_out k (u + 1) (by simp at hu; omega), zero_mul]

open Real in
/-- Averaging `cos(θ(S_k ± 1))` gives `cos(θ S_k) cos θ`, so `E cos(θ S_k) = (cos θ)^k`. -/
theorem expect_cos (θ : ℝ) (k : ℕ) : ∑' u : ℤ, srw k u * cos ((u : ℝ) * θ) = cos θ ^ k := by
  induction k with
  | zero =>
    rw [tsum_eq_single 0]
    · simp [srw]
    · intro u hu; simp [srw, hu]
  | succ k ih =>
    have hA : ∑' u : ℤ, srw k (u - 1) * cos ((u : ℝ) * θ) = ∑' w : ℤ, srw k w * cos (((w : ℝ) + 1) * θ) := by
      rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun w : ℤ => srw k w * cos (((w : ℝ) + 1) * θ))]
      refine tsum_congr fun u => ?_
      simp
    have hB : ∑' u : ℤ, srw k (u + 1) * cos ((u : ℝ) * θ) = ∑' w : ℤ, srw k w * cos (((w : ℝ) - 1) * θ) := by
      rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun w : ℤ => srw k w * cos (((w : ℝ) - 1) * θ))]
      refine tsum_congr fun u => ?_
      simp
    have e : ∀ u : ℤ, srw (k + 1) u * cos ((u : ℝ) * θ) =
        (srw k (u - 1) * cos ((u : ℝ) * θ) + srw k (u + 1) * cos ((u : ℝ) * θ)) / 2 := fun u => by
      simp only [srw]; ring
    simp_rw [e]
    rw [tsum_div_const, (summable_srw_sub k _).tsum_add (summable_srw_add k _), hA, hB,
      ← (summable_srw_mul k _).tsum_add (summable_srw_mul k _)]
    have : ∀ w : ℤ, srw k w * cos (((w : ℝ) + 1) * θ) + srw k w * cos (((w : ℝ) - 1) * θ) =
        2 * cos θ * (srw k w * cos ((w : ℝ) * θ)) := by
      intro w; rw [add_mul, sub_mul, one_mul, cos_add, cos_sub]; ring
    simp_rw [this]
    rw [tsum_mul_left, ih, pow_succ]
    ring

/-! ### (ii) The expectation as a finite sum over the support (book lines 615-620) -/

theorem sum_Icc_symm (g : ℤ → ℝ) (N : ℕ) :
    ∑ j ∈ Finset.Icc (-(N : ℤ)) N, g j = g 0 + ∑ j ∈ range N, (g ((j : ℤ) + 1) + g (-((j : ℤ) + 1))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih, Finset.sum_range_succ]
    push_cast
    ring

open Real in
/-- `(cos θ)^{2m} = b_m + 2 ∑_{j=1}^m p_m(j) cos(2jθ)`, using `p_m(-j) = p_m(j)`. -/
theorem cos_pow_eq_sum (m : ℕ) (θ : ℝ) :
    cos θ ^ (2 * m) = pp m 0 + 2 * ∑ j ∈ range m, pp m ((j : ℤ) + 1) * cos (2 * ((j : ℝ) + 1) * θ) := by
  have h1 := expect_cos θ (2 * m)
  have hinj : Function.Injective (fun j : ℤ => 2 * j) := fun a b h => by simpa using h
  have h2 : ∑' u : ℤ, srw (2 * m) u * cos ((u : ℝ) * θ) = ∑' j : ℤ, pp m j * cos (2 * (j : ℝ) * θ) := by
    rw [← hinj.tsum_eq (f := fun u : ℤ => srw (2 * m) u * cos ((u : ℝ) * θ))]
    · refine tsum_congr fun j => ?_
      simp only [pp]; push_cast; ring_nf
    · intro u hu
      have hev : u % 2 = 0 := by
        by_contra hne
        apply hu
        show srw (2 * m) u * cos ((u : ℝ) * θ) = 0
        rw [srw_parity (2 * m) u (by push_cast; omega)]
        simp
      exact ⟨u / 2, by simp only; omega⟩
  have h3 : ∑' j : ℤ, pp m j * cos (2 * (j : ℝ) * θ) =
      ∑ j ∈ Finset.Icc (-(m : ℤ)) m, pp m j * cos (2 * (j : ℝ) * θ) := by
    refine tsum_eq_sum fun j hj => ?_
    rw [pp_eq_zero m j (by simp at hj; omega), zero_mul]
  rw [← h1, h2, h3, sum_Icc_symm (fun j => pp m j * cos (2 * (j : ℝ) * θ)) m, Finset.mul_sum]
  simp only [Int.cast_zero, mul_zero, zero_mul, cos_zero, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pp_neg]
  push_cast
  rw [show 2 * (-((j : ℝ) + 1)) * θ = -(2 * ((j : ℝ) + 1) * θ) by ring, cos_neg]
  ring

/-! ### (iii) Cosine orthogonality on `[0, π/2]` (book lines 621-626) -/

open Real in
theorem integral_cos_two_mul (n : ℤ) :
    ∫ θ in (0 : ℝ)..(π / 2), cos (2 * (n : ℝ) * θ) = if n = 0 then π / 2 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  · have hc : (2 * (n : ℝ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hn)
    rw [if_neg hn, intervalIntegral.integral_comp_mul_left (fun x => cos x) hc, integral_cos]
    have : 2 * (n : ℝ) * (π / 2) = n * π := by ring
    simp [this, Real.sin_int_mul_pi]

open Real in
theorem integral_cos_mul_cos (l j : ℕ) :
    ∫ θ in (0 : ℝ)..(π / 2), cos (2 * (l : ℝ) * θ) * cos (2 * (j : ℝ) * θ) =
      if l = j then (if j = 0 then π / 2 else π / 4) else 0 := by
  have hpt : ∀ θ : ℝ, cos (2 * (l : ℝ) * θ) * cos (2 * (j : ℝ) * θ) =
      (cos (2 * ((((l : ℤ) - j : ℤ)) : ℝ) * θ) + cos (2 * ((((l : ℤ) + j : ℤ)) : ℝ) * θ)) / 2 := by
    intro θ
    push_cast
    rw [show 2 * ((l : ℝ) - j) * θ = 2 * l * θ - 2 * j * θ by ring,
      show 2 * ((l : ℝ) + j) * θ = 2 * l * θ + 2 * j * θ by ring, cos_sub, cos_add]
    ring
  have hc : ∀ n : ℤ, Continuous fun θ : ℝ => cos (2 * (n : ℝ) * θ) := fun n => by fun_prop
  simp_rw [hpt]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _),
    integral_cos_two_mul, integral_cos_two_mul]
  have h1 : ((l : ℤ) - j = 0) ↔ l = j := by omega
  have h2 : ((l : ℤ) + j = 0) ↔ (l = 0 ∧ j = 0) := by omega
  by_cases hlj : l = j
  · by_cases hj : j = 0
    · subst hlj; subst hj; simp
    · subst hlj
      have h3 : ¬ ((l : ℤ) + l = 0) := by omega
      simp [hj, h3]
      ring
  · have : ¬ (l = 0 ∧ j = 0) := fun h => hlj (by omega)
    simp [hlj, this, h1, h2]

open Real in
/-- `p_m(j) = (2/π) ∫_0^{π/2} (cos θ)^{2m} cos(2jθ) dθ` for `j ≥ 0` (book lines 622-626). -/
theorem pp_eq_integral (m j : ℕ) :
    pp m j = (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * cos (2 * (j : ℝ) * θ) := by
  set cc : ℕ → ℝ := fun l => if l = 0 then pp m 0 else 2 * pp m l with hcc
  have hexp : ∀ θ : ℝ, cos θ ^ (2 * m) = ∑ l ∈ range (m + 1), cc l * cos (2 * (l : ℝ) * θ) := by
    intro θ
    rw [Finset.sum_range_succ', cos_pow_eq_sum, Finset.mul_sum]
    simp only [hcc, if_true, Nat.cast_zero, mul_zero, zero_mul, cos_zero, mul_one, Nat.succ_ne_zero, if_false]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring
  have hc : ∀ l : ℕ, Continuous fun θ : ℝ => cc l * (cos (2 * (l : ℝ) * θ) * cos (2 * (j : ℝ) * θ)) := fun l => by
    fun_prop
  have hpt : ∀ θ : ℝ, cos θ ^ (2 * m) * cos (2 * (j : ℝ) * θ) =
      ∑ l ∈ range (m + 1), cc l * (cos (2 * (l : ℝ) * θ) * cos (2 * (j : ℝ) * θ)) := by
    intro θ
    rw [hexp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => mul_assoc _ _ _
  have hint : ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * cos (2 * (j : ℝ) * θ) =
      ∑ l ∈ range (m + 1), cc l * (if l = j then (if j = 0 then π / 2 else π / 4) else 0) := by
    simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (fun l _ => ((hc l).intervalIntegrable _ _))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos]
  rw [hint]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  by_cases hjm : j ≤ m
  · rw [if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le hjm))]
    by_cases hj0 : j = 0
    · subst hj0
      have e0 : ((0 : ℕ) : ℤ) = 0 := rfl
      simp only [hcc, if_true, e0]
      field_simp
    · simp only [hcc, if_neg hj0]
      field_simp
      ring
  · rw [if_neg (fun h => hjm (Nat.lt_succ_iff.1 (Finset.mem_range.1 h)))]
    rw [mul_zero]
    exact pp_eq_zero m j (Or.inr (by omega))

theorem bb_succ (m : ℕ) : bb (m + 1) = bb m * ((2 * m + 1) / (2 * m + 2)) := by
  have h1 : ∀ n : ℕ, bb n = (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (2 * n) := fun n => by
    have := pp_eq_integral n 0
    simpa [bb_eq_pp] using this
  rw [h1, h1]
  have := integral_cos_pow (a := 0) (b := Real.pi / 2) (n := 2 * m)
  have e : 2 * (m + 1) = 2 * m + 2 := by ring
  rw [e, this]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  field_simp

theorem bb_eq_choose (m : ℕ) : bb m = Ring.choose ((1 / 2 : ℝ) + m - 1) m := by
  have key : ∀ n : ℕ, Ring.choose ((1 / 2 : ℝ) + n - 1) n =
      ((n.factorial : ℝ))⁻¹ * (ascPochhammer ℝ n).eval (1 / 2) := by
    intro n
    rw [Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      show (1 / 2 : ℝ) + n - 1 - n + 1 = 1 / 2 by ring, Polynomial.ascPochhammer_smeval_eq_eval]
    simp
  induction m with
  | zero => simp [bb_zero]
  | succ m ih =>
    rw [bb_succ, ih, key, key, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- `∑_m b_m t^m = (1 - t)^{-1/2}` for `0 ≤ t < 1` (the binomial series, book lines 627-634). -/
theorem hasSum_bb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun m : ℕ => bb m * t ^ m) (1 / (1 - t) ^ (1 / 2 : ℝ)) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum (y := t)
    (by simpa [Metric.mem_eball, edist_zero_right, Real.enorm_eq_ofReal ht0] using ht1)
  simp only [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] at h
  have e : (fun m : ℕ => bb m * t ^ m) = fun n : ℕ => Ring.choose ((1 / 2 : ℝ) + n - 1) n * t ^ n :=
    funext fun m => by rw [bb_eq_choose]
  rw [e]
  exact h

/-! ### The truncated differences `A_M(k, l)`, `eq:rotated-truncation` (book lines 569-588) -/

theorem sum_range_even (f : ℕ → ℝ) (hf : ∀ k, k % 2 = 1 → f k = 0) (M : ℕ) :
    ∑ k ∈ range (2 * M + 1), f k = ∑ m ∈ range (M + 1), f (2 * m) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 := by ring
    have e2 : 2 * (M + 1) = 2 * M + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ _ (M + 1), e2,
      hf (2 * M + 1) (by omega)]
    ring

/-- `A_M(k, l) = (1/4) ∑_{m ≤ M} [b_m² - p_m(k) p_m(l)]` (book lines 583-584). -/
noncomputable def Am (M : ℕ) (k l : ℤ) : ℝ := (1 / 4) * ∑ m ∈ range (M + 1), (bb m ^ 2 - pp m k * pp m l)

/-- `eq:rotated-truncation` (book lines 575-588): for `x = (k + l, k - l)`, "Since the walk visits such a site only
at even times, we have by~\eqref{eq:rotated-walks}" `𝒢_{2M}(0) - 𝒢_{2M}(x) = A_M(k, l)`, "and the same identity is
true with $2M+1$ in place of $2M$" (both parities of `J`, with `M = ⌊J/2⌋`). -/
theorem green_diff_eq (J : ℕ) (x : Fin 2 → ℤ) (k l : ℤ) (h1 : x 0 + x 1 = 2 * k) (h2 : x 0 - x 1 = 2 * l) :
    zdGreenN 2 J 0 - zdGreenN 2 J x = Am (J / 2) k l := by
  unfold zdGreenN
  simp only [walk_prob, sub_zero]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h2' : (1 / (2 * ((2 : ℕ) : ℝ))) = 1 / 4 := by norm_num
  rw [h2', Am]
  congr 1
  have hf : ∀ k' : ℕ, rot k' 0 - rot k' x = srw k' 0 * srw k' 0 - srw k' (2 * k) * srw k' (2 * l) := by
    intro k'
    simp only [rot, h1, h2]
    simp
  simp only [hf]
  have hodd : ∀ k' : ℕ, k' % 2 = 1 → srw k' 0 * srw k' 0 - srw k' (2 * k) * srw k' (2 * l) = 0 := by
    intro k' hk
    rw [srw_parity k' 0 (by omega), srw_parity k' (2 * k) (by omega)]
    simp
  have heven : ∀ M : ℕ, ∑ k' ∈ range (2 * M + 1), (srw k' 0 * srw k' 0 - srw k' (2 * k) * srw k' (2 * l)) =
      ∑ m ∈ range (M + 1), (bb m ^ 2 - pp m k * pp m l) := by
    intro M
    rw [sum_range_even (fun k' => srw k' 0 * srw k' 0 - srw k' (2 * k) * srw k' (2 * l)) hodd M]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [bb, pp, sq]
  rcases Nat.even_or_odd' J with ⟨M, rfl | rfl⟩
  · rw [Nat.mul_div_cancel_left _ two_pos, heven]
  · have : (2 * M + 1) / 2 = M := by omega
    rw [this, ← heven, Finset.sum_range_succ _ (2 * M + 1), hodd (2 * M + 1) (by omega), add_zero]

/-! ### The truncated difference along the diagonal (book lines 603-608) -/

/-- `𝒢_J(0) - 𝒢_J(n, n)`. -/
noncomputable def Dg (J n : ℕ) : ℝ := zdGreenN 2 J 0 - zdGreenN 2 J ![(n : ℤ), (n : ℤ)]

/-- The closed form `(1/4) ∑_{m ≤ M} b_m [b_m - p_m(n)]` of `D_M(n)` (book line 607). -/
noncomputable def Dm (M n : ℕ) : ℝ := (1 / 4) * ∑ m ∈ range (M + 1), bb m * (bb m - pp m n)

/-- Book lines 606-607: `D_M(n) ≔ A_M(n, 0) = (1/4) ∑_{m=0}^M b_m [b_m - p_m(n)]` (`p_m(0) = b_m`). -/
theorem Dm_eq_Am (M n : ℕ) : Dm M n = Am M n 0 := by
  unfold Dm Am
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← bb_eq_pp]
  ring

/-- Book lines 603-608: "At $(n,n)$ the rotated coordinates are $2n$ and $0$, so \eqref{eq:rotated-truncation} gives
the truncated difference" `D_M(n) = A_M(n, 0)`: `𝒢_J(0) - 𝒢_J(n, n) = D_{⌊J/2⌋}(n)` (`green_diff_eq` at `k = n`,
`l = 0`; for odd `J` by the `2M+1` case of `eq:rotated-truncation`, book line 587). -/
theorem Dg_eq_Dm (J n : ℕ) : Dg J n = Dm (J / 2) n := by
  rw [Dm_eq_Am, Dg, green_diff_eq J ![(n : ℤ), (n : ℤ)] n 0 (by simp [two_mul]) (by simp)]

/-! ### The increments and the weights `W_M` -/

/-- `W_M(θ) = sin θ ∑_{m ≤ M} b_m (cos θ)^{2m}` (book lines 643-650, the brace at 647). -/
noncomputable def Wm (M : ℕ) (θ : ℝ) : ℝ := Real.sin θ * ∑ m ∈ range (M + 1), bb m * Real.cos θ ^ (2 * m)

open Real in
theorem pp_sub_eq (m n : ℕ) :
    pp m n - pp m ((n + 1 : ℕ) : ℤ) =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * (2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * sin θ)) := by
  rw [pp_eq_integral m n, pp_eq_integral m (n + 1), ← mul_sub]
  congr 1
  have hc : ∀ v : ℕ, Continuous fun θ : ℝ => cos θ ^ (2 * m) * cos (2 * (v : ℝ) * θ) := fun v => by fun_prop
  rw [← intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  push_cast
  have : cos (2 * (n : ℝ) * θ) - cos (2 * ((n : ℝ) + 1) * θ) = 2 * (sin ((2 * (n : ℝ) + 1) * θ) * sin θ) := by
    have h1 : 2 * (n : ℝ) * θ = (2 * (n : ℝ) + 1) * θ - θ := by ring
    have h2 : 2 * ((n : ℝ) + 1) * θ = (2 * (n : ℝ) + 1) * θ + θ := by ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  rw [← mul_sub, this]

open Real in
theorem inc_eq (M n : ℕ) :
    Dm M (n + 1) - Dm M n = (1 / π) * ∫ θ in (0 : ℝ)..(π / 2), sin (((2 * n + 1 : ℕ) : ℝ) * θ) * Wm M θ := by
  unfold Dm
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have hcont : ∀ m : ℕ, Continuous fun θ : ℝ =>
      bb m * (cos θ ^ (2 * m) * (2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * sin θ))) := fun m => by fun_prop
  have hterm : ∀ m ∈ range (M + 1), bb m * (bb m - pp m ((n + 1 : ℕ) : ℤ)) - bb m * (bb m - pp m n) =
      (2 / π) * ∫ θ in (0 : ℝ)..(π / 2), bb m * (cos θ ^ (2 * m) * (2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * sin θ))) := by
    intro m _
    have h := pp_sub_eq m n
    calc bb m * (bb m - pp m ((n + 1 : ℕ) : ℤ)) - bb m * (bb m - pp m n) = bb m * (pp m n - pp m ((n + 1 : ℕ) : ℤ)) := by ring
      _ = bb m * ((2 / π) * ∫ θ in (0 : ℝ)..(π / 2), cos θ ^ (2 * m) * (2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * sin θ))) := by rw [h]
      _ = _ := by rw [intervalIntegral.integral_const_mul]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun m _ => (hcont m).intervalIntegrable _ _)]
  have hpt : ∀ θ : ℝ, ∑ m ∈ range (M + 1), bb m * (cos θ ^ (2 * m) * (2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * sin θ))) =
      2 * (sin (((2 * n + 1 : ℕ) : ℝ) * θ) * Wm M θ) := by
    intro θ
    simp only [Wm]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_const_mul]
  field_simp
  ring

/-! ### Dominated convergence on `[0, π/2]` (book lines 651-658) -/

open Real in
theorem hasSum_bb_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) :
    HasSum (fun m : ℕ => bb m * cos θ ^ (2 * m)) (1 / sin θ) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  have ht0 : 0 ≤ cos θ ^ 2 := sq_nonneg _
  have ht1 : cos θ ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq θ]
  have h := hasSum_bb ht0 ht1
  have hval : 1 / (1 - cos θ ^ 2) ^ (1 / 2 : ℝ) = 1 / sin θ := by
    rw [← sin_sq, ← Real.sqrt_eq_rpow, Real.sqrt_sq hs.le]
  rw [hval] at h
  convert h using 2 with m
  rw [pow_mul]

open Real in
theorem Wm_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) (M : ℕ) : 0 ≤ Wm M θ ∧ Wm M θ ≤ 1 := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  have hnn : ∀ m : ℕ, 0 ≤ bb m * cos θ ^ (2 * m) := fun m =>
    mul_nonneg (bb_nonneg m) (by rw [pow_mul]; positivity)
  refine ⟨mul_nonneg hs.le (Finset.sum_nonneg fun m _ => hnn m), ?_⟩
  have := sum_le_hasSum (range (M + 1)) (fun m _ => hnn m) (hasSum_bb_cos h0 h1)
  unfold Wm
  calc sin θ * ∑ m ∈ range (M + 1), bb m * cos θ ^ (2 * m) ≤ sin θ * (1 / sin θ) :=
        mul_le_mul_of_nonneg_left this hs.le
    _ = 1 := by field_simp

open Real in
theorem tendsto_Wm {θ : ℝ} (h0 : 0 < θ) (h1 : θ < π) : Tendsto (fun M : ℕ => Wm M θ) atTop (𝓝 1) := by
  have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi h0 h1
  have h' := (tendsto_add_atTop_iff_nat 1).2 (hasSum_bb_cos h0 h1).tendsto_sum_nat
  have := h'.const_mul (sin θ)
  rw [show sin θ * (1 / sin θ) = 1 by field_simp] at this
  exact this

open Real in
theorem integral_sin_odd (n : ℕ) : ∫ θ in (0 : ℝ)..(π / 2), sin (((2 * n + 1 : ℕ) : ℝ) * θ) = 1 / (2 * n + 1) := by
  have hc : (((2 * n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hc, integral_sin]
  have : cos ((((2 * n + 1 : ℕ) : ℝ)) * (π / 2)) = 0 := by
    have e : (((2 * n + 1 : ℕ) : ℝ)) * (π / 2) = (n : ℝ) * π + π / 2 := by push_cast; ring
    rw [e, cos_add_pi_div_two, Real.sin_nat_mul_pi]
    simp
  simp only [mul_zero, this, cos_zero, smul_eq_mul]
  push_cast
  field_simp
  ring

open Real in
theorem tendsto_inc (n : ℕ) :
    Tendsto (fun M : ℕ => Dm M (n + 1) - Dm M n) atTop (𝓝 (1 / (π * (2 * n + 1)))) := by
  simp only [inc_eq]
  have hlim : Tendsto (fun M : ℕ => ∫ θ in (0 : ℝ)..(π / 2), sin (((2 * n + 1 : ℕ) : ℝ) * θ) * Wm M θ) atTop
      (𝓝 (∫ θ in (0 : ℝ)..(π / 2), sin (((2 * n + 1 : ℕ) : ℝ) * θ) * 1)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun M => ?_
      have : Continuous fun θ : ℝ => sin (((2 * n + 1 : ℕ) : ℝ) * θ) * Wm M θ := by
        unfold Wm; fun_prop
      exact this.aestronglyMeasurable
    · refine Eventually.of_forall fun M => ?_
      refine Eventually.of_forall fun θ hmem => ?_
      rw [Set.uIoc_of_le (by positivity)] at hmem
      have hlt : θ < π := lt_of_le_of_lt hmem.2 (by linarith [pi_pos])
      obtain ⟨hW0, hW1⟩ := Wm_bounds hmem.1 hlt M
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hW0]
      calc |sin (((2 * n + 1 : ℕ) : ℝ) * θ)| * Wm M θ ≤ 1 * 1 :=
            mul_le_mul (abs_sin_le_one _) hW1 hW0 zero_le_one
        _ = 1 := one_mul 1
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ hmem => ?_
      rw [Set.uIoc_of_le (by positivity)] at hmem
      have hlt : θ < π := lt_of_le_of_lt hmem.2 (by linarith [pi_pos])
      exact (tendsto_Wm hmem.1 hlt).const_mul _
  simp only [mul_one, integral_sin_odd] at hlim
  have := hlim.const_mul (1 / π)
  convert this using 2
  field_simp

/-! ### The potential kernel on the diagonal -/

open Real in
/-- The truncated differences converge to `(1/π) ∑_{j=1}^n 1/(2j-1)` (book lines 660-661, summing the limits 654-658 of the increments). -/
theorem tendsto_Dm (n : ℕ) :
    Tendsto (fun M : ℕ => Dm M n) atTop (𝓝 ((1 / π) * ∑ j ∈ Icc 1 n, 1 / (2 * (j : ℝ) - 1))) := by
  induction n with
  | zero =>
    have h0 : ∀ M, Dm M 0 = 0 := fun M => by
      unfold Dm
      have : ∀ m, bb m - pp m 0 = 0 := fun m => by simp [bb_eq_pp]
      simp [this]
    simp [h0]
  | succ n ih =>
    have h := ih.add (tendsto_inc n)
    have e : (fun M : ℕ => Dm M n + (Dm M (n + 1) - Dm M n)) = fun M => Dm M (n + 1) := by
      funext M; ring
    rw [e] at h
    convert h using 2
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    have : 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 := by ring
    rw [this]
    field_simp

theorem tendsto_Dg (n : ℕ) :
    Tendsto (fun J : ℕ => Dg J n) atTop (𝓝 ((1 / Real.pi) * ∑ j ∈ Icc 1 n, 1 / (2 * (j : ℝ) - 1))) := by
  have e : (fun J : ℕ => Dg J n) = fun J => Dm (J / 2) n := funext fun J => Dg_eq_Dm J n
  rw [e]
  exact (tendsto_Dm n).comp (Nat.tendsto_div_const_atTop (by norm_num))

open Real in
/-- `l.diagonal-potential` (book lines 590-662). The first claim is the limit of the increments (book lines 651-658,
`tendsto_inc`); the second sums the limits of the first `n` increments (lines 660-661, `tendsto_Dm`), and the truncations
at odd times agree with those at the preceding even times (line 661, `Dg_eq_Dm`). -/
theorem diagonal_potential :
    (∀ n : ℕ, ∃ L : ℝ, Tendsto (fun m : ℕ => zdGreenN 2 m 0 - zdGreenN 2 m ![(n : ℤ), (n : ℤ)]) atTop (𝓝 L)) ∧
    ∀ n : ℕ, potentialKernel 2 ![(n + 1 : ℤ), (n + 1 : ℤ)] - potentialKernel 2 ![(n : ℤ), (n : ℤ)] = 1 / (Real.pi * (2 * n + 1)) ∧
      potentialKernel 2 ![(n : ℤ), (n : ℤ)] = (1 / Real.pi) * ∑ j ∈ Finset.Icc 1 n, 1 / (2 * (j : ℝ) - 1) := by
  -- `a(n,n) = lim_J [𝒢_J(0) - 𝒢_J(n,n)]` (the limit exists by `tendsto_Dg`)
  have hA : ∀ n : ℕ, Tendsto (fun J : ℕ => Dg J n) atTop (𝓝 (potentialKernel 2 ![(n : ℤ), (n : ℤ)])) :=
    fun n => tendsto_nhds_limUnder ⟨_, tendsto_Dg n⟩
  refine ⟨fun n => ⟨_, tendsto_Dg n⟩, fun n => ⟨?_, (tendsto_Dg n).limUnder_eq⟩⟩
  -- book lines 651-658: `lim_M [D_M(n+1) - D_M(n)] = 1/(π(2n+1))`, read along `M = ⌊J/2⌋` (line 661)
  have hinc : Tendsto (fun J : ℕ => Dg J (n + 1) - Dg J n) atTop (𝓝 (1 / (π * (2 * n + 1)))) := by
    have e : (fun J : ℕ => Dg J (n + 1) - Dg J n) = fun J => Dm (J / 2) (n + 1) - Dm (J / 2) n :=
      funext fun J => by rw [Dg_eq_Dm, Dg_eq_Dm]
    rw [e]
    exact (tendsto_inc n).comp (Nat.tendsto_div_const_atTop (by norm_num))
  have e : (![(n + 1 : ℤ), (n + 1 : ℤ)] : Fin 2 → ℤ) = ![((n + 1 : ℕ) : ℤ), ((n + 1 : ℕ) : ℤ)] := by
    push_cast; rfl
  rw [e]
  exact tendsto_nhds_unique ((hA (n + 1)).sub (hA n)) hinc

end LaplacianGrowth.DiagonalPotential
