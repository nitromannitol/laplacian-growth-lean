import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Divisible.BoundedDegreeC
import LaplacianGrowth.Lattice.Properties
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Bounds

/-!
# `l.polya`: simple random walk on `ℤ^d` (`chapter-discrete-potential-theory.tex`, lines 469-528)

Proof of `l.polya` following the book: the point-mass bound `eq:point-mass-bound` (coordinates that move, binomial counts `N_i`, Chernoff
bound, Stirling's formula for the central binomial coefficient), the dichotomy by counting visits (`p^K` visits-at-least-`K+1`, `∑ p^K = 1/(1-p)`) giving transience for `d ≥ 3` and
recurrence for `d = 1, 2` (return probability `b_m` resp. `b_m²` by the rotated walks), and the strong Markov property at the returns
(independent excursions, each hitting `y` with positive probability) giving infinitely many visits.
-/

open Filter

namespace LaplacianGrowth.Polya

/-! ### The one-dimensional walk -/

/-- `q m y = P{S_m = y}` for one-dimensional simple random walk `S` started at `0`. -/
noncomputable def q : ℕ → ℤ → ℝ
  | 0, y => if y = 0 then 1 else 0
  | m + 1, y => (q m (y - 1) + q m (y + 1)) / 2

theorem q_succ (m : ℕ) (y : ℤ) : q (m + 1) y = (q m (y - 1) + q m (y + 1)) / 2 := rfl

/-- The binomial formula for `q`: the walk at time `m` is at `2k - m` with probability `C(m, k) / 2^m`, and nowhere else. -/
theorem q_closed (m : ℕ) :
    (∀ k : ℕ, q m (2 * (k : ℤ) - m) = if k ≤ m then (m.choose k : ℝ) / 2 ^ m else 0) ∧
      ∀ y : ℤ, (¬ ∃ k : ℕ, y = 2 * (k : ℤ) - m) → q m y = 0 := by
  induction m with
  | zero =>
    refine ⟨fun k => ?_, fun y hy => ?_⟩
    · cases k with
      | zero => simp [q]
      | succ k => simp [q]; omega
    · simp only [q]
      rw [if_neg]
      rintro rfl
      exact hy ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨fun k => ?_, fun y hy => ?_⟩
    · rw [q_succ]
      cases k with
      | zero =>
        have e1 : q m (2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = 0 := by
          refine h2 _ ?_
          rintro ⟨k', hk'⟩
          push_cast at hk'
          omega
        have e2 : q m (2 * ((0 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = 1 / 2 ^ m := by
          have := h1 0
          simp only [Nat.cast_zero, mul_zero, zero_sub] at this ⊢
          push_cast
          have e : -((m : ℤ) + 1) + 1 = -(m : ℤ) := by ring
          rw [e, this]
          simp
        rw [e1, e2]
        simp [pow_succ]
        field_simp
      | succ k =>
        have e1 : q m (2 * ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) - 1) = if k ≤ m then (m.choose k : ℝ) / 2 ^ m else 0 := by
          rw [← h1 k]; congr 1; push_cast; ring
        have e2 : q m (2 * ((k + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) = if k + 1 ≤ m then (m.choose (k + 1) : ℝ) / 2 ^ m else 0 := by
          rw [← h1 (k + 1)]; congr 1; push_cast; ring
        rw [e1, e2, Nat.choose_succ_succ]
        by_cases hk : k ≤ m
        · by_cases hk' : k + 1 ≤ m
          · simp only [hk, hk', if_true, Nat.succ_le_succ_iff.2 hk, Nat.cast_add, pow_succ]
            field_simp
          · have hkm : k = m := by omega
            subst hkm
            simp [Nat.choose_succ_self, pow_succ]
            field_simp
        · have hk' : ¬ k + 1 ≤ m := by omega
          have : ¬ k + 1 ≤ m + 1 := by omega
          simp [hk, hk', this]
    · have e1 : q m (y - 1) = 0 := by
        refine h2 _ ?_
        rintro ⟨k, hk⟩
        exact hy ⟨k + 1, by push_cast; omega⟩
      have e2 : q m (y + 1) = 0 := by
        refine h2 _ ?_
        rintro ⟨k, hk⟩
        exact hy ⟨k, by push_cast; omega⟩
      rw [q_succ, e1, e2]; norm_num

theorem q_nonneg (m : ℕ) (y : ℤ) : 0 ≤ q m y := by
  induction m generalizing y with
  | zero => simp only [q]; split_ifs <;> norm_num
  | succ m ih => rw [q_succ]; have := ih (y - 1); have := ih (y + 1); positivity

theorem q_le_choose_middle (m : ℕ) (y : ℤ) : q m y ≤ (m.choose (m / 2) : ℝ) / 2 ^ m := by
  by_cases h : ∃ k : ℕ, y = 2 * (k : ℤ) - m
  · obtain ⟨k, rfl⟩ := h
    rw [(q_closed m).1 k]
    split_ifs
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.choose_le_middle k m) (by positivity)
    · positivity
  · rw [(q_closed m).2 y h]; positivity

theorem q_le_one (m : ℕ) (y : ℤ) : q m y ≤ 1 := by
  refine (q_le_choose_middle m y).trans ?_
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.choose_le_two_pow m (m / 2)

/-- `b_m = 4^{-m} C(2m, m)`: the probability that the walk is back at `0` at time `2m` (book line 434). -/
noncomputable def bm (m : ℕ) : ℝ := (Nat.centralBinom m : ℝ) / 4 ^ m

theorem q_two_mul_zero (m : ℕ) : q (2 * m) 0 = bm m := by
  have := (q_closed (2 * m)).1 m
  have e : 2 * (m : ℤ) - ((2 * m : ℕ) : ℤ) = 0 := by push_cast; ring
  rw [e] at this
  rw [this, if_pos (by omega), bm, Nat.centralBinom_eq_two_mul_choose, pow_mul]
  norm_num

theorem choose_middle_le (m : ℕ) : (m.choose (m / 2) : ℝ) / 2 ^ m ≤ bm (m / 2) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m
  · have : 2 * j / 2 = j := by omega
    rw [this, bm, Nat.centralBinom_eq_two_mul_choose, pow_mul]
    norm_num
  · have : (2 * j + 1) / 2 = j := by omega
    rw [this, bm]
    have h1 : (2 * j + 1).choose j = (2 * j).choose j + (2 * j).choose (j + 1) := by
      rw [← Nat.choose_symm_half, Nat.choose_succ_succ]
    have h2 : (2 * j).choose (j + 1) ≤ (2 * j).choose j := by
      have := Nat.choose_le_middle (j + 1) (2 * j)
      have e : 2 * j / 2 = j := by omega
      rwa [e] at this
    have h3 : ((2 * j + 1).choose j : ℝ) ≤ 2 * ((2 * j).choose j : ℝ) := by
      rw [h1]; push_cast
      have : ((2 * j).choose (j + 1) : ℝ) ≤ (2 * j).choose j := by exact_mod_cast h2
      linarith
    rw [Nat.centralBinom_eq_two_mul_choose, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((2 * j + 1).choose j : ℝ) * 4 ^ j ≤ 2 * ((2 * j).choose j : ℝ) * 4 ^ j :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = ((2 * j).choose j : ℝ) * 2 ^ (2 * j + 1) := by rw [pow_succ, pow_mul]; norm_num; ring

/-! ### Stirling's formula for the central binomial coefficient (book line 436) -/

open Stirling Real in
/-- `b_m = s_{2m} / (s_m² √m)` for `m ≥ 1`, where `s_n` is Stirling's sequence. -/
theorem bm_eq_stirling {m : ℕ} (hm : 1 ≤ m) :
    bm m = stirlingSeq (2 * m) / (stirlingSeq m ^ 2 * √(m : ℝ)) := by
  have ha : (0 : ℝ) < m := by exact_mod_cast hm
  have hsa : 0 < √(m : ℝ) := Real.sqrt_pos.2 ha
  have hsq : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt ha.le
  have hfac : ((2 * m).factorial : ℝ) = (Nat.centralBinom m : ℝ) * (m.factorial : ℝ) ^ 2 := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega] at this
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast (by rw [← this]; ring)
  have h2m : √(2 * ((2 * m : ℕ) : ℝ)) = 2 * √(m : ℝ) := by
    rw [show (2 * ((2 * m : ℕ) : ℝ)) = 2 ^ 2 * m by push_cast; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : √(2 * (m : ℝ)) * √(2 * (m : ℝ)) = 2 * m := Real.mul_self_sqrt (by positivity)
  have hE : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  unfold stirlingSeq bm
  rw [h2m]
  have hp : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) = 4 ^ m * ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [show (((2 * m : ℕ) : ℝ) / Real.exp 1) = 2 * ((m : ℝ) / Real.exp 1) by push_cast; ring, mul_pow,
      pow_mul 2, ]
    norm_num
  rw [hp, hfac]
  have hq : ((m : ℝ) / Real.exp 1) ^ (2 * m) > 0 := by positivity
  have e1 : √(m : ℝ) ^ 2 = m := Real.sq_sqrt ha.le
  have e2 : √(2 * (m : ℝ)) ^ 2 = 2 * m := Real.sq_sqrt (by positivity)
  have e3 : (((m : ℝ) / Real.exp 1) ^ m) ^ 2 = ((m : ℝ) / Real.exp 1) ^ (2 * m) := by
    rw [← pow_mul, mul_comm]
  field_simp
  rw [e1, e2, e3]
  ring

open Stirling Real in
/-- `B / √(m+1) ≤ b_m ≤ A / √(m+1)` for all `m` (Stirling's formula, book line 436). -/
theorem bm_bounds : ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ m : ℕ, B / √((m : ℝ) + 1) ≤ bm m ∧ bm m ≤ A / √((m : ℝ) + 1) := by
  have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  set s1 := stirlingSeq 1 with hs1
  have hs1pos : 0 < s1 := stirlingSeq'_pos 0
  have hup : ∀ n : ℕ, 1 ≤ n → stirlingSeq n ≤ s1 := fun n hn => by
    have := stirlingSeq'_antitone (Nat.zero_le (n - 1))
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.sub_add_cancel hn, zero_add] at this
    rw [hs1]
    exact this
  have hlo : ∀ n : ℕ, 1 ≤ n → √π ≤ stirlingSeq n := fun n hn => sqrt_pi_le_stirlingSeq (by omega)
  refine ⟨max (s1 / π * √2) 1, min (√π / s1 ^ 2) 1, by positivity, ?_, fun m => ?_⟩
  · exact lt_min (by positivity) one_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [bm]
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsm : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsm1 : 0 < √((m : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hle1 : √((m : ℝ) + 1) ≤ √2 * √(m : ℝ) := by
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hle2 : √(m : ℝ) ≤ √((m : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
  have hs2m := hlo (2 * m) (by omega)
  have hs2mu := hup (2 * m) (by omega)
  have hsm_lo := hlo m hm
  have hsm_up := hup m hm
  have hsmp : 0 < stirlingSeq m := lt_of_lt_of_le hpi hsm_lo
  rw [bm_eq_stirling hm]
  constructor
  · -- lower bound
    have h1 : √π / (s1 ^ 2 * √(m : ℝ)) ≤ stirlingSeq (2 * m) / (stirlingSeq m ^ 2 * √(m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : stirlingSeq m ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ hsmp.le hsm_up 2
      nlinarith [mul_le_mul_of_nonneg_right hs2m (by positivity : (0 : ℝ) ≤ stirlingSeq m ^ 2 * √(m : ℝ)),
        mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ √π * √(m : ℝ))]
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ hsm1 (by positivity)]
    have hmin : min (√π / s1 ^ 2) 1 ≤ √π / s1 ^ 2 := min_le_left _ _
    calc min (√π / s1 ^ 2) 1 * (s1 ^ 2 * √(m : ℝ)) ≤ √π / s1 ^ 2 * (s1 ^ 2 * √(m : ℝ)) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
      _ = √π * √(m : ℝ) := by field_simp
      _ ≤ √π * √((m : ℝ) + 1) := mul_le_mul_of_nonneg_left hle2 hpi.le
  · -- upper bound
    have hπ : π ≤ stirlingSeq m ^ 2 := by
      have := pow_le_pow_left₀ hpi.le hsm_lo 2
      rwa [Real.sq_sqrt Real.pi_pos.le] at this
    have h1 : stirlingSeq (2 * m) / (stirlingSeq m ^ 2 * √(m : ℝ)) ≤ s1 / (π * √(m : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul hs2mu hπ Real.pi_pos.le hs1pos.le, hsm]
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hsm1]
    have hmax : s1 / π * √2 ≤ max (s1 / π * √2) 1 := le_max_left _ _
    calc s1 * √((m : ℝ) + 1) ≤ s1 * (√2 * √(m : ℝ)) := mul_le_mul_of_nonneg_left hle1 hs1pos.le
      _ = (s1 / π * √2) * (π * √(m : ℝ)) := by field_simp
      _ ≤ max (s1 / π * √2) 1 * (π * √(m : ℝ)) := mul_le_mul_of_nonneg_right hmax (by positivity)

/-- The one-dimensional kernel decays like `m^{-1/2}`: `q m y ≤ A / √(m+1)` (book lines 494-497: unimodality of the binomial
coefficients and, for odd `m`, conditioning on the last step). -/
theorem q_le_sqrt : ∃ A : ℝ, 0 < A ∧ ∀ (m : ℕ) (y : ℤ), q m y ≤ A / Real.sqrt ((m : ℝ) + 1) := by
  obtain ⟨A, B, hA, hB, hb⟩ := bm_bounds
  refine ⟨A * Real.sqrt 2, by positivity, fun m y => ?_⟩
  refine (q_le_choose_middle m y).trans ((choose_middle_le m).trans ((hb (m / 2)).2.trans ?_))
  have h1 : Real.sqrt ((m : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (((m / 2 : ℕ) : ℝ) + 1) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by
      have : m ≤ 2 * (m / 2) + 1 := by omega
      exact_mod_cast this
    linarith
  have hp : 0 < Real.sqrt (((m / 2 : ℕ) : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hp' : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  rw [div_le_div_iff₀ hp hp']
  calc A * Real.sqrt ((m : ℝ) + 1) ≤ A * (Real.sqrt 2 * Real.sqrt (((m / 2 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left h1 hA.le
    _ = A * Real.sqrt 2 * Real.sqrt (((m / 2 : ℕ) : ℝ) + 1) := by ring

/-- The return probability of the one-dimensional walk is at least `B / √(m+1)` at time `2m` (book line 521). -/
theorem q_two_mul_ge : ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ, B / Real.sqrt ((m : ℝ) + 1) ≤ q (2 * m) 0 := by
  obtain ⟨A, B, hA, hB, hb⟩ := bm_bounds
  exact ⟨B, hB, fun m => by rw [q_two_mul_zero]; exact (hb m).1⟩

/-! ### The walk on `ℤ^d`: conditioning on the coordinates that move (book lines 498-501) -/

section Lattice

variable {d : ℕ}

/-- `N_i(γ)`: the number of steps among those listed in `γ` that change the `i`th coordinate. -/
def Ncount {n : ℕ} (γ : Fin n → Fin d) (i : Fin d) : ℕ := ∑ k, if γ k = i then 1 else 0

theorem Ncount_cons {n : ℕ} (j : Fin d) (γ : Fin n → Fin d) (i : Fin d) :
    Ncount (Fin.cons j γ : Fin (n + 1) → Fin d) i = Ncount γ i + if j = i then 1 else 0 := by
  unfold Ncount
  rw [Fin.sum_univ_succ]
  simp [add_comm]

/-- Given the sequence of coordinates that move, the coordinates of `X_n` are independent one-dimensional walks, run for `N_i` steps. -/
noncomputable def Phi {n : ℕ} (γ : Fin n → Fin d) (x : Fin d → ℤ) : ℝ := ∏ i, q (Ncount γ i) (x i)

/-- `P_0{X_n = x}` for simple random walk on `ℤ^d`, as an average over the sequence of coordinates that move (book lines 498-501). -/
noncomputable def Fker (d n : ℕ) (x : Fin d → ℤ) : ℝ := (1 / (d : ℝ) ^ n) * ∑ γ : Fin n → Fin d, Phi γ x

theorem Phi_nonneg {n : ℕ} (γ : Fin n → Fin d) (x : Fin d → ℤ) : 0 ≤ Phi γ x :=
  Finset.prod_nonneg fun _ _ => q_nonneg _ _

theorem Fker_nonneg (n : ℕ) (x : Fin d → ℤ) : 0 ≤ Fker d n x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun γ _ => Phi_nonneg γ x)

theorem prod_step (N' : Fin d → ℕ) (x : Fin d → ℤ) (j : Fin d) :
    ∏ i, q (N' i + if j = i then 1 else 0) (x i) =
      ((∏ i, q (N' i) ((x - (Pi.single j 1 : Fin d → ℤ)) i)) + ∏ i, q (N' i) ((x + (Pi.single j 1 : Fin d → ℤ)) i)) / 2 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => q (N' i) ((x + (Pi.single j 1 : Fin d → ℤ)) i)) (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, q (N' i + if j = i then 1 else 0) (x i) =
      ∏ i ∈ Finset.univ.erase j, q (N' i) ((x - (Pi.single j 1 : Fin d → ℤ)) i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    simp [hij]
  have h2 : ∏ i ∈ Finset.univ.erase j, q (N' i + if j = i then 1 else 0) (x i) =
      ∏ i ∈ Finset.univ.erase j, q (N' i) ((x + (Pi.single j 1 : Fin d → ℤ)) i) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    simp [hij]
  rw [← h1, ← h2]
  simp only [if_true, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, q_succ]
  ring

theorem Fker_succ (n : ℕ) (x : Fin d → ℤ) :
    Fker d (n + 1) x = (1 / (2 * (d : ℝ))) * ∑ i : Fin d, (Fker d n (x + Pi.single i 1) + Fker d n (x - Pi.single i 1)) := by
  unfold Fker
  have hsum : ∑ γ : Fin (n + 1) → Fin d, Phi γ x =
      ∑ j : Fin d, ∑ γ : Fin n → Fin d, Phi (Fin.cons j γ : Fin (n + 1) → Fin d) x := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin d)).sum_comp, Fintype.sum_prod_type]
    rfl
  have hstep : ∀ (j : Fin d) (γ : Fin n → Fin d), Phi (Fin.cons j γ : Fin (n + 1) → Fin d) x =
      (Phi γ (x - Pi.single j 1) + Phi γ (x + Pi.single j 1)) / 2 := by
    intro j γ
    unfold Phi
    simp only [Ncount_cons]
    exact prod_step (fun i => Ncount γ i) x j
  rw [hsum]
  simp only [hstep]
  have e : ∑ j : Fin d, ∑ γ : Fin n → Fin d, (Phi γ (x - Pi.single j 1) + Phi γ (x + Pi.single j 1)) / 2 =
      ((∑ j : Fin d, ∑ γ : Fin n → Fin d, Phi γ (x - Pi.single j 1)) +
        ∑ j : Fin d, ∑ γ : Fin n → Fin d, Phi γ (x + Pi.single j 1)) / 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
  rw [e]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  have hd' : (d : ℝ) ≠ 0 := by positivity
  simp only [← Finset.mul_sum, Finset.sum_add_distrib]
  rw [pow_succ]
  field_simp
  ring

/-! ### Identification with the random walk -/

open DiracPlusOne in
/-- Any nonnegative solution of the forward equation started at `δ_0` is the law of the walk: `P_w{X_n = x} = f_n(x - w)`. -/
theorem pj_zd_eq (hd : 1 ≤ d) (f : ℕ → (Fin d → ℤ) → ℝ) (hf0 : ∀ x, f 0 x = if x = 0 then 1 else 0)
    (hnn : ∀ n x, 0 ≤ f n x)
    (hrec : ∀ n x, f (n + 1) x = (1 / (2 * (d : ℝ))) * ∑ i : Fin d, (f n (x + Pi.single i 1) + f n (x - Pi.single i 1))) :
    ∀ (n : ℕ) (w x : Fin d → ℤ), pj (zd d) n w x = ENNReal.ofReal (f n (x - w)) := by
  have hdeg : ∀ x : Fin d → ℤ, 0 < (zd d).deg x := fun x => by
    show 0 < 2 * d
    omega
  have hd0 : (0 : ℝ) < 2 * d := by positivity
  intro n
  induction n with
  | zero =>
    intro w x
    rw [pj_zero, hf0]
    by_cases h : w = x
    · subst h; simp
    · have : x - w ≠ 0 := fun h' => h (sub_eq_zero.1 h').symm
      simp [h, this]
  | succ n ih =>
    intro w x
    rw [pj_succ_last (zd d) (zd_isSimple d) (zd_isSymmetric d) hdeg n w x]
    have hinv : ∀ y : Fin d → ℤ, (((zd d).deg y : ℕ) : ENNReal)⁻¹ = ENNReal.ofReal (1 / (2 * (d : ℝ))) := by
      intro y
      have h2 : (zd d).deg y = 2 * d := rfl
      rw [h2, ENNReal.ofReal_div_of_pos hd0, ENNReal.ofReal_one]
      have : ENNReal.ofReal (2 * (d : ℝ)) = ((2 * d : ℕ) : ENNReal) := by
        rw [show (2 * (d : ℝ)) = ((2 * d : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      rw [this, one_div]
    have hterm : ∀ k : Fin ((zd d).deg x), pj (zd d) n w ((zd d).head x k) * (((zd d).deg ((zd d).head x k) : ℕ) : ENNReal)⁻¹ =
        ENNReal.ofReal (f n ((zd d).head x k - w) / (2 * d)) := by
      intro k
      rw [ih w _]
      rw [hinv, ← ENNReal.ofReal_mul (hnn n _)]
      congr 1
      ring
    simp only [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => div_nonneg (hnn n _) hd0.le)]
    congr 1
    rw [zdAux_sum_two d ((zd d).deg x) rfl (fun k => f n ((zd d).head x k - w) / (2 * d)), hrec]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [zdAux_head_castAdd, zdAux_head_natAdd, add_sub_right_comm, sub_right_comm]
    ring_nf

end Lattice

/-! ### The point-mass bound (`eq:point-mass-bound`, book lines 494-512) -/

section Local

variable {d : ℕ}

theorem sum_exp_neg_Ncount (n : ℕ) (i : Fin d) :
    ∑ γ : Fin n → Fin d, Real.exp (-(Ncount γ i : ℝ)) = ((d : ℝ) - 1 + Real.exp (-1)) ^ n := by
  have h1 : ∀ γ : Fin n → Fin d, Real.exp (-(Ncount γ i : ℝ)) = ∏ k, (if γ k = i then Real.exp (-1) else 1) := by
    intro γ
    unfold Ncount
    push_cast
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    split_ifs <;> simp
  simp_rw [h1]
  have := Finset.sum_prod_piFinset (Finset.univ : Finset (Fin d)) (fun (_ : Fin n) (j : Fin d) => if j = i then Real.exp (-1) else 1)
  simp only [Fintype.piFinset_univ] at this
  rw [this]
  have h2 : ∀ j : Fin d, (if j = i then Real.exp (-1) else 1) = 1 + (if j = i then Real.exp (-1) - 1 else 0) := by
    intro j; split_ifs <;> ring
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  simp_rw [h2]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

/-- Counting form of the Chernoff bound for the number `N_i` of steps in direction `i` (book lines 503-509). -/
theorem card_bad_le (n : ℕ) (i : Fin d) :
    ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) ≤
      Real.exp (n / (2 * d)) * ((d : ℝ) - 1 + Real.exp (-1)) ^ n := by
  rw [← sum_exp_neg_Ncount n i, Finset.mul_sum]
  refine Finset.sum_le_sum fun γ _ => ?_
  split_ifs with h
  · rw [← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  · positivity

theorem exp_one_gt_two : (2 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9
  linarith

/-- `P{N_i < n/(2d)} ≤ e^{-c n / d}` with `c = 1/2 - e^{-1}` (book lines 506-512). -/
theorem chernoff_bound (hd : 1 ≤ d) (n : ℕ) (i : Fin d) :
    (1 / (d : ℝ) ^ n) * ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) ≤
      Real.exp (-((1 / 2 - Real.exp (-1)) / d) * n) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he : Real.exp (-1) < 1 := by
    rw [Real.exp_neg]; exact inv_lt_one_of_one_lt₀ (by have := exp_one_gt_two; linarith)
  have he0 := Real.exp_pos (-1)
  have h1 : (1 / (d : ℝ) ^ n) * (Real.exp (n / (2 * d)) * ((d : ℝ) - 1 + Real.exp (-1)) ^ n) =
      Real.exp (n / (2 * d)) * (1 - (1 - Real.exp (-1)) / d) ^ n := by
    have : (1 - (1 - Real.exp (-1)) / d) = ((d : ℝ) - 1 + Real.exp (-1)) / d := by field_simp; ring
    rw [this, div_pow]; field_simp
  have h2 : (1 - (1 - Real.exp (-1)) / d) ^ n ≤ Real.exp (-((1 - Real.exp (-1)) / d)) ^ n := by
    refine pow_le_pow_left₀ ?_ ?_ n
    · have : (1 - Real.exp (-1)) / d ≤ 1 := by
        rw [div_le_one hd0]
        have : (1 : ℝ) ≤ d := by exact_mod_cast hd
        linarith
      linarith
    · have := Real.add_one_le_exp (-((1 - Real.exp (-1)) / d)); linarith
  calc (1 / (d : ℝ) ^ n) * ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0)
      ≤ (1 / (d : ℝ) ^ n) * (Real.exp (n / (2 * d)) * ((d : ℝ) - 1 + Real.exp (-1)) ^ n) :=
        mul_le_mul_of_nonneg_left (card_bad_le n i) (by positivity)
    _ = Real.exp (n / (2 * d)) * (1 - (1 - Real.exp (-1)) / d) ^ n := h1
    _ ≤ Real.exp (n / (2 * d)) * Real.exp (-((1 - Real.exp (-1)) / d)) ^ n :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (-((1 / 2 - Real.exp (-1)) / d) * n) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        field_simp
        ring

theorem exp_decay_le (a : ℝ) (ha : 0 < a) (k : ℕ) (n : ℕ) (hn : 1 ≤ n) :
    Real.exp (-(a * n)) ≤ (k.factorial : ℝ) / a ^ k * ((n : ℝ) ^ k)⁻¹ := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h := Real.pow_div_factorial_le_exp (a * n) (by positivity) k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hpos : 0 < (a * n) ^ k / k.factorial := by positivity
  rw [Real.exp_neg]
  refine (inv_anti₀ hpos h).trans (le_of_eq ?_)
  rw [inv_div, mul_pow]
  field_simp

/-- The pointwise bound for the product of one-dimensional kernels when all `N_i ≥ n/(2d)` (book lines 498-501). -/
theorem Phi_le_of_good (hd : 1 ≤ d) {A : ℝ} (hA : 0 < A) (hq : ∀ (m : ℕ) (y : ℤ), q m y ≤ A / Real.sqrt ((m : ℝ) + 1))
    {n : ℕ} (hn : 1 ≤ n) (γ : Fin n → Fin d) (x : Fin d → ℤ) (hg : ∀ i, (n : ℝ) / (2 * d) ≤ Ncount γ i) :
    Phi γ x ≤ (A * Real.sqrt (2 * d) / Real.sqrt n) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < (n : ℝ) / (2 * d) := by positivity
  calc Phi γ x ≤ ∏ _i : Fin d, (A * Real.sqrt (2 * d) / Real.sqrt n) := by
        refine Finset.prod_le_prod (fun _ _ => q_nonneg _ _) fun i _ => ?_
        refine (hq _ _).trans ?_
        have h1 : Real.sqrt ((n : ℝ) / (2 * d)) ≤ Real.sqrt ((Ncount γ i : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith [hg i])
        have h2 : Real.sqrt ((n : ℝ) / (2 * d)) = Real.sqrt n / Real.sqrt (2 * d) := Real.sqrt_div hn0.le _
        have h3 : 0 < Real.sqrt ((n : ℝ) / (2 * d)) := Real.sqrt_pos.2 hpos
        calc A / Real.sqrt ((Ncount γ i : ℝ) + 1) ≤ A / Real.sqrt ((n : ℝ) / (2 * d)) :=
              div_le_div_of_nonneg_left hA.le h3 h1
          _ = A * Real.sqrt (2 * d) / Real.sqrt n := by
              rw [h2]
              have : 0 < Real.sqrt (2 * (d : ℝ)) := Real.sqrt_pos.2 (by positivity)
              have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
              field_simp
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem Phi_le_one {n : ℕ} (γ : Fin n → Fin d) (x : Fin d → ℤ) : Phi γ x ≤ 1 :=
  Finset.prod_le_one (fun _ _ => q_nonneg _ _) fun _ _ => q_le_one _ _

/-- The point-mass bound for the kernel `F_n`, in the form `C n^{-d/2}`. -/
theorem Fker_le (hd : 1 ≤ d) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin d → ℤ,
    Fker d n x ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  obtain ⟨A, hA, hq⟩ := q_le_sqrt
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := 1 / 2 - Real.exp (-1) with hc
  have hc0 : 0 < c := by
    have : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have := exp_one_gt_two
      rw [inv_lt_comm₀ (by positivity) (by norm_num)]
      · norm_num; linarith
    linarith
  set a : ℝ := c / d with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := (A * Real.sqrt (2 * d)) ^ d with hK
  have hK0 : 0 < K := by positivity
  set E : ℝ := (d.factorial : ℝ) / a ^ d with hE
  have hE0 : 0 < E := by positivity
  refine ⟨K + d * E, by positivity, fun n hn x => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set G : ℝ := (A * Real.sqrt (2 * d) / Real.sqrt n) ^ d with hG
  have hG0 : 0 ≤ G := by positivity
  have hGeq : G = K * (n : ℝ) ^ (-(d : ℝ) / 2) := by
    rw [hG, hK, div_pow]
    have : ((n : ℝ) ^ (-(d : ℝ) / 2)) = (Real.sqrt n ^ d)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le, ← Real.rpow_neg (by positivity)]
      congr 1; ring
    rw [this, div_eq_mul_inv]
  -- the exponential tail
  have htail : ∀ i : Fin d, (1 / (d : ℝ) ^ n) * ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) ≤
      E * (n : ℝ) ^ (-(d : ℝ) / 2) := by
    intro i
    refine (chernoff_bound hd n i).trans ?_
    have h1 : -((1 / 2 - Real.exp (-1)) / d) * n = -(a * n) := by rw [ha, hc]; ring
    rw [h1]
    refine (exp_decay_le a ha0 d n hn).trans ?_
    rw [hE]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : ((n : ℝ) ^ d)⁻¹ = (n : ℝ) ^ (-(d : ℝ)) := by
      rw [Real.rpow_neg hn0.le, Real.rpow_natCast]
    rw [this]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  -- split the sum
  have hpt : ∀ γ : Fin n → Fin d, Phi γ x ≤ G + ∑ i : Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) := by
    intro γ
    have hnn : 0 ≤ ∑ i : Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    by_cases hg : ∀ i, (n : ℝ) / (2 * d) ≤ Ncount γ i
    · have := Phi_le_of_good hd hA hq hn γ x hg
      linarith
    · obtain ⟨i, hi⟩ := not_forall.1 hg
      have hi' : (Ncount γ i : ℝ) < n / (2 * d) := not_le.1 hi
      have : (1 : ℝ) ≤ ∑ i : Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) := by
        calc (1 : ℝ) = if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0 := by rw [if_pos hi']
          _ ≤ _ := Finset.single_le_sum (f := fun i : Fin d => if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0)
                (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ i)
      linarith [Phi_le_one γ x]
  have hsum : ∑ γ : Fin n → Fin d, Phi γ x ≤ (d : ℝ) ^ n * G +
      ∑ i : Fin d, ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) := by
    calc ∑ γ : Fin n → Fin d, Phi γ x
        ≤ ∑ γ : Fin n → Fin d, (G + ∑ i : Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum fun γ _ => hpt γ
      _ = (d : ℝ) ^ n * G + ∑ i : Fin d, ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
          simp [Finset.sum_const]
  unfold Fker
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  calc 1 / (d : ℝ) ^ n * ∑ γ : Fin n → Fin d, Phi γ x
      ≤ 1 / (d : ℝ) ^ n * ((d : ℝ) ^ n * G +
          ∑ i : Fin d, ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = G + ∑ i : Fin d, (1 / (d : ℝ) ^ n) * ∑ γ : Fin n → Fin d, (if (Ncount γ i : ℝ) < n / (2 * d) then (1 : ℝ) else 0) := by
        rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ hdn.ne', one_mul, Finset.mul_sum]
    _ ≤ G + ∑ _i : Fin d, E * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        exact add_le_add_right (Finset.sum_le_sum fun i _ => htail i) G
    _ = (K + d * E) * (n : ℝ) ^ (-(d : ℝ) / 2) := by
        rw [hGeq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

theorem Fker_zero (x : Fin d → ℤ) : Fker d 0 x = if x = 0 then 1 else 0 := by
  unfold Fker Phi Ncount
  simp only [pow_zero, div_one, one_mul, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
    Finset.sum_empty, q]
  by_cases h : x = 0
  · simp [h]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra hcon
      exact h (funext fun i => by simpa using not_exists.1 hcon i)
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

open DiracPlusOne in
/-- The law of the walk on `ℤ^d` at time `n` is the kernel `F_n` (65beea4 lines 498-501).
FILL (65beea4 lines 498-501, "Given `N_1,…,N_d`, the coordinates of `X_n` are independent, and the `i`th has the law of
one-dimensional simple random walk at time `N_i`"): the book states the conditional law without proof. Here the mixture
`Fker` over the sequences of moving coordinates is identified with the law of `X_n` as the solution of the forward
equation started at `δ_0` (`pj_zd_eq`), whose one-step recursion (`Fker_succ`, `prod_step`) is the uniform choice of
the coordinate and of the sign. -/
theorem pj_zd_Fker (hd : 1 ≤ d) (n : ℕ) (w x : Fin d → ℤ) :
    pj (zd d) n w x = ENNReal.ofReal (Fker d n (x - w)) :=
  pj_zd_eq hd (Fker d) Fker_zero Fker_nonneg Fker_succ n w x

open DiracPlusOne in
/-- `eq:point-mass-bound` (book lines 474-481): `sup_x P_0{X_n = x} ≤ C_d n^{-d/2}`. -/
theorem point_mass_bound (hd : 1 ≤ d) : ∃ C : ℝ, ∀ (n : ℕ), 1 ≤ n → ∀ x : Fin d → ℤ,
    (driverLaw {ω | (zd d).walkPath 0 ω n = x}).toReal ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) := by
  obtain ⟨C, -, hC⟩ := Fker_le hd
  refine ⟨C, fun n hn x => ?_⟩
  have h : driverLaw {ω | (zd d).walkPath 0 ω n = x} = pj (zd d) n 0 x := rfl
  rw [h, pj_zd_Fker hd, ENNReal.toReal_ofReal (Fker_nonneg _ _), sub_zero]
  exact hC n hn x


end Local

/-! ### Excursions and the strong Markov property at returns (book lines 522-527)

An excursion from `x` is the piece of the path between two successive visits to `x`.  The `K`-fold iteration `iter` is the event that the walk
makes `K` successive excursions, each avoiding the set `D`; by the Markov property at the (fixed, summed over) return time its probability is the
`K`th power of the probability of one excursion avoiding `D`. -/

section Excursions

open MeasureTheory

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] (G : Digraph V)

/-- `m` is the first return time of the walk from `x` to `x`, and the walk avoids `D` before time `m`. -/
def exc (x : V) (D : Set V) (m : ℕ) : Set (ℕ → ℝ) :=
  {ω | 1 ≤ m ∧ G.walkPath x ω m = x ∧ (∀ t, 1 ≤ t → t < m → G.walkPath x ω t ≠ x) ∧
    ∀ t, t < m → G.walkPath x ω t ∉ D}

/-- `iter K`: the walk from `x` makes `K` successive excursions from `x`, each avoiding `D`. -/
def iter (x : V) (D : Set V) : ℕ → Set (ℕ → ℝ)
  | 0 => Set.univ
  | K + 1 => ⋃ m : ℕ, exc G x D m ∩ shiftDrivers m ⁻¹' iter x D K

omit [DecidableEq V] in
theorem measurableSet_exc (x : V) {D : Set V} (hD : MeasurableSet D) (m : ℕ) :
    MeasurableSet[driverSigma m] (exc G x D m) := by
  letI : MeasurableSpace (ℕ → ℝ) := driverSigma m
  have hk : ∀ t ≤ m, Measurable fun ω : ℕ → ℝ => G.walkPath x ω t := fun t ht =>
    BoundedDegreeC.measurable_walkPath_sigma G x ht
  have h1 : MeasurableSet {ω : ℕ → ℝ | G.walkPath x ω m = x} := hk m le_rfl (measurableSet_singleton x)
  have h2 : MeasurableSet {ω : ℕ → ℝ | ∀ t, 1 ≤ t → t < m → G.walkPath x ω t ≠ x} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun htm => ?_
    exact hk t htm.le (measurableSet_singleton x).compl
  have h3 : MeasurableSet {ω : ℕ → ℝ | ∀ t, t < m → G.walkPath x ω t ∉ D} := by
    simp only [Set.setOf_forall]
    refine MeasurableSet.iInter fun t => MeasurableSet.iInter fun htm => ?_
    exact hk t htm.le hD.compl
  exact (MeasurableSet.const (1 ≤ m)).inter (h1.inter (h2.inter h3))

omit [DecidableEq V] in
theorem measurableSet_iter (x : V) {D : Set V} (hD : MeasurableSet D) (K : ℕ) : MeasurableSet (iter G x D K) := by
  induction K with
  | zero => exact MeasurableSet.univ
  | succ K ih =>
    exact MeasurableSet.iUnion fun m =>
      (walkSM_driverSigma_le m _ (measurableSet_exc G x hD m)).inter ((measurable_shiftDrivers m) ih)

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] in
theorem disjoint_exc (x : V) (D : Set V) {m m' : ℕ} (h : m ≠ m') : Disjoint (exc G x D m) (exc G x D m') := by
  rw [Set.disjoint_left]
  rintro ω ⟨hm1, hmx, hmt, hmD⟩ ⟨hm1', hmx', hmt', hmD'⟩
  rcases lt_or_gt_of_ne h with hlt | hlt
  · exact hmt' m hm1 hlt hmx
  · exact hmt m' hm1' hlt hmx'

omit [DecidableEq V] in
/-- The Markov property at the first return time (a countable disjoint union of fixed times). -/
theorem driverLaw_iter_succ (x : V) {D : Set V} (hD : MeasurableSet D) (K : ℕ) :
    driverLaw (iter G x D (K + 1)) = driverLaw (⋃ m, exc G x D m) * driverLaw (iter G x D K) := by
  have hK : MeasurableSet (iter G x D K) := measurableSet_iter G x hD K
  have hex : ∀ m, MeasurableSet (exc G x D m) := fun m => walkSM_driverSigma_le m _ (measurableSet_exc G x hD m)
  have e : iter G x D (K + 1) = ⋃ m, exc G x D m ∩ shiftDrivers m ⁻¹' iter G x D K := rfl
  rw [e, measure_iUnion (fun m m' h => Disjoint.mono Set.inter_subset_left Set.inter_subset_left (disjoint_exc G x D h))
      (fun m => (hex m).inter ((measurable_shiftDrivers m) hK)),
    measure_iUnion (fun m m' h => disjoint_exc G x D h) hex, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun m => driverLaw_inter_preimage_shiftDrivers m _ (measurableSet_exc G x hD m) _ hK

omit [DecidableEq V] in
theorem driverLaw_iter (x : V) {D : Set V} (hD : MeasurableSet D) (K : ℕ) :
    driverLaw (iter G x D K) = driverLaw (⋃ m, exc G x D m) ^ K := by
  induction K with
  | zero => simp [iter]
  | succ K ih => rw [driverLaw_iter_succ G x hD, ih, pow_succ']

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] in
/-- After a visit to `x` at time `s`, the shifted walk from `x` is the continuation of the path. -/
theorem walkPath_shift (x : V) (ω : ℕ → ℝ) {s : ℕ} (hs : G.walkPath x ω s = x) (t : ℕ) :
    G.walkPath x (shiftDrivers s ω) t = G.walkPath x ω (s + t) := by
  rw [G.walkPath_add, hs]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] in
theorem infinite_shift (x : V) (ω : ℕ → ℝ) {s : ℕ} (hs : G.walkPath x ω s = x)
    (h : {k | G.walkPath x ω k = x}.Infinite) : {k | G.walkPath x (shiftDrivers s ω) k = x}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨k, hk, hak⟩ := h.exists_gt (a + s)
  refine ⟨k - s, ?_, by omega⟩
  show G.walkPath x (shiftDrivers s ω) (k - s) = x
  rw [walkPath_shift G x ω hs, show s + (k - s) = k by omega]
  exact hk

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] in
/-- `K` excursions from `x` mean that there is a visit to `x` at some time `≥ K`. -/
theorem exists_return_of_mem_iter (x : V) (D : Set V) :
    ∀ (K : ℕ) (ω : ℕ → ℝ), ω ∈ iter G x D K → ∃ k, K ≤ k ∧ G.walkPath x ω k = x := by
  intro K
  induction K with
  | zero => intro ω _; exact ⟨0, le_rfl, rfl⟩
  | succ K ih =>
    intro ω hω
    simp only [iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage] at hω
    obtain ⟨m, ⟨hm1, hmx, -, -⟩, hs⟩ := hω
    obtain ⟨k, hk, hkx⟩ := ih _ hs
    refine ⟨m + k, by omega, ?_⟩
    rw [G.walkPath_add, hmx]
    exact hkx

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- A path that avoids `D` and returns to `x` infinitely often makes `K` excursions avoiding `D`, for every `K`. -/
theorem mem_iter_of_infinite (x : V) (D : Set V) :
    ∀ (K : ℕ) (ω : ℕ → ℝ), (∀ t, G.walkPath x ω t ∉ D) → {k | G.walkPath x ω k = x}.Infinite → ω ∈ iter G x D K := by
  intro K
  induction K with
  | zero => intros; trivial
  | succ K ih =>
    intro ω hD hinf
    have hex : ∃ m, 1 ≤ m ∧ G.walkPath x ω m = x := by
      obtain ⟨m, hm, hlt⟩ := hinf.exists_gt 0
      exact ⟨m, hlt, hm⟩
    have hm := Nat.find_spec hex
    have hmin : ∀ t, 1 ≤ t → t < Nat.find hex → G.walkPath x ω t ≠ x := fun t h1 h2 h3 =>
      Nat.find_min hex h2 ⟨h1, h3⟩
    simp only [iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨Nat.find hex, ⟨hm.1, hm.2, hmin, fun t _ => hD t⟩, ih _ ?_ (infinite_shift G x ω hm.2 hinf)⟩
    intro t
    rw [walkPath_shift G x ω hm.2]
    exact hD _

omit [MeasurableSpace V] [MeasurableSingletonClass V] [DecidableEq V] in
theorem iUnion_exc_empty (x : V) :
    (⋃ m, exc G x ∅ m) = {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = x} := by
  classical
  ext ω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨m, hm1, hmx, -, -⟩
    exact ⟨m, hm1, hmx⟩
  · intro hex
    have hm := Nat.find_spec hex
    exact ⟨Nat.find hex, hm.1, hm.2, fun t h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩, fun t _ => Set.notMem_empty _⟩

end Excursions

section VisitCount

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] (G : Digraph V)

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- `K` successive excursions are exactly `K + 1` visits to `x` (counting the visit at time `0`). -/
theorem mem_iter_iff_encard (x : V) (K : ℕ) :
    ∀ ω : ℕ → ℝ, ω ∈ iter G x ∅ K ↔ ((K : ℕ∞) + 1 ≤ {k | G.walkPath x ω k = x}.encard) := by
  induction K with
  | zero =>
    intro ω
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    rw [Nat.cast_zero, zero_add, ← Set.encard_singleton (0 : ℕ)]
    exact Set.encard_le_encard (Set.singleton_subset_iff.2 rfl)
  | succ K ih =>
    intro ω
    constructor
    · intro hω
      simp only [iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage] at hω
      obtain ⟨m, ⟨hm1, hmx, -, -⟩, hs⟩ := hω
      have h1 := (ih _).1 hs
      have hsub : insert 0 ((fun t => m + t) '' {k | G.walkPath x (shiftDrivers m ω) k = x}) ⊆
          {k | G.walkPath x ω k = x} := by
        intro t ht
        rcases ht with rfl | ⟨s, hs', rfl⟩
        · rfl
        · show G.walkPath x ω (m + s) = x
          rw [← walkPath_shift G x ω hmx s]; exact hs'
      have h0 : (0 : ℕ) ∉ (fun t => m + t) '' {k | G.walkPath x (shiftDrivers m ω) k = x} := by
        rintro ⟨s, -, hs0⟩; simp only at hs0; omega
      calc (((K + 1 : ℕ) : ℕ∞) + 1) = ((K : ℕ∞) + 1) + 1 := by push_cast; ring
        _ ≤ {k | G.walkPath x (shiftDrivers m ω) k = x}.encard + 1 := by gcongr
        _ = (insert 0 ((fun t => m + t) '' {k | G.walkPath x (shiftDrivers m ω) k = x})).encard := by
          rw [Set.encard_insert_of_notMem h0, (add_right_injective m).injOn.encard_image]
        _ ≤ _ := Set.encard_le_encard hsub
    · intro h
      have hex : ∃ m, 1 ≤ m ∧ G.walkPath x ω m = x := by
        by_contra hno
        push Not at hno
        have hle : {k | G.walkPath x ω k = x}.encard ≤ 1 := by
          rw [Set.encard_le_one_iff]
          intro a b ha hb
          have h0 : ∀ c, c ∈ {k | G.walkPath x ω k = x} → c = 0 := fun c hc => by
            by_contra hc0; exact hno c (by omega) hc
          rw [h0 a ha, h0 b hb]
        have h2 := h.trans hle
        have h3 : (((K + 1 + 1 : ℕ)) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by push_cast; exact h2
        have := Nat.cast_le.1 h3
        omega
      have hm := Nat.find_spec hex
      have hmin : ∀ t, 1 ≤ t → t < Nat.find hex → G.walkPath x ω t ≠ x := fun t h1 h2 h3 =>
        Nat.find_min hex h2 ⟨h1, h3⟩
      simp only [iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨Nat.find hex, ⟨hm.1, hm.2, hmin, fun t _ => Set.notMem_empty _⟩, (ih _).2 ?_⟩
      have hsub : {k | G.walkPath x ω k = x} ⊆
          insert 0 ((fun t => Nat.find hex + t) '' {k | G.walkPath x (shiftDrivers (Nat.find hex) ω) k = x}) := by
        intro t ht
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · right
          have hge : Nat.find hex ≤ t := by
            by_contra hlt
            exact hmin t (by omega) (by omega) ht
          refine ⟨t - Nat.find hex, ?_, by simp only; omega⟩
          show G.walkPath x (shiftDrivers (Nat.find hex) ω) (t - Nat.find hex) = x
          rw [walkPath_shift G x ω hm.2, show Nat.find hex + (t - Nat.find hex) = t by omega]
          exact ht
      have h2 : (((K + 1 : ℕ) : ℕ∞) + 1) ≤ {k | G.walkPath x (shiftDrivers (Nat.find hex) ω) k = x}.encard + 1 :=
        h.trans ((Set.encard_le_encard hsub).trans
          ((Set.encard_insert_le _ _).trans (add_le_add (Set.encard_image_le _ _) le_rfl)))
      rw [ENat.add_le_add_iff_right (by simp)] at h2
      exact h2

theorem encard_tail (e : ℕ∞) : {K : ℕ | (K : ℕ∞) + 1 ≤ e}.encard = e := by
  induction e using ENat.recTopCoe with
  | top =>
    have : {K : ℕ | (K : ℕ∞) + 1 ≤ ⊤} = Set.univ := by ext; simp
    rw [this, Set.encard_univ]; simp
  | coe m =>
    have : {K : ℕ | (K : ℕ∞) + 1 ≤ (m : ℕ∞)} = Set.Iio m := by
      ext K
      simp only [Set.mem_setOf_eq, Set.mem_Iio]
      exact_mod_cast Nat.succ_le_iff.symm
    rw [this, ← Finset.coe_range, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- The expected number of visits is `∑_K p^K` (book lines 480-484): the walk visits its start at least `K + 1` times with probability
`p^K` (`K` successive excursions, `driverLaw_iter`), and the number of visits is the sum over `K` of the indicators of these events. -/
theorem tsum_pj_eq_tsum_pow (x : V) :
    ∑' n, DiracPlusOne.pj G n x x = ∑' K : ℕ, (driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = x}) ^ K := by
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → ℝ | G.walkPath x ω n = x} := fun n =>
    (Digraph.measurable_walkPath_apply G x n) (measurableSet_singleton x)
  have hp : ∀ K : ℕ, (driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = x}) ^ K = driverLaw (iter G x ∅ K) := fun K => by
    rw [driverLaw_iter G x MeasurableSet.empty, iUnion_exc_empty]
  have hL : ∑' n, DiracPlusOne.pj G n x x = ∫⁻ ω, (({k | G.walkPath x ω k = x}.encard : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    calc ∑' n, DiracPlusOne.pj G n x x
        = ∑' n : ℕ, ∫⁻ ω, {ω : ℕ → ℝ | G.walkPath x ω n = x}.indicator 1 ω ∂driverLaw := by
          refine tsum_congr fun n => ?_
          rw [lintegral_indicator_one (hmeas n)]; rfl
      _ = ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → ℝ | G.walkPath x ω n = x}.indicator 1 ω ∂driverLaw :=
          (lintegral_tsum fun n => ((measurable_one.indicator (hmeas n)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have : ∀ n : ℕ, {ω : ℕ → ℝ | G.walkPath x ω n = x}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
              {k | G.walkPath x ω k = x}.indicator (fun _ => (1 : ℝ≥0∞)) n := fun n => by
            by_cases h : G.walkPath x ω n = x <;> simp [Set.indicator, h]
          simp_rw [this]
          rw [← tsum_subtype, ENNReal.tsum_set_one]
  have hR : ∑' K : ℕ, driverLaw (iter G x ∅ K) = ∫⁻ ω, (({k | G.walkPath x ω k = x}.encard : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    have hm : ∀ K : ℕ, MeasurableSet (iter G x ∅ K) := measurableSet_iter G x MeasurableSet.empty
    calc ∑' K : ℕ, driverLaw (iter G x ∅ K)
        = ∑' K : ℕ, ∫⁻ ω, (iter G x ∅ K).indicator 1 ω ∂driverLaw := by
          refine tsum_congr fun K => ?_
          rw [lintegral_indicator_one (hm K)]
      _ = ∫⁻ ω, ∑' K : ℕ, (iter G x ∅ K).indicator 1 ω ∂driverLaw :=
          (lintegral_tsum fun K => ((measurable_one.indicator (hm K)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have : ∀ K : ℕ, (iter G x ∅ K).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
              {K : ℕ | (K : ℕ∞) + 1 ≤ {k | G.walkPath x ω k = x}.encard}.indicator (fun _ => (1 : ℝ≥0∞)) K := fun K => by
            by_cases h : ω ∈ iter G x ∅ K
            · have h' := (mem_iter_iff_encard G x K ω).1 h
              simp [Set.indicator, h, h']
            · have h' : ¬ ((K : ℕ∞) + 1 ≤ {k | G.walkPath x ω k = x}.encard) := fun h' => h ((mem_iter_iff_encard G x K ω).2 h')
              simp [Set.indicator, h, h']
          simp_rw [this]
          rw [← tsum_subtype, ENNReal.tsum_set_one, encard_tail]
  rw [hL, ← hR]
  exact tsum_congr fun K => (hp K).symm

/-- Transient case (book lines 482-484): `∑ p^K = 1/(1 - p) < ∞` for `p < 1`, so the expected number of visits is finite. -/
theorem visits_lt_top_of_ne_one (x : V) (hρ : driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = x} ≠ 1) :
    ∑' n, DiracPlusOne.pj G n x x < ⊤ := by
  rw [tsum_pj_eq_tsum_pow, ENNReal.tsum_geometric]
  exact ENNReal.inv_lt_top.2 (tsub_pos_iff_lt.2 (lt_of_le_of_ne prob_le_one hρ))

/-- Recurrent case (book lines 482-484): `p = 1` gives `∑ p^K = ∞`, so the expected number of visits is infinite. -/
theorem visits_eq_top_of_eq_one (x : V) (hρ : driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = x} = 1) :
    ∑' n, DiracPlusOne.pj G n x x = ⊤ := by
  rw [tsum_pj_eq_tsum_pow, ENNReal.tsum_geometric, hρ]
  simp

end VisitCount

/-! ### Recurrence and transience (book lines 513-521) -/

section Recurrence

open DiracPlusOne

/-- A nonnegative series dominated below by a harmonic series along even indices diverges in `[0, ∞]`. -/
theorem tsum_ofReal_eq_top (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n) (c : ℝ) (hc : 0 < c)
    (h : ∀ m : ℕ, c / ((m : ℝ) + 1) ≤ f (2 * m)) : ∑' n, ENNReal.ofReal (f n) = ⊤ := by
  by_contra ht
  have h1 : Summable f := by
    have := ENNReal.summable_toReal ht
    simpa [ENNReal.toReal_ofReal (hf0 _)] using this
  have h2 : Summable (fun m : ℕ => f (2 * m)) :=
    h1.comp_injective (fun a b hab => by simpa using hab)
  have h3 : Summable (fun m : ℕ => c / ((m : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun m => by positivity) h h2
  have h4 : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    simpa [div_eq_mul_inv, mul_comm] using h3.mul_left (1 / c) |>.congr (fun m => by field_simp)
  have h5 : Summable (fun m : ℕ => 1 / (m : ℝ)) := by
    exact (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ)) 1).1 (by simpa using h4)
  exact Real.not_summable_one_div_natCast h5

/-- Dichotomy: an infinite Green function at `o` means that the walk from `o` is recurrent (book lines 480-486: the expected number of visits is `∑ p^K`). -/
theorem isRecurrentAt_of_tsum_top {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (G : Digraph V) (o : V) (h : ∑' n, DiracPlusOne.pj G n o o = ⊤) : G.IsRecurrentAt o := by
  by_contra hr
  exact (visits_lt_top_of_ne_one G o hr).ne h

/-- The one-dimensional kernel solves the forward equation of the walk on `ℤ`. -/
theorem pj_zd_one (n : ℕ) (w x : Fin 1 → ℤ) : DiracPlusOne.pj (zd 1) n w x = ENNReal.ofReal (q n (x 0 - w 0)) := by
  have := pj_zd_eq (d := 1) le_rfl (fun n x => q n (x 0))
    (fun x => by
      simp only [q]
      by_cases h : x = 0
      · simp [h]
      · have : x 0 ≠ 0 := fun h0 => h (funext fun i => by rw [Subsingleton.elim i 0]; exact h0)
        simp [h, this])
    (fun n x => q_nonneg _ _)
    (fun n x => by
      simp [q_succ]
      ring) n w x
  simpa using this

/-- The two-dimensional kernel through the rotated coordinates `(x₁ + x₂, x₁ - x₂)` (book `eq:rotated-walks`).
FILL (65beea4 lines 441-455, `eq:rotated-walks`, "the four pairs of signs … are equally likely. Hence `U` and `V` are
independent one-dimensional simple random walks"): the product of the laws of `U` and `V` solves the forward equation of
the walk, the four sign pairs being its one-step recursion, so it is the law of `X_k` by `pj_zd_eq`. -/
theorem pj_zd_two (n : ℕ) (w x : Fin 2 → ℤ) :
    DiracPlusOne.pj (zd 2) n w x =
      ENNReal.ofReal (q n ((x 0 - w 0) + (x 1 - w 1)) * q n ((x 0 - w 0) - (x 1 - w 1))) := by
  have := pj_zd_eq (d := 2) (by norm_num) (fun n x => q n (x 0 + x 1) * q n (x 0 - x 1))
    (fun x => by
      simp only [q]
      by_cases h : x = 0
      · simp [h]
      · have : ¬ (x 0 + x 1 = 0 ∧ x 0 - x 1 = 0) := by
          rintro ⟨h1, h2⟩
          apply h
          funext i
          fin_cases i
          · simp; omega
          · simp; omega
        rw [if_neg h]
        by_cases h1 : x 0 + x 1 = 0
        · have : ¬ x 0 - x 1 = 0 := fun h2 => this ⟨h1, h2⟩
          simp [this]
        · simp [h1])
    (fun n x => mul_nonneg (q_nonneg _ _) (q_nonneg _ _))
    (fun n x => by
      simp only [Fin.sum_univ_two, q_succ]
      simp
      ring_nf
      ) n w x
  simpa using this

theorem inv_le_inv_sqrt (B : ℝ) (hB : 0 < B) (m : ℕ) :
    B / ((m : ℝ) + 1) ≤ B / Real.sqrt ((m : ℝ) + 1) := by
  have h1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
  have h2 : Real.sqrt ((m : ℝ) + 1) ≤ (m : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact div_le_div_of_nonneg_left hB.le (Real.sqrt_pos.2 (by linarith)) h2

/-- Recurrence in dimension one (book lines 517-521: the return probability at time `2m` is `b_m ≍ m^{-1/2}`). -/
theorem recurrent_one (x : Fin 1 → ℤ) : (zd 1).IsRecurrentAt x := by
  obtain ⟨B, hB, hb⟩ := q_two_mul_ge
  refine isRecurrentAt_of_tsum_top _ x ?_
  simp only [pj_zd_one, sub_self]
  exact tsum_ofReal_eq_top (fun n => q n 0) (fun n => q_nonneg _ _) B hB
    (fun m => (inv_le_inv_sqrt B hB m).trans (hb m))

/-- Recurrence in dimension two (book lines 517-521: by `eq:rotated-walks` the return probability at time `2m` is `b_m²`). -/
theorem recurrent_two (x : Fin 2 → ℤ) : (zd 2).IsRecurrentAt x := by
  obtain ⟨B, hB, hb⟩ := q_two_mul_ge
  refine isRecurrentAt_of_tsum_top _ x ?_
  simp only [pj_zd_two, sub_self, add_zero]
  refine tsum_ofReal_eq_top (fun n => q n 0 * q n 0) (fun n => mul_nonneg (q_nonneg _ _) (q_nonneg _ _)) (B ^ 2)
    (by positivity) fun m => ?_
  have h1 : B / Real.sqrt ((m : ℝ) + 1) ≤ q (2 * m) 0 := hb m
  have h0 : 0 ≤ B / Real.sqrt ((m : ℝ) + 1) := by positivity
  have h2 : B ^ 2 / ((m : ℝ) + 1) = B / Real.sqrt ((m : ℝ) + 1) * (B / Real.sqrt ((m : ℝ) + 1)) := by
    have : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    rw [div_mul_div_comm, this]; ring_nf
  show B ^ 2 / ((m : ℝ) + 1) ≤ q (2 * m) 0 * q (2 * m) 0
  rw [h2]
  exact mul_le_mul h1 h1 h0 ((q_nonneg _ _))

/-- Transience for `d ≥ 3` (book lines 513-516: the bounds `eq:point-mass-bound` are summable). -/
theorem not_recurrent_of_three_le {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) : ¬ (zd d).IsRecurrentAt x := by
  intro h
  have hd1 : 1 ≤ d := by omega
  have htop := visits_eq_top_of_eq_one (zd d) x h
  obtain ⟨C, -, hC⟩ := Fker_le hd1
  simp only [pj_zd_Fker hd1, sub_self] at htop
  have hp : -(d : ℝ) / 2 < -1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hs : Summable (fun n : ℕ => C * (n : ℝ) ^ (-(d : ℝ) / 2) + if n = 0 then (1 : ℝ) else 0) :=
    ((Real.summable_nat_rpow.2 hp).mul_left C).add (hasSum_ite_eq 0 (1 : ℝ)).summable
  have hle : ∀ n : ℕ, Fker d n 0 ≤ C * (n : ℝ) ^ (-(d : ℝ) / 2) + if n = 0 then (1 : ℝ) else 0 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Fker_zero]
      simp only [if_true]
      have : 0 ≤ C * ((0 : ℕ) : ℝ) ^ (-(d : ℝ) / 2) := by
        have hC0 : 0 ≤ C := by
          have := hC 1 le_rfl 0
          have h0 := Fker_nonneg (d := d) 1 0
          simp at this
          linarith
        positivity
      linarith
    · rw [if_neg (by omega), add_zero]
      exact hC n hn 0
  have hfin : ∑' n : ℕ, ENNReal.ofReal (Fker d n 0) < ⊤ := by
    calc ∑' n : ℕ, ENNReal.ofReal (Fker d n 0)
        ≤ ∑' n : ℕ, ENNReal.ofReal (C * (n : ℝ) ^ (-(d : ℝ) / 2) + if n = 0 then (1 : ℝ) else 0) :=
          ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hle n)
      _ = ENNReal.ofReal (∑' n : ℕ, (C * (n : ℝ) ^ (-(d : ℝ) / 2) + if n = 0 then (1 : ℝ) else 0)) := by
          rw [ENNReal.ofReal_tsum_of_nonneg _ hs]
          intro n
          have hC0 : 0 ≤ C := by
            have := hC 1 le_rfl 0
            have h0 := Fker_nonneg (d := d) 1 0
            simp at this
            linarith
          split_ifs <;> positivity
      _ < ⊤ := ENNReal.ofReal_lt_top
  exact hfin.ne htop

end Recurrence

section Excursions

open MeasureTheory

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] (G : Digraph V)

omit [DecidableEq V] in
/-- Recurrence gives infinitely many returns, almost surely (book lines 480-484: the walk returns `k` times with probability `p^k`). -/
theorem ae_infinite_returns (x : V) (h : G.IsRecurrentAt x) :
    ∀ᵐ ω ∂driverLaw, {k | G.walkPath x ω k = x}.Infinite := by
  classical
  have hZ : driverLaw (⋃ m, exc G x ∅ m) = 1 := by rw [iUnion_exc_empty]; exact h
  have hK : ∀ K : ℕ, ∀ᵐ ω ∂driverLaw, ω ∈ iter G x ∅ K := fun K => by
    have h1 : driverLaw (iter G x ∅ K) = 1 := by rw [driverLaw_iter G x MeasurableSet.empty, hZ, one_pow]
    exact ae_iff.2 ((prob_compl_eq_zero_iff (measurableSet_iter G x MeasurableSet.empty K)).2 h1)
  filter_upwards [ae_all_iff.2 hK] with ω hω
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨k, hk, hkx⟩ := exists_return_of_mem_iter G x ∅ (a + 1) ω (hω (a + 1))
  exact ⟨k, hkx, by omega⟩

omit [DecidableEq V] in
open DiracPlusOne in
/-- The Markov property at a fixed time: `P_x{X_t = x, X_{t+k} = z} = P_x{X_t = x} P_x{X_k = z}`. -/
theorem driverLaw_visit_visit (x z : V) (t k : ℕ) :
    driverLaw {ω | G.walkPath x ω t = x ∧ G.walkPath x ω (t + k) = z} =
      driverLaw {ω | G.walkPath x ω t = x} * pj G k x z := by
  have e : {ω : ℕ → ℝ | G.walkPath x ω t = x ∧ G.walkPath x ω (t + k) = z} =
      {ω | G.walkPath x ω t = x} ∩ shiftDrivers t ⁻¹' {ω | G.walkPath x ω k = z} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [G.walkPath_add, h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [G.walkPath_add, h1]⟩
  have hB : MeasurableSet {ω : ℕ → ℝ | G.walkPath x ω k = z} :=
    (Digraph.measurable_walkPath_apply G x k) (measurableSet_singleton z)
  have hA : MeasurableSet[driverSigma t] {ω : ℕ → ℝ | G.walkPath x ω t = x} :=
    Digraph.measurable_walkPath_driverSigma G x t (measurableSet_singleton x)
  rw [e, driverLaw_inter_preimage_shiftDrivers t _ hA _ hB]
  rfl

open DiracPlusOne in
/-- With positive probability the walk from `x` reaches `y ≠ x` before returning to `x`. -/
theorem hit_before_return_pos (hdeg : ∀ v, 0 < G.deg v) (hc : G.IsStronglyConnected) {x y : V} (hxy : x ≠ y) :
    0 < driverLaw {ω | ∃ n, 1 ≤ n ∧ G.walkPath x ω n = y ∧ ∀ t, 1 ≤ t → t ≤ n → G.walkPath x ω t ≠ x} := by
  classical
  have hex := exists_pj_ne_zero G hdeg hc x y
  set n := Nat.find hex with hn
  have hn0 : pj G n x y ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j, j < n → pj G j x y = 0 := fun j hj => not_not.1 (Nat.find_min hex hj)
  have hn1 : 1 ≤ n := by
    by_contra h0
    have : n = 0 := by omega
    rw [this, pj_zero, if_neg hxy] at hn0
    exact hn0 rfl
  set H := {ω : ℕ → ℝ | ∃ n, 1 ≤ n ∧ G.walkPath x ω n = y ∧ ∀ t, 1 ≤ t → t ≤ n → G.walkPath x ω t ≠ x} with hH
  set N : Set (ℕ → ℝ) := ⋃ t : ℕ, {ω | 1 ≤ t ∧ t < n ∧ G.walkPath x ω t = x ∧ G.walkPath x ω n = y} with hN
  have hNnull : driverLaw N = 0 := by
    refine measure_iUnion_null fun t => ?_
    by_cases ht : 1 ≤ t ∧ t < n
    · have e : {ω : ℕ → ℝ | 1 ≤ t ∧ t < n ∧ G.walkPath x ω t = x ∧ G.walkPath x ω n = y} =
          {ω | G.walkPath x ω t = x ∧ G.walkPath x ω (t + (n - t)) = y} := by
        ext ω
        simp only [Set.mem_setOf_eq, show t + (n - t) = n by omega]
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨ht.1, ht.2, h.1, h.2⟩⟩
      rw [e, driverLaw_visit_visit, hmin (n - t) (by omega), mul_zero]
    · have e : {ω : ℕ → ℝ | 1 ≤ t ∧ t < n ∧ G.walkPath x ω t = x ∧ G.walkPath x ω n = y} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ht ⟨h.1, h.2.1⟩
      rw [e, measure_empty]
  have hsub : {ω : ℕ → ℝ | G.walkPath x ω n = y} ⊆ H ∪ N := by
    intro ω hω
    by_cases h : ∀ t, 1 ≤ t → t ≤ n → G.walkPath x ω t ≠ x
    · exact Or.inl ⟨n, hn1, hω, h⟩
    · right
      simp only [not_forall, not_not] at h
      obtain ⟨t, ht1, htn, htx⟩ := h
      have htn' : t < n := by
        rcases htn.lt_or_eq with h | h
        · exact h
        · exfalso; subst h; exact hxy (htx.symm.trans hω)
      exact Set.mem_iUnion.2 ⟨t, ht1, htn', htx, hω⟩
  by_contra hH0
  have hH0' : driverLaw H = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hH0)
  apply hn0
  have : driverLaw {ω : ℕ → ℝ | G.walkPath x ω n = y} ≤ 0 :=
    (measure_mono hsub).trans ((measure_union_le H N).trans (by rw [hH0', hNnull]; simp))
  exact nonpos_iff_eq_zero.1 this

omit [DecidableEq V] in
/-- One excursion avoiding `y` has probability `< 1` (it fails when the walk reaches `y` before returning). -/
theorem driverLaw_exc_lt_one (hdeg : ∀ v, 0 < G.deg v) (hc : G.IsStronglyConnected) {x y : V} (hxy : x ≠ y) :
    driverLaw (⋃ m, exc G x {y} m) < 1 := by
  classical
  set H := {ω : ℕ → ℝ | ∃ n, 1 ≤ n ∧ G.walkPath x ω n = y ∧ ∀ t, 1 ≤ t → t ≤ n → G.walkPath x ω t ≠ x} with hH
  have hHpos := hit_before_return_pos G hdeg hc hxy
  have hdis : Disjoint H (⋃ m, exc G x {y} m) := by
    rw [Set.disjoint_left]
    rintro ω ⟨n, hn1, hny, hnx⟩ hω
    obtain ⟨m, hm1, hmx, hmt, hmD⟩ := Set.mem_iUnion.1 hω
    rcases le_or_gt m n with hmn | hmn
    · exact hnx m hm1 hmn hmx
    · exact hmD n hmn hny
  have hZm : MeasurableSet (⋃ m, exc G x {y} m) :=
    MeasurableSet.iUnion fun m => walkSM_driverSigma_le m _ (measurableSet_exc G x (measurableSet_singleton y) m)
  have h1 : driverLaw H + driverLaw (⋃ m, exc G x {y} m) ≤ 1 := by
    rw [← measure_union hdis hZm]
    exact prob_le_one
  by_contra hge
  have hge' : 1 ≤ driverLaw (⋃ m, exc G x {y} m) := not_lt.1 hge
  have : 1 < driverLaw H + driverLaw (⋃ m, exc G x {y} m) :=
    calc (1 : ENNReal) < 1 + driverLaw H := ENNReal.lt_add_right ENNReal.one_ne_top hHpos.ne'
      _ = driverLaw H + 1 := add_comm _ _
      _ ≤ _ := add_le_add_right hge' _
  exact absurd h1 (not_le.2 this)

omit [DecidableEq V] in
/-- Infinitely many excursions avoiding `y` have probability zero when one excursion avoiding `y` has probability `< 1`. -/
theorem driverLaw_iInter_iter_eq_zero (hdeg : ∀ v, 0 < G.deg v) (hc : G.IsStronglyConnected) {x y : V} (hxy : x ≠ y) :
    driverLaw (⋂ K, iter G x {y} K) = 0 := by
  have hlt := driverLaw_exc_lt_one G hdeg hc hxy
  have hle : ∀ K : ℕ, driverLaw (⋂ K, iter G x {y} K) ≤ driverLaw (⋃ m, exc G x {y} m) ^ K := fun K =>
    (measure_mono (Set.iInter_subset _ K)).trans_eq (driverLaw_iter G x (measurableSet_singleton y) K)
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)

/-- The walk from `x` visits `y` infinitely often, almost surely, when it is recurrent at `x` (book lines 522-527: the excursions are independent
and each visits `y` with the same positive probability). -/
theorem ae_infinite_visits (hdeg : ∀ v, 0 < G.deg v) (hc : G.IsStronglyConnected) (x y : V) (hrec : G.IsRecurrentAt x) :
    ∀ᵐ ω ∂driverLaw, {k | G.walkPath x ω k = y}.Infinite := by
  by_cases hxy : x = y
  · subst hxy
    exact ae_infinite_returns G x hrec
  have h1 := ae_infinite_returns G x hrec
  have hQ := driverLaw_iInter_iter_eq_zero G hdeg hc hxy
  have hQm : MeasurableSet (⋂ K, iter G x {y} K) :=
    MeasurableSet.iInter fun K => measurableSet_iter G x (measurableSet_singleton y) K
  have hN : driverLaw (⋃ s : ℕ, {ω | G.walkPath x ω s = x} ∩ shiftDrivers s ⁻¹' (⋂ K, iter G x {y} K)) = 0 := by
    refine measure_iUnion_null fun s => ?_
    have hA : MeasurableSet[driverSigma s] {ω : ℕ → ℝ | G.walkPath x ω s = x} :=
      Digraph.measurable_walkPath_driverSigma G x s (measurableSet_singleton x)
    rw [driverLaw_inter_preimage_shiftDrivers s _ hA _ hQm, hQ, mul_zero]
  have h2 := measure_eq_zero_iff_ae_notMem.1 hN
  filter_upwards [h1, h2] with ω hω1 hω2
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨L, hL⟩ := hfin.bddAbove
  obtain ⟨s, hs, hsL⟩ := hω1.exists_gt L
  apply hω2
  simp only [Set.mem_iUnion]
  refine ⟨s, hs, ?_⟩
  simp only [Set.mem_preimage, Set.mem_iInter]
  intro K
  refine mem_iter_of_infinite G x {y} K _ ?_ (infinite_shift G x ω hs hω1)
  intro t ht
  rw [walkPath_shift G x ω hs] at ht
  have := hL (show s + t ∈ {k | G.walkPath x ω k = y} from ht)
  omega

end Excursions

/-! ### The statement for `ℤ^d` -/

theorem recurrent_of_le_two {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (x : Fin d → ℤ) : (zd d).IsRecurrentAt x := by
  interval_cases d
  · exact recurrent_one x
  · exact recurrent_two x

/-- For `d = 1, 2` the walk from `x` visits every site `y` infinitely often, almost surely (book lines 522-527). -/
theorem ae_infinite_visits_zd {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) (x y : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, {k : ℕ | (zd d).walkPath x ω k = y}.Infinite :=
  ae_infinite_visits (zd d) (fun v => by show 0 < 2 * d; omega) (zd_isStronglyConnected d) x y
    (recurrent_of_le_two hd1 hd2 x)

end LaplacianGrowth.Polya
