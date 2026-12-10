import LaplacianGrowth.Rotor.CombCircuits
import LaplacianGrowth.Rotor.CombConcentration
import LaplacianGrowth.Rotor.DirectedLattice

/-!
# Lattice points in a ball, the circuit time, the comb tree

Moved unchanged from `LaplacianGrowth.Rotor.CombDiamond`, which imports this file. Sections: The number of lattice
points in a ball; The circuit time; The structure of the comb tree.
-/

open MeasureTheory

namespace LaplacianGrowth

/-! ### The number of lattice points in a ball -/

section BallCard
open Finset

/-- Finite version of the integer `ℓ¹` ball of radius `m`. -/
noncomputable def combS (d m : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m).filter (fun x => ∑ j, |x j| ≤ (m : ℤ))

lemma mem_combS {d m : ℕ} {x : Fin d → ℤ} : x ∈ combS d m ↔ ∑ j, |x j| ≤ (m : ℤ) := by
  unfold combS
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨fun j => ?_, h⟩
    have : |x j| ≤ ∑ i, |x i| :=
      Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
    exact abs_le.mp (this.trans h)

lemma card_combS_zero (m : ℕ) : (combS 0 m).card = 1 := by
  rw [Finset.card_eq_one]
  exact ⟨default, by ext x; simp [mem_combS, Subsingleton.elim x default]⟩

lemma card_combS_succ (d m : ℕ) :
    (combS (d + 1) m).card =
      ∑ k ∈ Finset.Icc (-(m : ℤ)) m, (combS d (((m : ℤ) - |k|).toNat)).card := by
  rw [← Finset.card_sigma]
  symm
  refine Finset.card_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_
  · rintro ⟨k, y⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_combS] at hp ⊢
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    obtain ⟨hk, hy⟩ := hp
    have h1 := abs_le.mpr hk
    have := Int.toNat_of_nonneg (by linarith : 0 ≤ (m : ℤ) - |k|)
    linarith
  · rintro ⟨k, y⟩ _ ⟨k', y'⟩ _ h
    simp only [Fin.cons_inj] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · intro x hx
    refine ⟨⟨x 0, Fin.tail x⟩, ?_, Fin.cons_self_tail x⟩
    simp only [mem_combS] at hx
    rw [Fin.sum_univ_succ] at hx
    simp only [Finset.mem_sigma, Finset.mem_Icc, mem_combS]
    have h1 : |x 0| ≤ m := by
      have : 0 ≤ ∑ j : Fin d, |x j.succ| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      linarith
    refine ⟨abs_le.mp h1, ?_⟩
    have := Int.toNat_of_nonneg (by linarith : 0 ≤ (m : ℤ) - |x 0|)
    simp only [Fin.tail]
    linarith

lemma sum_Icc_abs_aux (g : ℕ → ℕ) (m n : ℕ) :
    ∑ k ∈ Finset.Icc (-(n : ℤ)) n, g (((m : ℤ) - |k|).toNat)
      = g m + 2 * ∑ i ∈ Finset.range n, g (m - (i + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ)
        = insert (-((n + 1 : ℕ) : ℤ)) (insert ((n + 1 : ℕ) : ℤ) (Finset.Icc (-(n : ℤ)) n)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [hs, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), ih,
      Finset.sum_range_succ]
    have : (((m : ℤ) - |((n + 1 : ℕ) : ℤ)|).toNat) = m - (n + 1) := by
      rw [abs_of_nonneg (by positivity)]; omega
    have h2 : (((m : ℤ) - |-((n + 1 : ℕ) : ℤ)|).toNat) = m - (n + 1) := by
      rw [abs_neg]; exact this
    rw [this, h2]; ring

lemma card_combS_succ' (d m : ℕ) :
    (combS (d + 1) m).card
      = (combS d m).card + 2 * ∑ i ∈ Finset.range m, (combS d i).card := by
  rw [card_combS_succ, sum_Icc_abs_aux (fun i => (combS d i).card) m m]
  congr 2
  have := Finset.sum_range_reflect (fun i => (combS d i).card) m
  rw [← this]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have := Finset.mem_range.1 hi
  congr 2; omega

lemma card_combS_one (m : ℕ) : (combS 1 m).card = 2 * m + 1 := by
  rw [card_combS_succ']
  simp [card_combS_zero]
  ring

/-- Power sum estimate. -/
lemma power_sum_est (d m : ℕ) :
    |∑ i ∈ Finset.range m, (i : ℝ) ^ d - (m : ℝ) ^ (d + 1) / (d + 1)| ≤ (m : ℝ) ^ d := by
  have hmono : MonotoneOn (fun x : ℝ => x ^ d) (Set.Icc 0 (0 + (m : ℝ))) := by
    intro a ha b hb hab
    exact pow_le_pow_left₀ ha.1 hab d
  have h1 := MonotoneOn.sum_le_integral hmono
  have h2 := MonotoneOn.integral_le_sum hmono
  rw [integral_pow] at h1 h2
  have hz : (0 : ℝ) ^ (d + 1) = 0 := by simp
  simp only [zero_add, hz, sub_zero] at h1 h2
  have h3 : ∑ i ∈ Finset.range m, ((i : ℝ) + 1) ^ d
      = ∑ i ∈ Finset.range m, (i : ℝ) ^ d + (m : ℝ) ^ d - (0 : ℝ) ^ d := by
    have := Finset.sum_range_succ' (fun i : ℕ => (i : ℝ) ^ d) m
    rw [Finset.sum_range_succ] at this
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero] at this
    linarith
  have h0 : (0 : ℝ) ^ d ≥ 0 := by positivity
  rw [abs_le]
  push_cast at h2
  constructor <;> linarith

lemma comb_main (d : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ,
    |((combS (d + 1) m).card : ℝ) - 2 ^ (d + 1) / ((d + 1).factorial : ℝ) * (m : ℝ) ^ (d + 1)|
      ≤ K * ((m : ℝ) + 1) ^ d := by
  induction d with
  | zero =>
    refine ⟨1, zero_le_one, fun m => ?_⟩
    rw [card_combS_one]
    simp
  | succ d ih =>
    obtain ⟨K, hK, IH⟩ := ih
    set c : ℝ := 2 ^ (d + 1) / ((d + 1).factorial : ℝ) with hc
    have hc0 : 0 ≤ c := by positivity
    refine ⟨2 * K + 3 * c, by positivity, fun m => ?_⟩
    have hc' : (2 : ℝ) ^ (d + 1 + 1) / ((d + 1 + 1).factorial : ℝ)
        = 2 * c / ((d : ℝ) + 1 + 1) := by
      rw [hc, Nat.factorial_succ (d + 1)]
      push_cast
      field_simp
      ring
    rw [hc']
    have hrec : ((combS (d + 1 + 1) m).card : ℝ)
        = (combS (d + 1) m).card + 2 * ∑ i ∈ Finset.range m, ((combS (d + 1) i).card : ℝ) := by
      rw [card_combS_succ']; push_cast; ring
    obtain ⟨e, he⟩ : ∃ e : ℕ → ℝ, ∀ i, e i = ((combS (d + 1) i).card : ℝ) - c * (i : ℝ) ^ (d + 1) :=
      ⟨_, fun _ => rfl⟩
    have IH' : ∀ i, |e i| ≤ K * ((i : ℝ) + 1) ^ d := fun i => by rw [he]; exact IH i
    have hsum : ∑ i ∈ Finset.range m, e i
        = ∑ i ∈ Finset.range m, ((combS (d + 1) i).card : ℝ)
          - c * ∑ i ∈ Finset.range m, (i : ℝ) ^ (d + 1) := by
      simp only [he, Finset.sum_sub_distrib, Finset.mul_sum]
    have hE : |∑ i ∈ Finset.range m, e i| ≤ m * (K * ((m : ℝ) + 1) ^ d) := by
      calc |∑ i ∈ Finset.range m, e i| ≤ ∑ i ∈ Finset.range m, |e i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range m, K * ((m : ℝ) + 1) ^ d := by
            refine Finset.sum_le_sum (fun i hi => (IH' i).trans ?_)
            have : (i : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 hi).le
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) (by linarith) d) hK
        _ = m * (K * ((m : ℝ) + 1) ^ d) := by simp
    have hP := power_sum_est (d + 1) m
    push_cast at hP
    have h3 := hP
    obtain ⟨P, hPdef⟩ : ∃ P : ℝ, P = ∑ i ∈ Finset.range m, (i : ℝ) ^ (d + 1)
        - (m : ℝ) ^ (d + 1 + 1) / ((d : ℝ) + 1 + 1) := ⟨_, rfl⟩
    rw [← hPdef] at h3
    have key : ((combS (d + 1 + 1) m).card : ℝ) - 2 * c / ((d : ℝ) + 1 + 1) * (m : ℝ) ^ (d + 1 + 1)
        = e m + c * (m : ℝ) ^ (d + 1)
          + 2 * (∑ i ∈ Finset.range m, ((combS (d + 1) i).card : ℝ)
            - c * ∑ i ∈ Finset.range m, (i : ℝ) ^ (d + 1)) + 2 * (c * P) := by
      rw [hrec, he m, hPdef]; ring
    rw [key, ← hsum]
    have h1 := abs_le.mp (IH' m)
    have h2 := abs_le.mp hE
    have h4 : |c * P| ≤ c * (m : ℝ) ^ (d + 1) := by
      rw [abs_mul, abs_of_nonneg hc0]; exact mul_le_mul_of_nonneg_left h3 hc0
    have h4' := abs_le.mp h4
    have hX : 0 ≤ ((m : ℝ) + 1) ^ d := by positivity
    have h5 : (m : ℝ) ^ (d + 1) ≤ ((m : ℝ) + 1) ^ (d + 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have h6 : ((m : ℝ) + 1) ^ (d + 1) = ((m : ℝ) + 1) ^ d * ((m : ℝ) + 1) := pow_succ _ _
    have h7 : c * (m : ℝ) ^ (d + 1) ≤ c * ((m : ℝ) + 1) ^ (d + 1) :=
      mul_le_mul_of_nonneg_left h5 hc0
    have h8 : K * ((m : ℝ) + 1) ^ d * (1 + 2 * m) ≤ 2 * K * ((m : ℝ) + 1) ^ d * ((m : ℝ) + 1) := by
      have : 0 ≤ K * ((m : ℝ) + 1) ^ d := mul_nonneg hK hX
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith
    have h9 : (2 * K + 3 * c) * ((m : ℝ) + 1) ^ (d + 1)
        = 2 * K * ((m : ℝ) + 1) ^ d * ((m : ℝ) + 1) + 3 * (c * ((m : ℝ) + 1) ^ (d + 1)) := by
      rw [h6]; ring
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h4'.1, h4'.2]

lemma pow_sub_pow_le_aux (n : ℕ) (R m : ℝ) (hm : 0 ≤ m) (hmR : m ≤ R) :
    R ^ (n + 1) - m ^ (n + 1) ≤ (n + 1) * R ^ n * (R - m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : m ^ (n + 1) ≤ R ^ (n + 1) := pow_le_pow_left₀ hm hmR _
    have hR : 0 ≤ R := hm.trans hmR
    have : R ^ (n + 1 + 1) - m ^ (n + 1 + 1)
        = R * (R ^ (n + 1) - m ^ (n + 1)) + m ^ (n + 1) * (R - m) := by ring
    rw [this]
    have h2 : R * (R ^ (n + 1) - m ^ (n + 1)) ≤ R * (((n : ℝ) + 1) * R ^ n * (R - m)) :=
      mul_le_mul_of_nonneg_left ih hR
    have h3 : m ^ (n + 1) * (R - m) ≤ R ^ (n + 1) * (R - m) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e : R * (((n : ℝ) + 1) * R ^ n * (R - m)) + R ^ (n + 1) * (R - m)
        = ((n : ℝ) + 1 + 1) * R ^ (n + 1) * (R - m) := by ring
    push_cast
    linarith [h2, h3, e]

theorem comb_ball_card (d : ℕ) (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ R : ℝ, 0 ≤ R → (combBall d R).Finite ∧
      |((combBall d R).ncard : ℝ) - 2 ^ d / (d.factorial : ℝ) * R ^ d| ≤ K * (R + 1) ^ (d - 1) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  obtain ⟨K0, hK0, H⟩ := comb_main d
  set c : ℝ := 2 ^ (d + 1) / ((d + 1).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨K0 + c * (d + 1), by positivity, fun R hR => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊R⌋₊ := ⟨_, rfl⟩
  have hset : combBall (d + 1) R = ((combS (d + 1) m : Finset _) : Set (Fin (d + 1) → ℤ)) := by
    ext x
    simp only [combBall, Set.mem_setOf_eq, Finset.mem_coe, mem_combS]
    have : ((m : ℕ) : ℤ) = ⌊R⌋ := by rw [hm]; exact Int.natCast_floor_eq_floor hR
    rw [this, Int.le_floor]
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_⟩
  rw [hset, Set.ncard_coe_finset]
  have hmR : (m : ℝ) ≤ R := by rw [hm]; exact Nat.floor_le hR
  have hRm : R < m + 1 := by rw [hm]; exact Nat.lt_floor_add_one R
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hp := pow_sub_pow_le_aux d R m hm0 hmR
  have hp0 : (m : ℝ) ^ (d + 1) ≤ R ^ (d + 1) := pow_le_pow_left₀ hm0 hmR _
  have hpR : ((d : ℝ) + 1) * R ^ d * (R - m) ≤ ((d : ℝ) + 1) * (R + 1) ^ d := by
    have h1 : R ^ d ≤ (R + 1) ^ d := pow_le_pow_left₀ hR (by linarith) d
    have h2 : R ^ d * (R - m) ≤ R ^ d * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hR d)
    have h3 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
    calc ((d : ℝ) + 1) * R ^ d * (R - m) = ((d : ℝ) + 1) * (R ^ d * (R - m)) := by ring
      _ ≤ ((d : ℝ) + 1) * (R + 1) ^ d :=
        mul_le_mul_of_nonneg_left (by linarith) h3
  have h1 := abs_le.mp (H m)
  have h5 : (m : ℝ) + 1 ≤ R + 1 := by linarith
  have h6 : ((m : ℝ) + 1) ^ d ≤ (R + 1) ^ d := pow_le_pow_left₀ (by positivity) h5 d
  have h7 : c * (R ^ (d + 1) - (m : ℝ) ^ (d + 1)) ≤ c * (((d : ℝ) + 1) * (R + 1) ^ d) :=
    mul_le_mul_of_nonneg_left (hp.trans hpR) hc0
  have h8 : 0 ≤ c * (R ^ (d + 1) - (m : ℝ) ^ (d + 1)) :=
    mul_nonneg hc0 (by linarith)
  have h9 : K0 * ((m : ℝ) + 1) ^ d ≤ K0 * (R + 1) ^ d :=
    mul_le_mul_of_nonneg_left h6 hK0
  simp only [Nat.add_sub_cancel]
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2]

end BallCard

/-! ### The circuit time -/

section TimeEst

theorem cte_pow_sub_pow (x y : ℝ) (hy : 0 ≤ y) (hxy : y ≤ x) (j : ℕ) :
    ((j : ℝ) + 1) * (x - y) * y ^ j ≤ x ^ (j + 1) - y ^ (j + 1) ∧
      x ^ (j + 1) - y ^ (j + 1) ≤ ((j : ℝ) + 1) * (x - y) * x ^ j := by
  have hx : 0 ≤ x := hy.trans hxy
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    have hyx : y ^ j ≤ x ^ j := pow_le_pow_left₀ hy hxy j
    have hy0 : 0 ≤ y ^ j := pow_nonneg hy j
    have hxy0 : 0 ≤ x - y := by linarith
    have hj : (0 : ℝ) ≤ (j : ℝ) + 1 := by positivity
    have e : x ^ (j + 1 + 1) - y ^ (j + 1 + 1)
        = x * (x ^ (j + 1) - y ^ (j + 1)) + (x - y) * y ^ (j + 1) := by ring
    have a1 : x * (((j : ℝ) + 1) * (x - y) * y ^ j) ≤ x * (x ^ (j + 1) - y ^ (j + 1)) :=
      mul_le_mul_of_nonneg_left h1 hx
    have a2 : y * (((j : ℝ) + 1) * (x - y) * y ^ j) ≤ x * (((j : ℝ) + 1) * (x - y) * y ^ j) :=
      mul_le_mul_of_nonneg_right hxy (by positivity)
    have b1 : x * (x ^ (j + 1) - y ^ (j + 1)) ≤ x * (((j : ℝ) + 1) * (x - y) * x ^ j) :=
      mul_le_mul_of_nonneg_left h2 hx
    have b2 : (x - y) * y ^ (j + 1) ≤ (x - y) * x ^ (j + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) hxy0
    push_cast
    rw [e]
    constructor
    · have : ((j : ℝ) + 1 + 1) * (x - y) * y ^ (j + 1)
          = y * (((j : ℝ) + 1) * (x - y) * y ^ j) + (x - y) * y ^ (j + 1) := by ring
      rw [this]; linarith
    · have : ((j : ℝ) + 1 + 1) * (x - y) * x ^ (j + 1)
          = x * (((j : ℝ) + 1) * (x - y) * x ^ j) + (x - y) * x ^ (j + 1) := by ring
      rw [this]; linarith

theorem cte_sum_pow (d n : ℕ) :
    (n : ℝ) ^ (d + 1) / ((d : ℝ) + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d ∧
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ d ≤ (n : ℝ) ^ (d + 1) / ((d : ℝ) + 1) + (n : ℝ) ^ d := by
  have hD : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [Finset.sum_Icc_succ_top (by omega)]
    push_cast
    obtain ⟨c1, c2⟩ := cte_pow_sub_pow ((n : ℝ) + 1) n (by positivity) (by linarith) d
    have hq1 : (n : ℝ) ^ d ≤ ((n + 1 : ℝ) ^ (d + 1) - (n : ℝ) ^ (d + 1)) / ((d : ℝ) + 1) := by
      rw [le_div_iff₀ hD]; nlinarith
    have hq2 : ((n + 1 : ℝ) ^ (d + 1) - (n : ℝ) ^ (d + 1)) / ((d : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ d := by
      rw [div_le_iff₀ hD]; nlinarith
    have hsplit : ((n : ℝ) + 1) ^ (d + 1) / ((d : ℝ) + 1)
        = (n : ℝ) ^ (d + 1) / ((d : ℝ) + 1)
          + (((n : ℝ) + 1) ^ (d + 1) - (n : ℝ) ^ (d + 1)) / ((d : ℝ) + 1) := by ring
    rw [hsplit]
    constructor <;> linarith

theorem cte_perk (e : ℕ) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ R : ℝ, 0 ≤ R → (combBall (e + 1) R).Finite ∧
      |((combBall (e + 1) R).ncard : ℝ) - 2 ^ (e + 1) / ((e + 1).factorial : ℝ) * R ^ (e + 1)|
        ≤ K * (R + 1) ^ e)
    (n : ℕ) (b : ℝ) (s k : ℕ) (hn : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ (n : ℝ) / 2)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hs1 : 1 ≤ s)
    (hsl : (combBall (e + 1) (2 * k - 2 * b)).ncard ≤ s)
    (hsu : s ≤ (combBall (e + 1) (2 * k + 2 * b)).ncard) :
    |(s : ℝ) - 2 ^ (e + 1) / ((e + 1).factorial : ℝ) * (2 * (k : ℝ)) ^ (e + 1)|
      ≤ (2 ^ (e + 1) / ((e + 1).factorial : ℝ) * (2 * ((e : ℝ) + 1) * 3 ^ e) + K * 4 ^ e)
        * b * (n : ℝ) ^ e := by
  set c : ℝ := 2 ^ (e + 1) / ((e + 1).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set N : ℝ := (n : ℝ) with hN
  set P : ℝ := N ^ e with hP
  have hN2 : 2 ≤ N := by rw [hN]; exact_mod_cast hn
  have hkN : (k : ℝ) ≤ N := by rw [hN]; exact_mod_cast hkn
  have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hP0 : 0 ≤ P := by positivity
  have h3 : (3 * N) ^ e = 3 ^ e * P := by rw [mul_pow]
  have h4 : (4 * N) ^ e = 4 ^ e * P := by rw [mul_pow]
  have hbP : K * 4 ^ e * P * 1 ≤ K * 4 ^ e * P * b :=
    mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hcb : 0 ≤ c * (2 * ((e : ℝ) + 1)) * 3 ^ e * P := by positivity
  rw [abs_le]
  have hy0 : (0 : ℝ) ≤ 2 * k := by positivity
  constructor
  · -- lower bound
    by_cases hR : (0 : ℝ) ≤ 2 * k - 2 * b
    · obtain ⟨hfin, hV⟩ := hK _ hR
      have hV' := (abs_le.mp hV).1
      have hs' : ((combBall (e + 1) (2 * k - 2 * b)).ncard : ℝ) ≤ s := by exact_mod_cast hsl
      obtain ⟨-, c2⟩ := cte_pow_sub_pow (2 * k) (2 * k - 2 * b) hR (by linarith) e
      have hxe : (2 * (k : ℝ)) ^ e ≤ (3 * N) ^ e := pow_le_pow_left₀ hy0 (by linarith) e
      have hRe : (2 * (k : ℝ) - 2 * b + 1) ^ e ≤ (4 * N) ^ e :=
        pow_le_pow_left₀ (by linarith) (by linarith) e
      have u1 : c * ((2 * (k : ℝ)) ^ (e + 1) - (2 * k - 2 * b) ^ (e + 1))
          ≤ c * (((e : ℝ) + 1) * (2 * b) * (3 ^ e * P)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        calc _ ≤ ((e : ℝ) + 1) * (2 * k - (2 * k - 2 * b)) * (2 * (k : ℝ)) ^ e := c2
          _ = ((e : ℝ) + 1) * (2 * b) * (2 * (k : ℝ)) ^ e := by ring
          _ ≤ ((e : ℝ) + 1) * (2 * b) * (3 ^ e * P) := by
            rw [← h3]; exact mul_le_mul_of_nonneg_left hxe (by positivity)
      have u2 : K * (2 * (k : ℝ) - 2 * b + 1) ^ e ≤ K * (4 ^ e * P) := by
        rw [← h4]; exact mul_le_mul_of_nonneg_left hRe hK0
      nlinarith
    · rw [not_le] at hR
      have h0 : (0 : ℝ) ≤ s := by positivity
      have hxe : (2 * (k : ℝ)) ^ e ≤ (3 * N) ^ e := pow_le_pow_left₀ hy0 (by linarith) e
      have u1 : c * (2 * (k : ℝ)) ^ (e + 1) ≤ c * (2 * b * (3 ^ e * P)) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        rw [pow_succ, ← h3, mul_comm]
        exact mul_le_mul (by linarith) hxe (by positivity) (by linarith)
      have : (0 : ℝ) ≤ c * (2 * ((e : ℝ)) * 3 ^ e) * b * P := by positivity
      have : 0 ≤ K * 4 ^ e * P * b := by positivity
      nlinarith
  · -- upper bound
    have hR : (0 : ℝ) ≤ 2 * k + 2 * b := by positivity
    obtain ⟨hfin, hV⟩ := hK _ hR
    have hV' := (abs_le.mp hV).2
    have hs' : (s : ℝ) ≤ ((combBall (e + 1) (2 * k + 2 * b)).ncard : ℝ) := by exact_mod_cast hsu
    obtain ⟨-, c2⟩ := cte_pow_sub_pow (2 * k + 2 * b) (2 * k) hy0 (by linarith) e
    have hxe : (2 * (k : ℝ) + 2 * b) ^ e ≤ (3 * N) ^ e :=
      pow_le_pow_left₀ hR (by linarith) e
    have hRe : (2 * (k : ℝ) + 2 * b + 1) ^ e ≤ (4 * N) ^ e :=
      pow_le_pow_left₀ (by linarith) (by linarith) e
    have u1 : c * ((2 * (k : ℝ) + 2 * b) ^ (e + 1) - (2 * k) ^ (e + 1))
        ≤ c * (((e : ℝ) + 1) * (2 * b) * (3 ^ e * P)) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      calc _ ≤ ((e : ℝ) + 1) * (2 * k + 2 * b - 2 * k) * (2 * (k : ℝ) + 2 * b) ^ e := c2
        _ = ((e : ℝ) + 1) * (2 * b) * (2 * (k : ℝ) + 2 * b) ^ e := by ring
        _ ≤ ((e : ℝ) + 1) * (2 * b) * (3 ^ e * P) := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left hxe (by positivity)
    have u2 : K * (2 * (k : ℝ) + 2 * b + 1) ^ e ≤ K * (4 ^ e * P) := by
      rw [← h4]; exact mul_le_mul_of_nonneg_left hRe hK0
    nlinarith

theorem comb_time_estimate (d : ℕ) (hd : 2 ≤ d) (K : ℝ) (hK0 : 0 ≤ K)
    (hK : ∀ R : ℝ, 0 ≤ R → (combBall d R).Finite ∧
      |((combBall d R).ncard : ℝ) - 2 ^ d / (d.factorial : ℝ) * R ^ d| ≤ K * (R + 1) ^ (d - 1)) :
    ∃ M : ℝ, 0 < M ∧ ∀ (n : ℕ) (b : ℝ) (s : ℕ → ℕ), 2 ≤ n → 1 ≤ b → b ≤ (n : ℝ) / 2 →
      (∀ k : ℕ, 1 ≤ k → k ≤ n → 1 ≤ s k ∧ (combBall d (2 * k - 2 * b)).ncard ≤ s k ∧
        s k ≤ (combBall d (2 * k + 2 * b)).ncard) →
      |((2 * ∑ k ∈ Finset.Icc 1 n, (s k - 1) : ℕ) : ℝ) - 2 ^ (2 * d + 1) / ((d + 1).factorial : ℝ) * (n : ℝ) ^ (d + 1)| ≤
        M * b * (n : ℝ) ^ d := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have hK' : ∀ R : ℝ, 0 ≤ R → (combBall (e + 1) R).Finite ∧
      |((combBall (e + 1) R).ncard : ℝ) - 2 ^ (e + 1) / ((e + 1).factorial : ℝ) * R ^ (e + 1)|
        ≤ K * (R + 1) ^ e := by
    intro R hR
    simpa using hK R hR
  set c : ℝ := 2 ^ (e + 1) / ((e + 1).factorial : ℝ) with hc
  have hc0 : 0 ≤ c := by positivity
  set A : ℝ := c * (2 * ((e : ℝ) + 1) * 3 ^ e) + K * 4 ^ e with hA
  have hA0 : 0 ≤ A := by positivity
  have hc2 : 0 ≤ c * 2 ^ (e + 1) := by positivity
  refine ⟨2 * A + 2 + 2 * (c * 2 ^ (e + 1)), by positivity, ?_⟩
  intro n b s hn hb1 hbn hs
  set N : ℝ := (n : ℝ) with hN
  have hN2 : 2 ≤ N := by rw [hN]; exact_mod_cast hn
  have hP0 : 0 ≤ N ^ e := by positivity
  have hW : N * N ^ e = N ^ (e + 1) := by ring
  have hW0 : 0 ≤ N ^ (e + 1) := by positivity
  have hNW : N ≤ N ^ (e + 1) := le_self_pow₀ (by linarith) (by omega)
  have hper : ∀ k ∈ Finset.Icc 1 n,
      |(s k : ℝ) - c * (2 * (k : ℝ)) ^ (e + 1)| ≤ A * b * N ^ e := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨h1, h2, h3⟩ := hs k hk.1 hk.2
    exact cte_perk e K hK0 hK' n b (s k) k hn hb1 hbn hk.1 hk.2 h1 h2 h3
  have hX : |∑ k ∈ Finset.Icc 1 n, ((s k : ℝ) - c * (2 * (k : ℝ)) ^ (e + 1))|
      ≤ A * b * N ^ (e + 1) := by
    calc _ ≤ ∑ k ∈ Finset.Icc 1 n, |(s k : ℝ) - c * (2 * (k : ℝ)) ^ (e + 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 n, A * b * N ^ e := Finset.sum_le_sum hper
      _ = A * b * N ^ (e + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          simp only [Nat.add_sub_cancel]
          rw [← hW, ← hN]; ring
  have hsum : ∑ k ∈ Finset.Icc 1 n, ((s k : ℝ) - c * (2 * (k : ℝ)) ^ (e + 1))
      = ∑ k ∈ Finset.Icc 1 n, (s k : ℝ)
        - c * 2 ^ (e + 1) * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (e + 1) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]; ring
  have hT : (((2 * ∑ k ∈ Finset.Icc 1 n, (s k - 1) : ℕ)) : ℝ)
      = 2 * (∑ k ∈ Finset.Icc 1 n, (s k : ℝ) - N) := by
    have : ∀ k ∈ Finset.Icc 1 n, ((s k - 1 : ℕ) : ℝ) = (s k : ℝ) - 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      exact Nat.cast_sub (hs k hk.1 hk.2).1 |>.trans (by simp)
    rw [Nat.cast_mul, Nat.cast_sum, Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    simp [hN]
  obtain ⟨hQ1, hQ2⟩ := cte_sum_pow (e + 1) n
  push_cast at hQ1 hQ2
  set Q : ℝ := ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (e + 1) with hQ
  set G : ℝ := N ^ (e + 1 + 1) / ((e : ℝ) + 1 + 1) with hG
  have htarget : 2 ^ (2 * (e + 1) + 1) / (((e + 1 + 1).factorial : ℕ) : ℝ) * N ^ (e + 1 + 1)
      = 2 * (c * 2 ^ (e + 1)) * G := by
    rw [hG, hc, Nat.factorial_succ (e + 1)]
    push_cast
    field_simp
    ring
  rw [hT, htarget]
  have hY1 : c * 2 ^ (e + 1) * (Q - G) ≤ c * 2 ^ (e + 1) * N ^ (e + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hc2
  have hY0 : 0 ≤ c * 2 ^ (e + 1) * (Q - G) :=
    mul_nonneg hc2 (by linarith)
  have hb0 : 0 ≤ b := by linarith
  have e1 : c * 2 ^ (e + 1) * N ^ (e + 1) * 1 ≤ c * 2 ^ (e + 1) * N ^ (e + 1) * b :=
    mul_le_mul_of_nonneg_left hb1 (by positivity)
  have e2 : N * 1 ≤ N ^ (e + 1) * b := by nlinarith
  rw [hsum] at hX
  rw [abs_le] at hX ⊢
  constructor <;> nlinarith [hX.1, hX.2]

end TimeEst

/-! ### The structure of the comb tree -/

section CombStruct

variable {d : ℕ}

/-- `j` is the largest index with `x j ≠ 0`. -/
def IsTop (x : Fin d → ℤ) (j : Fin d) : Prop := x j ≠ 0 ∧ ∀ k, j < k → x k = 0

theorem IsTop.unique {x : Fin d → ℤ} {j j' : Fin d} (h : IsTop x j) (h' : IsTop x j') : j = j' := by
  rcases lt_trichotomy j j' with hl | he | hg
  · exact absurd (h.2 j' hl) h'.1
  · exact he
  · exact absurd (h'.2 j hg) h.1

theorem combPar_top {x : Fin d → ℤ} (hx : x ≠ 0) :
    ∃ j, IsTop x j ∧ combPar x = Function.update x j (x j - Int.sign (x j)) := by
  classical
  have h : ∃ j, x j ≠ 0 := by
    by_contra hc
    exact hx (funext fun j => by simpa using not_exists.1 hc j)
  have hne : (Finset.univ.filter fun j => x j ≠ 0).Nonempty := by obtain ⟨j, hj⟩ := h; exact ⟨j, by simpa using hj⟩
  refine ⟨combIdx x h, ⟨?_, ?_⟩, ?_⟩
  · have := Finset.max'_mem (Finset.univ.filter fun j => x j ≠ 0) hne
    simpa [combIdx] using this
  · intro k hk
    by_contra hxk
    have := Finset.le_max' (Finset.univ.filter fun j => x j ≠ 0) k (by simpa using hxk)
    exact absurd hk (not_lt.2 this)
  · unfold combPar
    rw [dif_pos h]

theorem exists_top {x : Fin d → ℤ} (hx : x ≠ 0) : ∃ j, IsTop x j := by
  obtain ⟨j, hj, -⟩ := combPar_top hx
  exact ⟨j, hj⟩

theorem par_of_top {x : Fin d → ℤ} {j : Fin d} (h : IsTop x j) :
    combPar x = Function.update x j (x j - Int.sign (x j)) := by
  have hx : x ≠ 0 := fun h0 => h.1 (by simp [h0])
  obtain ⟨j', hj', hp⟩ := combPar_top hx
  rw [hp, hj'.unique h]

theorem int_sign_add_sign {a : ℤ} (ha : a ≠ 0) : Int.sign (a + Int.sign a) = Int.sign a := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    have : a + -1 < 0 := by omega
    rw [Int.sign_eq_neg_one_of_neg this]
  · rw [Int.sign_eq_one_of_pos h]
    have : 0 < a + 1 := by omega
    rw [Int.sign_eq_one_of_pos this]

/-- The structure of a child `c` of a non-root vertex `v` (`chapter-rotor-basic.tex` lines 2109-2111): either the straight child
`2v - par v`, in the same direction, or `v ± e_k` with `k` larger than the top index of `v`. -/
theorem step_top {c v : Fin d → ℤ} (_hc : c ≠ 0) (_hv : v ≠ 0) (hp : combPar c = v) {j k : Fin d} (hj : IsTop v j)
    (hk : IsTop c k) :
    (c = v + v - combPar v ∧ k = j) ∨
      (j < k ∧ c ≠ v + v - combPar v ∧ (c = v + Pi.single k 1 ∨ c = v - Pi.single k 1)) := by
  have hv' : v = Function.update c k (c k - Int.sign (c k)) := by rw [← hp]; exact par_of_top hk
  have hvk : v k = c k - Int.sign (c k) := by rw [hv']; simp
  have hvl : ∀ l, l ≠ k → v l = c l := fun l hl => by rw [hv']; simp [hl]
  have hck := hk.1
  by_cases hbig : 1 < |c k|
  · -- same direction
    have hvk0 : v k ≠ 0 := by
      rw [hvk]
      rcases lt_or_gt_of_ne hck with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]; rw [abs_of_neg h] at hbig; omega
      · rw [Int.sign_eq_one_of_pos h]; rw [abs_of_pos h] at hbig; omega
    have hvtop : IsTop v k := ⟨hvk0, fun l hl => by rw [hvl l (ne_of_gt hl)]; exact hk.2 l hl⟩
    have hkj : k = j := hvtop.unique hj |>.symm ▸ rfl
    left
    refine ⟨?_, hkj⟩
    have hpv := par_of_top hvtop
    have hsg : Int.sign (v k) = Int.sign (c k) := by
      rw [hvk]
      rcases lt_or_gt_of_ne hck with h | h
      · rw [Int.sign_eq_neg_one_of_neg h]
        have : c k - -1 < 0 := by rw [abs_of_neg h] at hbig; omega
        rw [Int.sign_eq_neg_one_of_neg this]
      · rw [Int.sign_eq_one_of_pos h]
        have : 0 < c k - 1 := by rw [abs_of_pos h] at hbig; omega
        rw [Int.sign_eq_one_of_pos this]
    funext l
    by_cases hl : l = k
    · subst hl
      have h1 : combPar v l = v l - (v l).sign := by rw [hpv]; simp
      simp only [Pi.sub_apply, Pi.add_apply, h1, hsg]
      rw [hvk]; ring
    · simp [hpv, hl, hvl l hl]
  · -- a new direction
    have hc1 : c k = 1 ∨ c k = -1 := by
      rcases lt_or_gt_of_ne hck with h | h
      · rw [abs_of_neg h] at hbig; omega
      · rw [abs_of_pos h] at hbig; omega
    have hvk0 : v k = 0 := by
      rw [hvk]; rcases hc1 with h | h <;> simp [h]
    have hjk : j < k := by
      rcases lt_trichotomy j k with h | h | h
      · exact h
      · exact absurd (h ▸ hvk0) hj.1
      · exact absurd (by rw [hvl j (ne_of_gt h)]; exact hk.2 j h) hj.1
    right
    refine ⟨hjk, ?_, ?_⟩
    · intro hcs
      have hpv := par_of_top hj
      have hcj : IsTop c j := by
        refine ⟨?_, fun l hl => ?_⟩
        · rw [hcs, hpv]; simp
          have := hj.1
          intro h
          rcases lt_or_gt_of_ne this with h' | h'
          · rw [Int.sign_eq_neg_one_of_neg h'] at h; omega
          · rw [Int.sign_eq_one_of_pos h'] at h; omega
        · rw [hcs, hpv]
          have := hj.2 l hl
          simp [Function.update, Ne.symm (ne_of_lt hl), this]
      have := hcj.unique hk
      omega
    · rcases hc1 with h | h
      · left
        funext l
        by_cases hl : l = k
        · subst hl; simp [h, hvk0]
        · simp [hl, hvl l hl]
      · right
        funext l
        by_cases hl : l = k
        · subst hl; simp [h, hvk0]
        · simp [hl, hvl l hl]

end CombStruct

end LaplacianGrowth
