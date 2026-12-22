/-
The configuration at `m = 2d²+d+1`. The odometer is `(d+1) δ₀ + ½ 1_N`, `N` the neighbors of the origin; this is checked
through the uniqueness of the finitely supported solution of the odometer conditions.
-/
import LaplacianGrowth.Divisible.PartialSites.SmallMass

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph Finset

variable {d : ℕ} {v : ℕ → Site d}

/-- The odometer as a function of the distance to the origin. -/
noncomputable def eqProfile (d : ℕ) (n : ℤ) : ℝ := if n = 0 then (d : ℝ) + 1 else if n = 1 then 1 / 2 else 0

theorem eq_balance (x : Site d) :
    source d (2 * d ^ 2 + d + 1) x + nbSum (fun y => eqProfile d (norm1 y)) x - 2 * d * eqProfile d (norm1 x) =
      if norm1 x ≤ 1 then 1 else if norm1 x = 2 then (nz x : ℝ) / 2 else 0 := by
  have hn := norm1_nonneg x
  rw [balance_radial (eqProfile d) x]
  unfold eqProfile
  by_cases h0 : norm1 x = 0
  · rw [nz_zero_of_norm1_zero h0, h0]
    norm_num
    ring
  · by_cases h1 : norm1 x = 1
    · rw [nz_eq_one_of_norm1_eq_one h1, h1]
      norm_num
      ring
    · by_cases h2 : norm1 x = 2
      · rw [h2]
        norm_num
        ring
      · rw [if_neg h0, if_neg (show norm1 x - 1 ≠ 0 by omega), if_neg (show norm1 x - 1 ≠ 1 by omega),
          if_neg (show norm1 x + 1 ≠ 0 by omega), if_neg (show norm1 x + 1 ≠ 1 by omega), if_neg h0, if_neg h1,
          if_neg (show ¬norm1 x ≤ 1 by omega), if_neg h2]
        ring

/-- A site at distance two has one or two nonzero coordinates. -/
theorem nz_of_norm1_two {x : Site d} (h : norm1 x = 2) : nz x = 1 ∨ nz x = 2 := by
  have h1 := nz_le_norm1 x
  have h2 := nz_pos_of_norm1_pos (x := x) (by omega)
  omega

theorem eq_odom (hd : 1 ≤ d) (hv : IsThorough v) :
    odom d (2 * d ^ 2 + d + 1) v = fun y => eqProfile d (norm1 y) := by
  have hm : (0 : ℝ) ≤ 2 * d ^ 2 + d + 1 := by positivity
  refine (background hd hm hv).2.2 _ (radial_support_finite (eqProfile d) (N := 1) fun n hn => ?_) (fun y => ?_)
    (fun y => ?_) fun y hy => ?_
  · unfold eqProfile
    rw [if_neg (by omega), if_neg (by omega)]
  · unfold eqProfile
    split_ifs <;> positivity
  · rw [eq_balance]
    split_ifs with h1 h2
    · exact le_rfl
    · rcases nz_of_norm1_two h2 with h | h <;> rw [h] <;> norm_num
    · exact zero_le_one
  · have hn := norm1_nonneg y
    have h1 : norm1 y ≤ 1 := by
      by_contra h
      have : eqProfile d (norm1 y) = 0 := by
        unfold eqProfile
        rw [if_neg (by omega), if_neg (by omega)]
      rw [this] at hy
      exact lt_irrefl _ hy
    rw [eq_balance, if_pos h1]

theorem eq_finalMass (hd : 1 ≤ d) (hv : IsThorough v) (x : Site d) :
    finalMass d (2 * d ^ 2 + d + 1) v x =
      if norm1 x ≤ 1 then 1 else if norm1 x = 2 then (nz x : ℝ) / 2 else 0 := by
  rw [finalMass_eq, eq_odom hd hv]
  exact eq_balance x

theorem equalityOdometer : EqualityOdometer d := by
  intro hd v hv x
  rw [eq_odom (by omega) hv]
  show eqProfile d (norm1 x) = _
  unfold eqProfile
  by_cases h0 : x = 0
  · rw [if_pos (norm1_eq_zero.2 h0), if_pos h0]
  · rw [if_neg (mt norm1_eq_zero.1 h0), if_neg h0]
    exact if_congr norm1_eq_one rfl rfl

theorem equalitySites : EqualitySites d := by
  intro hd v hv
  ext x
  show (0 < finalMass d (2 * d ^ 2 + d + 1) v x ∧ finalMass d (2 * d ^ 2 + d + 1) v x < 1) ↔
    ∃ i : Fin d, x = Pi.single i 2 ∨ x = Pi.single i (-2)
  rw [eq_finalMass (by omega) hv]
  constructor
  · rintro ⟨h0, h1⟩
    split_ifs at h0 h1 with hn h2
    · exact absurd h1 (lt_irrefl _)
    · have hnz : nz x = 1 := by
        rcases nz_of_norm1_two h2 with h | h
        · exact h
        · rw [h] at h1
          norm_num at h1
      obtain ⟨k, hx, hk⟩ := eq_single_of_nz_eq_one hnz
      have : |x k| = 2 := by omega
      rcases (abs_eq (zero_le_two (α := ℤ))).1 this with h' | h'
      · exact ⟨k, Or.inl (by rw [hx, h'])⟩
      · exact ⟨k, Or.inr (by rw [hx, h'])⟩
    · exact absurd h0 (lt_irrefl _)
  · rintro ⟨i, hi⟩
    have h2 : norm1 x = 2 := by
      rcases hi with rfl | rfl <;> rw [norm1_single] <;> rfl
    have hnz : nz x = 1 := by
      have : (univ.filter fun j => x j ≠ 0) = {i} := by
        ext j
        rcases hi with rfl | rfl <;> rcases eq_or_ne j i with rfl | hj <;> simp [*]
      rw [nz, this, card_singleton]
    rw [if_neg (by omega), if_pos h2, hnz]
    norm_num

theorem equality : Equality d := by
  intro hd v hv
  rw [equalitySites hd v hv]
  set f : Fin d × Bool → Site d := fun p => Pi.single p.1 (if p.2 then 2 else -2) with hf
  have hrange : {x : Site d | ∃ i : Fin d, x = Pi.single i 2 ∨ x = Pi.single i (-2)} = Set.range f := by
    ext x
    constructor
    · rintro ⟨i, rfl | rfl⟩
      exacts [⟨(i, true), rfl⟩, ⟨(i, false), rfl⟩]
    · rintro ⟨⟨i, b⟩, rfl⟩
      cases b
      exacts [⟨i, Or.inr rfl⟩, ⟨i, Or.inl rfl⟩]
  have hinj : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    have hb : (if b then (2 : ℤ) else -2) ≠ 0 := by cases b <;> decide
    have hij : i = j := by
      by_contra hij
      have := congrFun h i
      simp only [hf, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      exact hb this
    subst hij
    have := congrFun h i
    simp only [hf, Pi.single_eq_same] at this
    cases b <;> cases c <;> simp at this ⊢
  rw [hrange, Set.ncard_range_of_injective hinj]
  simp [mul_comm]

end LaplacianGrowth.PartialSites
