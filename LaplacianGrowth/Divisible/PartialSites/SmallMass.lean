/-
For `m ≤ 2d+1` the odometer in closed form.
-/
import LaplacianGrowth.Divisible.PartialSites.Odometer

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth LaplacianGrowth.Digraph Finset

variable {d : ℕ} {m : ℝ} {v : ℕ → Site d}

theorem source_eq_norm1 (x : Site d) : source d m x = if norm1 x = 0 then m else 0 := by
  rcases eq_or_ne x 0 with rfl | h
  · rw [source_zero, if_pos (norm1_eq_zero.2 rfl)]
  · rw [source_of_ne h, if_neg (mt norm1_eq_zero.1 h)]

/-- The mass balance for an odometer which depends on the distance to the origin only. -/
theorem balance_radial (g : ℤ → ℝ) (x : Site d) :
    source d m x + nbSum (fun y => g (norm1 y)) x - 2 * d * g (norm1 x) =
      (if norm1 x = 0 then m else 0) + (nz x * g (norm1 x - 1) + (2 * d - nz x) * g (norm1 x + 1))
        - 2 * d * g (norm1 x) := by
  rw [source_eq_norm1, nbSum_radial]

theorem nz_zero_of_norm1_zero {x : Site d} (h : norm1 x = 0) : nz x = 0 := by
  have := nz_le_norm1 x
  omega

theorem radial_support_finite (g : ℤ → ℝ) {N : ℤ} (hg : ∀ n, N < n → g n = 0) :
    (Function.support fun y : Site d => g (norm1 y)).Finite := by
  refine (Set.Finite.pi fun _ : Fin d => Set.finite_Icc (-N) N).subset fun x hx => ?_
  intro i _
  have h1 : norm1 x ≤ N := not_lt.1 fun h => hx (hg _ h)
  have h2 : |x i| ≤ norm1 x := single_le_sum (f := fun j => |x j|) (fun _ _ => abs_nonneg _) (mem_univ i)
  exact abs_le.1 (h2.trans h1)

/-- The final masses for `0 < m ≤ 2d+1`. -/
theorem finalMass_small (hd : 1 ≤ d) (hm : 0 < m) (hm' : m ≤ 2 * d + 1) (hv : IsThorough v) (x : Site d) :
    finalMass d m v x =
      if norm1 x = 0 then min m 1 else if norm1 x = 1 then max (m - 1) 0 / (2 * d) else 0 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := max (m - 1) 0 / (2 * d) with hc
  have hc0 : 0 ≤ c := div_nonneg (le_max_right _ _) (by positivity)
  have h2dc : 2 * d * c = max (m - 1) 0 := by
    rw [hc]
    field_simp
  have hc1 : c ≤ 1 := by
    rw [hc, div_le_one (by positivity)]
    exact max_le (by linarith) (by positivity)
  set g : ℤ → ℝ := fun n => if n = 0 then c else 0 with hg
  have bal : ∀ y : Site d, source d m y + nbSum (fun y => g (norm1 y)) y - 2 * d * g (norm1 y) =
      if norm1 y = 0 then min m 1 else if norm1 y = 1 then c else 0 := by
    intro y
    have hn := norm1_nonneg y
    rw [balance_radial g y]
    simp only [hg]
    by_cases h0 : norm1 y = 0
    · rw [nz_zero_of_norm1_zero h0, h0]
      norm_num
      rw [h2dc]
      rcases le_total m 1 with h | h
      · rw [min_eq_left h, max_eq_right (by linarith)]
        ring
      · rw [min_eq_right h, max_eq_left (by linarith)]
        ring
    · by_cases h1 : norm1 y = 1
      · rw [nz_eq_one_of_norm1_eq_one h1, h1]
        norm_num
      · rw [if_neg h0, if_neg h0, if_neg h1, if_neg (show norm1 y - 1 ≠ 0 by omega),
          if_neg (show norm1 y + 1 ≠ 0 by omega), if_neg h0]
        ring
  have hu : odom d m v = fun y => g (norm1 y) := by
    refine (background hd hm.le hv).2.2 _ (radial_support_finite g (N := 0) fun n hn => ?_) (fun y => ?_)
      (fun y => ?_) fun y hy => ?_
    · exact if_neg (by omega)
    · simp only [hg]
      split_ifs
      exacts [hc0, le_rfl]
    · rw [bal]
      split_ifs
      exacts [min_le_right _ _, hc1, zero_le_one]
    · have h0 : norm1 y = 0 := by
        by_contra h0
        simp [hg, h0] at hy
      have hcpos : 0 < c := by simpa [hg, h0] using hy
      have h1m : 1 ≤ m := by
        by_contra h
        rw [hc, max_eq_right (by linarith [not_le.1 h]), zero_div] at hcpos
        exact lt_irrefl _ hcpos
      rw [bal, if_pos h0, min_eq_right h1m]
  rw [finalMass_eq, hu]
  exact bal x

theorem smallMass : SmallMass d := by
  intro hd m hm hm' hm1 v hv
  have hd1 : 1 ≤ d := by omega
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd1
  have key := finalMass_small hd1 hm hm'.le hv
  rcases lt_or_gt_of_ne hm1 with h | h
  · refine ⟨0, ?_⟩
    show 0 < finalMass d m v 0 ∧ finalMass d m v 0 < 1
    rw [key, if_pos (norm1_eq_zero.2 rfl), min_eq_left h.le]
    exact ⟨hm, h⟩
  · refine ⟨Pi.single ⟨0, hd1⟩ 1, ?_⟩
    have h1 : norm1 (Pi.single ⟨0, hd1⟩ 1 : Site d) = 1 := by
      rw [norm1_single]
      rfl
    show 0 < finalMass d m v _ ∧ finalMass d m v _ < 1
    rw [key, if_neg (by omega), if_pos h1, max_eq_left (by linarith)]
    exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

/-- At `m = 1` and `m = 2d+1` there is no partially filled site. -/
theorem zero_or_one_of_eq (hd : 1 ≤ d) (h : m = 1 ∨ m = 2 * d + 1) (hv : IsThorough v) (x : Site d) :
    finalMass d m v x = 0 ∨ finalMass d m v x = 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rcases h with rfl | rfl
  · have h1 : (1 : ℝ) ≤ 2 * d + 1 := by linarith
    rw [finalMass_small hd one_pos h1 hv, min_self, sub_self, max_self, zero_div]
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl, Or.inl rfl]
  · have hpos : (0 : ℝ) < 2 * d + 1 := by positivity
    rw [finalMass_small hd hpos le_rfl hv, add_sub_cancel_right, max_eq_left (by positivity),
      div_self (by positivity), min_eq_right (by linarith)]
    split_ifs
    exacts [Or.inr rfl, Or.inr rfl, Or.inl rfl]

end LaplacianGrowth.PartialSites
