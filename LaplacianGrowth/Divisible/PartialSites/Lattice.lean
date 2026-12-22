/-
Sums over the neighbors of a site of ℤ^d, and the `ℓ¹` norm.
-/
import LaplacianGrowth.Divisible.PartialSites.Defs
import LaplacianGrowth.Lattice.Properties

namespace LaplacianGrowth.PartialSites

open LaplacianGrowth Finset

variable {d : ℕ}

/-- The sum of `f` over the `2d` neighbors of `x`. -/
def nbSum (f : Site d → ℝ) (x : Site d) : ℝ := ∑ k, (f (x + Pi.single k 1) + f (x + Pi.single k (-1)))

theorem laplacian_eq (f : Site d → ℝ) (x : Site d) :
    (zd d).laplacian f x = nbSum f x - 2 * d * f x := by
  have h : ∀ k : Fin d, x - Pi.single k 1 = x + Pi.single k (-1) := fun k => by
    rw [Pi.single_neg, sub_eq_add_neg]
  rw [zd_laplacian_apply]
  simp only [h, nbSum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The neighbor sum, listing the two directions of each axis starting with the sign `s`. -/
theorem nbSum_sign {s : ℤ} (hs : s = 1 ∨ s = -1) (f : Site d → ℝ) (x : Site d) :
    nbSum f x = ∑ k, (f (x + Pi.single k s) + f (x + Pi.single k (-s))) := by
  rcases hs with rfl | rfl
  · rfl
  · refine sum_congr rfl fun k _ => ?_
    rw [neg_neg, add_comm]

theorem nbSum_nonneg {f : Site d → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Site d) : 0 ≤ nbSum f x :=
  sum_nonneg fun _ _ => add_nonneg (hf _) (hf _)

theorem le_nbSum {f : Site d → ℝ} (hf : ∀ y, 0 ≤ f y) (x : Site d) (k : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    f (x + Pi.single k s) ≤ nbSum f x := by
  rw [nbSum_sign hs]
  refine le_trans (le_add_of_nonneg_right (hf (x + Pi.single k (-s)))) ?_
  exact single_le_sum (f := fun k => f (x + Pi.single k s) + f (x + Pi.single k (-s)))
    (fun _ _ => add_nonneg (hf _) (hf _)) (mem_univ k)

/-! ## The `ℓ¹` norm -/

/-- The graph distance to the origin. -/
def norm1 (x : Site d) : ℤ := ∑ i, |x i|

/-- The number of nonzero coordinates. -/
def nz (x : Site d) : ℕ := (univ.filter fun i => x i ≠ 0).card

theorem norm1_nonneg (x : Site d) : 0 ≤ norm1 x := sum_nonneg fun _ _ => abs_nonneg _

theorem norm1_eq_zero {x : Site d} : norm1 x = 0 ↔ x = 0 := by
  unfold norm1
  rw [sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _]
  simp [funext_iff]

theorem nz_le_norm1 (x : Site d) : (nz x : ℤ) ≤ norm1 x := by
  unfold nz norm1
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact_mod_cast Int.one_le_abs h
  · simp

theorem norm1_single (k : Fin d) (a : ℤ) : norm1 (Pi.single k a : Site d) = |a| := by
  unfold norm1
  rw [sum_eq_single k]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

theorem norm1_add_single (x : Site d) (k : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    norm1 (x + Pi.single k s) = norm1 x + if s * x k < 0 then -1 else 1 := by
  have h : norm1 (x + Pi.single k s) - norm1 x = |x k + s| - |x k| := by
    unfold norm1
    rw [← sum_sub_distrib, sum_eq_single k]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  have h' : |x k + s| - |x k| = if s * x k < 0 then -1 else 1 := by
    simp only [abs_eq_max_neg]
    rcases hs with rfl | rfl <;> split_ifs <;> omega
  omega

/-- The neighbor sum of a function of the distance to the origin. -/
theorem nbSum_radial (g : ℤ → ℝ) (x : Site d) :
    nbSum (fun y => g (norm1 y)) x =
      nz x * g (norm1 x - 1) + (2 * d - nz x) * g (norm1 x + 1) := by
  have h : ∀ k : Fin d, g (norm1 (x + Pi.single k 1)) + g (norm1 (x + Pi.single k (-1))) =
      (if x k ≠ 0 then g (norm1 x - 1) - g (norm1 x + 1) else 0) + 2 * g (norm1 x + 1) := by
    intro k
    rw [norm1_add_single x k (Or.inl rfl), norm1_add_single x k (Or.inr rfl)]
    rcases lt_trichotomy (x k) 0 with hk | hk | hk
    · rw [if_pos (by omega), if_neg (by omega), if_pos hk.ne, ← sub_eq_add_neg]
      ring
    · rw [if_neg (by omega), if_neg (by omega), if_neg (not_not.2 hk)]
      ring
    · rw [if_neg (by omega), if_pos (by omega), if_pos hk.ne', ← sub_eq_add_neg]
      ring
  unfold nbSum
  simp only [h]
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    nsmul_eq_mul]
  unfold nz
  ring

/-- A site with one nonzero coordinate. -/
theorem eq_single_of_nz_eq_one {x : Site d} (h : nz x = 1) :
    ∃ k, x = Pi.single k (x k) ∧ norm1 x = |x k| := by
  obtain ⟨k, hk⟩ := card_eq_one.1 h
  have hx : x = Pi.single k (x k) := by
    funext i
    rcases eq_or_ne i k with rfl | hi
    · simp
    · rw [Pi.single_eq_of_ne hi]
      by_contra h0
      have : i ∈ ({k} : Finset (Fin d)) := hk ▸ mem_filter.2 ⟨mem_univ i, h0⟩
      exact hi (mem_singleton.1 this)
  refine ⟨k, hx, ?_⟩
  conv_lhs => rw [hx]
  exact norm1_single k (x k)

theorem nz_pos_of_norm1_pos {x : Site d} (h : 0 < norm1 x) : 0 < nz x := by
  refine card_pos.2 ?_
  by_contra hc
  rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hc
  have : x = 0 := funext fun i => not_not.1 (hc (mem_univ i))
  rw [← norm1_eq_zero] at this
  omega

theorem nz_eq_one_of_norm1_eq_one {x : Site d} (h : norm1 x = 1) : nz x = 1 := by
  have h1 := nz_le_norm1 x
  have h2 := nz_pos_of_norm1_pos (x := x) (by omega)
  omega

theorem norm1_eq_one {x : Site d} : norm1 x = 1 ↔ ∃ i : Fin d, x = Pi.single i 1 ∨ x = Pi.single i (-1) := by
  constructor
  · intro h
    obtain ⟨k, hx, hn⟩ := eq_single_of_nz_eq_one (nz_eq_one_of_norm1_eq_one h)
    have : |x k| = 1 := by omega
    rcases (abs_eq (zero_le_one' ℤ)).1 this with h' | h'
    · exact ⟨k, Or.inl (by rw [hx, h'])⟩
    · exact ⟨k, Or.inr (by rw [hx, h'])⟩
  · rintro ⟨i, rfl | rfl⟩ <;> rw [norm1_single] <;> rfl

end LaplacianGrowth.PartialSites
