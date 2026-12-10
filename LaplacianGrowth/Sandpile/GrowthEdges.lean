import LaplacianGrowth.Sandpile.ParallelLemmas

/-!
# Counting grains on `ℤ^d`: conservation of grains

Ingredient of `p.compact-growth-sandpile` (`chapter-sandpile.tex`, lines 1609-1765): the sum of the Laplacian of a
finitely supported function vanishes (conservation of grains). The toppled-edges bound for a cube is in
`Sandpile/GrowthConnected.lean`.
-/

namespace LaplacianGrowth

section GrowthEdges

variable {d : ℕ}

theorem zd_deg_ne_zero (hd : 1 ≤ d) (x : Fin d → ℤ) : (zd d).deg x ≠ 0 := by
  rw [zd_deg]; omega

theorem zd_card_nbrs (x : Fin d → ℤ) : (zdNbrs d x).card = 2 * d := by
  unfold zdNbrs
  rw [Finset.card_image_of_injective _ ((zd_isSimple d).2 x), Finset.card_univ, Fintype.card_fin, zd_deg]

/-- Conservation of grains: the Laplacian of a function whose support and its neighbours lie in `Z` sums to zero over `Z`. -/
theorem zd_sum_laplacianZ (f : (Fin d → ℤ) → ℤ) (Z : Finset (Fin d → ℤ))
    (hZ : ∀ y, f y ≠ 0 → y ∈ Z ∧ ∀ z, (zd d).Adj y z → z ∈ Z) :
    ∑ x ∈ Z, (zd d).laplacianZ f x = 0 := by
  have h1 : ∀ x, (zd d).laplacianZ f x = ∑ y ∈ zdNbrs d x, f y - 2 * d * f x := by
    intro x
    rw [Digraph.laplacianZ_eq, zd_sum_head_nbrs, zd_deg]
    push_cast
    ring
  simp only [h1, Finset.sum_sub_distrib]
  have h2 : ∀ x, ∑ y ∈ zdNbrs d x, f y = ∑ y ∈ Z, if y ∈ zdNbrs d x then f y else 0 := by
    intro x
    rw [Finset.sum_ite_mem]
    symm
    apply Finset.sum_subset Finset.inter_subset_right
    intro y hy hyn
    by_contra hne
    exact hyn (Finset.mem_inter.2 ⟨(hZ y hne).1, hy⟩)
  have h3 : ∀ y ∈ Z, ∑ x ∈ Z, (if y ∈ zdNbrs d x then f y else 0) = 2 * d * f y := by
    intro y _
    by_cases hfy : f y = 0
    · simp [hfy]
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have : Z.filter (fun x => y ∈ zdNbrs d x) = zdNbrs d y := by
        ext x
        simp only [Finset.mem_filter, mem_zdNbrs]
        constructor
        · rintro ⟨_, h⟩
          exact (zd_isSymmetric d x y).1 h
        · intro h
          exact ⟨(hZ y hfy).2 x h, (zd_isSymmetric d y x).1 h⟩
      rw [this, zd_card_nbrs]
      push_cast
      ring
  have h4 : ∑ x ∈ Z, ∑ y ∈ zdNbrs d x, f y = ∑ y ∈ Z, 2 * (d : ℤ) * f y := by
    simp only [h2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl h3
  rw [h4]
  simp

theorem zd_laplacianZ_nbrs (f : (Fin d → ℤ) → ℤ) (x : Fin d → ℤ) :
    (zd d).laplacianZ f x = ∑ y ∈ zdNbrs d x, f y - 2 * d * f x := by
  rw [Digraph.laplacianZ_eq, zd_sum_head_nbrs f x, zd_deg]
  push_cast
  ring

end GrowthEdges

end LaplacianGrowth
