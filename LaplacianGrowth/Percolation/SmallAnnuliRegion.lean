import LaplacianGrowth.Percolation.AnnulusCycle

/-!
# The region inside the cycle of Step 8 of `x.percolation-annulus-cycle`

`chapter-solutions.tex` at 65beea4, line 5275: the cycle of Step 8 "surrounds the origin since the replacements only
enlarge the region inside the rectangle". The region inside the rectangle `|u| ≤ ℓ + 1/2`, `|v| ≤ ℓ`, enlarged by the
two replacements, is `notchedBox ℓ`. It is the open rectangle `|u| < ℓ + 1/2`, `|v| < ℓ` together with the open strip
`|u| < 1/2`, `|v| < ℓ + 1`, that is, with the two unit squares `|u| < 1/2`, `ℓ < |v| < ℓ + 1` the replacements add and
the open segments `|u| < 1/2`, `|v| = ℓ` they remove from the curve. This file proves (the frontier computation is a
FILL: the book does not spell it out):
* the region is open and bounded and contains the origin;
* its frontier consists of the twelve sides of the notched rectangle (`frontier_cases`);
* a cycle whose curve contains the frontier of such a region and misses the origin surrounds the origin
  (`surrounds_of_region`): the component of the origin in the complement of the curve stays in the region.
-/

open Set

namespace LaplacianGrowth.Percolation

/-- The region inside the rectangle `|u| ≤ L + 1/2`, `|v| ≤ L`, enlarged by the two replacements of Step 8 (open). -/
def notchedBox (L : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-(L + 1 / 2)) (L + 1 / 2) ×ˢ Ioo (-L) L ∪ Ioo (-(1 / 2)) (1 / 2) ×ˢ Ioo (-(L + 1)) (L + 1)

/-- The same region with its frontier (closed). -/
def notchedBoxClosed (L : ℝ) : Set (ℝ × ℝ) :=
  Icc (-(L + 1 / 2)) (L + 1 / 2) ×ˢ Icc (-L) L ∪ Icc (-(1 / 2)) (1 / 2) ×ˢ Icc (-(L + 1)) (L + 1)

theorem notchedBox_open (L : ℝ) : IsOpen (notchedBox L) :=
  (isOpen_Ioo.prod isOpen_Ioo).union (isOpen_Ioo.prod isOpen_Ioo)

theorem notchedBox_subset (L : ℝ) : notchedBox L ⊆ notchedBoxClosed L :=
  union_subset_union (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
    (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

theorem notchedBoxClosed_closed (L : ℝ) : IsClosed (notchedBoxClosed L) :=
  (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)

theorem notchedBox_bounded (L : ℝ) : Bornology.IsBounded (notchedBox L) :=
  ((isCompact_Icc.prod isCompact_Icc).union (isCompact_Icc.prod isCompact_Icc)).isBounded.subset (notchedBox_subset L)

theorem zero_mem_notchedBox {L : ℝ} (hL : 0 < L) : ((0 : ℝ), (0 : ℝ)) ∈ notchedBox L := by
  simp only [notchedBox, mem_union, mem_prod, mem_Ioo]
  left
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- FILL (line 5275 does not spell it out). A point of the frontier of the region lies on one of the twelve sides of
the notched rectangle: the vertical sides `u = ±(L + 1/2)`, the four parts of the horizontal sides `v = ±L` with
`|u| ≥ 1/2`, the tops of the notches `v = ±(L + 1)`, and the four sides of the notches `u = ±1/2`, `L ≤ |v| ≤ L + 1`. -/
theorem frontier_cases {L u v : ℝ} (hL : 0 < L) (hz : (u, v) ∈ frontier (notchedBox L)) :
    (u = L + 1 / 2 ∧ -L ≤ v ∧ v ≤ L) ∨ (u = -(L + 1 / 2) ∧ -L ≤ v ∧ v ≤ L) ∨
    (v = L ∧ 1 / 2 ≤ u ∧ u ≤ L + 1 / 2) ∨ (v = L ∧ -(L + 1 / 2) ≤ u ∧ u ≤ -(1 / 2)) ∨
    (v = -L ∧ -(L + 1 / 2) ≤ u ∧ u ≤ -(1 / 2)) ∨ (v = -L ∧ 1 / 2 ≤ u ∧ u ≤ L + 1 / 2) ∨
    (v = L + 1 ∧ -(1 / 2) ≤ u ∧ u ≤ 1 / 2) ∨ (v = -(L + 1) ∧ -(1 / 2) ≤ u ∧ u ≤ 1 / 2) ∨
    (u = 1 / 2 ∧ L ≤ v ∧ v ≤ L + 1) ∨ (u = -(1 / 2) ∧ L ≤ v ∧ v ≤ L + 1) ∨
    (u = -(1 / 2) ∧ -(L + 1) ≤ v ∧ v ≤ -L) ∨ (u = 1 / 2 ∧ -(L + 1) ≤ v ∧ v ≤ -L) := by
  have h1 : (u, v) ∈ notchedBoxClosed L :=
    closure_minimal (notchedBox_subset L) (notchedBoxClosed_closed L) (frontier_subset_closure hz)
  have h2 : (u, v) ∉ notchedBox L := by
    have := hz.2
    rwa [(notchedBox_open L).interior_eq] at this
  have hR1 : ¬ (-(L + 1 / 2) < u ∧ u < L + 1 / 2 ∧ -L < v ∧ v < L) := fun ⟨a, b, c, d⟩ => h2 (by
    simp only [notchedBox, mem_union, mem_prod, mem_Ioo]
    exact Or.inl ⟨⟨a, b⟩, c, d⟩)
  have hR2 : ¬ (-(1 / 2) < u ∧ u < 1 / 2 ∧ -(L + 1) < v ∧ v < L + 1) := fun ⟨a, b, c, d⟩ => h2 (by
    simp only [notchedBox, mem_union, mem_prod, mem_Ioo]
    exact Or.inr ⟨⟨a, b⟩, c, d⟩)
  simp only [notchedBoxClosed, mem_union, mem_prod, mem_Icc] at h1
  have key : ((-(L + 1 / 2) ≤ u ∧ u ≤ L + 1 / 2) ∧ -L ≤ v ∧ v ≤ L) ∨
      ((-(1 / 2) ≤ u ∧ u ≤ 1 / 2) ∧ (-(L + 1) ≤ v ∧ v ≤ L + 1) ∧ (v < -L ∨ L < v)) := by
    rcases h1 with h | ⟨⟨hu1, hu2⟩, hv1, hv2⟩
    · exact Or.inl h
    by_cases hv : -L ≤ v ∧ v ≤ L
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, hv⟩
    refine Or.inr ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, ?_⟩
    by_contra hc
    push Not at hc
    exact hv hc
  rcases key with ⟨⟨hu1, hu2⟩, hv1, hv2⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩, hlt | hgt⟩
  · -- a point of the closed rectangle outside the open region
    rcases hu2.eq_or_lt with h | h
    · exact Or.inl ⟨h, hv1, hv2⟩
    rcases hu1.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl ⟨h'.symm, hv1, hv2⟩)
    have hv : v = L ∨ v = -L := by
      by_contra hc
      push Not at hc
      exact hR1 ⟨h', h, lt_of_le_of_ne hv1 (Ne.symm hc.2), lt_of_le_of_ne hv2 hc.1⟩
    have hu : u ≤ -(1 / 2) ∨ 1 / 2 ≤ u := by
      by_contra hc
      push Not at hc
      exact hR2 ⟨hc.1, hc.2, by linarith, by linarith⟩
    rcases hv with rfl | rfl <;> rcases hu with hu | hu
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu1, hu⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, hu, hu2⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu1, hu⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hu, hu2⟩)))))
  · -- a point of the bottom notch
    rcases hv1.eq_or_lt with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.symm, hu1, hu2⟩)))))))
    have hu : u = -(1 / 2) ∨ u = 1 / 2 := by
      by_contra hc
      push Not at hc
      exact hR2 ⟨lt_of_le_of_ne hu1 (Ne.symm hc.1), lt_of_le_of_ne hu2 hc.2, h, by linarith⟩
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hv1, hlt.le⟩))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨rfl, hv1, hlt.le⟩))))))))))
  · -- a point of the top notch
    rcases hv2.eq_or_lt with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hu1, hu2⟩))))))
    have hu : u = -(1 / 2) ∨ u = 1 / 2 := by
      by_contra hc
      push Not at hc
      exact hR2 ⟨lt_of_le_of_ne hu1 (Ne.symm hc.1), lt_of_le_of_ne hu2 hc.2, by linarith, h⟩
    rcases hu with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨rfl, hgt.le, hv2⟩)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hgt.le, hv2⟩))))))))

/-- A cycle whose curve misses the origin and contains the frontier of an open bounded region containing the origin
surrounds the origin: the component of the origin in the complement of the curve is preconnected and misses the
frontier, so it lies in the region or outside its closure, and it meets the region. -/
theorem surrounds_of_region (Λ : LatCycle) {B : Set (ℝ × ℝ)} (hB : IsOpen B) (hb : Bornology.IsBounded B)
    (h0 : ((0 : ℝ), (0 : ℝ)) ∈ B) (hfr : frontier B ⊆ Λ.curve) (h0c : ((0 : ℝ), (0 : ℝ)) ∉ Λ.curve) :
    Λ.Surrounds := by
  refine ⟨h0c, hb.subset ?_⟩
  have hKc : connectedComponentIn Λ.curveᶜ ((0 : ℝ), (0 : ℝ)) ⊆ Λ.curveᶜ := connectedComponentIn_subset _ _
  have hsub : connectedComponentIn Λ.curveᶜ ((0 : ℝ), (0 : ℝ)) ⊆ B ∪ (closure B)ᶜ := fun z hz => by
    by_cases h1 : z ∈ B
    · exact Or.inl h1
    · refine Or.inr fun h2 => hKc hz (hfr ⟨h2, ?_⟩)
      rwa [hB.interior_eq]
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hB isClosed_closure.isOpen_compl
    (Disjoint.mono_left subset_closure disjoint_compl_right) hsub
    ⟨_, mem_connectedComponentIn h0c, h0⟩

/-! ### Points of the sides on the segments between lattice points -/

/-- A point of the vertical side `u = a - 1/2` between heights `k` and `k + 1`. -/
theorem vseg_mem (a k : ℤ) {v : ℝ} (h1 : (k : ℝ) ≤ v) (h2 : v ≤ k + 1) :
    ((a : ℝ) - 1 / 2, v) ∈ segment ℝ (LatCycle.pt (a, k)) (LatCycle.pt (a, k + 1)) :=
  ⟨k + 1 - v, v - k, by linarith, by linarith, by ring, by
    simp only [LatCycle.pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    push_cast
    constructor <;> ring⟩

/-- A point of the horizontal side `v = w` between `u = k - 1/2` and `u = k + 1/2`. -/
theorem hseg_mem (k w : ℤ) {u : ℝ} (h1 : (k : ℝ) - 1 / 2 ≤ u) (h2 : u ≤ k + 1 / 2) :
    (u, (w : ℝ)) ∈ segment ℝ (LatCycle.pt (k, w)) (LatCycle.pt (k + 1, w)) :=
  ⟨k + 1 / 2 - u, u - k + 1 / 2, by linarith, by linarith, by ring, by
    simp only [LatCycle.pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
    push_cast
    constructor <;> ring⟩

/-- An integer unit interval `[k, k + 1] ⊆ [c, d]` containing a given point of `[c, d]`. -/
theorem exists_int_unit {c d : ℤ} (hcd : c < d) {x : ℝ} (h1 : (c : ℝ) ≤ x) (h2 : x ≤ d) :
    ∃ k : ℤ, c ≤ k ∧ k < d ∧ (k : ℝ) ≤ x ∧ x ≤ k + 1 := by
  by_cases hx : x < d
  · exact ⟨⌊x⌋, Int.le_floor.2 h1, Int.floor_lt.2 hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  · refine ⟨d - 1, by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith [not_lt.1 hx]

end LaplacianGrowth.Percolation
