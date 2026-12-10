import LaplacianGrowth.Percolation.SmallAnnuli

/-!
# Parts (b), (c) and (d) of `x.percolation-annulus-cycle` in the printed form

`chapter-solutions.tex` (pin 65beea4), lines 5203-5276. The steps of the solution are the library lemmas of
`LaplacianGrowth/Percolation/` (Step 1 `hcrossing_iff_not_dualVCrossing`, Step 4 `step4`, Step 7 `exists_boundary_cycle`);
here they are put in the form of the printed claims: "exactly one" of the two crossings, the inequality with the constant
`1/32`, and the simple cycle contained in the four crossings of a square annulus.
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation.ExAnnulus

/-- Part (b), Step 1 (lines 5213-5217, 65beea4): for `R = [0, m] × [0, n]` exactly one of the following occurs: `R` has a
horizontal crossing, or `R*` has a vertical crossing (`hcrossing_iff_not_dualVCrossing`: not both, by (P); one of them,
by the set `M` and the parity argument).
DIFFERENCE OF FORM (E-064): (P) at line 5213, inside
`hcrossing_iff_not_dualVCrossing`. -/
theorem xor_hcrossing_dualVCrossing {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (ω : Config) :
    Xor (HCrossing ω 0 m 0 n) (DualVCrossing ω m n) := by
  have h := hcrossing_iff_not_dualVCrossing hm hn ω
  by_cases ha : HCrossing ω 0 m 0 n
  · exact Or.inl ⟨ha, h.1 ha⟩
  · exact Or.inr ⟨not_not.1 (mt h.2 ha), ha⟩

/-- Part (c), Step 4 (`chapter-solutions.tex` at `65beea4`, line 5249): `Π(2m - n, 2n) ≥ P(X) P(X_1) Π(n, n) ≥ Π(m, 2n)² / 32`
(`step4`, with `P(X) = P(X_1)` by `percLaw_XEv_eq_XEv₁`; the constant `(1/2)^5` is `1/32`). -/
theorem crossProb_sq_div_le {n m : ℤ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) :
    crossProb (1 / 2) m (2 * n) ^ 2 / 32 ≤ crossProb (1 / 2) (2 * m - n) (2 * n) := by
  have h32 : (2⁻¹ : ENNReal) ^ 5 = 32⁻¹ := by
    rw [← ENNReal.inv_pow]
    norm_num
  calc crossProb (1 / 2) m (2 * n) ^ 2 / 32 = (2⁻¹ : ENNReal) ^ 5 * crossProb (1 / 2) m (2 * n) ^ 2 := by
        rw [h32, div_eq_mul_inv, mul_comm]
    _ ≤ _ := step4 hn hm

/-- Part (d), Step 7 (lines 5262-5273, 65beea4): crossings of the four rectangles `R₁, …, R₄` of the square annulus
contain a simple cycle surrounding the origin. With `W₀` a set of edges of the four rectangles containing the four
crossings: the squares `U` reached from the square centered at `z = (0, 1/2)` by chains crossing no edge of `W₀` lie in
`R₀` (`Usq_subset`, by (P)); the edges `J` with exactly one adjacent square in `U` lie in `W₀` (`Jb_subset`), and a simple
cycle of `J` is crossed an odd number of times by the upward ray from `z` (`exists_boundary_cycle`); it surrounds the
origin (`LatCycle.surrounds_of_odd`), the origin being off the curve since the rectangles avoid it (FILL: every point of
an edge of `R₁`, `R₂`, `R₃`, `R₄` has `v ≥ ℓ + 2`, `u ≥ ℓ + 5/2`, `v ≤ -(ℓ + 2)`, `u ≤ -(ℓ + 5/2)` respectively).
DIFFERENCE OF FORM (E-064, E-065): (P) at line 5271, inside
`Usq_subset`; Jordan at line 5273, by `LatCycle.surrounds_of_odd`. -/
theorem frame_cycle {N ℓ : ℤ} (hℓ : 1 ≤ ℓ) (hN : ℓ + 3 ≤ N) {W₀ : Edge → Prop} (F : FrameCrossings W₀ N ℓ)
    (hW : ∀ e, W₀ e → EdgeInRect (1 - N) N (ℓ + 2) N e ∨ EdgeInRect (ℓ + 3) N (-N) N e ∨
      EdgeInRect (1 - N) N (-N) (-(ℓ + 2)) e ∨ EdgeInRect (1 - N) (-(ℓ + 2)) (-N) N e) :
    ∃ Λ : LatCycle, (∀ i, W₀ (edgeOf (Λ.vtx i) (Λ.vtx (finRotate Λ.len i)))) ∧ Λ.Surrounds := by
  obtain ⟨C, hC, hodd⟩ := exists_boundary_cycle (N := N) (U := Usq W₀) (by omega)
    (fun s hs => Usq_subset hℓ hN F hs) Relation.ReflTransGen.refl
  refine ⟨C, fun i => Jb_subset (hC i), C.surrounds_of_odd ?_ hodd⟩
  intro h0
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h0
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hadj := C.adj i
  rcases hW _ (Jb_subset (hC i)) with hq | hq | hq | hq <;> obtain ⟨hu, hv⟩ := inRect_of_edge hadj hq <;>
    obtain ⟨b1, b2, b3, b4⟩ := seg_box hu hv hi <;> dsimp only at b1 b2 b3 b4 <;> push_cast at b1 b2 b3 b4 <;> linarith

end LaplacianGrowth.Percolation.ExAnnulus
