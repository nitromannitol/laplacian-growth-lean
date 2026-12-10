import LaplacianGrowth.Sandpile.GroupOrderTiling

/-!
# Counting cosets by cutting the tile (`l.size`, the book's proof, part 2)

`chapter-sandpile.tex` at pin `65beea4`, lines 678-695: cut `P` along the unit cubes `k + C`, `k ∈ ℤ^m`, and translate each piece by `-k` into
`C`. For each coset of `ℤ^m Δ'` in `ℤ^m`, the pieces with `k` in that coset tile `C` exactly once, so `vol P` is the number
of cosets.
-/

namespace LaplacianGrowth.Digraph

open scoped Matrix

variable {V : Type*} [DecidableEq V] (G : Digraph V) [Fintype G.NonSink]

/-- `x ↦ x Δ'` is a bijection when `det Δ' ≠ 0`. -/
theorem count_rLapMap_bijective (h : G.rLap.det ≠ 0) : Function.Bijective G.rLapMap := by
  have hdet : (G.rLap.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [tile_det_map_eq]
    exact_mod_cast h
  have hU : IsUnit (G.rLap.map (Int.cast : ℤ → ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  exact ⟨Matrix.vecMul_injective_iff_isUnit.2 hU, Matrix.vecMul_surjective_iff_isUnit.2 hU⟩

/-- Membership in the row lattice `ℤ^m Δ'`. -/
theorem count_mem_rowLattice_iff (x : G.NonSink → ℤ) :
    x ∈ G.rowLattice ↔ ∃ w : G.NonSink → ℤ, w ᵥ* G.rLap = x := by
  unfold rowLattice
  rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
  rfl

/-- `rLapMap` of the cast of an integer vector `w` is the cast of `w Δ'`. -/
theorem count_rLapMap_cast (w : G.NonSink → ℤ) :
    G.rLapMap (fun i => (w i : ℝ)) = fun j => ((w ᵥ* G.rLap) j : ℝ) := by
  funext j
  simp [rLapMap, Matrix.vecMul, dotProduct, rLap]

omit [DecidableEq V] [Fintype G.NonSink] in
/-- `z ∈ (x ↦ x - v) '' S` iff `z + v ∈ S`. -/
theorem count_mem_image_sub (v : G.NonSink → ℝ) (S : Set (G.NonSink → ℝ)) (z : G.NonSink → ℝ) :
    z ∈ (fun y => y - v) '' S ↔ z + v ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa using hp
  · intro hz
    exact ⟨z + v, hz, by simp⟩

omit [DecidableEq V] [Fintype G.NonSink] in
/-- Translation by `-v`, as a preimage. -/
theorem count_image_sub_eq_preimage (v : G.NonSink → ℝ) (S : Set (G.NonSink → ℝ)) :
    (fun y => y - v) '' S = (fun y => y + v) ⁻¹' S := by
  ext z
  exact count_mem_image_sub G v S z

/-- Two integer vectors give the same sandpile class iff they differ by a vector `w Δ'`. -/
theorem count_mk_eq_iff (k k₀ : G.NonSink → ℤ) :
    (QuotientAddGroup.mk k : G.SandpileGroup) = QuotientAddGroup.mk k₀ ↔
      ∃ w : G.NonSink → ℤ, k = k₀ - w ᵥ* G.rLap := by
  rw [QuotientAddGroup.eq, count_mem_rowLattice_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [hw]; abel⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, by rw [hw]; abel⟩

/-- For fixed `z`, exactly one `k` in the class of `k₀` puts `z + k` in `P`. This is the book's
partition of `ℝ^m` by the translates `P + kΔ'`, read through the class of `k`. -/
theorem count_existsUnique_coset (h : G.rLap.det ≠ 0) (k₀ : G.NonSink → ℤ) (z : G.NonSink → ℝ) :
    ∃! k : G.NonSink → ℤ, (QuotientAddGroup.mk k : G.SandpileGroup) = QuotientAddGroup.mk k₀ ∧
      z + (fun i => (k i : ℝ)) ∈ G.tile := by
  obtain ⟨w₀, hw₀, huniq⟩ := existsUnique_sub_mem_tile G h (z + fun i => (k₀ i : ℝ))
  have key : ∀ w : G.NonSink → ℤ, z + (fun i => ((k₀ - w ᵥ* G.rLap) i : ℝ)) =
      (z + fun i => (k₀ i : ℝ)) - G.rLapMap (fun i => (w i : ℝ)) := by
    intro w
    rw [count_rLapMap_cast]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Int.cast_sub]
    ring
  refine ⟨k₀ - w₀ ᵥ* G.rLap, ⟨(count_mk_eq_iff G _ _).2 ⟨w₀, rfl⟩, ?_⟩, ?_⟩
  · rw [key w₀]
    exact hw₀
  · rintro k ⟨hk, hkmem⟩
    obtain ⟨w, rfl⟩ := (count_mk_eq_iff G k k₀).1 hk
    rw [key w] at hkmem
    rw [huniq w hkmem]

/-- `P` is measurable: it is the image of the cube under a continuous linear equivalence. -/
theorem count_measurableSet_tile (h : G.rLap.det ≠ 0) : MeasurableSet G.tile := by
  obtain ⟨hinj, hsurj⟩ := count_rLapMap_bijective G h
  let e : (G.NonSink → ℝ) ≃L[ℝ] (G.NonSink → ℝ) :=
    (LinearEquiv.ofBijective G.rLapMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv
  have hC : MeasurableSet G.unitCube := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have himg : G.tile = e '' G.unitCube := rfl
  rw [himg]
  exact e.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hC

/-- Translates of `P` are measurable. -/
theorem count_measurableSet_piece (h : G.rLap.det ≠ 0) (v : G.NonSink → ℝ) :
    MeasurableSet ((fun y => y - v) '' G.tile) := by
  rw [count_image_sub_eq_preimage G]
  exact (count_measurableSet_tile G h).preimage (measurable_add_const v)

/-- For each coset, the translated pieces with `k` in that coset tile the unit cube. -/
theorem tsum_volume_pieces_coset (h : G.rLap.det ≠ 0) (c : G.SandpileGroup) :
    ∑' k : {k : G.NonSink → ℤ // (QuotientAddGroup.mk k : G.SandpileGroup) = c},
      MeasureTheory.volume ((fun y => y - fun i => (k.1 i : ℝ)) '' G.tile ∩ G.unitCube) = 1 := by
  obtain ⟨k₀, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hunion : (⋃ k : {k : G.NonSink → ℤ // (QuotientAddGroup.mk k : G.SandpileGroup) = QuotientAddGroup.mk k₀},
      (fun y => y - fun i => (k.1 i : ℝ)) '' G.tile ∩ G.unitCube) = G.unitCube := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun k => Set.inter_subset_right) fun z hz => ?_
    obtain ⟨k', ⟨hk', hmem⟩, -⟩ := count_existsUnique_coset G h k₀ z
    exact Set.mem_iUnion.2 ⟨⟨k', hk'⟩, (count_mem_image_sub G _ _ z).2 hmem, hz⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun k : {k : G.NonSink → ℤ //
      (QuotientAddGroup.mk k : G.SandpileGroup) = QuotientAddGroup.mk k₀} =>
        (fun y => y - fun i => (k.1 i : ℝ)) '' G.tile ∩ G.unitCube) := by
    rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ hne
    refine Set.disjoint_left.2 fun z hz₁ hz₂ => hne ?_
    have m₁ := (count_mem_image_sub G _ _ z).1 hz₁.1
    have m₂ := (count_mem_image_sub G _ _ z).1 hz₂.1
    obtain ⟨k', -, huniq⟩ := count_existsUnique_coset G h k₀ z
    have e₁ := huniq k₁ ⟨hk₁, m₁⟩
    have e₂ := huniq k₂ ⟨hk₂, m₂⟩
    exact Subtype.ext (e₁.trans e₂.symm)
  have hmeas : ∀ k : {k : G.NonSink → ℤ // (QuotientAddGroup.mk k : G.SandpileGroup) = QuotientAddGroup.mk k₀},
      MeasurableSet ((fun y => y - fun i => (k.1 i : ℝ)) '' G.tile ∩ G.unitCube) := fun k =>
    (count_measurableSet_piece G h _).inter (MeasurableSet.univ_pi fun _ => measurableSet_Ico)
  have hm := MeasureTheory.measure_iUnion (μ := MeasureTheory.volume) hdisj hmeas
  rw [hunion, tile_volume_unitCube] at hm
  exact hm.symm

omit [DecidableEq V] [Fintype G.NonSink] in
/-- Membership in the unit cube translated by `k`: `z - k ∈ [0,1)^m` coordinatewise. -/
theorem count_mem_cube_iff (k : G.NonSink → ℤ) (z : G.NonSink → ℝ) :
    z ∈ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube ↔ ∀ i, 0 ≤ z i - k i ∧ z i - k i < 1 := by
  simp [unitCube, Set.mem_pi, Set.mem_Ico]

omit [DecidableEq V] in
/-- The cube `k + C` as a set: measurable. -/
theorem count_measurableSet_cube (k : G.NonSink → ℤ) :
    MeasurableSet ((fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) :=
  (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (continuous_sub_right _).measurable

/-- Cutting `P` along the unit cubes: `vol P = ∑_k vol (P ∩ (k + C))`. -/
theorem count_volume_tile_eq_tsum (h : G.rLap.det ≠ 0) :
    MeasureTheory.volume G.tile = ∑' k : G.NonSink → ℤ,
      MeasureTheory.volume (G.tile ∩ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) := by
  have hdisj : Pairwise (Function.onFun Disjoint fun k : G.NonSink → ℤ =>
      G.tile ∩ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) := by
    intro k₁ k₂ hne
    refine Set.disjoint_left.2 fun z hz₁ hz₂ => hne ?_
    funext i
    have a₁ := (count_mem_cube_iff G k₁ z).1 hz₁.2 i
    have a₂ := (count_mem_cube_iff G k₂ z).1 hz₂.2 i
    have b₁ : (k₁ i : ℝ) < k₂ i + 1 := by linarith [a₁.1, a₁.2, a₂.1, a₂.2]
    have b₂ : (k₂ i : ℝ) < k₁ i + 1 := by linarith [a₁.1, a₁.2, a₂.1, a₂.2]
    have c₁ : k₁ i < k₂ i + 1 := by exact_mod_cast b₁
    have c₂ : k₂ i < k₁ i + 1 := by exact_mod_cast b₂
    omega
  have hunion : (⋃ k : G.NonSink → ℤ, G.tile ∩ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) = G.tile := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun k => Set.inter_subset_left) fun z hz => ?_
    refine Set.mem_iUnion.2 ⟨fun i => ⌊z i⌋, hz, (count_mem_cube_iff G _ z).2 fun i => ?_⟩
    exact ⟨by linarith [Int.floor_le (z i)], by linarith [Int.lt_floor_add_one (z i)]⟩
  have hm := MeasureTheory.measure_iUnion (μ := MeasureTheory.volume) hdisj fun k =>
    (count_measurableSet_tile G h).inter (count_measurableSet_cube G k)
  rw [hunion] at hm
  exact hm

/-- The piece `(P - k) ∩ C` has the same volume as `P ∩ (k + C)`. -/
theorem count_volume_piece_eq (k : G.NonSink → ℤ) :
    MeasureTheory.volume ((fun y => y - fun i => (k i : ℝ)) '' G.tile ∩ G.unitCube) =
      MeasureTheory.volume (G.tile ∩ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) := by
  have e : (fun y => y - fun i => (k i : ℝ)) '' G.tile ∩ G.unitCube =
      (fun y => y + fun i => (k i : ℝ)) ⁻¹' (G.tile ∩ (fun y => y - fun i => (k i : ℝ)) ⁻¹' G.unitCube) := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, count_mem_image_sub G, add_sub_cancel_right]
  rw [e, MeasureTheory.measure_preimage_add_right]

/-- `vol P` is the number of cosets. FILL: the proof uses that the number of cosets is finite without saying so; it
follows from `vol P = |det L'| < ∞`. -/
theorem volume_tile_eq_natCard (h : G.rLap.det ≠ 0) :
    MeasureTheory.volume G.tile = (Nat.card G.SandpileGroup : ENNReal) := by
  -- cut `P` into cubes, then regroup the pieces by coset; each coset contributes `1`
  have hsum : MeasureTheory.volume G.tile = ∑' _ : G.SandpileGroup, (1 : ENNReal) := by
    rw [count_volume_tile_eq_tsum G h]
    refine (tsum_congr fun k => (count_volume_piece_eq G k).symm).trans ?_
    refine ((ENNReal.tsum_fiberwise _ (QuotientAddGroup.mk : (G.NonSink → ℤ) → G.SandpileGroup)).symm).trans ?_
    exact tsum_congr fun c => tsum_volume_pieces_coset G h c
  -- `vol P < ∞`, so there are finitely many cosets
  have hfin : Finite G.SandpileGroup := by
    by_contra hinf
    haveI := not_finite_iff_infinite.1 hinf
    have htop : MeasureTheory.volume G.tile = ⊤ :=
      hsum.trans (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)
    rw [volume_tile G] at htop
    exact ENNReal.ofReal_ne_top htop
  haveI := Fintype.ofFinite G.SandpileGroup
  rw [hsum, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

/-- `l.size`, by the book's tiling argument. -/
theorem natCard_sandpileGroup_tiling (h : G.rLap.det ≠ 0) : Nat.card G.SandpileGroup = G.rLap.det.natAbs := by
  have h1 := volume_tile_eq_natCard G h
  rw [volume_tile G] at h1
  have h2 : ENNReal.ofReal |(G.rLap.det : ℝ)| = ((G.rLap.det.natAbs : ℕ) : ENNReal) := by
    rw [← ENNReal.ofReal_natCast]
    congr 1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  exact_mod_cast (h1.symm.trans h2)

end LaplacianGrowth.Digraph
