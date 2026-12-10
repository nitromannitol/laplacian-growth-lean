import LaplacianGrowth.Sandpile.Group
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The order of the sandpile group by tiling (`l.size`, the book's proof)

`chapter-sandpile.tex` at pin `65beea4`, lines 678-695. Let `m` be the number of non-sink vertices and `P` the image of the unit cube
`C = [0, 1)^m` under `x ↦ x Δ'`. Then `P` has volume `|det Δ'|`, the translates of `P` by the lattice `ℤ^m Δ'` partition `ℝ^m`,
and cutting `P` along unit cubes and translating the pieces into `C` covers `C` once for each coset of `ℤ^m Δ'` in `ℤ^m`.
This file: the first two facts.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V) [Fintype G.NonSink]

/-- The unit cube `[0, 1)^m`. -/
def unitCube : Set (G.NonSink → ℝ) := Set.pi Set.univ (fun _ => Set.Ico 0 1)

/-- `x ↦ x Δ'` on `ℝ^m`. -/
noncomputable def rLapMap : (G.NonSink → ℝ) →ₗ[ℝ] (G.NonSink → ℝ) :=
  Matrix.vecMulLinear (G.rLap.map (Int.cast : ℤ → ℝ))

/-- `P`, the image of the unit cube. -/
def tile : Set (G.NonSink → ℝ) := G.rLapMap '' G.unitCube

/-- The determinant of the matrix of `x ↦ x ᵥ* M` is the determinant of `M`. -/
theorem tile_det_vecMulLinear {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    LinearMap.det (Matrix.vecMulLinear A) = A.det := by
  have hT : Matrix.vecMulLinear A = Matrix.toLin' (Matrix.transpose A) := by
    refine LinearMap.ext fun x => ?_
    rw [Matrix.vecMulLinear_apply, Matrix.toLin'_apply, Matrix.mulVec_transpose]
  rw [hT, LinearMap.det_toLin', Matrix.det_transpose]

/-- The reduced Laplacian cast to `ℝ` has determinant `det Δ'`. -/
theorem tile_det_map_eq : (G.rLap.map (Int.cast : ℤ → ℝ)).det = (G.rLap.det : ℝ) := by
  have h := RingHom.map_det (Int.castRingHom ℝ) G.rLap
  simpa [RingHom.mapMatrix_apply] using h.symm

/-- `x ↦ x Δ'` has determinant `det Δ'`. -/
theorem tile_det_rLapMap : LinearMap.det G.rLapMap = (G.rLap.det : ℝ) := by
  unfold rLapMap
  rw [tile_det_vecMulLinear, tile_det_map_eq]

omit [DecidableEq V] in
/-- The unit cube `[0, 1)^m` has volume `1`. -/
theorem tile_volume_unitCube : MeasureTheory.volume G.unitCube = 1 := by
  unfold unitCube
  rw [Real.volume_pi_Ico]
  simp

/-- The volume of `P` is `|det Δ'|`. -/
theorem volume_tile : MeasureTheory.volume G.tile = ENNReal.ofReal |(G.rLap.det : ℝ)| := by
  unfold tile
  rw [MeasureTheory.Measure.addHaar_image_linearMap, tile_volume_unitCube, mul_one, tile_det_rLapMap]

/-- The translates of `P` by the lattice points `z Δ'`, `z ∈ ℤ^m`, partition `ℝ^m`. -/
theorem existsUnique_sub_mem_tile (h : G.rLap.det ≠ 0) (y : G.NonSink → ℝ) :
    ∃! z : G.NonSink → ℤ, y - G.rLapMap (fun i => (z i : ℝ)) ∈ G.tile := by
  have hdet : (G.rLap.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    rw [tile_det_map_eq]
    exact_mod_cast h
  have hU : IsUnit (G.rLap.map (Int.cast : ℤ → ℝ)) :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hinj : Function.Injective G.rLapMap := Matrix.vecMul_injective_iff_isUnit.2 hU
  have hsurj : Function.Surjective G.rLapMap := Matrix.vecMul_surjective_iff_isUnit.2 hU
  -- the preimage `w` of `y` under `x ↦ x Δ'`
  obtain ⟨w, hw⟩ := hsurj y
  -- `y - z Δ' ∈ P` iff `w - z ∈ [0,1)^m` iff `z = ⌊w⌋` coordinatewise
  have key : ∀ z : G.NonSink → ℤ, y - G.rLapMap (fun i => (z i : ℝ)) ∈ G.tile ↔ ∀ i, z i = ⌊w i⌋ := by
    intro z
    have h1 : y - G.rLapMap (fun i => (z i : ℝ)) = G.rLapMap (w - fun i => (z i : ℝ)) := by
      rw [map_sub, hw]
    have hfl : ∀ i, (0 ≤ w i - (z i : ℝ) ∧ w i - (z i : ℝ) < 1) ↔ z i = ⌊w i⌋ := by
      intro i
      rw [eq_comm, Int.floor_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        constructor <;> linarith
    unfold tile
    rw [h1, hinj.mem_set_image, unitCube, Set.mem_pi]
    refine Iff.trans ?_ (forall_congr' hfl)
    simp only [Set.mem_univ, true_implies, Set.mem_Ico, Pi.sub_apply]
  refine ⟨fun i => ⌊w i⌋, (key _).2 fun i => rfl, fun z hz => ?_⟩
  funext i
  exact (key z).1 hz i

end LaplacianGrowth.Digraph
