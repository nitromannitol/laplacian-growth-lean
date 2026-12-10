import LaplacianGrowth.Percolation.Basic

/-!
# Step 6 of the solution of `x.percolation-annulus-cycle`: the half-dual lattice is a translate of `ℤ²`

`chapter-solutions.tex` at `65beea4`, line 5260 (part (d), Step 6): the linear map `Θ(x, y) = ((x - y)/2, (x + y)/2)`, with inverse `(u, v) ↦ (u + v, v - u)`, sends the half-dual
lattice `ℤ²_{1/2}` onto `(ℤ + 1/2) × ℤ`, a translate of `ℤ²`, the vectors `(±1, ±1)` to unit vectors, and `max {|x|, |y|}` to `|u| + |v|`.
Here the lattice `(ℤ + 1/2) × ℤ` is `ℤ²` of `Percolation/Basic.lean` with the vertex `(a, w)` standing at `(u, v) = (a - 1/2, w)`; the origin of the
`(x, y)`-plane is the midpoint `(1/2, 0)` of the edge `{(0, 0), (1, 0)}`.

The half-dual edge `e_v` indexed by its midpoint `v ∈ ℤ²` is the edge `midEquiv.symm v` of `ℤ²` (`midEquiv`, `halfMid_halfOf`); `ω v = true` (`e_v` closed) is
`true` (open) for the transported configuration, so the exchange of open and closed edges of the solution is not needed. The field is transported by
`percLaw_le_infinitePi`, closed cycles of the half-dual lattice by `halfCycleOf`, and `t.layer` follows from `LatticeLayer`, the statement that Steps 7-8 prove
(`layerEstimate_of_latticeLayer`).
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-! ### The vertices and edges -/

/-- The vertex `(x, y)` of the half-dual lattice (the point `(x + 1/2, y + 1/2)`) that `Θ` sends to the vertex `(a, w)` of `ℤ²` (`(u, v) = (a - 1/2, w)`). -/
def halfOf (s : Vtx) : ℤ × ℤ := (s.1 + s.2 - 1, s.2 - s.1)

theorem halfOf_injective : Function.Injective halfOf := by
  intro s t h
  simp only [halfOf, Prod.mk.injEq] at h
  ext <;> omega

/-- The unit edges of `ℤ²` are the edges of the half-dual lattice: `Θ` maps `(±1, ±1)` to unit vectors. -/
theorem halfAdj_halfOf {s t : Vtx} (h : VAdj s t) : HalfAdj (halfOf s) (halfOf t) := by
  unfold VAdj at h
  unfold HalfAdj halfOf
  refine ⟨by omega, by omega, (abs_eq (by norm_num)).2 (by omega), (abs_eq (by norm_num)).2 (by omega)⟩

/-- The midpoint index `v ∈ ℤ²` of the edge `e` (the half-dual edge `e_v` is the image of `e`). -/
def midOf (e : Edge) : Fin 2 → ℤ := if e.2 then ![e.1.1 + e.1.2, e.1.2 - e.1.1] else ![e.1.1 + e.1.2, e.1.2 - e.1.1 + 1]

/-- The edges of `ℤ²` are in bijection with the vertices `v ∈ ℤ²` (the midpoints of the edges of the half-dual lattice). -/
def midEquiv : Edge ≃ (Fin 2 → ℤ) where
  toFun := midOf
  invFun v := if (v 0 + v 1) % 2 = 0 then (((v 0 - v 1) / 2, (v 0 + v 1) / 2), true) else (((v 0 - v 1 + 1) / 2, (v 0 + v 1 - 1) / 2), false)
  left_inv := by
    rintro ⟨⟨a, w⟩, b⟩
    cases b
    · have h : ¬ ((a + w + (w - a + 1)) % 2 = 0) := by omega
      simp only [midOf, h, Bool.false_eq_true, if_false, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext <;> simp <;> omega
    · have h : (a + w + (w - a)) % 2 = 0 := by omega
      simp only [midOf, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one]
      ext <;> simp <;> omega
  right_inv := by
    intro v
    by_cases h : (v 0 + v 1) % 2 = 0
    · simp only [h, if_true, midOf]
      funext i
      fin_cases i <;> simp <;> omega
    · simp only [h, if_false, Bool.false_eq_true, midOf]
      funext i
      fin_cases i <;> simp <;> omega

theorem midEquiv_apply (e : Edge) : midEquiv e = midOf e := rfl

/-- The half-dual edge `{(x, y), (x', y')}` of midpoint `halfMid` is the image of the lattice edge `{s, t}` (`chapter-rotor-basic.tex` lines 1360-1361). -/
theorem halfMid_halfOf {s t : Vtx} (h : VAdj s t) : halfMid (halfOf s) (halfOf t) = midOf (edgeOf s t) := by
  obtain ⟨a, w⟩ := s
  obtain ⟨a', w'⟩ := t
  unfold VAdj at h
  dsimp only at h
  funext i
  fin_cases i
  · by_cases h1 : w = w'
    · simp [halfMid, halfOf, edgeOf, midOf, h1]; omega
    · simp [halfMid, halfOf, edgeOf, midOf, h1]; omega
  · by_cases h1 : w = w'
    · simp [halfMid, halfOf, edgeOf, midOf, h1]; omega
    · simp [halfMid, halfOf, edgeOf, midOf, h1]; omega

/-! ### Transport of the field -/

/-- A configuration on the midpoints `v ∈ ℤ²` of the edges of the half-dual lattice, seen as a configuration of the edges of `ℤ²`
(the half-dual edge `e_v` closed, `ω v = true`, is the lattice edge `midEquiv.symm v` open). -/
def Config.ofMid (ω : (Fin 2 → ℤ) → Bool) : Config := fun e => ω (midOf e)

/-- The configuration of the midpoints given by a configuration of the edges of `ℤ²`. -/
def Config.toMid (ω : Config) : (Fin 2 → ℤ) → Bool := fun v => ω (midEquiv.symm v)

theorem ofMid_toMid (ω : Config) : Config.ofMid (Config.toMid ω) = ω := by
  funext e
  simp [Config.ofMid, Config.toMid, ← midEquiv_apply]

/-- The field of `t.layer` is critical percolation on `ℤ²` (`chapter-solutions.tex` line 5260: `Θ` maps the half-dual edges to the unit edges of a
translate of `ℤ²`): the law of the transported configuration. Only the inequality for arbitrary sets is stated, which needs no measurability. -/
theorem percLaw_le_infinitePi (S : Set Config) :
    percLaw (1 / 2) S ≤ percHalf (Config.ofMid ⁻¹' S) := by
  haveI := bernoulliLaw_isProb (p := 1 / 2) (by norm_num) (by norm_num)
  have := Measure.infinitePi_map_piCongrLeft (X := fun _ : Fin 2 → ℤ => Bool) (fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2)) midEquiv
  have hf : Config.toMid = ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 → ℤ => Bool) midEquiv) := by
    funext ω v
    simp [Config.toMid, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  have hm : Measurable Config.toMid := by rw [hf]; exact MeasurableEquiv.measurable _
  have h2 : (percLaw (1 / 2)).map Config.toMid = percHalf := by
    rw [hf]; exact this
  have h3 : Config.toMid ⁻¹' (Config.ofMid ⁻¹' S) = S := by
    ext ω; simp [Set.mem_preimage, ofMid_toMid]
  calc percLaw (1 / 2) S = percLaw (1 / 2) (Config.toMid ⁻¹' (Config.ofMid ⁻¹' S)) := by rw [h3]
    _ ≤ (percLaw (1 / 2)).map Config.toMid (Config.ofMid ⁻¹' S) := Measure.le_map_apply (μ := percLaw (1 / 2)) hm.aemeasurable _
    _ = _ := by rw [h2]

/-! ### Cycles of the lattice `(ℤ + 1/2) × ℤ` -/

/-- A simple cycle of `ℤ²` with `len ≥ 3` distinct vertices, consecutive ones adjacent (cyclically). -/
structure LatCycle where
  /-- The number of vertices (and edges). -/
  len : ℕ
  /-- The vertices in cyclic order. -/
  vtx : Fin len → Vtx
  three_le : 3 ≤ len
  injective : Function.Injective vtx
  adj : ∀ i, VAdj (vtx i) (vtx (finRotate len i))

namespace LatCycle

/-- The point `(u, v) = (a - 1/2, w)` of the vertex `(a, w)` of `ℤ²`, in the coordinates of the lattice `(ℤ + 1/2) × ℤ` of the solution. -/
noncomputable def pt (s : Vtx) : ℝ × ℝ := ((s.1 : ℝ) - 1 / 2, (s.2 : ℝ))

/-- The closed polygon in the `(u, v)`-plane traced by the cycle. -/
noncomputable def curve (Λ : LatCycle) : Set (ℝ × ℝ) :=
  ⋃ i, segment ℝ (pt (Λ.vtx i)) (pt (Λ.vtx (finRotate Λ.len i)))

/-- Every edge of the cycle is open in `ω`. -/
def IsOpenFor (Λ : LatCycle) (ω : Config) : Prop :=
  ∀ i, ω (edgeOf (Λ.vtx i) (Λ.vtx (finRotate Λ.len i))) = true

/-- `Λ` surrounds the origin `(u, v) = (0, 0)` (the midpoint of the edge `{(0, 0), (1, 0)}`): it is not on the curve and lies in a bounded component of the
complement (the same definition as `HalfCycle.Surrounds`). -/
def Surrounds (Λ : LatCycle) : Prop :=
  ((0 : ℝ), (0 : ℝ)) ∉ Λ.curve ∧ Bornology.IsBounded (connectedComponentIn Λ.curveᶜ ((0 : ℝ), (0 : ℝ)))

end LatCycle

instance (u v : Vtx) : Decidable (VAdj u v) := by unfold VAdj; infer_instance

/-- Sanity: the unit square `(0,0), (1,0), (1,1), (0,1)` is a cycle of `ℤ²`, open for the all-open configuration. -/
example : ∃ Λ : LatCycle, Λ.len = 4 ∧ Λ.IsOpenFor (fun _ => true) :=
  ⟨⟨4, ![(0, 0), (1, 0), (1, 1), (0, 1)], by norm_num, by decide, by decide⟩, rfl, fun _ => rfl⟩

/-- **The lattice statement that Steps 7 and 8 prove** (`chapter-solutions.tex` lines 5260-5276, end of Step 6): there is `δ > 0` such that, for every `ℓ ≥ 1`,
with probability at least `δ` there is an open simple cycle of `(ℤ + 1/2) × ℤ` that surrounds the origin and satisfies `ℓ < |u| + |v| < 3ℓ` at all its points. -/
def LatticeLayer : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ →
    ENNReal.ofReal δ ≤ percLaw (1 / 2)
      {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ}

/-! ### Transport of cycles -/

/-- The cycle of the half-dual lattice corresponding to a cycle of `ℤ²`. -/
def halfCycleOf (Λ : LatCycle) : HalfCycle where
  len := Λ.len
  vtx i := halfOf (Λ.vtx i)
  three_le := Λ.three_le
  injective := halfOf_injective.comp Λ.injective
  adj i := halfAdj_halfOf (Λ.adj i)

/-- The linear map `Θ⁻¹ : (u, v) ↦ (u + v, v - u)`. -/
noncomputable def thetaInv : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem thetaInv_apply (z : ℝ × ℝ) : thetaInv z = (z.1 + z.2, z.2 - z.1) := rfl

/-- `Θ` as a homeomorphism of the plane: `(x, y) ↦ ((x - y)/2, (x + y)/2)`, with inverse `Θ⁻¹ = thetaInv`. -/
noncomputable def thetaHomeo : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun := thetaInv
  invFun z := ((z.1 - z.2) / 2, (z.1 + z.2) / 2)
  left_inv z := by ext <;> simp [thetaInv_apply] <;> ring
  right_inv z := by ext <;> simp [thetaInv_apply] <;> ring
  continuous_toFun := thetaInv.continuous
  continuous_invFun := by fun_prop

theorem thetaHomeo_apply (z : ℝ × ℝ) : thetaHomeo z = thetaInv z := rfl

theorem thetaInv_pt (s : Vtx) : thetaInv (LatCycle.pt s) = halfPt (halfOf s) := by
  simp only [thetaInv_apply, LatCycle.pt, halfPt, halfOf, Prod.mk.injEq]
  push_cast
  constructor <;> ring

/-- The curve of `halfCycleOf Λ` is the image of the curve of `Λ` under `Θ⁻¹`. -/
theorem curve_halfCycleOf (Λ : LatCycle) : (halfCycleOf Λ).curve = thetaInv '' Λ.curve := by
  unfold HalfCycle.curve LatCycle.curve
  rw [Set.image_iUnion]
  refine Set.iUnion_congr fun i => ?_
  have := image_segment ℝ thetaInv.toLinearMap.toAffineMap (LatCycle.pt (Λ.vtx i)) (LatCycle.pt (Λ.vtx (finRotate Λ.len i)))
  have e : ⇑thetaInv.toLinearMap.toAffineMap = ⇑thetaInv := rfl
  rw [e] at this
  rw [this, thetaInv_pt, thetaInv_pt]
  rfl

theorem isClosedFor_halfCycleOf (Λ : LatCycle) {ω : (Fin 2 → ℤ) → Bool} (h : Λ.IsOpenFor (Config.ofMid ω)) :
    (halfCycleOf Λ).IsClosedFor ω := fun i => by
  have e := halfMid_halfOf (Λ.adj i)
  have := h i
  simp only [Config.ofMid] at this
  show ω (halfMid (halfOf (Λ.vtx i)) (halfOf (Λ.vtx (finRotate Λ.len i)))) = true
  rw [e]
  exact this

theorem surrounds_halfCycleOf {Λ : LatCycle} (h : Λ.Surrounds) : (halfCycleOf Λ).Surrounds := by
  obtain ⟨h0, hb⟩ := h
  unfold HalfCycle.Surrounds
  rw [curve_halfCycleOf]
  have hz : thetaHomeo ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by simp [thetaHomeo_apply, thetaInv_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨z, hz', hz0⟩
    have : z = ((0 : ℝ), (0 : ℝ)) := thetaHomeo.injective (by rw [thetaHomeo_apply, hz0, hz])
    exact h0 (this ▸ hz')
  · have := thetaHomeo.image_connectedComponentIn (s := Λ.curveᶜ) (x := ((0 : ℝ), (0 : ℝ))) h0
    rw [hz, Homeomorph.image_compl] at this
    have e : ⇑thetaHomeo = ⇑thetaInv := rfl
    rw [e] at this
    rw [← this]
    exact thetaInv.lipschitz.isBounded_image hb

theorem mem_ccube_diff {ℓ : ℕ} {z : ℝ × ℝ} (h1 : (ℓ : ℝ) < |z.1| + |z.2|) (h2 : |z.1| + |z.2| < 3 * ℓ) :
    thetaInv z ∈ ccube (3 * ℓ) \ ccube ℓ := by
  obtain ⟨u, v⟩ := z
  simp only [thetaInv_apply, ccube, Set.mem_sdiff, Set.mem_prod, Set.mem_Icc] at h1 h2 ⊢
  rcases abs_cases u with ⟨hu, hu'⟩ | ⟨hu, hu'⟩ <;> rcases abs_cases v with ⟨hv, hv'⟩ | ⟨hv, hv'⟩ <;>
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ => ?_⟩ <;> linarith

/-- **Step 6, the reduction** (`chapter-solutions.tex` line 5260): `t.layer` follows from the lattice statement of Steps 7-8. -/
theorem layerEstimate_of_latticeLayer (h : LatticeLayer) : LayerEstimate := by
  obtain ⟨δ, hδ, hℓ⟩ := h
  refine ⟨δ, hδ, fun ℓ hℓ1 => (hℓ ℓ hℓ1).trans ((percLaw_le_infinitePi _).trans (measure_mono ?_))⟩
  rintro ω ⟨Λ, hopen, hsur, hshell⟩
  refine ⟨halfCycleOf Λ, isClosedFor_halfCycleOf Λ hopen, surrounds_halfCycleOf hsur, ?_⟩
  rw [curve_halfCycleOf]
  rintro _ ⟨z, hz, rfl⟩
  exact mem_ccube_diff (hshell z hz).1 (hshell z hz).2

end LaplacianGrowth.Percolation
