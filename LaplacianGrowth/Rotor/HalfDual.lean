import LaplacianGrowth.Sandpile.Bootstrap
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Connected.Basic

/-!
# The half-dual lattice, cycles of closed edges, and the cube `[-r, r]^2`

Book `chapter-rotor-basic.tex` at `65beea4`, lines 1355-1362 and 1433-1480 (`l.cycle`, `t.layer`). Critical bond percolation on the half-dual lattice is a
Bernoulli(1/2) field on `ℤ^2`, the edge `e_v` being indexed by its midpoint `v`.
-/

open MeasureTheory

namespace LaplacianGrowth

/-! ### The half-dual lattice, cycles of closed edges, and the cube `[-r, r]^2` -/

/-- A vertex `(x + 1/2, y + 1/2)` of the half-dual lattice `ℤ²_{1/2}` is stored as `(x, y)` with `x + y` odd
(`chapter-rotor-basic.tex` line 1355). Adjacency: Euclidean distance `√2`, that is, both coordinates change by one. -/
def HalfAdj (p q : ℤ × ℤ) : Prop :=
  (p.1 + p.2) % 2 = 1 ∧ (q.1 + q.2) % 2 = 1 ∧ |p.1 - q.1| = 1 ∧ |p.2 - q.2| = 1

instance (p q : ℤ × ℤ) : Decidable (HalfAdj p q) := by unfold HalfAdj; infer_instance

/-- The vertex `v` of `ℤ^2` of which the half-dual edge `{p, q}` is `e_v`, that is, the midpoint of the edge
(`chapter-rotor-basic.tex` lines 1360-1361: each vertex `v` of `ℤ^2` is the midpoint of a unique edge `e_v` of the half-dual
lattice). The edges of the half-dual lattice are therefore indexed by `ℤ^2` and the percolation configuration is a function
`ω : ℤ^2 → Bool` (`ω v = true` iff `e_v` is closed). -/
def halfMid (p q : ℤ × ℤ) : Fin 2 → ℤ := ![(p.1 + q.1 + 1) / 2, (p.2 + q.2 + 1) / 2]

/-- The point `(x + 1/2, y + 1/2) ∈ ℝ^2` of the vertex `(x, y)` of the half-dual lattice. -/
noncomputable def halfPt (p : ℤ × ℤ) : ℝ × ℝ := ((p.1 : ℝ) + 1 / 2, (p.2 : ℝ) + 1 / 2)

/-- Sanity: the edge from `(1/2, 3/2)` to `(3/2, 5/2)` has midpoint `(1, 2)`, and every edge `{p, q}` of the half-dual lattice
is `e_v` for the vertex `v = halfMid p q` of the lattice, which has parity `x + y` odd exactly when the edge has direction
`(1, 1)` (this is the parity rule used for the mirrors below). -/
example : halfMid (0, 1) (1, 2) = ![1, 2] := by decide

theorem halfAdj_dir {p q : ℤ × ℤ} (h : HalfAdj p q) :
    (p.1 - q.1 = p.2 - q.2) ↔ (halfMid p q 0 + halfMid p q 1) % 2 = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [halfMid, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases abs_cases (p.1 - q.1) with ⟨a, -⟩ | ⟨a, -⟩ <;> rcases abs_cases (p.2 - q.2) with ⟨b, -⟩ | ⟨b, -⟩ <;> omega

/-- A simple cycle of the half-dual lattice with `len ≥ 3` distinct vertices, consecutive ones adjacent (cyclically). -/
structure HalfCycle where
  /-- The number of vertices (and edges). -/
  len : ℕ
  /-- The vertices in cyclic order. -/
  vtx : Fin len → ℤ × ℤ
  three_le : 3 ≤ len
  injective : Function.Injective vtx
  adj : ∀ i, HalfAdj (vtx i) (vtx (finRotate len i))

namespace HalfCycle

/-- The closed polygon in `ℝ^2` traced by the cycle (the union of its edges, as segments). -/
noncomputable def curve (Λ : HalfCycle) : Set (ℝ × ℝ) :=
  ⋃ i, segment ℝ (halfPt (Λ.vtx i)) (halfPt (Λ.vtx (finRotate Λ.len i)))

/-- Every edge of the cycle is closed in the percolation configuration `ω` (`ω v = true` iff `e_v` is closed). -/
def IsClosedFor (Λ : HalfCycle) (ω : (Fin 2 → ℤ) → Bool) : Prop :=
  ∀ i, ω (halfMid (Λ.vtx i) (Λ.vtx (finRotate Λ.len i))) = true

/-- `Λ` surrounds the origin: the origin is not on the curve and lies in a bounded component of `ℝ^2 ∖ Λ`. (The origin is the
midpoint of the half-dual edge `e_0`, so it lies on the curve when `e_0 ∈ Λ`.) -/
def Surrounds (Λ : HalfCycle) : Prop :=
  ((0 : ℝ), (0 : ℝ)) ∉ Λ.curve ∧ Bornology.IsBounded (connectedComponentIn Λ.curveᶜ ((0 : ℝ), (0 : ℝ)))

/-- `Λ'` is enclosed by `Λ`: every point of `Λ'` lies in a bounded component of `ℝ^2 ∖ Λ`. -/
def EnclosedBy (Λ' Λ : HalfCycle) : Prop :=
  ∀ z ∈ Λ'.curve, z ∉ Λ.curve ∧ Bornology.IsBounded (connectedComponentIn Λ.curveᶜ z)

/-- The point `z` lies in the unbounded component of `ℝ^2 ∖ Λ`. -/
def InUnboundedComponent (Λ : HalfCycle) (z : ℝ × ℝ) : Prop :=
  z ∉ Λ.curve ∧ ¬ Bornology.IsBounded (connectedComponentIn Λ.curveᶜ z)

end HalfCycle

/-- Sanity: the diamond `(0,1), (1,2), (0,3), (-1,2)` is a cycle of the half-dual lattice, and it is closed for `ω = true`. -/
example : ∃ Λ : HalfCycle, Λ.len = 4 ∧ Λ.IsClosedFor (fun _ => true) :=
  ⟨⟨4, ![(0, 1), (1, 2), (0, 3), (-1, 2)], by norm_num, by decide, by decide⟩, rfl, fun _ => rfl⟩

/-- The closed square `ccube(0, r) = [-r, r]^2` (`chapter-rotor-basic.tex` line 1472). -/
def ccube (r : ℝ) : Set (ℝ × ℝ) := Set.Icc (-r) r ×ˢ Set.Icc (-r) r

/-- Sanity: `ccube r` contains the origin for `r ≥ 0`, and `ccube 1` is contained in `ccube 3`. -/
example (r : ℝ) (hr : 0 ≤ r) : ((0 : ℝ), (0 : ℝ)) ∈ ccube r := ⟨⟨by linarith, hr⟩, ⟨by linarith, hr⟩⟩

example : ccube 1 ⊆ ccube 3 := fun z hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

/-- Critical bond percolation on the half-dual lattice (`chapter-rotor-basic.tex` lines 1358-1359): the edges `e_v`,
indexed by their midpoints `v ∈ ℤ^2`, are independent and closed with probability `1/2`. -/
noncomputable abbrev percHalf : Measure ((Fin 2 → ℤ) → Bool) := Measure.infinitePi fun _ : Fin 2 → ℤ => bernoulliLaw (1 / 2)

/-- Sanity: critical bond percolation, the product of `bernoulliLaw (1/2)`, is built from a probability measure. -/
example : MeasureTheory.IsProbabilityMeasure (bernoulliLaw (1 / 2)) := by
  refine ⟨?_⟩
  simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end LaplacianGrowth
