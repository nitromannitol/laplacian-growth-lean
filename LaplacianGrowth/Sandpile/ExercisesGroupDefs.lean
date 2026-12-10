import LaplacianGrowth.Sandpile.Group
import LaplacianGrowth.Graph.Eulerian
import LaplacianGrowth.Lattice.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Defs

/-!
# Objects of two exercises of `chapter-sandpile.tex` (book pin `65beea4`)

* `Digraph.harmonicModOne`: the additive group of functions harmonic modulo `1` that vanish at the sink
  (`chapter-sandpile.tex`, lines 642-647; exercise `x.moduloh`, lines 2430-2436).
* `wiredCube`: the cube `{0, …, k}^d` with its boundary identified to one vertex, each edge replaced by two oppositely
  directed edges (exercise `x.sandpile.alld.recurrent`, lines 2481-2489).
-/

namespace LaplacianGrowth

namespace Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The additive group of the functions on the vertices that are harmonic modulo `1` and vanish at `s`
(`chapter-sandpile.tex`, lines 642-645): a function `f` with values in `ℝ/ℤ` (the book's `[0,1)` with addition modulo `1`)
such that `f s = 0` and `deg(v) f(v) = ∑_w a_{vw} f(w)` in `ℝ/ℤ` for every vertex `v`. -/
def harmonicModOne (s : V) : AddSubgroup (V → UnitAddCircle) where
  carrier := {f | f s = 0 ∧ ∀ v, G.deg v • f v = ∑ w, G.adj v w • f w}
  zero_mem' := ⟨rfl, fun v => by simp⟩
  add_mem' := by
    rintro f g ⟨hf0, hf⟩ ⟨hg0, hg⟩
    refine ⟨by simp [hf0, hg0], fun v => ?_⟩
    simp only [Pi.add_apply, nsmul_add, Finset.sum_add_distrib, hf v, hg v]
  neg_mem' := by
    rintro f ⟨hf0, hf⟩
    refine ⟨by simp [hf0], fun v => ?_⟩
    simp [hf v]

/-- Membership in `harmonicModOne`, spelled out. -/
theorem mem_harmonicModOne {s : V} {f : V → UnitAddCircle} :
    f ∈ G.harmonicModOne s ↔ f s = 0 ∧ ∀ v, G.deg v • f v = ∑ w, G.adj v w • f w :=
  Iff.rfl

end Digraph

/-- The vertices of the cube `{0, …, k}^d` that are not on its boundary: all coordinates lie strictly between `0` and
`k`. -/
noncomputable def cubeInterior (d k : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ioo (0 : ℤ) k

theorem mem_cubeInterior {d k : ℕ} {x : Fin d → ℤ} : x ∈ cubeInterior d k ↔ ∀ i, 0 < x i ∧ x i < k := by
  simp [cubeInterior]

/-- The identification of the boundary: a point of `ℤ^d` that is not an interior vertex of the cube is sent to the one
vertex `none` that replaces the boundary. -/
noncomputable def wire (d k : ℕ) (y : Fin d → ℤ) : Option (cubeInterior d k) :=
  if h : y ∈ cubeInterior d k then some ⟨y, h⟩ else none

/-- The directed edges of the cube from an interior vertex to the boundary: an interior vertex `x` and a lattice
direction `j` (an out-edge of `x` in `zd d`) whose head is not interior. -/
abbrev WiredCubeSinkEdge (d k : ℕ) : Type :=
  {p : cubeInterior d k × Fin (2 * d) // (zd d).head p.1.1 p.2 ∉ cubeInterior d k}

/-- The out-degrees of `wiredCube`. -/
noncomputable def wiredCubeDeg (d k : ℕ) : Option (cubeInterior d k) → ℕ
  | none => Fintype.card (WiredCubeSinkEdge d k)
  | some _ => 2 * d

/-- The heads of the out-edges of `wiredCube`. -/
noncomputable def wiredCubeHead (d k : ℕ) : (v : Option (cubeInterior d k)) → Fin (wiredCubeDeg d k v) →
    Option (cubeInterior d k)
  | none, i => some ((Fintype.equivFin (WiredCubeSinkEdge d k)).symm i).1.1
  | some x, i => wire d k ((zd d).head x.1 i)

/-- The cube `{0, …, k}^d` in `ℤ^d` with its boundary (the vertices with a coordinate equal to `0` or `k`) identified to
one vertex `none`, keeping edge multiplicities, each edge replaced by two oppositely directed edges
(`chapter-sandpile.tex`, lines 2483-2487). An interior vertex `x` has its `2d` lattice out-edges, the ones that lead to
the boundary now leading to `none`; the vertex `none` has one out-edge to `x` for each edge of the cube between `x` and
the boundary. The edges of the cube between two boundary vertices, which would be loops at `none`, are left out: they
are among the out-edges of `none`, all of which are deleted when `none` is made the sink (`Digraph.deleteOut`). -/
noncomputable def wiredCube (d k : ℕ) : Digraph (Option (cubeInterior d k)) where
  deg := wiredCubeDeg d k
  head := wiredCubeHead d k

/-- An interior vertex of `wiredCube` has out-degree `2d`. -/
theorem wiredCube_deg_some (d k : ℕ) (x : cubeInterior d k) : (wiredCube d k).deg (some x) = 2 * d := rfl

end LaplacianGrowth
