import LaplacianGrowth.Graph.Laplacian

/-!
# The lattice `ℤ^d`

`chapter-discrete-potential-theory.tex`, line 37: two sites of `ℤ^d` are neighbours if they differ by one in exactly one
coordinate. `zd d` is the digraph on `Fin d → ℤ` whose `2d` out-edges at `x` go to `x + e_i` (index `i`) and `x - e_i`
(index `d + i`); its Laplacian is the book's discrete Laplacian `Δf(x) = ∑_{y∼x} (f(y) - f(x))`.
-/

namespace LaplacianGrowth

/-- The lattice `ℤ^d` as a digraph. -/
def zd (d : ℕ) : Digraph (Fin d → ℤ) where
  deg _ := 2 * d
  head x k := if h : k.val < d then x + Pi.single ⟨k.val, h⟩ 1 else x - Pi.single ⟨k.val - d, by omega⟩ 1

end LaplacianGrowth

/-! Moved from `Sandpile/IidExploding.lean` (shared by several modules). -/

namespace LaplacianGrowth

noncomputable section

open Digraph

abbrev Z2 := Fin 2 → ℤ

end

end LaplacianGrowth

/-! Moved from `Potential/ExercisesGreenProbe.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesGreenProbe

noncomputable section

variable {d : ℕ}

/-- The Laplacian of `-g`. -/
theorem laplacian_neg (g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (fun v => -g v) x = -(zd d).laplacian g x := by
  unfold Digraph.laplacian
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end

end LaplacianGrowth.ExercisesGreenProbe

/-! Moved from `Sandpile/ExercisesLine.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesLine

noncomputable section

open LaplacianGrowth Digraph

/-- The site of `ℤ = ℤ^1` with coordinate `k`. -/
abbrev site (k : ℤ) : Fin 1 → ℤ := fun _ => k

end

end LaplacianGrowth.ExercisesLine

/-! Moved from `Divisible/ExercisesExplodesRound.lean` (shared by several modules). -/

namespace LaplacianGrowth.Explodes

noncomputable section

open Filter Topology
open Digraph

theorem zs_eta (x : Fin 1 → ℤ) : ExercisesLine.site (x 0) = x := funext fun i => by
  rw [Subsingleton.elim i 0]

end

end LaplacianGrowth.Explodes

/-! Moved from `Rotor/ExercisesFLatticeMirror.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesFLattice

noncomputable section

open MeasureTheory Digraph

/-- The direction north. -/
def north : Fin 2 → ℤ := ![0, 1]

end

end LaplacianGrowth.ExercisesFLattice
