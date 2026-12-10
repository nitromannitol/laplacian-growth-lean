import LaplacianGrowth.Graph.Digraph

/-!
# The graph Laplacian of a real function

Book eq. `general-laplace-graph` (`chapter-discrete-potential-theory.tex`, line 77): `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))`,
one term per out-edge of `v`. The integer matrix `lap = diag(deg) - A` of the sandpile chapter is the negative of this
operator on the vertex functions.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-- The Laplacian `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))`. -/
noncomputable def laplacian (f : V → ℝ) (v : V) : ℝ := ∑ i : Fin (G.deg v), (f (G.head v i) - f v)

end LaplacianGrowth.Digraph

/-! Moved from `Potential/ExercisesGreenResistance.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesGreenResistance

noncomputable section

open MeasureTheory
open scoped ENNReal
open Digraph
variable {V : Type*}

theorem laplacian_of_deg_eq_zero (G : Digraph V) (f : V → ℝ) {x : V} (h0 : G.deg x = 0) : G.laplacian f x = 0 := by
  unfold Digraph.laplacian
  exact Finset.sum_eq_zero fun i _ => absurd i.pos (by omega)

end

end LaplacianGrowth.ExercisesGreenResistance
