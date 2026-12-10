import LaplacianGrowth.Lattice.Basic

/-!
# The energy of a function on the closure of a finite set of `ℤ^d`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.dirichlet-energy`, lines 2603-2605: "The energy of
`u : Ā → ℝ` is the sum of `(u(x) - u(y))²` over the edges `{x, y}` of `ℤ^d` that meet `A`."

Every edge of `ℤ^d` is `{x, x + e_i}` for exactly one pair of a site `x` and a direction `i`; it meets `A` when `x ∈ A`
or `x + e_i ∈ A`, that is, when `x ∈ A ∪ (A - e_i)`.
-/

namespace LaplacianGrowth

/-- The energy of `u` for a finite `A ⊂ ℤ^d` (book lines 2603-2605): the sum of `(u(x) - u(y))²` over the edges
`{x, y}` of `ℤ^d` that meet `A`, each edge once. The edge `{x, x + e_i}` is indexed by the direction `i` and its lower
endpoint `x`, which ranges over `A ∪ (A - e_i)`. Both endpoints of such an edge are in `Ā = A ∪ ∂A`, so only the
values of `u` on `Ā` enter. -/
noncomputable def zdEnergy (d : ℕ) (A : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ x ∈ A ∪ A.image (fun y => y - Pi.single i 1), (u (x + Pi.single i 1) - u x) ^ 2

end LaplacianGrowth
