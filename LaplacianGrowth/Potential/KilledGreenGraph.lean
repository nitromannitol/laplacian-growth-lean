import LaplacianGrowth.Potential.GreenZd

/-!
# The killed Green function of `ℤ^d` as the killed Green function of the graph `ℤ^d`

The book defines the killed Green function twice: on `ℤ^d` with the factor `1/(2d)`
(`chapter-discrete-potential-theory.tex`, lines 827-834, `eq:thegreenkernel`; `zdKilledGreen`) and on a graph with
the factor `1/deg(v)` (`chapter-divisible-sandpile.tex`, line 573, `eq:green-normalized`, and line 792,
`eq:killedgreen`; `Digraph.killedGreen`), and line 791 calls the second "generalizing the killed Green function
`eq:thegreenkernel` on `ℤ^d`". On `ℤ^d` every vertex has degree `2d`, so the two agree. FILL: the check that they
agree (`deg = 2d`), which the book leaves to the reader.
-/

open scoped ENNReal

namespace LaplacianGrowth

/-- FILL: the killed Green function `𝒢_A(x, y)` of `ℤ^d` (`chapter-discrete-potential-theory.tex` lines 827-834) is the
killed Green function of the graph `ℤ^d` (`chapter-divisible-sandpile.tex` line 792), since `deg(y) = 2d`. -/
theorem zdKilledGreen_eq_killedGreen (d : ℕ) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    zdKilledGreen d A x y = (zd d).killedGreen A x y := by
  unfold zdKilledGreen Digraph.killedGreen
  congr 1
  show (2 * (d : ℝ≥0∞))⁻¹ = (((2 * d : ℕ)) : ℝ≥0∞)⁻¹
  rw [Nat.cast_mul, Nat.cast_ofNat]

end LaplacianGrowth
