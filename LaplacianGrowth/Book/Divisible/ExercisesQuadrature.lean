import LaplacianGrowth.Divisible.ExercisesQuadrature
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesQuadrature

/-!
# `chapter-divisible-sandpile.tex`: the exercises on the summation identities and the quadrature inequality on graphs

Book statements `x.sum-laplacian-zero` and `x.topplinginv`, proved from the library
(`LaplacianGrowth.Divisible.ExercisesQuadrature`) on the routes of the solutions (`chapter-solutions.tex`, lines
4439-4463 and 4465-4494 at pin `65beea4`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.sum-laplacian-zero`. (a) Pairing the two orientations of each edge (`exQuad_hasSum_laplacian`). (b) Both sums
have finitely many nonzero terms, so they converge absolutely, and the regrouping by edges gives the equality
(`exQuad_sum_parts`). -/
theorem x_sum_laplacian_zero : Statement.x_sum_laplacian_zero.{u} := by
  intro V _ G hsimple hsymm
  refine ⟨fun f hf => exQuad_hasSum_laplacian G hsimple hsymm f hf, fun f h hfh => ?_⟩
  obtain ⟨h1, h2, e⟩ := exQuad_sum_parts G hsimple hsymm f h hfh
  refine ⟨(summable_of_hasFiniteSupport h1).abs, (summable_of_hasFiniteSupport h2).abs, ?_⟩
  rw [tsum_eq_finsum h1, tsum_eq_finsum h2, e]

/-- `x.topplinginv`. (a) `⟨σ_1 - σ, h⟩ = q Δh(x) ≤ 0` (`exQuad_finsum_divTopple_mul_le`). (b) Along a thorough toppling
sequence `⟨σ_k, h⟩` is nonincreasing by part (a) and converges to `⟨σ_∞, h⟩` (`exQuad_finsum_divFinal_le`). -/
theorem x_topplinginv : Statement.x_topplinginv.{u} := by
  intro V _ G hsimple hsymm hc hnt σ hσ
  exact ⟨fun x h hx => exQuad_finsum_divTopple_mul_le G hsimple hsymm σ hσ x h hx,
    fun hst v hv h hh => exQuad_finsum_divFinal_le G hsimple hsymm hc σ hσ hst v hv h hh⟩

end LaplacianGrowth.Book
