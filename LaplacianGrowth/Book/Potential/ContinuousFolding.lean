import LaplacianGrowth.Book.Statements.ContinuousPotential
import LaplacianGrowth.Continuum.FoldingCapture

/-!
# `l.folding-capture` (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statement of Lemma `l.folding-capture` (lines 1867-1877), proved from the library
(`LaplacianGrowth.Continuum.FoldingCapture`, the fold of lines 1851-1862 and the proof of lines 1886-1918).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.folding-capture` (65beea4 lines 1867-1877; `LaplacianGrowth.Continuum.FoldingCapture.folding_capture`): let
`K ⊂ ℝ²` be compact, `δ > 0` and `K^δ = {e^{iφ} z : z ∈ K, |φ| ≤ δ}`. There are `N ≥ 0` and lines `ℓ_1, …, ℓ_{2N+1}`
through the origin, none the real axis, with `K* ⊂ 𝓕_{ℓ_{2N+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1} K^δ`. The lines are at the angles `π/2`,
`π/2^{j+1}`, `-π/2^{j+1}` (`1 ≤ j ≤ N`) with `π/2^{N+1} < δ` (lines 1887-1890); the ray of angle `θ` is mapped by
`𝓕_{ℓ_{2m+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1}` to the ray of angle of absolute value `dist(θ, (π/2^m)ℤ)` (lines 1892-1906), and a point
`x ∈ K*` has `x e^{ikπ/2^N} ∈ K^δ` mapped to `x` (lines 1908-1917). Compactness of `K` is not used. -/
theorem l_folding_capture : Statement.l_folding_capture :=
  fun K _ _ hδ => FoldingCapture.folding_capture K hδ

end LaplacianGrowth.Book
