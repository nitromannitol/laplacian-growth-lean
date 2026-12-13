import LaplacianGrowth.Sandpile.ParallelLemmas
import LaplacianGrowth.Sandpile.ZeroOneRobust
import LaplacianGrowth.Sandpile.GrowthRates
import LaplacianGrowth.Sandpile.GrowthCubic
import LaplacianGrowth.Book.Statements.Sandpile

/-!
# `chapter-sandpile.tex`: parallel toppling on `ℤ^d`

Book statements `l.symmetry_lemma`, `l.lemma:monotonicity_lemma` and `l.parallel-dominates`, proved from the library
(`LaplacianGrowth.Sandpile.ParallelLemmas`), and `p.compact-growth-sandpile` and `p.cubic-limitshape-redig` (`Sandpile/GrowthRates.lean`,
`Sandpile/GrowthCubic.lean`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.symmetry_lemma`. -/
theorem l_symmetry_lemma : Statement.l_symmetry_lemma :=
  fun _ hd σ₀ φ hφ h t => zd_parallel_symm hd φ hφ σ₀ h t

/-- `l.lemma:monotonicity_lemma`. -/
theorem l_lemma_monotonicity_lemma : Statement.l_lemma_monotonicity_lemma :=
  fun _ hd e he σ₀ hrefl hdec t => zd_monotonicity hd e he σ₀ hrefl hdec t

/-- `l.parallel-dominates` (`chapter-sandpile.tex` at 65beea4, statement lines 1407-1418, proof lines 1420-1446; (a)
lines 1421-1434, (b) lines 1436-1445). -/
theorem l_parallel_dominates : Statement.l_parallel_dominates :=
  fun d hd σ =>
    ⟨fun l hl => by
      obtain ⟨t, ht⟩ := zd_dominates_a hd σ l hl
      refine ⟨t, fun v => ?_⟩
      have h1 := ht v.1
      rw [zdCnt_eq_count] at h1
      show l.count v ≤ _
      exact_mod_cast h1,
    fun u h => zd_dominates_b' hd σ u h⟩

/-- `E.zero-one-robust` (`chapter-sandpile.tex` (65beea4), proof lines 1288-1323): `zd_one_periodic_robust`, by the
repeated sweeps `sweeps` with the printed closed form `σ + δ_x + δ_y - δ_{x+y-v}` (lines 1295-1315) and the addition of
the grains one at a time (`add_grains`, lines 1317-1322). -/
theorem E_zero_one_robust : Statement.E_zero_one_robust :=
  fun σ hper h01 hn => zd_one_periodic_robust σ hper h01 hn

/-- `p.compact-growth-sandpile`. -/
theorem p_compact_growth_sandpile : Statement.p_compact_growth_sandpile :=
  fun d hd => zd_growth_rates d hd

/-- `p.cubic-limitshape-redig` (`chapter-sandpile.tex` (65beea4), proof lines 1805-1850): `zd_cubic`; the symmetry of the
final box comes from order independence (`l.toppling-sequence-comparison`(b)), `zdCnt_aut_of_stable`, as printed. -/
theorem p_cubic_limitshape_redig : Statement.p_cubic_limitshape_redig :=
  fun d n hd hn => zd_cubic d n hd hn

end LaplacianGrowth.Book
