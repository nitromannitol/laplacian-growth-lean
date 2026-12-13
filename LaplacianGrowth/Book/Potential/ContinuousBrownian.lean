import LaplacianGrowth.Continuum.Brownian.HarmonicExit
import LaplacianGrowth.Continuum.Brownian.BeurlingEstimate
import LaplacianGrowth.Continuum.Brownian.SlitEscape
import LaplacianGrowth.Continuum.Brownian.Reflection
import LaplacianGrowth.Continuum.Brownian.BeurlingProjection
import LaplacianGrowth.Continuum.Brownian.ProjectionCorollary
import LaplacianGrowth.Book.Statements.ContinuousPotentialBrownian

/-!
# `chapter-continuous-potential-theory.tex`, planar Brownian motion (book pin `65beea4`)

Book statements of the section "Harmonic Measure and the Beurling Estimate": `l.harmonic-exit` (lines 1454-1465),
`t.continuum-beurling` (lines 1528-1539), `c.continuum-beurling` (lines 1644-1654) and `l.slit-escape` (lines
2018-2025), and of the section on the Beurling projection theorem: `t.beurling-projection` (lines 1710-1718),
`c.projection-beurling` (lines 1724-1732) and `l.reflection` (lines 1752-1761), proved from the library
(`LaplacianGrowth.Continuum.Brownian.HarmonicExit`, `LaplacianGrowth.Continuum.Brownian.BeurlingEstimate`,
`LaplacianGrowth.Continuum.Brownian.SlitEscape`, `LaplacianGrowth.Continuum.Brownian.Reflection`,
`LaplacianGrowth.Continuum.Brownian.BeurlingProjection`, `LaplacianGrowth.Continuum.Brownian.ProjectionCorollary`).
The projection theorem takes the reflection inequality as a hypothesis (`hrefl`), given here by the library lemma
`Continuum.Brownian.hitProb_reflect_le`; its corollary takes the projection theorem (`hproj`) and the slit lemma
(`hslit`), given by `Continuum.Brownian.beurling_projection_of_reflection` and
`Continuum.Brownian.slit_escape_of_exit`. The library theorems of `t.continuum-beurling`, `c.continuum-beurling` and
`l.slit-escape` take the conclusion of `l.harmonic-exit` for the process at hand as a hypothesis (`hexit`);
here it is given by the library theorem `Continuum.Brownian.harmonic_exit`, not by the Book result.
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.Brownian

/-- `l.harmonic-exit` (65beea4 lines 1454-1465, proof lines 1467-1500;
`LaplacianGrowth.Continuum.Brownian.harmonic_exit`): `h(z) = E_z[f(Z_{τ_{∂D}})]`. The hypothesis
`P_z{τ_{∂D} < ∞} = 1` for every `z ∈ D` is applied to the process at hand. -/
theorem l_harmonic_exit : Statement.l_harmonic_exit := by
  intro D hD hall E hE hED f hf hfb h hh hhb hlim z hz Ω _ P _ Z hZ hm hc
  exact harmonic_exit hD hz hZ hm hc (hall z hz P Z hZ hm hc) hE hED hf hfb hh hhb hlim

/-- `t.continuum-beurling` (65beea4 lines 1528-1539, proof lines 1558-1639;
`LaplacianGrowth.Continuum.Brownian.continuum_beurling_of_exit`, its hypothesis `hexit` from
`LaplacianGrowth.Continuum.Brownian.harmonic_exit` with `E = ∅` and `f = h`): `P_z{τ_R < τ_K} ≤ 4 √(r/R)`. -/
theorem t_continuum_beurling : Statement.t_continuum_beurling := by
  intro r R hr hrR K hK hKR z hzr Ω _ P _ Z hZ hm hc
  exact continuum_beurling_of_exit hZ hm hc
    (fun D hD hzD h hh hhb hmeas hbd hlim hfin => harmonic_exit hD hzD hZ hm hc hfin Set.finite_empty
      (Set.empty_subset _) hmeas hbd hh hhb fun y hy => hlim y hy.1)
    hr hrR hK hKR hzr

/-- `c.continuum-beurling` (65beea4 lines 1644-1654, proof lines 1656-1662;
`LaplacianGrowth.Continuum.Brownian.continuum_beurling_connected_of_exit`, its hypothesis `hexit` from
`LaplacianGrowth.Continuum.Brownian.harmonic_exit` with `E = ∅` and `f = h`): `P_z{τ_R < τ_K} ≤ 4 √(|z|/R)`. -/
theorem c_continuum_beurling : Statement.c_continuum_beurling := by
  intro R hR K hK hKc h0 hKR z Ω _ P _ Z hZ hm hc
  exact continuum_beurling_connected_of_exit hZ hm hc
    (fun D hD hzD h hh hhb hmeas hbd hlim hfin => harmonic_exit hD hzD hZ hm hc hfin Set.finite_empty
      (Set.empty_subset _) hmeas hbd hh hhb fun y hy => hlim y hy.1)
    hR hK hKc h0 hKR

/-- `l.slit-escape` (65beea4 lines 2018-2025, proof lines 2027-2084;
`LaplacianGrowth.Continuum.Brownian.slit_escape_of_exit`, its hypothesis `hexit` from
`LaplacianGrowth.Continuum.Brownian.harmonic_exit`): `P_{-1}{τ_r < τ_{[r,1]}} = (4/π) arctan √(2r/(1 + r²))`. -/
theorem l_slit_escape : Statement.l_slit_escape := by
  intro r hr0 hr1 Ω _ P _ Z hZ hm hc
  exact slit_escape_of_exit hr0 hr1 hZ hm hc
    fun D hD hzD hfin E hE hED f hf hfb h hh hhb hlim => harmonic_exit hD hzD hZ hm hc hfin hE hED hf hfb hh hhb hlim

/-- `l.reflection` (65beea4 lines 1752-1761, proof lines 1763-1848;
`LaplacianGrowth.Continuum.Brownian.reflection`): `P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K̃}}`. -/
theorem l_reflection : Statement.l_reflection := by
  intro r hr K hK hKr a ha Ω _ P _ Z hZ hm hc
  exact reflection hr hK hKr ha P Z hZ hm hc

/-- `t.beurling-projection` (65beea4 lines 1710-1718, proof lines 1925-1999;
`LaplacianGrowth.Continuum.Brownian.beurling_projection_of_reflection`, its hypothesis `hrefl` from
`LaplacianGrowth.Continuum.Brownian.hitProb_reflect_le`): `P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K*}}`. -/
theorem t_beurling_projection : Statement.t_beurling_projection := by
  intro r hr K hK hKr a ha Ω _ P _ Z hZ hm hc
  exact beurling_projection_of_reflection hr
    (fun K' hK' hK'r x hx => hitProb_reflect_le hr hK' hK'r hx) hK hKr ha hZ hm hc

/-- `c.projection-beurling` (65beea4 lines 1724-1732, proof lines 2113-2143, with `eq:slit-escape-bound` at lines 2097-2105;
`LaplacianGrowth.Continuum.Brownian.projection_beurling_of`, its hypothesis `hproj` from
`LaplacianGrowth.Continuum.Brownian.beurling_projection_of_reflection` with `hrefl` from
`LaplacianGrowth.Continuum.Brownian.hitProb_reflect_le`, and its hypothesis `hslit` from
`LaplacianGrowth.Continuum.Brownian.slit_escape_of_exit` with `hexit` from
`LaplacianGrowth.Continuum.Brownian.harmonic_exit`): `P_a{τ_r < τ_K} ≤ (4√2/π) r^{1/2}`. -/
theorem c_projection_beurling : Statement.c_projection_beurling := by
  intro K hK hKc h0 h1 r hr hr1 a ha Ω _ P _ Z hZ hm hc
  refine projection_beurling_of K hK hKc h0 h1 r hr hr1 a ha P Z hZ hm hc ?_ ?_
  · intro K' hK' hK'r Ω' _ P' _ Z' hZ' hm' hc'
    exact beurling_projection_of_reflection hr
      (fun K'' hK'' hK''r x hx => hitProb_reflect_le hr hK'' hK''r hx) hK' hK'r
      (by linarith : (-1 : ℝ) < -r) hZ' hm' hc'
  · intro Ω' _ P' _ Z' hZ' hm' hc'
    exact slit_escape_of_exit hr hr1 hZ' hm' hc'
      fun D hD hzD hfin E hE hED f hf hfb h hh hhb hlim =>
        harmonic_exit hD hzD hZ' hm' hc' hfin hE hED hf hfb hh hhb hlim

end LaplacianGrowth.Book
