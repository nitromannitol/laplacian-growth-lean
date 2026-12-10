import LaplacianGrowth.Continuum.PotentialRegularity
import LaplacianGrowth.Continuum.GreenInverse
import LaplacianGrowth.Book.Statements.ContinuousPotential

/-!
# The Green function as the inverse of the Laplacian (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statements of Theorem `t.greenisinverse` (statement lines 1172-1181, proof lines 1182-1201), Lemma
`l.potential-regularity` (statement lines 1205-1211, proof lines 1213-1237), Corollary `c.otherorder` (statement lines
1240-1243, proof lines 1246-1249) and Corollary `c.otherorder.dist` (statement lines 1261-1269, proof lines 1271-1278),
proved from the library (`LaplacianGrowth.Continuum.PotentialRegularity`, `LaplacianGrowth.Continuum.GreenInverse`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `l.potential-regularity` (65beea4 lines 1205-1237; `LaplacianGrowth.Continuum.PotentialRegularity.potential_regularity`):
for `d ≥ 2` and `σ` bounded, measurable, with compact support, (a) `𝒢σ` is continuous (continuity of translation in `L¹`),
and (b) if `σ` is `C²`, then `𝒢σ` is `C²` and `Δ𝒢σ = 𝒢(Δσ)` (differentiation under the integral sign). -/
theorem l_potential_regularity : Statement.l_potential_regularity := fun _ hd _ hσ ⟨_, hM⟩ hc =>
  PotentialRegularity.potential_regularity hd hσ hM hc

/-- `t.greenisinverse` (65beea4 lines 1172-1201; `LaplacianGrowth.Continuum.GreenInverse.euclLaplacian_contPotential_eq_neg`):
for `d ≥ 2` and `σ` continuous with compact support, if `𝒢σ` is `C²`, then `Δ(𝒢σ) = -σ`. The comparison functions
`𝒢σ - (σ(z) - ε) q` and `(σ(z) + ε) q - 𝒢σ`, `q = 𝒢1_{𝔹(z, δ)}` (`l.potentialofaball` about `z`), are superharmonic in
`𝔹(z, δ)` by `l.superharmonicpotential`(a) and `C²` there, so their Laplacians are nonpositive by `l.equivalentdefs`. -/
theorem t_greenisinverse : Statement.t_greenisinverse := fun _ hd _ hσ hc hG x =>
  GreenInverse.euclLaplacian_contPotential_eq_neg hd hσ hc hG x

/-- `c.otherorder` (65beea4 lines 1240-1249; `LaplacianGrowth.Continuum.GreenInverse.contPotential_euclLaplacian`): for
`d ≥ 2` and `ψ` of class `C²` with compact support, `𝒢(Δψ) = -ψ`, from `l.potential-regularity`(b) and
`t.greenisinverse`. -/
theorem c_otherorder : Statement.c_otherorder := fun _ hd _ hψ hc x =>
  GreenInverse.contPotential_euclLaplacian hd hψ hc x

/-- `c.otherorder.dist` (65beea4 lines 1261-1278;
`LaplacianGrowth.Continuum.GreenInverse.integral_contPotential_mul_euclLaplacian`): for `d ≥ 2`, `σ` bounded, measurable,
with compact support, and `ψ` of class `C²` with compact support, `∫ (𝒢σ) Δψ = -∫ σψ`, by Fubini's theorem and
`c.otherorder`. -/
theorem c_otherorder_dist : Statement.c_otherorder_dist := fun _ hd _ hσ ⟨_, hM⟩ hc _ hψ hψc =>
  GreenInverse.integral_contPotential_mul_euclLaplacian hd hσ hM hc hψ hψc

end LaplacianGrowth.Book
