import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Divisible.HarmonicMassSupport
import LaplacianGrowth.Book.Statements.DivisibleFoundations

/-!
# `divisible-foundations.tex`

Book statements, proved from the library (`LaplacianGrowth.Divisible.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.divsand-harmonic-mass`. -/
theorem l_divsand_harmonic_mass : Statement.l_divsand_harmonic_mass.{u} := by
  intro V _ G hsimple hsymm _ _ σ _ _ v _ hfin h hh
  exact G.finsum_divFinal_sub_mul_eq_zero hsimple hsymm σ v hfin h hh

/-- `l.twofamilies`. -/
theorem l_twofamilies : Statement.l_twofamilies.{u} :=
  fun G σ γ hγ => G.divF_eq_image_superMajorants σ γ hγ

/-- `l.dichot-odometer` (`divisible-foundations.tex` line 84, proof lines 90-103 at `65beea4`):
`Digraph.divOdometerLim_lt_top_or_eq_top`, with the printed steps in `Digraph.tendsto_divOdometer_of_eq_top`
(lines 91-92), `Digraph.tendsto_laplacian_divOdometer` (94-98), `Digraph.tendsto_divConfig_atTop` (99) and
`Digraph.divLAP_top_of_adj` (91-101). -/
theorem l_dichot_odometer : Statement.l_dichot_odometer.{u} := by
  intro V _ G hsimple hsymm hc _ σ v hv
  exact G.divOdometerLim_lt_top_or_eq_top hsimple hsymm hc (G.one_le_deg_of_isStronglyConnected hc) σ v hv

/-- `t.LAP`. -/
theorem t_LAP : Statement.t_LAP.{u} := by
  intro V _ G hsimple _ hc _ σ
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  exact ⟨fun f hf v x => G.divOdometerLim_le_of_mem_divF hdeg σ f hf v x,
    fun hσ v hv => G.divOdometerLim_isLeast hsimple hdeg σ hσ v hv, G.divStabilizes_iff_nonempty hsimple hc σ⟩

/-- `l.odom-support`. -/
theorem l_odom_support : Statement.l_odom_support.{u} := by
  intro V _ G hsimple hsymm hc _ _ σ
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  exact ⟨fun hσ v hv x hx => G.divFinal_eq_one_of_pos hsimple hdeg σ hσ v hv x hx,
    fun hfin => G.divStabilizes_of_finite_support hsimple hsymm hc σ hfin⟩

/-- `l.divsand-harmonic-mass` at book pin `65beea4`, as in the book's proof: the support of the odometer is finite,
trivially if `V` is finite and by `l.odom-support` (ii) otherwise. -/
theorem l_divsand_harmonic_mass_v2 : Statement.l_divsand_harmonic_mass_v2.{u} := by
  intro V _ G hsimple hsymm hc _ σ hσ _ v hv h hh
  exact G.finsum_divFinal_sub_mul_eq_zero_of_support_finite hsimple hsymm hc σ hσ v hv h hh

end LaplacianGrowth.Book
