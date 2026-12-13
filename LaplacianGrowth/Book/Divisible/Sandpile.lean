import LaplacianGrowth.Divisible.GeneralCond
import LaplacianGrowth.Divisible.GeneralLAP
import LaplacianGrowth.Divisible.Parallel
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.Quadrature
import LaplacianGrowth.Divisible.ParallelProc
import LaplacianGrowth.Divisible.OdometerSup
import LaplacianGrowth.Divisible.RandomWalkRep
import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Divisible.BoundedDegree
import LaplacianGrowth.Divisible.FiniteVolume
import LaplacianGrowth.Divisible.NestedVolume
import LaplacianGrowth.Divisible.BoundedDegreeB
import LaplacianGrowth.Divisible.BoundedDegreeB2
import LaplacianGrowth.Divisible.BoundedDegreeC
import LaplacianGrowth.Divisible.CriticalDensity
import LaplacianGrowth.Divisible.NotStabilizing
import LaplacianGrowth.Book.Statements.DivisibleSandpile

/-!
# `chapter-divisible-sandpile.tex`

Book statements, proved from the library (`LaplacianGrowth.Divisible.*`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `p.generalcond`. -/
theorem p_generalcond : Statement.p_generalcond.{u} := by
  intro V _ G hs _ hc _ σ
  exact G.divStabilizes_iff_exists_isStabilizing hs hc σ

/-- `p.generalLAP`. -/
theorem p_generalLAP : Statement.p_generalLAP.{u} := by
  intro V _ G hs hsym hc _ σ L hL hleg
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  exact ⟨fun f hf v => G.procOdometer_le_of_mem_divF hs hsym hdeg σ L hL hleg f hf v,
    fun hstab v => G.procOdometer_eq_divOdometerInf hs hsym hdeg σ L hL hleg hstab v⟩

/-- `l.monotonicity`. -/
theorem l_monotonicity : Statement.l_monotonicity.{u} :=
  fun G _ _ _ _ σ η h v => G.divOdometerInf_mono σ η h v

/-- `l.recursion`. -/
theorem l_recursion : Statement.l_recursion.{u} := by
  intro V _ G _ _ hc _ σ n x
  exact G.parallelOdometer_succ_eq_posPart (G.one_le_deg_of_isStronglyConnected hc) σ n x

/-- `t.divsandquadrature`. -/
theorem t_divsandquadrature : Statement.t_divsandquadrature.{u} := by
  intro V _ G hs hsym hc _ σ hσ v hv
  exact ⟨G.divFinal_quadrature hs hsym hc σ hσ v hv, fun η hη1 hηs hηq =>
    G.eq_of_quadrature hs hsym hc σ hσ η (G.divFinal σ v) hη1 (G.divFinal_quadrature hs hsym hc σ hσ v hv).1 hηs
      (G.divFinal_quadrature hs hsym hc σ hσ v hv).2.1 hηq (G.divFinal_quadrature hs hsym hc σ hσ v hv).2.2⟩

/-- `E.parallel.formal`. -/
theorem E_parallel_formal : Statement.E_parallel_formal.{u} := by
  intro V _ G hs hsym hc _
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  refine ⟨G.isTopplingProcedure_parallelProc, fun σ => ⟨G.isLegalProc_parallelProc σ,
    fun k x => G.parallelOdometer_succ_eq_max σ k x (hdeg x),
    fun hσ v => G.procOdometer_parallelProc_lt_top hs hsym hc σ hσ v,
    fun hfin => G.isStabilizing_parallelProc hs hsym hdeg σ hfin,
    fun k v => G.parallelConfig_succ hs hsym hdeg σ k v,
    fun k v => G.min_le_parallelConfig hs hsym hdeg σ k v⟩⟩

/-- `l.odometer-sup` (`chapter-divisible-sandpile.tex` line 525, proof 534-557). -/
theorem l_odometer_sup : Statement.l_odometer_sup.{u} := by
  intro V _ G hs hsym hc _ σ
  exact ⟨G.divOdometerInf_lt_top_or_eq_top σ, fun v => G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc σ v⟩

/-- `t.rwrep` (the random walk representation; `chapter-divisible-sandpile.tex` line 719, proof 731-762). -/
theorem t_rwrep : Statement.t_rwrep.{u} := by
  intro V _ G _ _ hc _ σ x n
  exact G.parallelOdometer_eq_max_walkExp hc σ x n

/-- `c.rwrep-infinite` (`chapter-divisible-sandpile.tex` line 767, proof 777-782). -/
theorem c_rwrep_infinite : Statement.c_rwrep_infinite.{u} := by
  intro V _ G hs hsym hc _ σ x
  exact G.divOdometerInf_eq_iSup_walkExp hs hsym hc σ x

/-- `p.diracplusone`: `DiracPlusOne.p_diracplusone` (`LaplacianGrowth/Divisible/DiracPlusOne.lean`). -/
theorem p_diracplusone : Statement.p_diracplusone.{u} :=
  DiracPlusOne.p_diracplusone

/-- `l.divsand-universal-return` (`chapter-divisible-sandpile.tex`, line 1036, proof 1049-1088): on an infinite connected graph with
degrees at most `D`, `M_n(x)³ ≤ 4 ‖𝒢_{<n}(x, ·)‖₂² ≤ 4 n M_n(x)`, so `M_n(x) ≤ 2 √n` and the expected number of visits
to `x` before time `n` is at most `2 D √n`. -/
theorem l_divsand_universal_return : Statement.l_divsand_universal_return.{u} := by
  intro V _ G hs hsym hc hinf D hD x n hn M hM
  haveI := hinf
  exact BoundedDegree.universal_return G hs hsym hc D hD x n hn M hM

/-- `p.finvol`. -/
theorem p_finvol : Statement.p_finvol.{u} := by
  intro V _ G hs hsym hc _ σ o K hK hKu hoK w hw
  exact FiniteVolume.finvol G hs hsym hc σ o K hK hKu hoK w hw

/-- `t.nestedvol`. -/
theorem t_nestedvol : Statement.t_nestedvol.{u} := by
  intro V _ G hs hsym hc hinf σ o
  haveI := hinf
  exact NestedVolume.nestedvol G hs hsym hc σ o

/-- `t.divsand-bounded-degree`: (a) `explodes_of_one_lt`, (b) `explodes_of_eq_one`, (c) `stabilizes_of_lt_one`. -/
theorem t_divsand_bounded_degree : Statement.t_divsand_bounded_degree.{u} := by
  intro V _ G hs hsym hc hinf D hD ν _ hb μ hμ
  haveI := hinf
  exact ⟨fun h1 => BoundedDegree.explodes_of_one_lt G hs hsym hc D hD ν hb μ hμ h1,
    fun h1 hnc => BoundedDegreeB.explodes_of_eq_one G hs hsym hc D hD ν hb μ hμ h1 hnc,
    fun h1 => BoundedDegreeC.stabilizes_of_lt_one G hs hsym hc D hD ν hb μ hμ h1⟩

/-- `p.cden` (65beea4 statement lines 1340-1359, proof lines 1361-1427; `CriticalDensity.Cd.part_a`,
`CriticalDensity.Cd.part_b`, `CriticalDensity.Cd.part_c`, `CriticalDensity.Cd.part_d`). -/
theorem p_cden : Statement.p_cden.{u} := by
  intro V _ G hs hsym hc _ Γ hΓ htrans o P _ hinv hint
  have H : CriticalDensity.Cd G Γ P := ⟨hs, hsym, hc, hΓ, htrans, hinv⟩
  refine ⟨fun k v w => H.part_a k v w, fun k => H.part_b hint k, fun hS v hv => ?_, fun hmean hS v hv => ?_⟩
  · have hae := H.ae_stabilizes o hS
    exact (MeasureTheory.integral_congr_ae (hae.mono fun σ hσ =>
      CriticalDensity.divFinal_eq_stableFinal G hs hc hσ hv o)).trans (H.part_c hint hae)
  · have hae := H.ae_stabilizes o hS
    filter_upwards [H.part_d hint hmean hae, hae] with σ h1 h2
    exact ⟨fun x => (CriticalDensity.divFinal_eq_stableFinal G hs hc h2 hv x).trans (h1.1 x), h1.2⟩

/-- `p.notstab`. -/
theorem p_notstab : Statement.p_notstab.{u} := by
  intro V _ G hs hsym hc _ Γ hΓ htrans o P _ hinv herg hint
  have H : CriticalDensity.Cd G Γ P := ⟨hs, hsym, hc, hΓ, htrans, hinv⟩
  exact ⟨H.notstab_a herg o, fun hm => H.notstab_b herg hint hm, fun hm => H.notstab_c herg hint hm⟩

end LaplacianGrowth.Book
