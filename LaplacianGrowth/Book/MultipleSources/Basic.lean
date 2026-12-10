import LaplacianGrowth.MultipleSources.PotentialC1
import LaplacianGrowth.MultipleSources.GrowthLemma
import LaplacianGrowth.MultipleSources.OvalTheorem
import LaplacianGrowth.MultipleSources.DomainContinuityL1
import LaplacianGrowth.MultipleSources.DomainContinuity
import LaplacianGrowth.MultipleSources.Comparison
import LaplacianGrowth.Growth.RotorAggregate.GreenGradient
import LaplacianGrowth.MultipleSources.RotorInner
import LaplacianGrowth.MultipleSources.RotorDensity
import LaplacianGrowth.Book.Statements.MultipleSources
import LaplacianGrowth.Book.Statements.MultipleSourcesRotor

/-!
# Multiple sources (`chapter-multiple-sources.tex`, book pin `65beea4`)

Book statements of the chapter, proved from the library (`LaplacianGrowth/MultipleSources/`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.MultipleSources

/-- `l.ms-potential-c1` (book lines 187-213): for `σ` bounded, measurable, with bounded support, `𝒢σ` is continuously
differentiable, the integrand `σ(y) ∇𝒢(x - y)` is integrable, and `∇𝒢σ(x) = ∫ ∇𝒢(x - y) σ(y) dy`
(`PotentialC1.contDiff_cPotential`, `PotentialC1.integrable_smul_fderiv_cGreen_sub_of_isBounded`,
`PotentialC1.fderiv_cPotential`). -/
theorem l_ms_potential_c1 : Statement.l_ms_potential_c1 := by
  intro σ hσ ⟨M, hM⟩ hs
  exact ⟨PotentialC1.contDiff_cPotential hσ hM hs, fun x =>
    ⟨PotentialC1.integrable_smul_fderiv_cGreen_sub_of_isBounded hσ hM hs x,
      PotentialC1.fderiv_cPotential hσ hM hs x⟩⟩

/-- `l.ms-growth` (book lines 519-531, proof 533-553): a positive solution of the perturbed Poisson equation on a ball that
is large at the centre is at least `r²/4` somewhere on the outer boundary. Library: `GrowthLemma.ms_growth`, whose one
hypothesis is `l.greengradient-local` in the plane (`RotorAggregate.greengradient_local`, used at book line 549). -/
theorem l_ms_growth : Statement.l_ms_growth :=
  GrowthLemma.ms_growth (RotorAggregate.greengradient_local (by norm_num))

/-- `t.ms-oval` (book lines 157-167, proof 215-304): for every `a ≥ 0`, `𝒪_a` has area two, `w_a` is nonnegative,
positive exactly on `𝒪_a` and `C¹` away from the sources, `w_a` and `∇w_a` vanish off `𝒪_a`, and for `a < r₀` the
boundary of `𝒪_a` is the quartic `eq:ms-quartic`. Library: `OvalTheorem.t_ms_oval` (Step 1 `OvalDisks.t_ms_oval_of_le`,
Step 2 `OvalMoments.volume_oval_of_lt` and `OvalExterior.potentialW_eq_zero_and_hasFDerivAt_of_lt`, Step 3
`OvalPositivity.t_ms_oval_of_lt`). -/
theorem t_ms_oval : Statement.t_ms_oval :=
  fun _ ha => OvalTheorem.t_ms_oval ha

/-- `l.ms-domain-continuity` (book lines 330-346, proof 373-412): (i) the shapes `Ω(q_n)` and the potentials `U_{q_n}`
converge to `Ω(q)` and `U_q`, (ii) `Ω(q)` contains the disks of radius `r₀` about the sources, and (iii) `U_q` is
at most quadratic near the boundary. Library: `DomainContinuityL1.domain_continuity_i` (proof lines 374-394) and
`DomainContinuity.l_ms_domain_continuity_ii_iii` (proof lines 396-411), whose hypotheses are the sign of `w_a` and its
vanishing off `𝒪_a` from `t.ms-oval` (lines 325-326; `OvalTheorem.potentialW_nonneg_and_pos_iff`,
`OvalTheorem.potentialW_eq_zero_and_hasFDerivAt`). -/
theorem l_ms_domain_continuity : Statement.l_ms_domain_continuity := fun q =>
  ⟨fun qn hq => DomainContinuityL1.domain_continuity_i q qn hq,
    DomainContinuity.l_ms_domain_continuity_ii_iii
      (fun _ ha _ h1 h2 => OvalTheorem.potentialW_nonneg_and_pos_iff ha h1 h2)
      (fun _ ha _ hz => OvalTheorem.potentialW_eq_zero_and_hasFDerivAt ha hz) q⟩

/-- `l.ms-comparison` (book lines 457-474, proof 476-514): the comparison function `F_n` is `n U_{p_n}(x/√n) + O_η(√n)`
away from the sources, has the logarithmic lower bound `eq:ms-source-bound` near them, and is at least `-C√n`
everywhere. Library: `Comparison.ms_comparison`, whose hypotheses are the area two of `𝒪_a` (the masses agree,
lines 491-493 and 512-513; `OvalTheorem.volume_oval`) and `w_a ≥ 0` (`U_{p_n} ≥ 0`, line 510;
`OvalTheorem.potentialW_nonneg_and_pos_iff`) from `t.ms-oval`. -/
theorem l_ms_comparison : Statement.l_ms_comparison :=
  Comparison.ms_comparison (fun _ ha => OvalTheorem.volume_oval ha)
    (fun _ ha _ h1 h2 => (OvalTheorem.potentialW_nonneg_and_pos_iff ha h1 h2).1)

/-- `l.ms-rotor-inner` (book line 633, statement lines 634-636, proof lines 639-673): for a compact `K ⊂ Ω(p)`,
`√n K ∩ ℤ² ⊂ A^R_n` for all sufficiently large `n`, uniformly over the rotor stacks (read as: the rotor
aggregate of `σ_n` exists, and every complete sequence of legal moves leaves `√n K ∩ ℤ²` occupied). Library:
`RotorInner.ms_rotor_inner`, which uses `eq:ms-green-gap` (lines 619-631, `RotorInner.odometer_eq_greenGap`) and
discharges `t.ms-oval` (`OvalTheorem.t_ms_oval`) and `l.greengradient-local` (`RotorAggregate.greengradient_local`) in
the library. -/
theorem l_ms_rotor_inner : Statement.l_ms_rotor_inner :=
  RotorInner.ms_rotor_inner

/-- `l.ms-rotor-density` ("No Thin Tentacles", book label line 680, statement lines 681-689, proof 692-754): there is an
absolute constant `c > 0` such that, for every `σ : ℤ² → ℕ` with finite support and all rotor stacks, the rotor
aggregate exists, and every occupied `x` and `s ≥ 1` with `σ = 0` on `𝔹^∙(x, 2s)` have `#(A ∩ 𝔹^∙(x, s)) ≥ c s²`.
Library: `RotorDensity.ms_rotor_density` (Step 1 `RotorDensity.exists_large_odometer`, with `l.ms-growth` through
`GrowthLemma.ms_growth` and `RotorAggregate.greengradient_local`; Step 2 `RotorDensity.ball_subset_aggregate`, with
`l.discreteMP`, `l.ballexittime` and `l.discrete-harnack` through `zd_discreteMP`, `BallExit.ballexittime` and
`DiscreteHarnack.discrete_harnack`). -/
theorem l_ms_rotor_density : Statement.l_ms_rotor_density :=
  RotorDensity.ms_rotor_density

end LaplacianGrowth.Book
