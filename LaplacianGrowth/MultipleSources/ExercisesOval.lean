import LaplacianGrowth.MultipleSources.DivisibleLimit
import LaplacianGrowth.MultipleSources.OvalPositivity
import LaplacianGrowth.MultipleSources.OvalTheorem
import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# Exercise `x.ms-components`: every component of `Ω(q)` contains a source

Exercise `x.ms-components` of `chapter-multiple-sources.tex` (lines 939-945); solution `chapter-solutions.tex`, lines
3605-3618 (book pin `65beea4`). The proof uses only the positivity of `U_q` on `Ω(q)` and its vanishing on `∂Ω(q)`
(the conjuncts `hsign` and `hext` of `t.ms-oval`), never the explicit boundary.

Also the distributional identity `∫ U_q Δψ = ∫_{Ω(q)} ψ - ψ(0) - ψ(q)` (`c.otherorder` for the source terms,
`c.otherorder.dist` for `𝒢1_{Ω(q)}`), shared with `x.ms-quadrature`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.MultipleSources.ExercisesOval

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources
open DomainContinuity OvalPositivity

/-- The hypothesis `hsign` of `t.ms-oval` (its third conjunct). -/
def HSign : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)

/-- The hypothesis `hext` of `t.ms-oval` (its fifth conjunct). -/
def HExt : Prop :=
  ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a → potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z

/-- `t.ms-oval` gives `hsign`. -/
theorem hSign : HSign := fun _ ha => (OvalTheorem.t_ms_oval ha).2.2.1

/-- `t.ms-oval` gives `hext`. -/
theorem hExt : HExt := fun _ ha => (OvalTheorem.t_ms_oval ha).2.2.2.2.1

variable {ψ : EucSpace 2 → ℝ}

/-- `∫ U_q Δψ = ∫ 1_{Ω(q)} ψ - ψ(0) - ψ(q)` for `ψ ∈ C²` with compact support (`x.ms-quadrature`, solution lines
3625-3631; used in `x.ms-components`, line 3611): `U_q = 𝒢 + 𝒢(· - q) - 𝒢1_{Ω(q)}`, the two source terms by
`c.otherorder` (`integral_cGreen_sub_mul_euclLaplacian`), the last by `c.otherorder.dist`
(`GreenInverse.integral_contPotential_mul_euclLaplacian`). All integrals exist (`𝒢` is locally integrable,
`𝒢1_{Ω(q)}` is continuous). -/
theorem integral_potentialU_mul_laplacian (q : ℂ) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, potentialU q (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x
      = (∫ x, shiftedIndicator q 0 x * ψ x) - ψ (Continuum.Planar.planarEquiv 0) - ψ (Continuum.Planar.planarEquiv q) := by
  obtain ⟨hφ, hφc⟩ := GreenInverse.continuous_euclLaplacian_and_hasCompactSupport hψ hψc
  have hP : Continuous (contPotential 2 (shiftedIndicator q 0)) :=
    PotentialRegularity.continuous_contPotential (by norm_num) (measurable_shiftedIndicator q 0)
      (abs_shiftedIndicator_le q 0) (hasCompactSupport_shiftedIndicator q 0)
  have hI1 := integrable_cGreen_sub_mul_euclLaplacian hψ hψc 0
  have hI2 := integrable_cGreen_sub_mul_euclLaplacian hψ hψc q
  have hI3 : Integrable fun x => contPotential 2 (shiftedIndicator q 0) x * euclLaplacian 2 ψ x :=
    (hP.mul hφ).integrable_of_hasCompactSupport hφc.mul_left
  have e : ∀ x, potentialU q (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x
      = (cGreen (Continuum.Planar.planarEquiv.symm x - 0) * euclLaplacian 2 ψ x
        + cGreen (Continuum.Planar.planarEquiv.symm x - q) * euclLaplacian 2 ψ x)
        - contPotential 2 (shiftedIndicator q 0) x * euclLaplacian 2 ψ x := by
    intro x
    rw [potentialU, cPotential_indicator_eq, LinearIsometryEquiv.apply_symm_apply, sub_zero]
    ring
  have h3 := GreenInverse.integral_contPotential_mul_euclLaplacian (by norm_num : 2 ≤ 2)
    (measurable_shiftedIndicator q 0) (abs_shiftedIndicator_le q 0) (hasCompactSupport_shiftedIndicator q 0) hψ hψc
  have hI12 : Integrable fun x => cGreen (Continuum.Planar.planarEquiv.symm x - 0) * euclLaplacian 2 ψ x
      + cGreen (Continuum.Planar.planarEquiv.symm x - q) * euclLaplacian 2 ψ x := hI1.add hI2
  rw [integral_congr_ae (ae_of_all _ e), integral_sub hI12 hI3, integral_add hI1 hI2,
    integral_cGreen_sub_mul_euclLaplacian hψ hψc 0, integral_cGreen_sub_mul_euclLaplacian hψ hψc q, h3]
  ring

/-- Solution lines 3607-3609 (FILL, two lines of topology): a point of the open set `Ω(q)` that is not in the open
component `Y` is not in `closure Y`, since `closure Y ⊆ Y ∪ ∂Y` and `∂Y ⊆ ∂Ω(q)` (`l.boundaryofcomponent`) does not
meet `Ω(q)`. -/
theorem notMem_closure_component {q x c : ℂ} (hc : c ∈ limitShape q)
    (hcY : c ∉ connectedComponentIn (limitShape q) x) :
    c ∉ closure (connectedComponentIn (limitShape q) x) := by
  intro hcl
  have hΩ := DivisibleLimit.isOpen_limitShape q
  have hYo : IsOpen (connectedComponentIn (limitShape q) x) := hΩ.connectedComponentIn
  have hfr : c ∈ frontier (connectedComponentIn (limitShape q) x) := by
    rw [hYo.frontier_eq]
    exact ⟨hcl, hcY⟩
  have hfr' := frontier_connectedComponentIn_subset hΩ x hfr
  rw [hΩ.frontier_eq] at hfr'
  exact hfr'.2 hc

/-- `x.ms-components`, solution lines 3606-3616: a component `Y` of `Ω(q)` containing neither `0` nor `q` is
impossible. By `l.boundaryofcomponent`, `∂Y ⊂ ∂Ω(q)` (S1); the sources are not in `closure Y` (S2); `U_q` is continuous
on `closure Y` and vanishes on `∂Y` by `t.ms-oval` (S3); `ΔU_q = 1` in `Y` by `c.otherorder.dist` and
`t.distributionalsuper`, so `-U_q` is superharmonic in `Y` (S4); by the minimum principle (`l.minimumprinciple` (a))
applied to `-U_q`, `U_q ≤ 0` in `Y` (S5), contradicting the positivity of `U_q` in `Ω(q)` (`t.ms-oval`, S6). The
analysis is done on `ℝ² = EucSpace 2` through `Continuum.Planar.planarEquiv`. -/
theorem source_mem_component (hsign : HSign) (hext : HExt) (q : ℂ) {x : ℂ} (hx : x ∈ limitShape q) :
    (0 : ℂ) ∈ connectedComponentIn (limitShape q) x ∨ q ∈ connectedComponentIn (limitShape q) x := by
  -- S0: suppose `Y` contains neither source
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨h0Y, hqY⟩ := hno
  set Y := connectedComponentIn (limitShape q) x with hYdef
  have hΩ := DivisibleLimit.isOpen_limitShape q
  have hYo : IsOpen Y := hΩ.connectedComponentIn
  have hYsub : Y ⊆ limitShape q := connectedComponentIn_subset _ _
  have hxY : x ∈ Y := mem_connectedComponentIn hx
  obtain ⟨hsrc0, hsrcq⟩ := zero_mem_limitShape_and_mem q
  -- S1 and S2: the sources are not in `closure Y`
  have h0cl : (0 : ℂ) ∉ closure Y := notMem_closure_component hsrc0 h0Y
  have hqcl : q ∉ closure Y := notMem_closure_component hsrcq hqY
  -- S3: `U_q` is continuous on `closure Y` and vanishes on `∂Y`
  have hcont : ContinuousOn (potentialU q) (closure Y) :=
    (continuousOn_potentialU q).mono fun z hz => ⟨fun h => h0cl (h ▸ hz), fun h => hqcl (h ▸ hz)⟩
  have hzero : ∀ z ∈ frontier Y, potentialU q z = 0 := fun z hz => by
    have hfr := frontier_connectedComponentIn_subset hΩ x hz
    rw [hΩ.frontier_eq] at hfr
    exact potentialU_eq_zero hext q hfr.2
  -- the transfer to `ℝ²`: `Y' = planarEquiv '' Y`, written as a preimage under `planarEquiv.symm`
  let e : EucSpace 2 ≃ₜ ℂ := Continuum.Planar.planarEquiv.symm.toHomeomorph
  have he : ∀ y, e y = Continuum.Planar.planarEquiv.symm y := fun _ => rfl
  set Y' : Set (EucSpace 2) := e ⁻¹' Y with hY'def
  have hY'o : IsOpen Y' := hYo.preimage e.continuous
  have hY'b : Bornology.IsBounded Y' := by
    obtain ⟨R, hR⟩ := ((isBounded_limitShape q).subset hYsub).subset_closedBall 0
    refine (isBounded_closedBall (x := (0 : EucSpace 2)) (r := R)).subset fun y hy => ?_
    have h1 : Continuum.Planar.planarEquiv.symm y ∈ closedBall (0 : ℂ) R := hR hy
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rwa [← Continuum.Planar.planarEquiv.symm.norm_map]
  have hclY' : closure Y' = e ⁻¹' closure Y := (e.preimage_closure Y).symm
  have hfrY' : frontier Y' = e ⁻¹' frontier Y := (e.preimage_frontier Y).symm
  let u : EucSpace 2 → ℝ := fun y => -potentialU q (Continuum.Planar.planarEquiv.symm y)
  have hu : ContinuousOn u (closure Y') := by
    rw [hclY']
    exact (hcont.comp e.continuous.continuousOn (mapsTo_preimage _ _)).neg
  -- S4: `ΔU_q = 1` in `Y`, so `-U_q` is superharmonic in `Y`
  have hsup : IsSuperharmonicOn Y' (fun y => (u y : EReal)) := by
    refine (DistributionalSuper.isSuperharmonicOn_iff_integral_mul_laplacian_nonpos (d := 2) (by norm_num) hY'o
      (hu.mono subset_closure)).2 fun φ hφ hφc hφY hφ0 => ?_
    have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (DistributionalSuper.natCast_le_top 2)
    have hsrcφ : ∀ c ∈ ({0, q} : Set ℂ), φ (Continuum.Planar.planarEquiv c) = 0 := by
      intro c hc
      refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
      have hcY : Continuum.Planar.planarEquiv.symm (Continuum.Planar.planarEquiv c) ∈ Y := hφY hmem
      rw [LinearIsometryEquiv.symm_apply_apply] at hcY
      rcases hc with rfl | hc
      · exact h0Y hcY
      · rw [mem_singleton_iff] at hc
        exact hqY (hc ▸ hcY)
    have hind : ∫ y, shiftedIndicator q 0 y * φ y = ∫ y, φ y := by
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      show shiftedIndicator q 0 y * φ y = φ y
      by_cases hy : y ∈ tsupport φ
      · have hyΩ : (0 : ℂ) + Continuum.Planar.planarEquiv.symm y ∈ limitShape q := by
          rw [zero_add]
          exact hYsub (hφY hy)
        show (limitShape q).indicator (fun _ => (1 : ℝ)) ((0 : ℂ) + Continuum.Planar.planarEquiv.symm y) * φ y = φ y
        rw [indicator_of_mem hyΩ, one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hy, mul_zero]
    have hneg : (fun y => u y * euclLaplacian 2 φ y)
        = fun y => -(potentialU q (Continuum.Planar.planarEquiv.symm y) * euclLaplacian 2 φ y) := funext fun y => neg_mul _ _
    rw [hneg, integral_neg, integral_potentialU_mul_laplacian q hφ2 hφc, hind,
      hsrcφ 0 (mem_insert _ _), hsrcφ q (mem_insert_of_mem _ (mem_singleton _))]
    have := integral_nonneg (f := φ) (μ := volume) hφ0
    linarith
  -- S5: the minimum principle for `-U_q`: `U_q ≤ 0` in `Y`
  have hzcl : Continuum.Planar.planarEquiv x ∈ closure Y' := by
    rw [hclY']
    show Continuum.Planar.planarEquiv.symm (Continuum.Planar.planarEquiv x) ∈ closure Y
    rw [LinearIsometryEquiv.symm_apply_apply]
    exact subset_closure hxY
  have hne : (closure Y').Nonempty := ⟨Continuum.Planar.planarEquiv x, hzcl⟩
  obtain ⟨y, hyfr, hymin⟩ := minimumPrinciple_attained (d := 2) (u := Real.toEReal ∘ u) (by norm_num) hY'b hY'o
    (fun _ _ => EReal.coe_ne_bot _)
    ((continuous_coe_real_ereal.comp_continuousOn hu).lowerSemicontinuousOn) hsup hne
  have hy0 : u y = 0 := by
    have hyfr' : Continuum.Planar.planarEquiv.symm y ∈ frontier Y := by
      rw [hfrY'] at hyfr
      exact hyfr
    show -potentialU q (Continuum.Planar.planarEquiv.symm y) = 0
    rw [hzero _ hyfr', neg_zero]
  have hle' : (0 : ℝ) ≤ u (Continuum.Planar.planarEquiv x) := by
    have h : ((u y : ℝ) : EReal) ≤ ((u (Continuum.Planar.planarEquiv x) : ℝ) : EReal) := hymin _ hzcl
    rw [hy0] at h
    exact EReal.coe_le_coe_iff.1 h
  have hUx : potentialU q x ≤ 0 := by
    have h : -potentialU q (Continuum.Planar.planarEquiv.symm (Continuum.Planar.planarEquiv x)) ≥ 0 := hle'
    rw [LinearIsometryEquiv.symm_apply_apply] at h
    linarith
  -- S6: contradiction with the positivity of `U_q` in `Ω(q)`
  have hx0 : x ≠ 0 := fun h => h0Y (h ▸ hxY)
  have hxq : x ≠ q := fun h => hqY (h ▸ hxY)
  exact absurd hUx (not_le.2 (DivisibleLimit.potentialU_pos hsign q hx hx0 hxq))

/-- `x.ms-components`, solution lines 3617-3618: since different components are disjoint, a component containing a
source is the component of that source; so there are at most two components. -/
theorem encard_components_le_two (hsign : HSign) (hext : HExt) (q : ℂ) :
    {Y : Set ℂ | ∃ x ∈ limitShape q, Y = connectedComponentIn (limitShape q) x}.encard ≤ 2 := by
  have hsub : {Y : Set ℂ | ∃ x ∈ limitShape q, Y = connectedComponentIn (limitShape q) x}
      ⊆ {connectedComponentIn (limitShape q) 0, connectedComponentIn (limitShape q) q} := by
    rintro Y ⟨x, hx, rfl⟩
    rcases source_mem_component hsign hext q hx with h | h
    · exact Or.inl (connectedComponentIn_eq h)
    · exact Or.inr (connectedComponentIn_eq h)
  refine (encard_le_encard hsub).trans ?_
  refine (encard_insert_le _ _).trans ?_
  rw [encard_singleton]
  norm_num

end LaplacianGrowth.MultipleSources.ExercisesOval
