/-
Explosion at mean one, and two checks of the statement.
`explosionAtMeanOne_of` takes `IidInvariantErgodic` as a hypothesis; `explosionAtMeanOne` puts in `iidInvariantErgodic`.
-/
import LaplacianGrowth.Divisible.CriticalExplosion.InvariantErgodic
import LaplacianGrowth.Divisible.CriticalExplosion.Mixture
import LaplacianGrowth.Divisible.CriticalExplosion.Subtraction
import LaplacianGrowth.Divisible.CriticalExplosion.Zeta
import LaplacianGrowth.Divisible.CriticalDensity
import LaplacianGrowth.Divisible.NotStabilizing
import LaplacianGrowth.Lattice.Properties

namespace LaplacianGrowth.CriticalExplosion

open LaplacianGrowth LaplacianGrowth.Digraph MeasureTheory

universe u

/-- The group of all automorphisms. -/
def autGroup {V : Type u} (G : LaplacianGrowth.Digraph V) : Subgroup (Equiv.Perm V) where
  carrier := {φ | G.IsAutomorphism φ}
  mul_mem' {a b} ha hb v w := (hb v w).trans (ha (b v) (b w))
  one_mem' _ _ := Iff.rfl
  inv_mem' {a} ha v w := by
    have h := ha (a⁻¹ v) (a⁻¹ w)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, mul_inv_cancel] at h
    exact h.symm

/-- **Explosion at mean one**, given that i.i.d. laws are invariant and ergodic. -/
theorem explosionAtMeanOne_of (hA : IidInvariantErgodic.{u}) : ExplosionAtMeanOne.{u} := by
  intro V _ G hG htrans ν _ hν
  have hG' := hG
  obtain ⟨hsimple, hsym, hc, hinf⟩ := hG
  haveI : Countable V := countable_of_isStronglyConnected G hc
  obtain ⟨o⟩ : Nonempty V := inferInstance
  have hΓaut : ∀ φ ∈ autGroup G, G.IsAutomorphism φ := fun φ h => h
  have hΓtr : ∀ x y : V, ∃ φ ∈ autGroup G, φ x = y := fun x y => by
    obtain ⟨φ, h1, h2⟩ := htrans x y
    exact ⟨φ, h1, h2⟩
  obtain ⟨hinv, herg⟩ := hA G hG' (autGroup G) hΓaut hΓtr ν
  set P : Measure (V → ℝ) := iidLaw V ν with hP
  haveI : IsProbabilityMeasure P := by rw [hP]; unfold iidLaw; infer_instance
  have heval : MeasurePreserving (fun σ : V → ℝ => σ o) P ν :=
    measurePreserving_eval_infinitePi (fun _ : V => ν) o
  have hint : Integrable (fun σ : V → ℝ => σ o) P := heval.integrable_comp_of_integrable hν.1
  have hmean : ∫ σ, σ o ∂P = 1 := by
    rw [← hν.2.1, ← heval.map_eq]
    exact (integral_map heval.measurable.aemeasurable aestronglyMeasurable_id).symm
  have hStab : MeasurableSet {σ : V → ℝ | G.DivStabilizes σ} :=
    CriticalDensity.measurableSet_stabilizes G hsimple hsym hc o
  by_contra hne
  have H : CriticalDensity.Cd G (autGroup G) P := ⟨hsimple, hsym, hc, hΓaut, hΓtr, hinv⟩
  have h1 : P {σ | G.DivStabilizes σ} = 1 := (H.notstab_a herg o).resolve_left hne
  -- every mixture of two independent copies stabilizes with final mass one
  have hfinal : ∀ᵐ σ ∂P, FinalMassOne G σ := by
    have hae := H.ae_stabilizes o h1
    filter_upwards [H.part_d hint hmean hae, hae] with σ h2 h3
    exact ⟨h3, h2.2⟩
  have hpair : ∀ᵐ p ∂(P.prod P), FinalMassOne G p.1 ∧ ∀ S : Finset V, FinalMassOne G (S.piecewise p.2 p.1) := by
    refine (Measure.quasiMeasurePreserving_fst.ae hfinal).and (ae_all_iff.2 fun S => ?_)
    exact (mixtureLaw ν S).quasiMeasurePreserving.ae hfinal
  -- an exhaustion of `V`, and the subtraction
  obtain ⟨e, he⟩ := exists_surjective_nat V
  set K : ℕ → Finset V := fun n => (Finset.range n).image e with hK
  have hKmono : Monotone K := fun m n h => Finset.image_subset_image (Finset.range_mono h)
  have hKcov : ∀ x, ∃ n, x ∈ K n := fun x => by
    obtain ⟨k, hk⟩ := he x
    exact ⟨k + 1, Finset.mem_image.2 ⟨k, Finset.self_mem_range_succ k, hk⟩⟩
  have hzeta : ∀ᵐ p ∂(P.prod P), G.DivStabilizes (fun x => 1 + max (p.1 x - p.2 x) 0) := by
    filter_upwards [hpair] with p hp
    refine subtractionStep G hG' p.1 p.2 K hKmono hKcov hp.1 fun n => ?_
    have heq : (K n).piecewise (fun x => min (p.1 x) (p.2 x)) p.1 =
        ((K n).filter fun x => p.2 x < p.1 x).piecewise p.2 p.1 := by
      funext x
      by_cases hx : x ∈ K n
      · rw [Finset.piecewise_eq_of_mem _ _ _ hx]
        by_cases hlt : p.2 x < p.1 x
        · have hmem : x ∈ (K n).filter (fun y => p.2 y < p.1 y) := Finset.mem_filter.2 ⟨hx, hlt⟩
          rw [Finset.piecewise_eq_of_mem _ _ _ hmem, min_eq_right hlt.le]
        · have hmem : x ∉ (K n).filter (fun y => p.2 y < p.1 y) := fun h => hlt (Finset.mem_filter.1 h).2
          rw [Finset.piecewise_eq_of_notMem _ _ _ hmem, min_eq_left (not_lt.1 hlt)]
      · have hmem : x ∉ (K n).filter (fun y => p.2 y < p.1 y) := fun h => hx (Finset.mem_filter.1 h).1
        rw [Finset.piecewise_eq_of_notMem _ _ _ hx, Finset.piecewise_eq_of_notMem _ _ _ hmem]
    rw [heq]
    exact hp.2 _
  -- the new configuration is i.i.d. with mean above one
  obtain ⟨hprob, hD⟩ := zetaLawAndMean.{u} (V := V) ν
  haveI := hprob
  obtain ⟨hmp, hcrit⟩ := hD
  obtain ⟨hint', hmean'⟩ := hcrit hν
  obtain ⟨hinv', herg'⟩ := hA G hG' (autGroup G) hΓaut hΓtr (zetaLaw ν)
  set P' : Measure (V → ℝ) := iidLaw V (zetaLaw ν) with hP'
  haveI : IsProbabilityMeasure P' := by rw [hP']; unfold iidLaw; infer_instance
  have heval' : MeasurePreserving (fun σ : V → ℝ => σ o) P' (zetaLaw ν) :=
    measurePreserving_eval_infinitePi (fun _ : V => zetaLaw ν) o
  have hint'' : Integrable (fun σ : V → ℝ => σ o) P' := heval'.integrable_comp_of_integrable hint'
  have hmean'' : 1 < ∫ σ, σ o ∂P' := by
    have h : ∫ σ, σ o ∂P' = ∫ s, s ∂(zetaLaw ν) := by
      rw [← heval'.map_eq]
      exact (integral_map heval'.measurable.aemeasurable aestronglyMeasurable_id).symm
    rwa [h]
  have H' : CriticalDensity.Cd G (autGroup G) P' := ⟨hsimple, hsym, hc, hΓaut, hΓtr, hinv'⟩
  have h0 : P' {σ | G.DivStabilizes σ} = 0 := H'.notstab_b herg' hint'' hmean''
  have h1' : P' {σ | G.DivStabilizes σ} = 1 := by
    rw [← hmp.measure_preimage hStab.nullMeasurableSet]
    exact (mem_ae_iff_prob_eq_one (hmp.measurable hStab)).1 hzeta
  rw [h0] at h1'
  exact zero_ne_one h1'

/-- **Explosion at mean one** on vertex-transitive graphs. -/
theorem explosionAtMeanOne : ExplosionAtMeanOne.{u} := explosionAtMeanOne_of iidInvariantErgodic

/-- The hypotheses can be met. -/
theorem hypothesesSatisfiable : HypothesesSatisfiable := by
  intro d hd
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ⟨⟨zd_isSimple d, zd_isSymmetric d, zd_isStronglyConnected d, inferInstance⟩, ?_, ?_⟩
  · intro x y
    refine ⟨Equiv.addRight (y - x), ?_, by simp⟩
    intro a b
    simp only [zd_adj_iff, Equiv.coe_addRight, Pi.add_apply, add_sub_add_right_eq_sub]
  · have htwo : (2⁻¹ : ENNReal) + 2⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    have htop : (2⁻¹ : ENNReal) ≠ ⊤ := ENNReal.inv_ne_top.2 two_ne_zero
    have hne : (2⁻¹ : ENNReal) ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top
    set ν : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac 0 + (2⁻¹ : ENNReal) • Measure.dirac 2 with hν
    have hint0 : Integrable (fun s : ℝ => s) ((2⁻¹ : ENNReal) • Measure.dirac (0 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure htop
    have hint2 : Integrable (fun s : ℝ => s) ((2⁻¹ : ENNReal) • Measure.dirac (2 : ℝ)) :=
      (integrable_dirac (by simp)).smul_measure htop
    refine ⟨ν, ⟨by simp [hν, htwo]⟩, hint0.add_measure hint2, ?_, ?_⟩
    · rw [hν, integral_add_measure hint0 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp
    · rintro ⟨c, hc⟩
      rw [hν, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff hne, Measure.ae_ennreal_smul_measure_iff hne,
        ae_dirac_eq, ae_dirac_eq] at hc
      have h0 : (0 : ℝ) = c := hc.1
      have h2 : (2 : ℝ) = c := hc.2
      linarith

/-- The constant configuration `1` stabilizes. -/
theorem constantOneStabilizes : ConstantOneStabilizes.{u} := by
  intro V _ G hG
  obtain ⟨hsimple, -, hc, hinf⟩ := hG
  refine (G.divStabilizes_iff_nonempty hsimple hc _).2 ⟨0, le_refl _, fun v => ?_⟩
  simp [Digraph.laplacian]

end LaplacianGrowth.CriticalExplosion
