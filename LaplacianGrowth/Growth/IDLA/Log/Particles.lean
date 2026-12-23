import LaplacianGrowth.Growth.IDLA.Log.Cut

/-!
The particles one after another: the walk of a particle is independent of the occupied set that it finds, so a product
of factors with mean at most one has mean at most one.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace Particles

variable {d : ℕ}

lemma measurable_factor (O : Set (Fin d → ℤ)) (x : ℕ → Fin d → ℤ)
    (Φ : Set (Fin d → ℤ) → (ℕ → Fin d → ℤ) → ℝ≥0∞)
    (hΦ : ∀ F : Finset (Fin d → ℤ), Measurable (Φ (O ∪ ↑F))) (i : ℕ) :
    Measurable fun ω => Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) := by
  have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ => Φ (O ∪ ↑F) ((zd d).walkPath (x i) (ω i)) :=
    fun F => (hΦ F).comp ((Digraph.measurable_walkPath (zd d) (x i)).comp (measurable_pi_apply i))
  have h := (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
      Φ (O ∪ ↑q.2) ((zd d).walkPath (x i) (q.1 i))) hF).comp
    (measurable_id.prodMk (IDLA.measurable_addedRun O x i))
  simp only [IDLA.releaseRun_eq_union]
  exact h

end Particles

/-- A product of one factor for each particle, each with mean at most one for every occupied set, is measurable and
has mean at most one. -/
theorem logParticles_holds (d : ℕ) : LogParticles d := by
  intro O x Φ hΦ N
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm : ∀ n, Measurable fun ω =>
      ∏ i ∈ Finset.range n, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) := fun n =>
    Finset.measurable_prod _ fun i _ => Particles.measurable_factor O x Φ hΦ i
  refine ⟨hm N, fun hmean => ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [IDLA.lintegral_walksLaw_eq_update N (hm (N + 1))]
    refine le_trans (lintegral_mono fun ω => ?_) ih
    have hne : ∀ (u : ℕ → ℝ), ∀ m < N, Function.update ω N u m = ω m := fun u m hm =>
      Function.update_of_ne (Nat.ne_of_lt hm) u ω
    have hprod : ∀ u : ℕ → ℝ,
        ∏ i ∈ Finset.range (N + 1),
            Φ (releaseRun d O x (Function.update ω N u) i) ((zd d).walkPath (x i) (Function.update ω N u i))
          = (∏ i ∈ Finset.range N, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i))) *
              Φ (releaseRun d O x ω N) ((zd d).walkPath (x N) u) := by
      intro u
      rw [Finset.prod_range_succ, IDLA.releaseRun_congr O x (hne u), Function.update_self]
      refine congrArg₂ _ (Finset.prod_congr rfl fun i hi => ?_) rfl
      have hi' := Finset.mem_range.1 hi
      rw [IDLA.releaseRun_congr O x fun m hm => hne u m (hm.trans hi'), hne u i hi']
    have hu : Measurable fun u : ℕ → ℝ => Φ (releaseRun d O x ω N) ((zd d).walkPath (x N) u) := by
      rw [IDLA.releaseRun_eq_union]
      exact (hΦ _).comp (Digraph.measurable_walkPath (zd d) (x N))
    simp_rw [hprod]
    rw [lintegral_const_mul _ hu]
    refine mul_le_of_le_one_right' ?_
    rw [IDLA.releaseRun_eq_union]
    exact hmean _ _

end LaplacianGrowth.IDLALog
