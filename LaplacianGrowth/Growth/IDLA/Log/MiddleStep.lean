import LaplacianGrowth.Growth.IDLA.Log.Cut

/-!
One trial of a walk, followed by a product with mean at most one.

The mean of one step is split over the event that the trial succeeds. On this event the strong Markov property, at the
time when the walk leaves the shell, bounds the mean of what follows by one; off this event the factor is `1/2`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

/-- One trial from a given site, followed by a product with mean at most one from every site, has mean at most four
times the probability of success plus `1/2`. -/
theorem logMiddleStep_holds (d : ℕ) : LogMiddleStep d := by
  intro k O s y F hF hmean
  classical
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  let T : (ℕ → Fin d → ℤ) → ℕ∞ := Digraph.hitTime (logShellAt d k s)ᶜ
  let E : Set (ℕ → Fin d → ℤ) := {q | logSuccess d k O s q}
  have hT : IsPathStoppingTimeENat T := Digraph.isPathStoppingTimeENat_hitTime _
  have hE : ∀ p p' (n : ℕ), T p = n → (∀ j ≤ n, p j = p' j) → p ∈ E → p' ∈ E := by
    intro p p' n hn hpp hp
    show T p' < Digraph.hitTime (logShellAt d k s \ O) p'
    have hp' : (n : ℕ∞) < Digraph.hitTime (logShellAt d k s \ O) p := hn ▸ hp
    rw [hT p p' n hn hpp]
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨j, hj, hje⟩ := Digraph.hitT_attain _ p' (ne_top_of_le_ne_top (ENat.coe_ne_top n) hc)
    have hjn : j ≤ n := by rw [hje] at hc; exact_mod_cast hc
    rw [← hpp j hjn] at hj
    exact absurd (hp'.trans_le (Digraph.hitT_le_of_mem _ p j hj)) (not_lt.2 (by exact_mod_cast hjn))
  set A : Set (ℕ → ℝ) := {ω | logSuccess d k O s ((zd d).walkPath y ω)} with hA
  have hA' : {ω | (zd d).walkPath y ω ∈ E ∧ T ((zd d).walkPath y ω) < ⊤} = A := by
    ext ω
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le h le_top⟩⟩
  have hAm : MeasurableSet A := hA' ▸ (zd d).walkSM_measurableSet_stopFinite y hT E hE
  have hsm := (zd d).lintegral_strongMarkov y hT E hE F hF
  rw [hA'] at hsm
  have hon : ∀ ω ∈ A, logStep d k O s F ((zd d).walkPath y ω)
      = 4 * F (fun n => (zd d).walkPath y ω ((T ((zd d).walkPath y ω)).toNat + n)) := fun ω h => by
    unfold logStep
    rw [if_pos (show logSuccess d k O s ((zd d).walkPath y ω) from h)]
    rfl
  have hoff : ∀ ω ∈ Aᶜ, logStep d k O s F ((zd d).walkPath y ω) = 2⁻¹ := fun ω h => by
    unfold logStep
    rw [if_neg (show ¬ logSuccess d k O s ((zd d).walkPath y ω) from h)]
  rw [← lintegral_add_compl _ hAm, setLIntegral_congr_fun hAm hon, setLIntegral_congr_fun hAm.compl hoff,
    lintegral_const_mul' _ _ (by norm_num), hsm, setLIntegral_const]
  refine add_le_add (mul_le_mul' le_rfl ?_) (mul_le_of_le_one_right' prob_le_one)
  refine (setLIntegral_mono measurable_const fun ω _ => hmean _).trans ?_
  simp

end LaplacianGrowth.IDLALog
