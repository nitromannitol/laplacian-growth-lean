import LaplacianGrowth.Growth.IDLA.Log.Cut

/-!
A walk up to its first visit of the middle level of a shell.

The mean is split over the event that the walk visits the middle level before it leaves the occupied set. On this event
the strong Markov property applies at that visit; off this event the integrand is one.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

open Classical in
/-- A factor with mean at most one from every site of the middle level, applied at the first visit of that level, still
has mean at most one. -/
theorem logFirstVisit_holds (d : ℕ) : LogFirstVisit d := by
  intro k O s x G hG hmean
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  let T : (ℕ → Fin d → ℤ) → ℕ∞ := Digraph.hitTime (logMid d k s)
  let E : Set (ℕ → Fin d → ℤ) := {p | T p ≤ Digraph.hitTime Oᶜ p}
  have hT : IsPathStoppingTimeENat T := Digraph.isPathStoppingTimeENat_hitTime _
  have hE : ∀ p p' (n : ℕ), T p = n → (∀ j ≤ n, p j = p' j) → p ∈ E → p' ∈ E := by
    intro p p' n hn hpp hp
    show T p' ≤ Digraph.hitTime Oᶜ p'
    have hp' : (n : ℕ∞) ≤ Digraph.hitTime Oᶜ p := hn ▸ hp
    rw [hT p p' n hn hpp]
    refine Digraph.hitT_ge_of_forall _ _ _ fun j hj => ?_
    by_contra hc
    rw [not_le] at hc
    rw [← hpp j hc.le] at hj
    have h := hp'.trans (Digraph.hitT_le_of_mem _ p j hj)
    exact absurd (show n ≤ j by exact_mod_cast h) (not_le.2 hc)
  set A : Set (ℕ → ℝ) := {ω | logReached d k O s ((zd d).walkPath x ω)} with hA
  have hA' : {ω | (zd d).walkPath x ω ∈ E ∧ T ((zd d).walkPath x ω) < ⊤} = A := by
    ext ω
    exact ⟨fun h => ⟨h.2.ne, h.1⟩, fun h => ⟨h.2, lt_top_iff_ne_top.2 h.1⟩⟩
  have hAm : MeasurableSet A := hA' ▸ (zd d).walkSM_measurableSet_stopFinite x hT E hE
  have hsm := (zd d).lintegral_strongMarkov x hT E hE G hG
  rw [hA'] at hsm
  have hon : ∀ ω ∈ A, (if logReached d k O s ((zd d).walkPath x ω)
        then G (logAfter (logMid d k s) ((zd d).walkPath x ω)) else 1)
      = G (fun n => (zd d).walkPath x ω ((T ((zd d).walkPath x ω)).toNat + n)) := fun ω h => by
    rw [if_pos (show logReached d k O s ((zd d).walkPath x ω) from h)]
    rfl
  have hoff : ∀ ω ∈ Aᶜ, (if logReached d k O s ((zd d).walkPath x ω)
        then G (logAfter (logMid d k s) ((zd d).walkPath x ω)) else 1) = 1 := fun ω h => by
    rw [if_neg (show ¬ logReached d k O s ((zd d).walkPath x ω) from h)]
  rw [← lintegral_add_compl _ hAm, setLIntegral_congr_fun hAm hon, setLIntegral_congr_fun hAm.compl hoff, hsm]
  have hle : ∫⁻ ω in A, ∫⁻ ω', G ((zd d).walkPath ((zd d).walkPath x ω (T ((zd d).walkPath x ω)).toNat) ω')
      ∂driverLaw ∂driverLaw ≤ ∫⁻ _ in A, 1 ∂driverLaw := by
    refine setLIntegral_mono measurable_const fun ω hω => hmean _ ?_
    obtain ⟨j, hj, hje⟩ := Digraph.hitT_attain (logMid d k s) ((zd d).walkPath x ω) hω.1
    have hTj : (T ((zd d).walkPath x ω)).toNat = j := by
      show (Digraph.hitTime (logMid d k s) ((zd d).walkPath x ω)).toNat = j
      rw [hje, ENat.toNat_coe]
    rw [hTj]
    exact hj
  refine (add_le_add hle le_rfl).trans ?_
  simp only [setLIntegral_const, one_mul]
  rw [measure_add_measure_compl hAm, measure_univ]

end LaplacianGrowth.IDLALog
