import LaplacianGrowth.Growth.IDLA.Log.Cut

/-!
One step and the whole product of the trials are measurable functions of the path.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

namespace TrialsMeasurable

variable {d : ℕ}

lemma measurable_logAfter (A : Set (Fin d → ℤ)) : Measurable (logAfter A : (ℕ → Fin d → ℤ) → ℕ → _) := by
  have he : Measurable fun q : (ℕ → Fin d → ℤ) × ℕ => q.1 q.2 :=
    measurable_from_prod_countable_left fun n => measurable_pi_apply n
  have h : Measurable fun p : ℕ → Fin d → ℤ => (Digraph.hitTime A p).toNat :=
    (measurable_of_countable ENat.toNat).comp (Digraph.measurable_hitTime _)
  exact measurable_pi_lambda _ fun t =>
    he.comp (measurable_id.prodMk ((measurable_of_countable fun m : ℕ => m + t).comp h))

lemma measurableSet_logSuccess (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) :
    MeasurableSet {q | logSuccess d k O s q} :=
  ((Digraph.measurable_hitTime (logShellAt d k s)ᶜ).prodMk (Digraph.measurable_hitTime (logShellAt d k s \ O)))
    (MeasurableSet.of_discrete (s := {z : ℕ∞ × ℕ∞ | z.1 < z.2}))

lemma measurableSet_logReached (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) :
    MeasurableSet {p | logReached d k O s p} :=
  ((Digraph.measurable_hitTime (logMid d k s)).prodMk (Digraph.measurable_hitTime Oᶜ))
    (MeasurableSet.of_discrete (s := {z : ℕ∞ × ℕ∞ | z.1 ≠ ⊤ ∧ z.1 ≤ z.2}))

lemma measurable_logStep (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞)
    (hF : Measurable F) : Measurable (logStep d k O s F) := by
  classical
  unfold logStep
  exact Measurable.ite (measurableSet_logSuccess k O s) ((hF.comp (measurable_logAfter _)).const_mul 4)
    measurable_const

end TrialsMeasurable

/-- One step and the whole product of the trials are measurable in the path. -/
theorem logMeasurableTrials_holds (d : ℕ) : LogMeasurableTrials d := by
  intro k O
  classical
  refine ⟨fun s F hF => TrialsMeasurable.measurable_logStep k O s F hF, fun L => ?_⟩
  induction L with
  | nil =>
    have h : logTrials d k O [] = fun _ => 1 := by
      funext p
      simp [logTrials]
    rw [h]
    exact measurable_const
  | cons s rest ih =>
    have h : logTrials d k O (s :: rest) = fun p =>
        if logReached d k O s p then logStep d k O s (logTrials d k O rest) (logAfter (logMid d k s) p) else 1 := by
      funext p
      exact logTrials_cons k O s rest p
    rw [h]
    exact Measurable.ite (TrialsMeasurable.measurableSet_logReached k O s)
      ((TrialsMeasurable.measurable_logStep k O s _ ih).comp (TrialsMeasurable.measurable_logAfter _))
      measurable_const

end LaplacianGrowth.IDLALog
