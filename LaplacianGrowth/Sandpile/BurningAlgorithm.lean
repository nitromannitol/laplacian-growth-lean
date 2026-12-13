import LaplacianGrowth.Sandpile.BurnSteps
import LaplacianGrowth.Sandpile.RouteGrains
import LaplacianGrowth.Graph.EulerianSink

/-!
# Dhar's burning algorithm (`l.burn`, `l.defi`)
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (H : Digraph V)

/-- On an Eulerian digraph with sink, the burning vector at a non-sink `v` is the number of edges `s → v`. -/
theorem burnVec_deleteOut_apply (hH : H.IsEulerian) (s : V) (v : (H.deleteOut s).NonSink) :
    (H.deleteOut s).burnVec v = (H.adj s v.1 : ℤ) := by
  have hvs : v.1 ≠ s := fun h => v.2 (by rw [h]; exact (isGlobalSink_deleteOut H hH.1 s).1)
  have h1 := deleteOut_indeg H hvs
  have h2 := deleteOut_deg_of_ne H hvs
  have h3 := hH.2 v.1
  show ((H.deleteOut s).deg v.1 : ℤ) - ((H.deleteOut s).indeg v.1 : ℤ) = (H.adj s v.1 : ℤ)
  rw [h2]
  omega

/-- On an Eulerian digraph with sink, `β = deg - indeg ≥ 0`. -/
theorem burnVec_deleteOut_nonneg (hH : H.IsEulerian) (s : V) : 0 ≤ (H.deleteOut s).burnVec := by
  refine Pi.le_def.2 fun v => ?_
  rw [Pi.zero_apply, burnVec_deleteOut_apply H hH s v]
  exact Nat.cast_nonneg _

/-- `l.burn` (a). -/
theorem isRecurrent_iff_burn (hH : H.IsEulerian) (s : V) (σ : (H.deleteOut s).Sandpile) :
    (H.deleteOut s).IsRecurrent σ ↔ (H.deleteOut s).StabilizesTo (σ + (H.deleteOut s).burnVec) σ := by
  have hs := isGlobalSink_deleteOut H hH.1 s
  have hβ := burnVec_deleteOut_nonneg H hH s
  constructor
  · intro hrec
    obtain ⟨τ, l, hl, hst, heq⟩ :=
      (H.deleteOut s).exists_stabilizesTo_of_finite hs (σ + (H.deleteOut s).burnVec)
    subst heq
    have hall : ∀ w : (H.deleteOut s).NonSink, w ∈ l := fun w => by
      by_contra hw
      exact (H.deleteOut s).not_hasForbidden_of_isRecurrent hrec
        ((H.deleteOut s).hasForbidden_of_not_mem hrec.1 l hl hst w hw)
    exact ⟨l, hl, hrec.1, (H.deleteOut s).toppleList_burnVec_eq_of_mem hrec.1 l hl hall⟩
  · rintro ⟨l, hl, hσ, heq⟩
    have hall : ∀ v : (H.deleteOut s).NonSink, v ∈ l := fun v =>
      (H.deleteOut s).mem_of_toppleList_burnVec_eq hs hσ l hl heq v
    have hnn : 0 ≤ σ := by
      refine Pi.le_def.2 fun v => ?_
      have h0 := (H.deleteOut s).toppleList_nonneg_of_mem (σ + (H.deleteOut s).burnVec) l hl v (hall v)
      rw [heq] at h0
      rw [Pi.zero_apply]
      exact h0
    have hroute : ∀ w : (H.deleteOut s).NonSink, ∃ v : (H.deleteOut s).NonSink,
        (H.deleteOut s).burnVec v ≠ 0 ∧ (H.deleteOut s).Reaches v.1 w.1 := by
      intro w
      have hws : w.1 ≠ s := fun h => w.2 (by rw [h]; exact hs.1)
      obtain ⟨v, hv, hr⟩ := exists_adj_reaches_deleteOut H hws (hH.1 s w.1)
      have hvN : (H.deleteOut s).deg v ≠ 0 := by
        intro h0
        have he : w.1 = v := (H.deleteOut s).eq_of_reaches_of_isSink h0 hr
        exact w.2 (by rw [he]; exact h0)
      refine ⟨⟨v, hvN⟩, ?_, hr⟩
      rw [burnVec_deleteOut_apply H hH s ⟨v, hvN⟩]
      exact_mod_cast hv
    exact (H.deleteOut s).isRecurrent_of_route hs hnn hβ ⟨l, hl, hσ, heq⟩ hroute

/-- `l.burn` (b). -/
theorem count_eq_one_of_burn (hH : H.IsEulerian) (s : V) {σ : (H.deleteOut s).Sandpile}
    (hσ : (H.deleteOut s).IsRecurrent σ) (l : List (H.deleteOut s).NonSink)
    (hl : (H.deleteOut s).IsLegal (σ + (H.deleteOut s).burnVec) l)
    (hst : (H.deleteOut s).IsStable ((H.deleteOut s).toppleList (σ + (H.deleteOut s).burnVec) l))
    (v : (H.deleteOut s).NonSink) : l.count v = 1 := by
  have hs := isGlobalSink_deleteOut H hH.1 s
  have hnd : l.Nodup := (H.deleteOut s).nodup_of_isLegal_burnVec hσ.1 l hl
  have hle : l.count v ≤ 1 := List.nodup_iff_count_le_one.1 hnd v
  have hst2 := (isRecurrent_iff_burn H hH s σ).1 hσ
  have h1 : (H.deleteOut s).StabilizesTo (σ + (H.deleteOut s).burnVec)
      ((H.deleteOut s).toppleList (σ + (H.deleteOut s).burnVec) l) :=
    ⟨l, hl, hst, rfl⟩
  have heq := (H.deleteOut s).stabilizesTo_unique h1 hst2
  have hmem : v ∈ l := (H.deleteOut s).mem_of_toppleList_burnVec_eq hs hσ.1 l hl heq v
  have hpos : 0 < l.count v := List.count_pos_iff.2 hmem
  omega

/-- `l.defi` (`chapter-sandpile.tex` at 65beea4, statement lines 1188-1192, proof lines 1194-1204): the forward
direction is the first step of the proof of `l.burn` (lines 1105-1117, `not_hasForbidden_of_isRecurrent`); conversely the
vertices that never topple induce a forbidden subconfiguration (lines 1135-1139, `hasForbidden_of_not_mem`), so every
vertex topples and `(σ + β)° = σ` (lines 1142-1143, `toppleList_burnVec_eq_of_mem`), and `l.burn`(a) gives recurrence. -/
theorem isRecurrent_iff_not_hasForbidden (hH : H.IsEulerian) (s : V) {σ : (H.deleteOut s).Sandpile}
    (hσ : (H.deleteOut s).IsStable σ) :
    (H.deleteOut s).IsRecurrent σ ↔ ¬ (H.deleteOut s).HasForbidden σ := by
  have hs := isGlobalSink_deleteOut H hH.1 s
  constructor
  · intro hrec
    exact (H.deleteOut s).not_hasForbidden_of_isRecurrent hrec
  · intro hnf
    obtain ⟨τ, l, hl, hst, heq⟩ :=
      (H.deleteOut s).exists_stabilizesTo_of_finite hs (σ + (H.deleteOut s).burnVec)
    subst heq
    have hall : ∀ w : (H.deleteOut s).NonSink, w ∈ l := fun w => by
      by_contra hw
      exact hnf ((H.deleteOut s).hasForbidden_of_not_mem hσ l hl hst w hw)
    exact (isRecurrent_iff_burn H hH s σ).2
      ⟨l, hl, hσ, (H.deleteOut s).toppleList_burnVec_eq_of_mem hσ l hl hall⟩

end LaplacianGrowth.Digraph
