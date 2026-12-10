import LaplacianGrowth.Sandpile.RecurrentExists
import LaplacianGrowth.Sandpile.RecurrentUnique

/-!
# The inverse of a recurrent sandpile (`x.recurrentsandpile`)

`chapter-sandpile.tex`, exercise `x.recurrentsandpile`; its solution is `chapter-solutions.tex`, lines 4075-4095.
If `ξ(v) ≥ 3 deg(v) - 3` at every non-sink vertex and `σ` is recurrent, then `(ξ - ξ° - σ)°` is recurrent, lies in the
class of `-σ`, and `(σ + (ξ - ξ° - σ)°)°` is the recurrent sandpile of class `0`.
-/

open LaplacianGrowth

namespace LaplacianGrowth.ExercisesRecurrent

open Digraph

variable {V : Type*}

/-- Solution lines 4076-4082: for every non-sink vertex `v`, since `ξ°` and `σ` are stable,
`ξ(v) - ξ°(v) - σ(v) ≥ (3 deg(v) - 3) - 2 (deg(v) - 1) = deg(v) - 1`. -/
theorem deg_sub_one_le_sub_sub (G : Digraph V) {ξ ξ' σ : G.Sandpile}
    (hξ : ∀ v : G.NonSink, 3 * (G.deg v.1 : ℤ) - 3 ≤ ξ v) (hξ' : G.IsStable ξ') (hσ : G.IsStable σ)
    (v : G.NonSink) : (G.deg v.1 : ℤ) - 1 ≤ (ξ - ξ' - σ) v := by
  have h1 := hξ v
  have h2 : ξ' v < (G.deg v.1 : ℤ) := hξ' v
  have h3 : σ v < (G.deg v.1 : ℤ) := hσ v
  show (G.deg v.1 : ℤ) - 1 ≤ ξ v - ξ' v - σ v
  omega

/-- Solution lines 4083-4088: a sandpile `β` with at least `deg(v) - 1` grains at each non-sink vertex `v` is
accessible. If `α` is an arbitrary sandpile, then `α` stabilizes (`c.signed-sandpile-stabilizes`), and `α°` has at most
`deg(v) - 1` grains at each non-sink vertex `v`, so adding grains to `α°` gives `β`. -/
theorem accessible_of_deg_sub_one_le [DecidableEq V] [Fintype V] (G : Digraph V) {s : V} (hs : G.IsGlobalSink s)
    (β : G.Sandpile) (hβ : ∀ v : G.NonSink, (G.deg v.1 : ℤ) - 1 ≤ β v) : G.Accessible β := by
  intro α
  obtain ⟨α', l, hl, hst, heq⟩ := G.exists_stabilizesTo_of_finite hs α
  have h1 := G.reflTransGen_toppleList α l hl
  rw [heq] at h1
  have hnn : (0 : G.Sandpile) ≤ β - α' := by
    refine Pi.le_def.2 fun v => ?_
    have hv : α' v < (G.deg v.1 : ℤ) := hst v
    have hb := hβ v
    show (0 : ℤ) ≤ β v - α' v
    omega
  have h2 := G.reflTransGen_add α' (β - α') hnn
  have hsum : α' + (β - α') = β := by abel
  rw [hsum] at h2
  exact h1.trans h2

/-- Solution line 4088 ("Therefore `(ξ - ξ° - σ)°` is recurrent"): the stabilization of an accessible sandpile is
recurrent. FILL (the solution gives no reason): it is stable, and it is obtained from an accessible sandpile by legal
topplings, so it is accessible. -/
theorem isRecurrent_of_accessible_of_stabilizesTo [DecidableEq V] (G : Digraph V) {β τ : G.Sandpile}
    (hβ : G.Accessible β) (h : G.StabilizesTo β τ) : G.IsRecurrent τ := by
  obtain ⟨l, hl, hst, heq⟩ := h
  have h1 := G.reflTransGen_toppleList β l hl
  rw [heq] at h1
  exact ⟨hst, G.accessible_of_reflTransGen hβ h1⟩

/-- Solution lines 4090-4092: the difference `ξ - ξ°` belongs to the integer row-span of the reduced Laplacian, so
`(ξ - ξ° - σ)°` lies in the class of `-σ`. -/
theorem mk_eq_neg_of_stabilizesTo_sub_sub [DecidableEq V] (G : Digraph V) [Fintype G.NonSink]
    {ξ ξ' σ τ : G.Sandpile} (hξ : G.StabilizesTo ξ ξ') (hτ : G.StabilizesTo (ξ - ξ' - σ) τ) :
    (QuotientAddGroup.mk τ : G.SandpileGroup) = -QuotientAddGroup.mk σ := by
  rw [G.mk_eq_of_stabilizesTo hτ, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, G.mk_eq_of_stabilizesTo hξ,
    sub_self, zero_sub]

/-- Solution lines 4092-4094: each class contains exactly one recurrent sandpile (`l.rec0`, `l.rec1`), which proves
the formula. FILL (the solution stops at "which proves the formula"): if `σ`, `τ` are recurrent and `τ` lies in the
class of `-σ`, then `(σ + τ)°` is recurrent (`l.lemma:basic-rec-sandpile-equivalence`; `τ ≥ 0` as it is accessible) and
lies in the class `0`, hence it is the recurrent sandpile `I` of class `0` by `l.rec1`. Of the two cited lemmas only
`l.rec1` (at most one recurrent sandpile in a class) is applied here: `l.rec0` (at least one) is what provides `I`, and
`I` is given. -/
theorem stabilizesTo_add_of_mk_eq_neg [DecidableEq V] [Fintype V] (G : Digraph V) {s : V} (hs : G.IsGlobalSink s)
    {σ τ I : G.Sandpile} (hσ : G.IsRecurrent σ) (hτ : G.IsRecurrent τ)
    (hmk : (QuotientAddGroup.mk τ : G.SandpileGroup) = -QuotientAddGroup.mk σ) (hI : G.IsRecurrent I)
    (hI0 : (QuotientAddGroup.mk I : G.SandpileGroup) = 0) : G.StabilizesTo (σ + τ) I := by
  obtain ⟨ρ, hρ⟩ := G.exists_stabilizesTo_of_finite hs (σ + τ)
  have hρrec : G.IsRecurrent ρ := G.isRecurrent_of_stabilizesTo_add hσ (G.nonneg_of_accessible hτ.2) hρ
  have hρmk : (QuotientAddGroup.mk ρ : G.SandpileGroup) = QuotientAddGroup.mk I := by
    rw [G.mk_eq_of_stabilizesTo hρ, QuotientAddGroup.mk_add, hmk, add_neg_cancel, hI0]
  rwa [G.eq_of_isRecurrent_of_mk_eq hρrec hI hρmk] at hρ

/-- `x.recurrentsandpile` (solution lines 4075-4095): if `ξ(v) ≥ 3 deg(v) - 3` at every non-sink vertex, `σ` is
recurrent and `I` is the recurrent sandpile of class `0`, then `τ = (ξ - ξ° - σ)°` is recurrent and `(σ + τ)° = I`. -/
theorem isRecurrent_and_stabilizesTo_add [DecidableEq V] [Fintype V] (G : Digraph V) {s : V}
    (hs : G.IsGlobalSink s) {I σ ξ ξ' τ : G.Sandpile} (hI : G.IsRecurrent I)
    (hI0 : (QuotientAddGroup.mk I : G.SandpileGroup) = 0) (hσ : G.IsRecurrent σ)
    (hξ : ∀ v : G.NonSink, 3 * (G.deg v.1 : ℤ) - 3 ≤ ξ v) (hξ' : G.StabilizesTo ξ ξ')
    (hτ : G.StabilizesTo (ξ - ξ' - σ) τ) : G.IsRecurrent τ ∧ G.StabilizesTo (σ + τ) I := by
  have hstab : G.IsStable ξ' := by
    obtain ⟨_, _, h, _⟩ := hξ'
    exact h
  have hτrec : G.IsRecurrent τ :=
    isRecurrent_of_accessible_of_stabilizesTo G
      (accessible_of_deg_sub_one_le G hs _ (deg_sub_one_le_sub_sub G hξ hstab hσ.1)) hτ
  exact ⟨hτrec, stabilizesTo_add_of_mk_eq_neg G hs hσ hτrec (mk_eq_neg_of_stabilizesTo_sub_sub G hξ' hτ) hI hI0⟩

end LaplacianGrowth.ExercisesRecurrent
