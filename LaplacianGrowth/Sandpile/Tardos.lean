import LaplacianGrowth.Sandpile.GradientBound
import LaplacianGrowth.Sandpile.NoSinkStable

/-!
# The Tardos bound (`l.lemma:tardos-bound`)
-/

open LaplacianGrowth

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

theorem length_le_tardos (hc : H.Connected) (h2 : 2 ≤ Fintype.card V) (σ : H.toDigraph.Sandpile) (hσ : 0 ≤ σ)
    (l : List H.toDigraph.NonSink) (hl : H.toDigraph.IsLegal σ l)
    (hst : H.toDigraph.IsStable (H.toDigraph.toppleList σ l)) :
    (l.length : ℤ) ≤ (∑ v, σ v) * H.diam * Fintype.card V := by
  have hdeg : ∀ x : V, H.toDigraph.deg x ≠ 0 := fun x => H.toDigraph_deg_ne_zero hc h2 x
  have hσ' : ∀ y, (0 : ℤ) ≤ σ y := Pi.le_def.1 hσ
  have hN : 0 ≤ ∑ y, σ y := Finset.sum_nonneg fun y _ => hσ' y
  haveI : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have hfin : H.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.1 hc
  -- Step 1: some non-sink `z` does not occur in `l`, so its odometer value is `0`
  obtain ⟨z, -, -, hzl, -⟩ := H.exists_adj_not_mem_of_isStable hc h2 σ hσ l hl hst
  -- Step 2: along a walk `a → b`, the odometer changes by at most `N` per edge
  have hwalk : ∀ {a b : V} (p : H.Walk a b),
      (l.count (⟨a, hdeg a⟩ : H.toDigraph.NonSink) : ℤ) - l.count (⟨b, hdeg b⟩ : H.toDigraph.NonSink)
        ≤ (p.length : ℤ) * ∑ y, σ y := by
    intro a b p
    induction p with
    | nil => simp
    | @cons a c b h p ih =>
      have h1 := H.count_sub_count_le hc h2 σ hσ l hl hst ⟨a, hdeg a⟩ ⟨c, hdeg c⟩ h
      rw [SimpleGraph.Walk.length_cons]
      push_cast
      linarith
  -- Step 3: `z` has odometer value `0`, so each `x` has odometer value at most `dist x z * N ≤ diam * N`
  have hzero : (l.count (⟨z.1, hdeg z.1⟩ : H.toDigraph.NonSink) : ℤ) = 0 := by
    show (l.count z : ℤ) = 0
    exact_mod_cast List.count_eq_zero.2 hzl
  have hbound : ∀ x : V, (l.count (⟨x, hdeg x⟩ : H.toDigraph.NonSink) : ℤ) ≤ (H.diam : ℤ) * ∑ y, σ y := by
    intro x
    obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x z.1
    have h1 := hwalk p
    rw [hp, hzero, sub_zero] at h1
    have hd : H.dist x z.1 ≤ H.diam := SimpleGraph.dist_le_diam hfin
    have hd' : (H.dist x z.1 : ℤ) ≤ (H.diam : ℤ) := by exact_mod_cast hd
    have hle := mul_le_mul_of_nonneg_right hd' hN
    linarith
  -- Step 4: the grains in `l` add up to its length, and there are `|V|` non-sinks
  have hsumN : ∀ m : List H.toDigraph.NonSink, ∑ y : H.toDigraph.NonSink, m.count y = m.length := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      simp only [List.count_cons, beq_iff_eq, Finset.sum_add_distrib, ih, List.length_cons, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
  have hcard : Fintype.card H.toDigraph.NonSink = Fintype.card V :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv hdeg)
  calc (l.length : ℤ) = ∑ y : H.toDigraph.NonSink, (l.count y : ℤ) := by exact_mod_cast (hsumN l).symm
    _ ≤ ∑ y : H.toDigraph.NonSink, (H.diam : ℤ) * ∑ x, σ x := Finset.sum_le_sum fun y _ => hbound y.1
    _ = (∑ v, σ v) * H.diam * Fintype.card V := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
        ring

end SimpleGraph
