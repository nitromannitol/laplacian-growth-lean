import LaplacianGrowth.Sandpile.Termination

/-!
# Stabilization on a digraph with a global sink

Library form of `l.finite-sandpile-stabilizes` and `c.signed-sandpile-stabilizes` (`chapter-sandpile.tex`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Same route as printed (E-003, reworked): `chapter-sandpile.tex` (pin `65beea4`) lines 249-269. The book sorts the distances
of the positive grains, padded with zeros, into an `N`-tuple `ℓ⃗` and uses the lexicographic order. Here the sorted
`N`-tuple is encoded as a multiset compared by the counts of entries `≤ k` (`paddedDist`, `CntLT`); this is the same
lexicographic order on sorted tuples, not a different argument.
The key step: by well-founded induction on the padded multiset of grain distances, a sandpile, possibly with negative
entries, that is nonpositive outside a finset, with positive mass at most `N`, stabilizes. -/
theorem stabilizes_of_paddedDist {s : V} (hs : G.IsGlobalSink s) (N : ℕ)
    (ms : {m : Multiset ℕ // Multiset.card m = N}) :
    ∀ (η : G.Sandpile) (F : Finset G.NonSink), (∀ x, x ∉ F → η x ≤ 0) → G.massOn η F ≤ N →
      G.paddedDist s N η F = ms.1 → G.Stabilizes η := by
  induction ms using (wellFounded_cntLT N).induction
  rename_i ms ih
  intro η F hF hN hms
  by_cases hst : G.IsStable η
  · exact ⟨[], isLegal_nil G η, by rwa [toppleList_nil]⟩
  obtain ⟨v, hv⟩ : ∃ v, G.IsUnstable η v := by
    unfold IsStable at hst
    push Not at hst
    exact hst
  have hvF : v ∈ F := by
    by_contra h
    have h0 : η v ≤ 0 := hF v h
    have hv' : (G.deg v.1 : ℤ) ≤ η v := hv
    have hd : G.deg v.1 ≠ 0 := v.2
    omega
  obtain ⟨F', hF'def⟩ : ∃ F' : Finset G.NonSink,
      F' = F ∪ (Finset.univ.image (G.head v.1)).subtype (fun x => G.deg x ≠ 0) := ⟨_, rfl⟩
  have hFF' : F ⊆ F' := by
    rw [hF'def]
    exact Finset.subset_union_left
  have hvF' : v ∈ F' := hFF' hvF
  have hadj0 : ∀ x : G.NonSink, x ∉ F' → G.adj v.1 x.1 = 0 := by
    intro x hx
    unfold Digraph.adj
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hi
    apply hx
    rw [hF'def]
    exact Finset.mem_union_right _ (Finset.mem_subtype.2 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩))
  have hzero' : ∀ x, x ∉ F' → G.topple η v x ≤ 0 := by
    intro x hx
    have hxF : x ∉ F := fun h => hx (hFF' h)
    have hxv : x ≠ v := fun h => hx (by rw [h]; exact hvF')
    simp [topple_apply, hF x hxF, hadj0 x hx, hxv]
  have hmassF' : G.massOn η F' = G.massOn η F := by
    unfold massOn
    exact (Finset.sum_subset hFF' fun x _ hxF => by simp [Int.toNat_eq_zero.2 (hF x hxF)]).symm
  have hmF' : G.massOn η F' ≤ N := by
    rw [hmassF']
    exact hN
  have hpd : G.paddedDist s N η F' = ms.1 :=
    (G.paddedDist_eq_of_subset s N η F F' hFF' fun x _ hxF => hF x hxF).trans hms
  have hmass' : G.massOn (G.topple η v) F' ≤ N :=
    le_trans (G.massOn_topple_le η v hv F' hvF') hmF'
  have hlt : CntLT (G.paddedDist s N (G.topple η v) F') ms.1 := by
    have h := G.cntLT_paddedDist_topple hs N η v hv F' hvF' hmF'
    rw [hpd] at h
    exact h
  obtain ⟨l, hl, hst'⟩ := ih ⟨G.paddedDist s N (G.topple η v) F', G.card_paddedDist s N (G.topple η v) F' hmass'⟩
    hlt (G.topple η v) F' hzero' hmass' rfl
  exact ⟨v :: l, (isLegal_cons G η v l).2 ⟨hv, hl⟩, by rw [toppleList_cons]; exact hst'⟩

/-- The book's proof of `l.finite-sandpile-stabilizes` (pin `65beea4` lines 233-271), in its general form: a sandpile, possibly with
negative entries, with finite positive mass (finitely many positive heights) stabilizes. -/
theorem stabilizes_of_finite_posMass {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile)
    (hfin : {x | 0 < σ x}.Finite) : G.Stabilizes σ := by
  have hF : ∀ x, x ∉ hfin.toFinset → σ x ≤ 0 := by
    intro x hx
    by_contra h
    exact hx (hfin.mem_toFinset.2 (not_le.1 h))
  exact G.stabilizes_of_paddedDist hs (G.massOn σ hfin.toFinset)
    ⟨G.paddedDist s (G.massOn σ hfin.toFinset) σ hfin.toFinset, G.card_paddedDist s _ σ hfin.toFinset le_rfl⟩
    σ hfin.toFinset hF le_rfl rfl

/-- A nonnegative sandpile with finite support on a digraph with a global sink stabilizes. -/
theorem stabilizes_of_nonneg_of_finite {s : V} (hs : G.IsGlobalSink s)
    (σ : G.Sandpile) (_hσ : 0 ≤ σ) (hfin : (Function.support σ).Finite) : G.Stabilizes σ :=
  G.stabilizes_of_finite_posMass hs σ (hfin.subset fun x (hx : 0 < σ x) => Function.mem_support.2 hx.ne')

/-- `c.signed-sandpile-stabilizes` (`chapter-sandpile.tex` at 65beea4, statement lines 276-279, proof lines 281-285): on a
finite digraph every sandpile has finite positive mass (line 282, `Set.toFinite`), and the proof of
`l.finite-sandpile-stabilizes` in its general form (lines 235-238, sandpiles possibly with negative entries and finite
positive mass; `stabilizes_of_finite_posMass`) shows that it stabilizes (lines 282-284). -/
theorem stabilizes_of_finite [Finite V] {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile) : G.Stabilizes σ :=
  G.stabilizes_of_finite_posMass hs σ (Set.toFinite _)

end LaplacianGrowth.Digraph
