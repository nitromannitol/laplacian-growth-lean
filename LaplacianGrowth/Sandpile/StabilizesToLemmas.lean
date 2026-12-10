import LaplacianGrowth.Sandpile.Accessible

/-!
# Lemmas on `(σ + β)° = σ`

For `l.route-grains` (`chapter-sandpile.tex`, line 996).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Iterating `(σ + β)° = σ` gives `(σ + kβ)° = σ`. -/
theorem stabilizesTo_add_nsmul {σ β : G.Sandpile} (hβ : 0 ≤ β) (h : G.StabilizesTo (σ + β) σ) (k : ℕ) :
    G.StabilizesTo (σ + k • β) σ := by
  induction k with
  | zero =>
    obtain ⟨_, _, hst, _⟩ := h
    simp only [zero_smul, add_zero]
    exact ⟨[], isLegal_nil G _, hst, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl, _, heq⟩ := h
    obtain ⟨l', hl', hst', heq'⟩ := ih
    have hk : σ + (k + 1) • β = (σ + β) + k • β := by
      rw [succ_nsmul]; abel
    have hpos : 0 ≤ k • β := nsmul_nonneg hβ k
    have hl1 : G.IsLegal (σ + (k + 1) • β) l := by
      rw [hk]; exact isLegal_add_of_nonneg G _ _ hpos l hl
    have heq1 : G.toppleList (σ + (k + 1) • β) l = σ + k • β := by
      rw [hk, toppleList_add, heq]
    refine ⟨l ++ l', ?_, hst', ?_⟩
    · rw [isLegal_append]
      exact ⟨hl1, by rw [heq1]; exact hl'⟩
    · rw [toppleList_append, heq1, heq']

/-- Legal topplings do not change the stabilization (on a finite digraph with a global sink). -/
theorem stabilizesTo_toppleList [Finite V] {s : V} (hs : G.IsGlobalSink s) {η τ : G.Sandpile}
    (h : G.StabilizesTo η τ) (l : List G.NonSink) (hl : G.IsLegal η l) : G.StabilizesTo (G.toppleList η l) τ := by
  obtain ⟨τ', hτ'⟩ := G.exists_stabilizesTo_of_finite hs (G.toppleList η l)
  have hcomb : G.StabilizesTo η τ' := by
    obtain ⟨l', hl', hst', heq'⟩ := hτ'
    refine ⟨l ++ l', ?_, hst', ?_⟩
    · rw [isLegal_append]
      exact ⟨hl, hl'⟩
    · rw [toppleList_append, heq']
  rw [← G.stabilizesTo_unique hcomb h]
  exact hτ'

/-- If `β ≥ 1` at every non-sink vertex and `(σ + β)° = σ`, then `σ` is recurrent. -/
theorem isRecurrent_of_one_le [Fintype G.NonSink] {σ β : G.Sandpile} (hβ : ∀ v, 1 ≤ β v)
    (h : G.StabilizesTo (σ + β) σ) : G.IsRecurrent σ := by
  have hst : G.IsStable σ := by
    obtain ⟨_, _, hs, _⟩ := h
    exact hs
  have hβ0 : (0 : G.Sandpile) ≤ β := Pi.le_def.2 fun v => by
    have := hβ v
    show (0 : ℤ) ≤ β v
    omega
  refine ⟨hst, ?_⟩
  intro ξ
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ, ∀ v : G.NonSink, (ξ v - σ v).toNat ≤ ℓ :=
    ⟨Finset.univ.sup (fun v : G.NonSink => (ξ v - σ v).toNat), fun v => Finset.le_sup (f := fun v : G.NonSink => (ξ v - σ v).toNat) (Finset.mem_univ v)⟩
  have hξle : ξ ≤ σ + ℓ • β := by
    refine Pi.le_def.2 fun v => ?_
    have h1 : ξ v - σ v ≤ (ℓ : ℤ) := by
      have h2 : ((ξ v - σ v).toNat : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ v
      linarith [Int.self_le_toNat (ξ v - σ v)]
    have h3 : (ℓ : ℤ) ≤ (ℓ : ℤ) * β v := le_mul_of_one_le_right (Nat.cast_nonneg ℓ) (hβ v)
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    linarith
  obtain ⟨l, hl, _, heq⟩ := G.stabilizesTo_add_nsmul hβ0 h ℓ
  have hσℓ : Relation.ReflTransGen G.AddOrTopple (σ + ℓ • β) σ := by
    have h3 := G.reflTransGen_toppleList (σ + ℓ • β) l hl
    rw [heq] at h3
    exact h3
  have hξℓ : Relation.ReflTransGen G.AddOrTopple ξ (σ + ℓ • β) := by
    have h4 := G.reflTransGen_add ξ (σ + ℓ • β - ξ) (sub_nonneg.2 hξle)
    have e : ξ + (σ + ℓ • β - ξ) = σ + ℓ • β := by abel
    rw [e] at h4
    exact h4
  exact hξℓ.trans hσℓ

end LaplacianGrowth.Digraph
