import LaplacianGrowth.Sandpile.StabilizesTo

/-!
# Every class contains a nonnegative stable sandpile (`l.grain`)

Book `chapter-sandpile.tex` at pin `65beea4`, statement lines 739-744, proof lines 746-761. Both stabilizations are
obtained from `l.finite-sandpile-stabilizes` (`Digraph.stabilizes_of_nonneg_of_finite`), as the proof cites it: `δ` and
`β` are nonnegative sandpiles with finitely many grains.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `l.grain` (`chapter-sandpile.tex` at `65beea4`, lines 739-761): on a finite digraph with a global sink, every class
of `ℤ^{n-1}/ℤ^{n-1}Δ'` contains a nonnegative stable sandpile. Lines 747-749: `δ = deg` and its stabilization `δ°`, by
`l.finite-sandpile-stabilizes` (`stabilizes_of_nonneg_of_finite`); lines 749-751: `δ - δ°` is positive and equivalent to
the zero sandpile; lines 751-757: `β = α + (-m)(δ - δ°)` is nonnegative and equivalent to `α` (here `m` is the book's
`-m`); lines 757-759: `β°`, again by `l.finite-sandpile-stabilizes` since `β ≥ 0`, is stable, in the class of `α`, and
nonnegative since legal topplings preserve nonnegativity. -/
theorem exists_nonneg_stable_mk_eq [Fintype V] {s : V} (hs : G.IsGlobalSink s) (α : G.NonSink → ℤ) :
    ∃ β : G.Sandpile, 0 ≤ β ∧ G.IsStable β ∧
      (QuotientAddGroup.mk α : G.SandpileGroup) = QuotientAddGroup.mk β := by
  -- Lines 747-749: `δ = deg` and its stabilization `τ = δ°` by `l.finite-sandpile-stabilizes`.
  obtain ⟨δ, hδdef⟩ : ∃ δ : G.Sandpile, δ = fun v : G.NonSink => (G.deg v : ℤ) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := fun v => by rw [hδdef]; exact Nat.cast_nonneg _
  obtain ⟨τ, hτ⟩ := (G.stabilizes_iff_exists_stabilizesTo δ).1
    (G.stabilizes_of_nonneg_of_finite hs δ hδ0 (Set.toFinite _))
  -- Lines 749-751: `ε = δ - δ°` is at least `1` and has class `0`.
  have hτs : G.IsStable τ := by
    obtain ⟨_, _, h, _⟩ := hτ
    exact h
  have hmkτ : (QuotientAddGroup.mk τ : G.SandpileGroup) = QuotientAddGroup.mk δ :=
    G.mk_eq_of_stabilizesTo hτ
  obtain ⟨ε, hεdef⟩ : ∃ ε : G.Sandpile, ε = δ - τ := ⟨_, rfl⟩
  have hε1 : ∀ v : G.NonSink, (1 : ℤ) ≤ ε v := by
    intro v
    have h1 := hτs v
    have h2 : ε v = (G.deg v : ℤ) - τ v := by
      rw [hεdef, hδdef]
      rfl
    omega
  have hεmk : (QuotientAddGroup.mk ε : G.SandpileGroup) = 0 := by
    rw [hεdef, QuotientAddGroup.mk_sub, hmkτ, sub_self]
  -- Lines 751-757: `m` (the book's `-m`) and `β = α + m ε`, nonnegative and equivalent to `α`.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ v : G.NonSink, -α v ≤ (m : ℤ) := by
    refine ⟨Finset.univ.sup (fun v : G.NonSink => (-α v).toNat), fun v => ?_⟩
    have h1 : (-α v).toNat ≤ Finset.univ.sup (fun v : G.NonSink => (-α v).toNat) :=
      Finset.le_sup (f := fun v : G.NonSink => (-α v).toNat) (Finset.mem_univ v)
    exact le_trans (Int.self_le_toNat _) (by exact_mod_cast h1)
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : G.Sandpile, β₀ = α + m • ε := ⟨_, rfl⟩
  have h0 : 0 ≤ β₀ := by
    rw [Pi.le_def]
    intro v
    rw [hβ₀, Pi.zero_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    nlinarith [hm v, hε1 v, (Nat.cast_nonneg m : (0 : ℤ) ≤ m)]
  have hmk₀ : (QuotientAddGroup.mk β₀ : G.SandpileGroup) = QuotientAddGroup.mk α := by
    rw [hβ₀, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, hεmk, nsmul_zero, add_zero]
  -- Lines 757-759: `β°` exists by `l.finite-sandpile-stabilizes` since `β ≥ 0`; it is stable, in the class of `α`,
  -- and nonnegative since legal topplings preserve nonnegativity.
  obtain ⟨β, hβ⟩ := (G.stabilizes_iff_exists_stabilizesTo β₀).1
    (G.stabilizes_of_nonneg_of_finite hs β₀ h0 (Set.toFinite _))
  refine ⟨β, ?_, ?_, ?_⟩
  · obtain ⟨l, hl, _, rfl⟩ := hβ
    exact G.toppleList_nonneg _ l h0 hl
  · obtain ⟨_, _, h, _⟩ := hβ
    exact h
  · rw [G.mk_eq_of_stabilizesTo hβ, hmk₀]

end LaplacianGrowth.Digraph
