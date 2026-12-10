import LaplacianGrowth.Sandpile.Accessible
import LaplacianGrowth.Sandpile.Grain

/-!
# Every class contains a recurrent sandpile (`l.rec0`)
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A sandpile at least the maximal out-degree everywhere is accessible. -/
theorem accessible_of_deg_le [Fintype V] {s : V} (hs : G.IsGlobalSink s) (β : G.Sandpile)
    (hβ : ∀ v w : G.NonSink, (G.deg w : ℤ) ≤ β v) : G.Accessible β := by
  intro ρ
  -- `ρ →* ρ'` with `ρ'` stable, and `ρ' ≤ β` since `ρ' v < deg v ≤ β v`
  obtain ⟨ρ', hρ⟩ := G.exists_stabilizesTo_of_finite hs ρ
  obtain ⟨l, hl, hst, heq⟩ := hρ
  have h1 := reflTransGen_toppleList G ρ l hl
  rw [heq] at h1
  have hnn : (0 : G.Sandpile) ≤ β - ρ' := by
    refine Pi.le_def.2 fun v => ?_
    have hv : ρ' v < (G.deg v : ℤ) := hst v
    have hb : (G.deg v : ℤ) ≤ β v := hβ v v
    rw [Pi.zero_apply, Pi.sub_apply]
    linarith
  -- `ρ' →* ρ' + (β - ρ') = β`
  have h2 := reflTransGen_add G ρ' (β - ρ') hnn
  have hsum : ρ' + (β - ρ') = β := by abel
  rw [hsum] at h2
  exact h1.trans h2

/-- On a finite digraph with a global sink, every class of `ℤ^{n-1}/ℤ^{n-1}Δ'` contains a recurrent sandpile. -/
theorem exists_isRecurrent_mk_eq [Fintype V] {s : V} (hs : G.IsGlobalSink s) (α : G.NonSink → ℤ) :
    ∃ σ : G.Sandpile, G.IsRecurrent σ ∧ (QuotientAddGroup.mk α : G.SandpileGroup) = QuotientAddGroup.mk σ := by
  -- `ε = δ - δ°` with `δ = deg`: `ε ≥ 1` everywhere and `mk ε = 0` (as in `exists_nonneg_stable_mk_eq`)
  obtain ⟨δ, hδdef⟩ : ∃ δ : G.Sandpile, δ = fun v : G.NonSink => (G.deg v : ℤ) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ := G.exists_stabilizesTo_of_finite hs δ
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
  -- `D` bounds every out-degree; `m` makes `m • ε + α ≥ D` everywhere
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ w : G.NonSink, G.deg w ≤ D :=
    ⟨Finset.univ.sup (fun w : G.NonSink => G.deg w),
      fun w => Finset.le_sup (f := fun w : G.NonSink => G.deg w) (Finset.mem_univ w)⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ v : G.NonSink, (D : ℤ) - α v ≤ (m : ℤ) := by
    refine ⟨Finset.univ.sup (fun v : G.NonSink => ((D : ℤ) - α v).toNat), fun v => ?_⟩
    have h1 : ((D : ℤ) - α v).toNat ≤ Finset.univ.sup (fun v : G.NonSink => ((D : ℤ) - α v).toNat) :=
      Finset.le_sup (f := fun v : G.NonSink => ((D : ℤ) - α v).toNat) (Finset.mem_univ v)
    exact le_trans (Int.self_le_toNat _) (by exact_mod_cast h1)
  obtain ⟨β, hβdef⟩ : ∃ β : G.Sandpile, β = α + m • ε := ⟨_, rfl⟩
  have hβv : ∀ v : G.NonSink, (D : ℤ) ≤ β v := by
    intro v
    have h1 := hm v
    have h2 := hε1 v
    have h3 : (0 : ℤ) ≤ m := Nat.cast_nonneg m
    rw [hβdef, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    nlinarith [h1, h2, h3]
  have hβ : ∀ v w : G.NonSink, (G.deg w : ℤ) ≤ β v := by
    intro v w
    have h1 : (G.deg w : ℤ) ≤ D := by exact_mod_cast hD w
    linarith [hβv v]
  have hmkβ : (QuotientAddGroup.mk β : G.SandpileGroup) = QuotientAddGroup.mk α := by
    rw [hβdef, QuotientAddGroup.mk_add, QuotientAddGroup.mk_nsmul, hεmk, nsmul_zero, add_zero]
  -- `β` is accessible, so it stabilizes to a recurrent sandpile in the same class
  have hacc : G.Accessible β := accessible_of_deg_le G hs β hβ
  obtain ⟨σ, hσ⟩ := G.exists_stabilizesTo_of_finite hs β
  have hmkσ : (QuotientAddGroup.mk σ : G.SandpileGroup) = QuotientAddGroup.mk β :=
    G.mk_eq_of_stabilizesTo hσ
  obtain ⟨l, hl, hst, heq⟩ := hσ
  have hσacc : G.Accessible σ := by
    have h1 := reflTransGen_toppleList G β l hl
    rw [heq] at h1
    exact accessible_of_reflTransGen G hacc h1
  refine ⟨σ, ⟨hst, hσacc⟩, ?_⟩
  rw [hmkσ, hmkβ]

end LaplacianGrowth.Digraph
