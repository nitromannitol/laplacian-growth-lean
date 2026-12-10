import LaplacianGrowth.Rotor.ActionEquivalence
import LaplacianGrowth.Rotor.ActionTransitive
import LaplacianGrowth.Rotor.ActionFree
import LaplacianGrowth.Rotor.Acyclic
import LaplacianGrowth.Sandpile.RecurrentExists
import LaplacianGrowth.Sandpile.GroupOrder
import LaplacianGrowth.Sandpile.DetPos

/-!
# The sandpile group acts on the acyclic configurations: counting them (proof of `p.mat`, lines 612-617)

`chapter-rotor-basic.tex`, proof of `p.mat`. By `l.rotor-action-equivalence` the action of `ℤ^{n-1}` on the acyclic
configurations factors through the sandpile group `𝒮(G) = ℤ^{n-1}/ℤ^{n-1}Δ'`. This action is transitive
(`l.rotor-action-transitive`) and free (`l.rotor-action-free`, on recurrent representatives), so for a fixed acyclic `ρ₀` the
map `g ↦ g(ρ₀)` is a bijection from the sandpile group onto the acyclic configurations. Hence their number is the order of
the group, which is `det Δ'` (`l.size`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The action of the sandpile group on the acyclic configurations, induced by `actOf` since the rows of `Δ'` act
trivially (`l.rotor-action-equivalence`); written additively as a homomorphism to the permutations. -/
noncomputable def sandpileGroupAct {s : V} (hs : G.IsGlobalSink s) :
    G.SandpileGroup →+ Additive (Equiv.Perm (G.AcyclicConfig s)) :=
  QuotientAddGroup.lift G.rowLattice (G.actOf hs) (G.rowLattice_le_ker_actOf hs)

theorem sandpileGroupAct_mk {s : V} (hs : G.IsGlobalSink s) (α : G.NonSink → ℤ) :
    G.sandpileGroupAct hs (QuotientAddGroup.mk α) = G.actOf hs α :=
  QuotientAddGroup.lift_mk' _ _ α

/-- The sandpile group acts freely and transitively on the acyclic configurations (`l.rotor-action-transitive`,
`l.rotor-action-free`): for any acyclic `ρ₀`, the orbit map `g ↦ g(ρ₀)` is a bijection. -/
theorem bijective_sandpileGroupAct_orbit {s : V} (hs : G.IsGlobalSink s) (ρ₀ : G.AcyclicConfig s) :
    Function.Bijective (fun g : G.SandpileGroup => (G.sandpileGroupAct hs g).toMul ρ₀) := by
  -- on a nonnegative sandpile, the particle count at each non-sink vertex is the height
  have hpart : ∀ σ : G.Sandpile, 0 ≤ σ → ∀ u : G.NonSink,
      ((Sandpile.toParticles G σ u.1 : ℕ) : ℤ) = σ u := by
    intro σ hσ u
    have hu : G.deg u.1 ≠ 0 := u.2
    show ((if h : G.deg u.1 ≠ 0 then (σ ⟨u.1, h⟩).toNat else 0 : ℕ) : ℤ) = σ u
    rw [dif_pos hu]
    exact Int.toNat_of_nonneg (hσ u)
  -- a recurrent sandpile acts by routing its particles
  have hroute : ∀ σ : G.Sandpile, G.IsRecurrent σ →
      G.RoutesTo (Sandpile.toParticles G σ) ρ₀.1
        ((G.sandpileGroupAct hs (QuotientAddGroup.mk σ)).toMul ρ₀).1 := by
    intro σ hσ
    have hfun : (fun u : G.NonSink => ((Sandpile.toParticles G σ u.1 : ℕ) : ℤ)) = σ := by
      funext u
      exact hpart σ (G.nonneg_of_accessible hσ.2) u
    have h := G.routesTo_actOf hs (Sandpile.toParticles G σ) ρ₀
    rw [hfun] at h
    rwa [sandpileGroupAct_mk]
  refine ⟨?_, ?_⟩
  · -- free: two group elements moving `ρ₀` to the same configuration are equal
    intro g₁ g₂ h
    obtain ⟨α₁, rfl⟩ := QuotientAddGroup.mk_surjective g₁
    obtain ⟨α₂, rfl⟩ := QuotientAddGroup.mk_surjective g₂
    obtain ⟨σ₁, hσ₁, hmk₁⟩ := G.exists_isRecurrent_mk_eq hs α₁
    obtain ⟨σ₂, hσ₂, hmk₂⟩ := G.exists_isRecurrent_mk_eq hs α₂
    rw [hmk₁] at h ⊢
    rw [hmk₂] at h ⊢
    have h12 : σ₁ = σ₂ := by
      apply G.eq_of_isRecurrent_of_routesTo hs hσ₁ hσ₂ ρ₀.1 _ (hroute σ₁ hσ₁)
      rw [congrArg Subtype.val h]
      exact hroute σ₂ hσ₂
    rw [h12]
  · -- transitive: every acyclic configuration is reached by routing some particle configuration
    intro ρ₁
    obtain ⟨σ, hσ⟩ := G.exists_routesTo_of_isAcyclic hs ρ₀.2 ρ₁.2
    refine ⟨QuotientAddGroup.mk (fun u : G.NonSink => (σ u.1 : ℤ)), Subtype.ext ?_⟩
    show ((G.sandpileGroupAct hs (QuotientAddGroup.mk _)).toMul ρ₀).1 = ρ₁.1
    rw [sandpileGroupAct_mk]
    exact G.routesTo_unique (G.routesTo_actOf hs σ ρ₀) hσ

/-- The number of acyclic configurations is `det Δ'`: the sandpile group acts freely and transitively on them, so their
number is the order of the group, which is `|det Δ'|` (`l.size`), and `det Δ' > 0` (`DetPos`). -/
theorem natCard_acyclic_eq_det_of_action {s : V} (hs : G.IsGlobalSink s) :
    (Nat.card {ρ : G.RotorConfig {s} // G.IsAcyclic ρ} : ℤ) = G.rLap.det := by
  obtain ⟨ρ₀, hρ₀⟩ := G.exists_isAcyclic hs
  have h1 : Nat.card G.SandpileGroup = Nat.card (G.AcyclicConfig s) :=
    Nat.card_congr (Equiv.ofBijective _ (G.bijective_sandpileGroupAct_orbit hs ⟨ρ₀, hρ₀⟩))
  have h3 : Nat.card G.SandpileGroup = G.rLap.det.natAbs :=
    G.natCard_sandpileGroup (G.rLap_det_ne_zero hs)
  show (Nat.card (G.AcyclicConfig s) : ℤ) = G.rLap.det
  rw [← h1, h3]
  exact Int.natAbs_of_nonneg (le_of_lt (G.rLap_det_pos hs))

end LaplacianGrowth.Digraph
