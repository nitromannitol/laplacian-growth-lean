import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Rotor.HitsAbsorbing

/-!
# Finitely many rotor changes do not affect recurrence (`l.rotor-recurrence-finite-change`)

`chapter-rotor-basic.tex`, lines 688-708. The proof uses start-independence (`l.rotor-recurrence-start-independent`), which
enters here as the hypothesis `hsi`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Advancing the rotor at `v` `k` times. -/
theorem advance_iterate_apply {Z : Set V} (ρ : G.RotorConfig Z) (v w : {x : V // x ∉ Z}) (k : ℕ) :
    ((fun r => G.advance r v)^[k] ρ) w = if w = v then (finRotate _)^[k] (ρ w) else ρ w := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (if w = v then finRotate _ (((fun r => G.advance r v)^[k] ρ) w)
      else ((fun r => G.advance r v)^[k] ρ) w) = _
    rw [ih]
    split_ifs with h
    · rw [Function.iterate_succ_apply']
    · rfl

/-- A full turn of the rotor at `v` gives back the configuration. -/
theorem advance_iterate_deg {Z : Set V} (ρ : G.RotorConfig Z) (v : {x : V // x ∉ Z}) :
    (fun r => G.advance r v)^[G.deg v.1] ρ = ρ := by
  funext w
  rw [advance_iterate_apply]
  split_ifs with h
  · subst h
    haveI : NeZero (G.deg w.1) := ⟨(Fin.pos (ρ w)).ne'⟩
    rw [finRotate_iterate_eq, Fin.natCast_self, add_zero]
  · rfl

/-- Book lines 700-704: if `ρ` is recurrent, so is `ρ` with the rotor at `v` advanced once. Start a particle at `v`: after
one step the rotors are `advance ρ v` and the particle is at a neighbour `w`, so the walk from `w` for `advance ρ v` is the
walk from `v` for `ρ` shifted by one step, hence recurrent; by start-independence, recurrent from every vertex. -/
theorem isRecurrentWalk_advance
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (ρ : G.RotorConfig (∅ : Set V)) (v : {x : V // x ∉ (∅ : Set V)}) (x : V) (h : G.IsRecurrentWalk ρ x) (z : V) :
    G.IsRecurrentWalk (G.advance ρ v) z := by
  -- start-independence: the walk for `ρ` from `v` is recurrent
  have hv : G.IsRecurrentWalk ρ v.1 := hsi ρ x v.1 h
  obtain ⟨u, hu⟩ := hv
  -- the first step of the walk from `v` moves the particle to `w`, and the rotors become `advance ρ v`
  have hstep : G.walkStep (ρ, v.1) = (G.advance ρ v, G.head v.1 (G.advance ρ v v)) := by
    rw [walkStep, dif_pos v.2]
  have hwalk : ∀ n, G.rotorWalk ρ v.1 (n + 1) = G.rotorWalk (G.advance ρ v) (G.head v.1 (G.advance ρ v v)) n := by
    intro n
    unfold rotorWalk
    rw [Function.iterate_succ_apply, hstep]
  have hw : G.IsRecurrentWalk (G.advance ρ v) (G.head v.1 (G.advance ρ v v)) := by
    refine ⟨u, fun hfin => hu ?_⟩
    refine Set.Finite.subset ((hfin.image Nat.succ).insert 0) ?_
    intro n hn
    cases n with
    | zero => exact Set.mem_insert _ _
    | succ m =>
      apply Set.mem_insert_of_mem
      refine ⟨m, ?_, rfl⟩
      show G.rotorWalk (G.advance ρ v) (G.head v.1 (G.advance ρ v v)) m = u
      rw [← hwalk m]
      exact hn
  exact hsi _ _ z hw

/-- Book lines 706-708: `ρ` is obtained from `advance ρ v` by `deg v - 1` further advances at `v`, so the same argument
gives the converse. -/
theorem isRecurrentWalk_of_advance
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (ρ : G.RotorConfig (∅ : Set V)) (v : {x : V // x ∉ (∅ : Set V)}) (x : V) (h : G.IsRecurrentWalk (G.advance ρ v) x)
    (z : V) : G.IsRecurrentWalk ρ z := by
  -- by induction, every `k` further advances at `v` keep the walk recurrent from every vertex
  have hall : ∀ k : ℕ, ∀ z, G.IsRecurrentWalk ((fun r => G.advance r v)^[k] (G.advance ρ v)) z := by
    intro k
    induction k with
    | zero => intro z; exact hsi _ x z h
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply']
      exact G.isRecurrentWalk_advance hsi _ v v.1 (ih v.1) z
  -- `deg v - 1` further advances at `v` from `advance ρ v` give back `ρ`
  have hd : G.deg v.1 - 1 + 1 = G.deg v.1 := by
    have := Fin.pos (ρ v)
    omega
  have hk : (fun r => G.advance r v)^[G.deg v.1 - 1] (G.advance ρ v) = ρ := by
    calc (fun r => G.advance r v)^[G.deg v.1 - 1] (G.advance ρ v)
        = (fun r => G.advance r v)^[G.deg v.1 - 1 + 1] ρ := (Function.iterate_succ_apply _ _ _).symm
      _ = (fun r => G.advance r v)^[G.deg v.1] ρ := by rw [hd]
      _ = ρ := G.advance_iterate_deg ρ v
  have hfin := hall (G.deg v.1 - 1) z
  rw [hk] at hfin
  exact hfin

/-- One rotor increment at `v` does not change recurrence from any vertex. -/
theorem finChange_advance_iff
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (ρ : G.RotorConfig (∅ : Set V)) (v : {x : V // x ∉ (∅ : Set V)}) (x : V) :
    G.IsRecurrentWalk ρ x ↔ G.IsRecurrentWalk (G.advance ρ v) x :=
  ⟨fun h => G.isRecurrentWalk_advance hsi ρ v x h x, fun h => G.isRecurrentWalk_of_advance hsi ρ v x h x⟩

/-- Any number of rotor increments at `v` does not change recurrence from any vertex. -/
theorem finChange_iterate_iff
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (ρ : G.RotorConfig (∅ : Set V)) (v : {x : V // x ∉ (∅ : Set V)}) (k : ℕ) (x : V) :
    G.IsRecurrentWalk ρ x ↔ G.IsRecurrentWalk ((fun r => G.advance r v)^[k] ρ) x := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (G.finChange_advance_iff hsi _ v x)

/-- Strong induction on the number of vertices where `ρ` and `ρ'` differ (book line 698). -/
theorem finChange_iff_ncard
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (x : V) (n : ℕ) : ∀ (ρ ρ' : G.RotorConfig (∅ : Set V)), {v | ρ v ≠ ρ' v}.Finite →
      {v | ρ v ≠ ρ' v}.ncard = n → (G.IsRecurrentWalk ρ x ↔ G.IsRecurrentWalk ρ' x) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ρ ρ' hfin hn
  by_cases hempty : {v | ρ v ≠ ρ' v} = ∅
  · have heq : ρ = ρ' := by
      funext v
      by_contra hne
      have hmem : v ∈ {v | ρ v ≠ ρ' v} := hne
      rw [hempty] at hmem
      simp at hmem
    rw [heq]
  · obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.2 hempty
    have hvne : ρ v ≠ ρ' v := hv
    haveI : NeZero (G.deg v.1) := ⟨(Fin.pos (ρ v)).ne'⟩
    -- advance the rotor at `v` the number of times that makes it agree with `ρ'` at `v`
    have hρ₁v : (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ v = ρ' v := by
      rw [advance_iterate_apply, if_pos rfl, finRotate_iterate_eq, Fin.cast_val_eq_self, add_sub_cancel]
    have hρ₁w : ∀ w, w ≠ v → (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ w = ρ w := by
      intro w hw
      rw [advance_iterate_apply, if_neg hw]
    have hsub : {u | (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ u ≠ ρ' u} ⊆ {u | ρ u ≠ ρ' u} := by
      intro u hu
      simp only [Set.mem_setOf_eq] at hu ⊢
      by_cases huv : u = v
      · rw [huv] at hu
        exact absurd hρ₁v hu
      · rw [← hρ₁w u huv]
        exact hu
    have hss : {u | (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ u ≠ ρ' u} ⊂ {u | ρ u ≠ ρ' u} := by
      rw [Set.ssubset_iff_of_subset hsub]
      exact ⟨v, hv, fun h => (show (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ v ≠ ρ' v from h) hρ₁v⟩
    have hfin₁ : {u | (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ u ≠ ρ' u}.Finite := hfin.subset hsub
    have hlt : {u | (fun r => G.advance r v)^[(ρ' v - ρ v).val] ρ u ≠ ρ' u}.ncard < n := by
      rw [← hn]
      exact Set.ncard_lt_ncard hss hfin
    exact (G.finChange_iterate_iff hsi ρ v _ x).trans
      (ih _ hlt _ ρ' hfin₁ rfl)

/-- `l.rotor-recurrence-finite-change` (line 688), given start-independence `hsi`: rotor configurations that differ at
finitely many vertices are both recurrent or both transient. Book line 698: every finite change is a finite sequence of
single rotor increments. -/
theorem isRecurrentWalk_iff_of_finite
    (hsi : ∀ (ρ : G.RotorConfig (∅ : Set V)) (x z : V), G.IsRecurrentWalk ρ x → G.IsRecurrentWalk ρ z)
    (ρ ρ' : G.RotorConfig (∅ : Set V)) (hfin : {v | ρ v ≠ ρ' v}.Finite) (x : V) :
    G.IsRecurrentWalk ρ x ↔ G.IsRecurrentWalk ρ' x :=
  G.finChange_iff_ncard hsi x _ ρ ρ' hfin rfl

end LaplacianGrowth.Digraph
