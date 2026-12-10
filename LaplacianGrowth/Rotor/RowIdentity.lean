import LaplacianGrowth.Rotor.RoutingAdd
import LaplacianGrowth.Graph.Distance

/-!
# A full turn of a rotor: the row identity

Firing `v` exactly `deg v` times returns its rotor to the start and sends one particle along each out-edge. So routing
`deg v` extra particles at `v` gives the same rotors as routing one extra particle at the head of each out-edge of `v`
(the row of the reduced Laplacian acts trivially).
-/

namespace LaplacianGrowth.Digraph

open Fin.NatCast Fin.CommRing

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Over a full turn, the departures from `v` visit each out-edge once. -/
theorem nu_deg {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (x : V) : G.nu v r (G.deg v.1) x = G.adj v.1 x := by
  haveI : NeZero (G.deg v.1) := ⟨(Fin.pos r).ne'⟩
  -- the `j`-th departure (j < deg) goes along `finRotate^[j+1] r`; `b ↦ b - r - 1` inverts it
  have hright : ∀ b : Fin (G.deg v.1), (finRotate _)^[(b - r - 1).val + 1] r = b := by
    intro b
    rw [finRotate_iterate_eq, Nat.cast_succ, Fin.cast_val_eq_self]
    ring
  have hcard : G.nu v r (G.deg v.1) x = ((Finset.range (G.deg v.1)).filter
      (fun j => G.head v.1 ((finRotate _)^[j + 1] r) = x)).card := rfl
  unfold adj
  rw [hcard]
  apply Finset.card_nbij' (fun j => (finRotate _)^[j + 1] r) (fun b : Fin (G.deg v.1) => (b - r - 1).val)
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at ha ⊢
    exact ha.2
  · intro b hb
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and, hright] at hb ⊢
    exact ⟨(b - r - 1).isLt, hb⟩
  · intro a ha
    have ha' : a < G.deg v.1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1
    show ((finRotate _)^[a + 1] r - r - 1).val = a
    rw [finRotate_iterate_eq]
    have h : r + ((a + 1 : ℕ) : Fin (G.deg v.1)) - r - 1 = (a : Fin (G.deg v.1)) := by
      push_cast
      ring
    rw [h, Fin.val_natCast, Nat.mod_eq_of_lt ha']
  · intro b _
    exact hright b

/-- Firing `u` no more often than it holds particles keeps the sequence legal. -/
theorem isLegalAct_replicate_of_le {Z : Set V} (s : G.PRState Z) (u : {x : V // x ∉ Z}) (n : ℕ)
    (hn : n ≤ s.σ u.1) : G.IsLegalAct s (List.replicate n u) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [List.replicate_succ]
    refine ⟨by omega, ih _ ?_⟩
    have h := G.sigma_actuate s u (by omega) u.1
    rw [if_pos rfl] at h
    split_ifs at h <;> omega

open Classical in
/-- Particles after firing `u` `n` times in a row: `n` leave `u`, and the departures from `u` go to `x`. -/
theorem actuateList_replicate_σ {Z : Set V} (s : G.PRState Z) (u : {x : V // x ∉ Z}) (n : ℕ)
    (hl : G.IsLegalAct s (List.replicate n u)) (x : V) :
    ((G.actuateList s (List.replicate n u)).σ x : ℤ) =
      s.σ x - (if x = u.1 then (n : ℤ) else 0) + (G.nu u (s.ρ u) n x : ℤ) := by
  have key := G.actuateList_σ_aux s x (List.replicate n u) hl {u}
    (fun w hw => by rw [List.eq_of_mem_replicate hw]; exact Finset.mem_singleton_self u)
  rw [key, Finset.sum_singleton]
  by_cases hxu : x = u.1
  · subst hxu
    rw [dif_pos u.2]
    simp
  · have hc : (if hx : x ∉ Z then (((List.replicate n u).count ⟨x, hx⟩ : ℕ) : ℤ) else 0) = 0 := by
      by_cases hx : x ∉ Z
      · have hnot : (⟨x, hx⟩ : {y : V // y ∉ Z}) ∉ List.replicate n u :=
          fun h => hxu (congrArg Subtype.val (List.eq_of_mem_replicate h))
        rw [dif_pos hx, List.count_eq_zero.2 hnot, Nat.cast_zero]
      · rw [dif_neg hx]
    rw [hc, if_neg hxu]
    simp

/-- A full turn of `v`, from `τ + deg v • δ_v` with rotors `ρ`: the rotors return and the particles become `τ + adj v`. -/
theorem actuateList_replicate_deg {s : V} (hs : G.IsGlobalSink s) (τ : V → ℕ) (v : V) (hv : v ≠ s)
    (ρ : G.RotorConfig {s}) :
    G.actuateList (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
        (List.replicate (G.deg v) ⟨v, fun h => hv (Set.mem_singleton_iff.1 h)⟩)
      = ⟨τ + fun w => G.adj v w, ρ⟩ := by
  have hdeg := G.deg_ne_zero_of_ne hs hv
  haveI : NeZero (G.deg v) := ⟨hdeg⟩
  have hv' : v ∉ ({s} : Set V) := fun h => hv (Set.mem_singleton_iff.1 h)
  have hleg : G.IsLegalAct (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
      (List.replicate (G.deg v) ⟨v, hv'⟩) := by
    apply G.isLegalAct_replicate_of_le
    show G.deg v ≤ ((τ + G.deg v • Pi.single v 1 : V → ℕ) v)
    simp
  apply PRState.ext
  · funext x
    have h := G.actuateList_replicate_σ _ ⟨v, hv'⟩ (G.deg v) hleg x
    have h2 : G.nu (⟨v, hv'⟩ : {y : V // y ∉ ({s} : Set V)}) (ρ ⟨v, hv'⟩) (G.deg v) x = G.adj v x :=
      G.nu_deg _ _ x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h ⊢
    rw [h2] at h
    split_ifs at h ⊢ <;> omega
  · funext w
    rw [actuateList_ρ]
    by_cases hw : w = ⟨v, hv'⟩
    · subst hw
      rw [List.count_replicate_self, finRotate_iterate_eq, Fin.natCast_self, add_zero]
    · rw [List.count_eq_zero.2 (fun h => hw (List.eq_of_mem_replicate h)), Function.iterate_zero_apply]

theorem routesTo_row_iff [Fintype V] {s : V} (hs : G.IsGlobalSink s) (τ : V → ℕ) (v : V) (hv : v ≠ s)
    (ρ ρ' : G.RotorConfig {s}) :
    G.RoutesTo (τ + G.deg v • Pi.single v 1) ρ ρ' ↔ G.RoutesTo (τ + fun w => G.adj v w) ρ ρ' := by
  have hv' : v ∉ ({s} : Set V) := fun h => hv (Set.mem_singleton_iff.1 h)
  have hend := G.actuateList_replicate_deg hs τ v hv ρ
  have hleg : G.IsLegalAct (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
      (List.replicate (G.deg v) ⟨v, hv'⟩) := by
    apply G.isLegalAct_replicate_of_le
    show G.deg v ≤ ((τ + G.deg v • Pi.single v 1 : V → ℕ) v)
    simp
  constructor
  · intro h
    obtain ⟨l, hl, hst, hr⟩ := h
    obtain ⟨l₂, hl₂, hst₂⟩ := G.exists_isLegalAct_isStable {s} (Set.singleton_nonempty s)
      (fun w _ => ⟨s, Set.mem_singleton s, hs.2 w⟩) (⟨τ + fun w => G.adj v w, ρ⟩ : G.PRState {s})
    have hLl : G.IsLegalAct (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
        (List.replicate (G.deg v) ⟨v, hv'⟩ ++ l₂) := by
      rw [isLegalAct_append, hend]
      exact ⟨hleg, hl₂⟩
    have hLs : (G.actuateList (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
        (List.replicate (G.deg v) ⟨v, hv'⟩ ++ l₂)).IsStable := by
      rw [actuateList_append, hend]
      exact hst₂
    have h₂ : G.RoutesTo (τ + G.deg v • Pi.single v 1) ρ
        (G.actuateList (⟨τ + G.deg v • Pi.single v 1, ρ⟩ : G.PRState {s})
          (List.replicate (G.deg v) ⟨v, hv'⟩ ++ l₂)).ρ := ⟨_, hLl, hLs, rfl⟩
    have h₁ : G.RoutesTo (τ + G.deg v • Pi.single v 1) ρ ρ' := ⟨l, hl, hst, hr⟩
    have heq := G.routesTo_unique h₁ h₂
    rw [actuateList_append, hend] at heq
    unfold RoutesTo
    exact ⟨l₂, hl₂, hst₂, heq.symm⟩
  · intro h
    obtain ⟨l, hl, hst, hr⟩ := h
    unfold RoutesTo
    refine ⟨List.replicate (G.deg v) ⟨v, hv'⟩ ++ l, ?_, ?_, ?_⟩
    · rw [isLegalAct_append, hend]
      exact ⟨hleg, hl⟩
    · rw [actuateList_append, hend]
      exact hst
    · rw [actuateList_append, hend]
      exact hr

end LaplacianGrowth.Digraph
