import LaplacianGrowth.Rotor.CircuitReflectingEdges
import LaplacianGrowth.Rotor.CircuitConverseSetup

/-!
# A converse to circuit growth (`p.circuitconverse`)

`chapter-rotor-basic.tex`, lines 1110-1156: with the mechanism and rotors of Step 1, induction on `n` (Step 2): at time
`T(n-1)` the rotors on `S_n` lead to `o` inside `S_n` and the rotors off `S_n` are the initial ones; then the `n`th circuit
uses exactly the edges with an endpoint in `S_n`, once each.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The edge used at time `t + k` is the edge used at time `k` by the walk restarted at time `t`. -/
theorem rotorEdge_add (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t k : ℕ) :
    G.rotorEdge ρ o (t + k) = G.rotorEdge (G.rotorAt ρ o t) (G.rotorWalk ρ o t) k := by
  have hW : G.rotorWalk ρ o (t + k) = G.rotorWalk (G.rotorAt ρ o t) (G.rotorWalk ρ o t) k :=
    G.rotorWalk_add ρ o t k
  have hR : G.rotorAt ρ o (t + k + 1) = G.rotorAt (G.rotorAt ρ o t) (G.rotorWalk ρ o t) (k + 1) :=
    G.rotorAt_add ρ o t (k + 1)
  unfold rotorEdge
  rw [← hW]
  congr 1
  exact congrFun hR ⟨G.rotorWalk ρ o (t + k), by simp⟩

/-- Gluing the paths of Step 2 (`p.circuitconverse`): `f` follows the old path `g1` from `S'` to `o` inside `S''`, a step from
`∂S'` lands in `S'`, and off `S' ∪ B` it agrees with the initial forest `g0`, which leads from `S''` into `S' ∪ B` inside
`S''`. Then `f` leads every point of `S''` to `o` inside `S''`. -/
theorem cvConv_glue {X : Type*} (f g1 g0 : X → X) (o : X) (S' S'' B : Set X) (hsub : S' ⊆ S'') (hB : B ⊆ S'')
    (hfg1 : ∀ y ∈ S', f y = g1 y) (hA : ∀ x ∈ S', ∃ k, g1^[k] x = o ∧ ∀ j ≤ k, g1^[j] x ∈ S')
    (hbdf : ∀ y ∈ B, f y ∈ S') (hgF : ∀ x ∈ S'', ∃ k, g0^[k] x ∈ S' ∪ B ∧ ∀ j ≤ k, g0^[j] x ∈ S'')
    (hfg2 : ∀ y ∈ S'', y ∉ S' ∪ B → f y = g0 y) :
    ∀ x ∈ S'', ∃ k, f^[k] x = o ∧ ∀ j ≤ k, f^[j] x ∈ S'' := by
  -- from `S'`: follow `g1`, which `f` agrees with on `S'`
  have C1 : ∀ x ∈ S', ∃ k, f^[k] x = o ∧ ∀ j ≤ k, f^[j] x ∈ S'' := by
    intro x hx
    obtain ⟨k, hk, hkR⟩ := hA x hx
    obtain ⟨k', hk', heq, hR'⟩ := cvSetup_track f g1 S' {o} (fun y hy _ => hfg1 y hy) x k
      (Set.mem_singleton_iff.mpr hk) hkR
    refine ⟨k', by rw [heq k' le_rfl]; exact Set.mem_singleton_iff.mp hk', fun j hj => ?_⟩
    rw [heq j hj]
    exact hsub (hR' j hj)
  -- from `S' ∪ B`: a point of `B` takes one step into `S'`
  have C2 : ∀ y ∈ S' ∪ B, ∃ k, f^[k] y = o ∧ ∀ j ≤ k, f^[j] y ∈ S'' := by
    intro y hy
    rcases hy with hy | hy
    · exact C1 y hy
    · obtain ⟨k, hk, hkR⟩ := C1 (f y) (hbdf y hy)
      refine ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk, fun j hj => ?_⟩
      cases j with
      | zero => exact hB hy
      | succ j =>
        rw [Function.iterate_succ_apply]
        exact hkR j (by omega)
  -- from `S''`: follow the forest `g0` into `S' ∪ B`, then apply `C2`
  intro x hx
  obtain ⟨k1, hk1T, hk1R⟩ := hgF x hx
  obtain ⟨k2, hk2T, heq2, hR2⟩ := cvSetup_track f g0 S'' (S' ∪ B) hfg2 x k1 hk1T hk1R
  obtain ⟨k3, hk3, hk3R⟩ := C2 (f^[k2] x) (by rw [heq2 k2 le_rfl]; exact hk2T)
  refine ⟨k3 + k2, by rw [Function.iterate_add_apply]; exact hk3, fun j hj => ?_⟩
  rcases le_total j k2 with h | h
  · rw [heq2 j h]
    exact hR2 j h
  · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm k2 j', Function.iterate_add_apply]
    exact hk3R j' (by omega)

/-- The invariant of the Step 2 induction at level `m`, at time `t = T(m)`: the walk up to `t` stays in `S (m+1)`; the rotors
at time `t` lead every point of `S (m+1)` to `o` inside `S (m+1)`; the rotors off `S (m+1)` are still the initial ones. -/
def cvConv_Inv (ρ : G.RotorConfig (∅ : Set V)) (o : V) (S : ℕ → Set V) (m t : ℕ) : Prop :=
  (∀ r ≤ t, G.rotorWalk ρ o r ∈ S (m + 1)) ∧
    (∀ x ∈ S (m + 1), ∃ k, (G.rotorNext (G.rotorAt ρ o t))^[k] x = o ∧
      ∀ j ≤ k, (G.rotorNext (G.rotorAt ρ o t))^[j] x ∈ S (m + 1)) ∧
    ∀ z, z ∉ S (m + 1) → G.rotorAt ρ o t ⟨z, by simp⟩ = ρ ⟨z, by simp⟩

open Classical in
/-- One induction step of Step 2 (book lines 1132-1156): the `(m+1)`st circuit uses exactly the edges with an endpoint in
`S (m+1)`, and at its end the invariant holds for `S (m+2)`. -/
theorem cvConv_step (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (S : ℕ → Set V)
    (hS : ∀ n, 1 ≤ n → (S n).Finite) (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1))
    (o : V) (hdeg : 1 ≤ G.deg o) (ρ : G.RotorConfig (∅ : Set V))
    (hR : ∀ n, 1 ≤ n → G.HasReflectingBoundary (S n) ρ)
    (hA2 : ∀ n, 1 ≤ n → ∀ x ∈ S (n + 1), ∃ k, (G.rotorNext ρ)^[k] x ∈ S n ∪ G.outerBoundary (S n) ∧
      ∀ j ≤ k, (G.rotorNext ρ)^[j] x ∈ S (n + 1))
    (m t : ℕ) (ht : G.circuitTime ρ o m = t) (hInv : G.cvConv_Inv ρ o S m t) :
    (∀ p : (u : V) × Fin (G.deg u), {r : ℕ | G.circuitTime ρ o m ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o (m + 1) ∧
        G.rotorEdge ρ o r = p}.encard = if p.1 ∈ S (m + 1) ∨ G.head p.1 p.2 ∈ S (m + 1) then 1 else 0) ∧
      ∃ t' : ℕ, G.circuitTime ρ o (m + 1) = t' ∧ G.cvConv_Inv ρ o S (m + 1) t' := by
  unfold cvConv_Inv at hInv
  obtain ⟨hI, hA, hB⟩ := hInv
  have hX : G.rotorWalk ρ o t = o := (G.isCircuitEnd_of_circuitTime_eq ρ o m t ht).1.1
  have ho' : o ∈ S (m + 1) := hI 0 (Nat.zero_le t)
  have hS1 : (S (m + 1)).Finite := hS (m + 1) (by omega)
  have hRt : G.HasReflectingBoundary (S (m + 1)) (G.rotorAt ρ o t) :=
    G.hasReflectingBoundary_of_eq (S (m + 1)) ρ (G.rotorAt ρ o t) (fun y hy => hB y hy.1) (hR (m + 1) (by omega))
  have hpath : ∀ x ∈ S (m + 1), ∃ k, (G.rotorNext (G.rotorAt ρ o t))^[k] x = o := fun x hx => by
    obtain ⟨k, hk, -⟩ := hA x hx
    exact ⟨k, hk⟩
  obtain ⟨hT1, hmemT⟩ :=
    G.circuitTime_one_lt_top_of_reflecting hs hsym hc (S (m + 1)) hS1 (G.rotorAt ρ o t) hRt o ho' hdeg
  obtain ⟨t', ht'⟩ := ENat.ne_top_iff_exists.mp hT1.ne
  have ht'' : G.circuitTime (G.rotorAt ρ o t) o 1 = t' := ht'.symm
  obtain ⟨P1, P2, P3⟩ := G.rotorAt_circuitTime_one_of_reflecting hs hsym hc (S (m + 1)) hS1 (G.rotorAt ρ o t) hRt o
    ho' hdeg hpath t' ht''
  have hsucc : G.circuitTime ρ o (m + 1) = (t : ℕ∞) + G.circuitTime (G.rotorAt ρ o t) o 1 :=
    G.circuitTime_succ ρ o hdeg m t ht
  have hρ2 : G.rotorAt ρ o (t + t') = G.rotorAt (G.rotorAt ρ o t) o t' := by
    rw [G.rotorAt_add ρ o t t', hX]
  constructor
  · intro p
    have hset : {r : ℕ | G.circuitTime ρ o m ≤ r ∧ (r : ℕ∞) < G.circuitTime ρ o (m + 1) ∧ G.rotorEdge ρ o r = p} =
        (fun k : ℕ => t + k) '' {k : ℕ | (k : ℕ∞) < G.circuitTime (G.rotorAt ρ o t) o 1 ∧
          G.rotorEdge (G.rotorAt ρ o t) o k = p} := by
      ext r
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨h1, h2, h3⟩
        rw [ht] at h1
        have hr : t ≤ r := by exact_mod_cast h1
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
        rw [hsucc] at h2
        refine ⟨k, ⟨(circBasic_add_lt_iff t k _).1 h2, ?_⟩, rfl⟩
        rw [G.rotorEdge_add ρ o t k, hX] at h3
        exact h3
      · rintro ⟨k, ⟨hk, h3⟩, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [ht]
          exact_mod_cast Nat.le_add_right t k
        · rw [hsucc]
          exact (circBasic_add_lt_iff t k _).2 hk
        · rw [G.rotorEdge_add ρ o t k, hX]
          exact h3
    rw [hset, (add_right_injective t).encard_image]
    exact G.encard_rotorEdge_eq_of_reflecting hs hsym hc (S (m + 1)) hS1 (G.rotorAt ρ o t) hRt o ho' hdeg hpath p
  · have hsub1 : S (m + 1) ⊆ S (m + 1 + 1) := fun x hx => hgrow (m + 1) (by omega) (Set.mem_union_left _ hx)
    have hsub2 : G.outerBoundary (S (m + 1)) ⊆ S (m + 1 + 1) :=
      fun x hx => hgrow (m + 1) (by omega) (Set.mem_union_right _ hx)
    have hI' : ∀ r ≤ t + t', G.rotorWalk ρ o r ∈ S (m + 1 + 1) := by
      intro r hr
      by_cases hrt : r ≤ t
      · exact hsub1 (hI r hrt)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ r by omega)
        rw [G.circBasic_walk_shift ρ o t hX k]
        have hk : (k : ℕ∞) ≤ G.circuitTime (G.rotorAt ρ o t) o 1 := by
          rw [ht'']
          exact_mod_cast (show k ≤ t' by omega)
        rcases hmemT k hk with h | h
        · exact hsub1 h
        · exact hsub2 h
    have hAnew : ∀ x ∈ S (m + 1 + 1), ∃ k, (G.rotorNext (G.rotorAt ρ o (t + t')))^[k] x = o ∧
        ∀ j ≤ k, (G.rotorNext (G.rotorAt ρ o (t + t')))^[j] x ∈ S (m + 1 + 1) := by
      refine cvConv_glue (G.rotorNext (G.rotorAt ρ o (t + t'))) (G.rotorNext (G.rotorAt ρ o t)) (G.rotorNext ρ) o
        (S (m + 1)) (S (m + 1 + 1)) (G.outerBoundary (S (m + 1))) hsub1 hsub2 ?_ hA ?_ (hA2 (m + 1) (by omega)) ?_
      · intro y hy
        rw [hρ2, G.cvSetup_rotorNext_apply, G.cvSetup_rotorNext_apply, P1 y hy]
      · intro y hy
        rw [hρ2]
        exact P2 y hy
      · intro y _ hy
        have hyS : y ∉ S (m + 1) := fun h => hy (Set.mem_union_left _ h)
        have hyB : y ∉ G.outerBoundary (S (m + 1)) := fun h => hy (Set.mem_union_right _ h)
        rw [hρ2, G.cvSetup_rotorNext_apply, G.cvSetup_rotorNext_apply, P3 y hyS hyB, hB y hyS]
    refine ⟨t + t', ?_, ?_⟩
    · rw [hsucc, ht'', ENat.coe_add]
    · unfold cvConv_Inv
      refine ⟨hI', hAnew, ?_⟩
      intro z hz
      have hz' : z ∉ (∅ : Set V) := by simp
      have hcnt : Nat.count (fun j => G.rotorWalk ρ o j = z) (t + t') = 0 := by
        apply count_eq_zero_of_forall
        intro j hj hwalk
        have hwalk' : G.rotorWalk ρ o j = z := hwalk
        have hmem := hI' j (by omega)
        rw [hwalk'] at hmem
        exact hz hmem
      show (G.walkStep^[t + t'] (ρ, o)).1 ⟨z, hz'⟩ = ρ ⟨z, hz'⟩
      rw [G.rotor_formula ρ o (t + t') z hz', hcnt, Function.iterate_zero, id_eq]

open Classical in
/-- `p.circuitconverse` (line 1110). -/
theorem exists_mechanism_circuit_edges (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (S : ℕ → Set V) (hS : ∀ n, 1 ≤ n → (S n).Finite ∧ G.IsConnectedSet (S n))
    (hgrow : ∀ n, 1 ≤ n → S n ∪ G.outerBoundary (S n) ⊆ S (n + 1)) (o : V) (ho : o ∈ S 1) (hdeg : 1 ≤ G.deg o) :
    ∃ G' : Digraph V, G'.deg = G.deg ∧ (∀ v w, G'.Adj v w ↔ G.Adj v w) ∧
      ∃ ρ : G'.RotorConfig (∅ : Set V), ∀ n, 1 ≤ n → G'.circuitTime ρ o n < ⊤ ∧
        ∀ p : (u : V) × Fin (G'.deg u),
          {r : ℕ | G'.circuitTime ρ o (n - 1) ≤ r ∧ (r : ℕ∞) < G'.circuitTime ρ o n ∧ G'.rotorEdge ρ o r = p}.encard =
            if p.1 ∈ S n ∨ G'.head p.1 p.2 ∈ S n then 1 else 0 := by
  obtain ⟨G', hdegG, hadjG, hsimpG, ρ, hR, hA1, hA2⟩ :=
    G.exists_mechanism_reflecting_forest hs hsym hc S (fun n hn => (hS n hn).2) hgrow o ho hdeg
  have hAdjEq : G'.Adj = G.Adj := funext fun v => funext fun w => propext (hadjG v w)
  have hbd : ∀ S' : Set V, G'.outerBoundary S' = G.outerBoundary S' := fun S' => by
    unfold outerBoundary
    rw [hAdjEq]
  have hgrow' : ∀ n, 1 ≤ n → S n ∪ G'.outerBoundary (S n) ⊆ S (n + 1) := fun n hn => by
    rw [hbd]
    exact hgrow n hn
  have hsym' : G'.IsSymmetric := by
    unfold IsSymmetric
    rw [hAdjEq]
    exact hsym
  have hc' : G'.IsStronglyConnected := by
    unfold IsStronglyConnected Reaches
    rw [hAdjEq]
    exact hc
  have hdeg' : 1 ≤ G'.deg o := by
    rw [congrFun hdegG o]
    exact hdeg
  have hS' : ∀ n, 1 ≤ n → (S n).Finite := fun n hn => (hS n hn).1
  have hInv0 : G'.cvConv_Inv ρ o S 0 0 := by
    unfold cvConv_Inv
    refine ⟨fun r hr => ?_, fun x hx => hA1 x hx, fun z _ => rfl⟩
    rw [Nat.le_zero.mp hr]
    exact ho
  have key : ∀ m, ∃ t : ℕ, G'.circuitTime ρ o m = t ∧ G'.cvConv_Inv ρ o S m t := by
    intro m
    induction m with
    | zero => exact ⟨0, by rw [circuitTime_zero, Nat.cast_zero], hInv0⟩
    | succ m ih =>
      obtain ⟨t, ht, hInv⟩ := ih
      obtain ⟨-, t', ht', hInv'⟩ :=
        G'.cvConv_step hsimpG hsym' hc' S hS' hgrow' o hdeg' ρ hR hA2 m t ht hInv
      exact ⟨t', ht', hInv'⟩
  refine ⟨G', hdegG, hadjG, ρ, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨t, ht, hInv⟩ := key m
  obtain ⟨hE, -⟩ := G'.cvConv_step hsimpG hsym' hc' S hS' hgrow' o hdeg' ρ hR hA2 m t ht hInv
  refine ⟨?_, fun p => ?_⟩
  · obtain ⟨t'', h'', -⟩ := key (m + 1)
    rw [h'']
    exact ENat.coe_lt_top _
  · simp only [Nat.add_sub_cancel]
    exact hE p

end LaplacianGrowth.Digraph
