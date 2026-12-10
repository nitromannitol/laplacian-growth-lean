import LaplacianGrowth.Rotor.Routing

/-!
# Cycle reversal (`l.rotor-cycle-reversal`)

On a finite digraph with every out-degree positive (no absorbing set), one step of rotor walk permutes the pairs `(ρ, x)`
in which the rotors form exactly one cycle and `x` lies on it.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

/-- The pairs `(ρ, x)`: `x` is periodic under following the rotors, and every vertex reaches `x`. -/
def IsUnicyclePair (p : G.RotorConfig (∅ : Set V) × V) : Prop :=
  (∃ n, 1 ≤ n ∧ (G.rotorNext p.1)^[n] p.2 = p.2) ∧ ∀ u, ∃ n, (G.rotorNext p.1)^[n] u = p.2

/-! Helpers. -/

omit [DecidableEq V] [Fintype V] in
/-- Maps that agree off `x` have equal iterates from `u` as long as the orbit of `u` under `f` has not yet hit `x`. -/
theorem iterate_agree_of_ne (f f' : V → V) (x : V) (hf : ∀ u, u ≠ x → f' u = f u) (u : V) (k : ℕ)
    (hk : ∀ i < k, f^[i] u ≠ x) : f'^[k] u = f^[k] u := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' f' k u, Function.iterate_succ_apply' f k u,
      ih (fun i hi => hk i (by omega)), hf _ (hk k (by omega))]

omit [Fintype V] in
/-- If every vertex reaches `x` under `f`, and `f'` agrees with `f` off `x`, then every vertex reaches `x` under `f'`. -/
theorem reach_of_agree (f f' : V → V) (x : V) (hf : ∀ u, u ≠ x → f' u = f u)
    (hreach : ∀ u, ∃ n, f^[n] u = x) (u : V) : ∃ n, f'^[n] u = x := by
  refine ⟨Nat.find (hreach u), ?_⟩
  rw [iterate_agree_of_ne f f' x hf u (Nat.find (hreach u)) (fun i hi => Nat.find_min (hreach u) hi)]
  exact Nat.find_spec (hreach u)

omit [DecidableEq V] [Fintype V] in
/-- A periodic point stays periodic after one more step. -/
theorem iter_periodic_apply (f : V → V) {x : V} {n : ℕ} (hn : f^[n] x = x) : f^[n] (f x) = f x := by
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hn]

omit [DecidableEq V] [Fintype V] in
/-- Two periodic points with the same image coincide. -/
theorem eq_of_apply_eq_periodic (f : V → V) {a b : V} (ha : ∃ m, 1 ≤ m ∧ f^[m] a = a)
    (hb : ∃ n, 1 ≤ n ∧ f^[n] b = b) (h : f a = f b) : a = b := by
  obtain ⟨m, hm, hma⟩ := ha
  obtain ⟨n, hn, hnb⟩ := hb
  have hN : 1 ≤ m * n := Nat.mul_pos hm hn
  have hA : f^[m * n] a = a := by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed hma n
  have hB : f^[m * n] b = b := by
    rw [Nat.mul_comm, Function.iterate_mul]
    exact Function.iterate_fixed hnb m
  obtain ⟨M, hM⟩ : ∃ M, m * n = M + 1 := ⟨m * n - 1, (Nat.sub_add_cancel hN).symm⟩
  rw [hM] at hA hB
  calc a = f^[M + 1] a := hA.symm
    _ = f^[M] (f a) := Function.iterate_succ_apply f M a
    _ = f^[M] (f b) := by rw [h]
    _ = f^[M + 1] b := (Function.iterate_succ_apply f M b).symm
    _ = b := hB

omit [DecidableEq V] [Fintype V] in
/-- With no absorbing set, the step at `x` is just `advance` followed by reading the new rotor. -/
theorem rotorNext_of_mem (ρ : G.RotorConfig (∅ : Set V)) (u : V) (hu : u ∉ (∅ : Set V)) :
    G.rotorNext ρ u = G.head u (ρ ⟨u, hu⟩) := by
  unfold rotorNext
  rw [dif_pos hu]

omit [Fintype V] in
/-- Advancing the rotor at `x` does not change where the rotors at other vertices point. -/
theorem rotorNext_advance_ne (ρ : G.RotorConfig (∅ : Set V)) (x : V) (hx : x ∉ (∅ : Set V)) (u : V) (hu : u ≠ x) :
    G.rotorNext (G.advance ρ ⟨x, hx⟩) u = G.rotorNext ρ u := by
  have hu' : u ∉ (∅ : Set V) := by simp
  rw [rotorNext_of_mem G _ u hu', rotorNext_of_mem G _ u hu']
  simp [advance, Subtype.ext_iff, hu]

omit [Fintype V] in
/-- One rotor-walk step from `(ρ, x)`, with no absorbing set. -/
theorem walkStep_of_mem (ρ : G.RotorConfig (∅ : Set V)) (x : V) (hx : x ∉ (∅ : Set V)) :
    G.walkStep (ρ, x) = (G.advance ρ ⟨x, hx⟩, G.rotorNext (G.advance ρ ⟨x, hx⟩) x) := by
  have hx' : (ρ, x).2 ∉ (∅ : Set V) := hx
  unfold walkStep
  rw [dif_pos hx', rotorNext_of_mem G _ x hx]

omit [Fintype V] in
/-- In a unicyclic pair, `x` is still periodic after advancing its own rotor. -/
theorem periodic_advance (ρ : G.RotorConfig (∅ : Set V)) (x : V) (hx : x ∉ (∅ : Set V))
    (hp : G.IsUnicyclePair (ρ, x)) :
    ∃ n, 1 ≤ n ∧ (G.rotorNext (G.advance ρ ⟨x, hx⟩))^[n] x = x := by
  obtain ⟨-, hreach⟩ := hp
  obtain ⟨k, hk⟩ := reach_of_agree (G.rotorNext ρ) (G.rotorNext (G.advance ρ ⟨x, hx⟩)) x
    (fun w hw => G.rotorNext_advance_ne ρ x hx w hw) hreach (G.rotorNext (G.advance ρ ⟨x, hx⟩) x)
  exact ⟨k + 1, by omega, (Function.iterate_succ_apply (G.rotorNext (G.advance ρ ⟨x, hx⟩)) k x).trans hk⟩

omit [Fintype V] in
theorem isUnicyclePair_walkStep (_hdeg : ∀ v, G.deg v ≠ 0) {p : G.RotorConfig (∅ : Set V) × V}
    (hp : G.IsUnicyclePair p) : G.IsUnicyclePair (G.walkStep p) := by
  obtain ⟨ρ, x⟩ := p
  have hx : x ∉ (∅ : Set V) := by simp
  obtain ⟨n, hn, hnx⟩ := G.periodic_advance ρ x hx hp
  obtain ⟨-, hreach⟩ := hp
  rw [G.walkStep_of_mem ρ x hx]
  unfold IsUnicyclePair
  dsimp only
  refine ⟨⟨n, hn, iter_periodic_apply _ hnx⟩, fun u => ?_⟩
  obtain ⟨k, hk⟩ := reach_of_agree (G.rotorNext ρ) (G.rotorNext (G.advance ρ ⟨x, hx⟩)) x
    (fun w hw => G.rotorNext_advance_ne ρ x hx w hw) hreach u
  exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩

omit [Fintype V] in
theorem walkStep_injOn (_hdeg : ∀ v, G.deg v ≠ 0) {p q : G.RotorConfig (∅ : Set V) × V} (hp : G.IsUnicyclePair p)
    (hq : G.IsUnicyclePair q) (h : G.walkStep p = G.walkStep q) : p = q := by
  obtain ⟨ρ, x⟩ := p
  obtain ⟨σ, z⟩ := q
  have hx : x ∉ (∅ : Set V) := by simp
  have hz : z ∉ (∅ : Set V) := by simp
  have hpx := G.periodic_advance ρ x hx hp
  have hqz := G.periodic_advance σ z hz hq
  rw [G.walkStep_of_mem ρ x hx, G.walkStep_of_mem σ z hz] at h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  rw [h1] at hpx h2
  have hxz : x = z := eq_of_apply_eq_periodic (G.rotorNext (G.advance σ ⟨z, hz⟩)) hpx hqz h2
  subst hxz
  have hρσ : ρ = σ := by
    funext w
    by_cases hw : w = ⟨x, hx⟩
    · subst hw
      have h' := congrFun h1 ⟨x, hx⟩
      simpa [advance] using h'
    · have h' := congrFun h1 w
      simpa [advance, hw] using h'
  subst hρσ
  rfl

/-- ROUTE DEVIATION (erratum E-007): `chapter-rotor-basic.tex` (pin 65beea4), proof lines 367-381. The book's
steps are kept, in the vocabulary of the functional graph `rotorNext`: "removing the rotor edge at `x` leaves an oriented
spanning tree rooted at `x`" (lines 369-371) is replaced by "every vertex reaches `x` along the other rotors"
(`iterate_agree_of_ne`, `reach_of_agree`), and "`x` is the vertex preceding `y` on the cycle" (lines 377-378) by "two
periodic points with the same image are equal" (`eq_of_apply_eq_periodic`). E-007, resolution `accept` (same argument,
different vocabulary).

`l.rotor-cycle-reversal`, library form: the step is injective on the finite set of pairs (line 376). -/
theorem exists_equiv_walkStep (hdeg : ∀ v, G.deg v ≠ 0) :
    ∃ e : {p // G.IsUnicyclePair p} ≃ {p // G.IsUnicyclePair p}, ∀ p, (e p).1 = G.walkStep p.1 := by
  let g : {p // G.IsUnicyclePair p} → {p // G.IsUnicyclePair p} :=
    fun p => ⟨G.walkStep p.1, G.isUnicyclePair_walkStep hdeg p.2⟩
  have hg : Function.Injective g := by
    intro p q hpq
    apply Subtype.ext
    exact G.walkStep_injOn hdeg p.2 q.2 (congrArg Subtype.val hpq)
  exact ⟨Equiv.ofBijective g hg.bijective_of_finite, fun p => rfl⟩

end LaplacianGrowth.Digraph
