import LaplacianGrowth.Rotor.LivePathNoReturn
import LaplacianGrowth.Rotor.CircuitBasic
import LaplacianGrowth.Divisible.LeastAction

/-!
# No infinite live path: recurrence and complete circuits (`p.live-path-recurrence`)

`chapter-rotor-basic.tex`, lines 1840-1877.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- The position `rotorPos` at `v` depends only on the rotor at `v`. -/
theorem lpRec_rotorPos_congr (ρ ρ' : G.RotorConfig (∅ : Set V)) (v : V) (hv : v ∉ (∅ : Set V))
    (h : ρ ⟨v, hv⟩ = ρ' ⟨v, hv⟩) (i : Fin (G.deg v)) : G.rotorPos ρ v i = G.rotorPos ρ' v i := by
  unfold rotorPos
  rw [h]

omit [DecidableEq V] in
/-- Book lines 1871-1873: changing finitely many rotors does not create an infinite live path (a tail avoids the changed
vertices). -/
theorem not_exists_isInfiniteLivePath_of_finite_diff (ρ ρ' : G.RotorConfig (∅ : Set V)) (hfin : {v | ρ v ≠ ρ' v}.Finite)
    (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ' x := by
  rintro ⟨x, hx⟩
  unfold IsInfiniteLivePath at hx
  obtain ⟨hxinj, hadj, hlive⟩ := hx
  -- the changed vertices, as elements of `V`; the walk `x` meets them finitely often (it is injective)
  have hDfin : (Subtype.val '' {v | ρ v ≠ ρ' v}).Finite := hfin.image _
  have hpre : (x ⁻¹' (Subtype.val '' {v | ρ v ≠ ρ' v})).Finite := hDfin.preimage hxinj.injOn
  obtain ⟨M, hM⟩ := hpre.bddAbove
  have hfree : ∀ k, M + 1 ≤ k → x k ∉ Subtype.val '' {v | ρ v ≠ ρ' v} := by
    intro k hk hkD
    have hkM : k ≤ M := hM hkD
    omega
  apply h
  refine ⟨fun k => x (M + 1 + k), ?_⟩
  unfold IsInfiniteLivePath
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab
    have h1 := hxinj hab
    omega
  · intro k
    exact hadj (M + 1 + k)
  · intro k i j hi hj
    -- the vertex `w` of the tail is not a changed vertex, so `ρ` and `ρ'` agree there
    have hw0 : x (M + 1 + (k + 1)) ∉ (∅ : Set V) := by simp
    have hEq : ρ ⟨x (M + 1 + (k + 1)), hw0⟩ = ρ' ⟨x (M + 1 + (k + 1)), hw0⟩ := by
      by_contra hne
      exact hfree (M + 1 + (k + 1)) (by omega) ⟨⟨_, hw0⟩, hne, rfl⟩
    have key := hlive (M + 1 + k) i j hi hj
    rw [G.lpRec_rotorPos_congr ρ ρ' _ hw0 hEq i, G.lpRec_rotorPos_congr ρ ρ' _ hw0 hEq j]
    exact key

/-- The rotors at time `t` of the walk from `o` differ from `ρ` only at vertices visited before `t` (book lines 1873-1874),
hence at finitely many vertices (`rotor_formula`). -/
theorem lpRec_rotorAt_finite_diff (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) :
    {v | ρ v ≠ G.rotorAt ρ o t v}.Finite := by
  have hS : ((Finset.range t).image (fun j => G.rotorWalk ρ o j) : Set V).Finite := Finset.finite_toSet _
  refine (hS.preimage Subtype.val_injective.injOn).subset (fun v hv => ?_)
  by_contra hnot
  have hnot' : ∀ j < t, ¬ (G.rotorWalk ρ o j = v.1) := fun j hj heq =>
    hnot (Finset.mem_coe.2 (Finset.mem_image.2 ⟨j, Finset.mem_range.2 hj, heq⟩))
  have hcount : Nat.count (fun j => G.rotorWalk ρ o j = v.1) t = 0 :=
    count_eq_zero_of_forall _ t (fun j hj => hnot' j hj)
  have h1 := G.rotor_formula ρ o t v.1 v.2
  rw [hcount, Function.iterate_zero_apply] at h1
  exact hv h1.symm

/-- Book lines 1873-1875: from the walk at `o` at time `t`, the walk restarted with the rotors at `t` returns to `o`,
provided the rotors differ from `ρ` at finitely many vertices (the book's argument for the first return). -/
theorem lpRec_return_of_finite_diff (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    [Nontrivial V] (ρ ρ' : G.RotorConfig (∅ : Set V)) (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x)
    (hfin : {v | ρ v ≠ ρ' v}.Finite) (o : V) : ∃ s, 1 ≤ s ∧ G.rotorWalk ρ' o s = o := by
  by_contra hne
  have hnr : ∀ t, 1 ≤ t → G.rotorWalk ρ' o t ≠ o := fun t ht heq => hne ⟨t, ht, heq⟩
  obtain ⟨x, hx, -⟩ :=
    G.exists_isInfiniteLivePath_of_no_return hs hsym hc ρ' o (G.one_le_deg_of_isStronglyConnected hc o) hnr
  exact G.not_exists_isInfiniteLivePath_of_finite_diff ρ ρ' hfin h ⟨x, hx⟩

/-- A return to `o` at time `t` is followed by a later return (restart the walk at `t`, with rotors `rotorAt ρ o t`). -/
theorem lpRec_next_return (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (ρ : G.RotorConfig (∅ : Set V)) (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) (o : V) (t : ℕ)
    (ht : G.rotorWalk ρ o t = o) : ∃ s, 1 ≤ s ∧ G.rotorWalk ρ o (t + s) = o := by
  obtain ⟨s, hs1, hret⟩ :=
    G.lpRec_return_of_finite_diff hs hsym hc ρ (G.rotorAt ρ o t) h (G.lpRec_rotorAt_finite_diff ρ o t) o
  exact ⟨s, hs1, by rw [G.circBasic_walk_shift ρ o t ht s]; exact hret⟩

/-- There are return times to `o` at least any given bound. -/
theorem lpRec_exists_return_ge (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (ρ : G.RotorConfig (∅ : Set V)) (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) (o : V) (n : ℕ) :
    ∃ t, G.rotorWalk ρ o t = o ∧ n ≤ t := by
  induction n with
  | zero => exact ⟨0, rfl, le_refl 0⟩
  | succ n ih =>
    obtain ⟨t, ht, hnt⟩ := ih
    obtain ⟨s, hs1, hret⟩ := G.lpRec_next_return hs hsym hc ρ h o t ht
    exact ⟨t + s, hret, by omega⟩

/-- Book lines 1874-1876: the walk returns to `o` infinitely often (the last step of `p.live-path-recurrence`: it then completes
every circuit, `n`th circuit ending at the `n deg o`th visit, and is recurrent). -/
theorem lpRec_returns_infinite (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (ρ : G.RotorConfig (∅ : Set V)) (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) (o : V) :
    {n | G.rotorWalk ρ o n = o}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨M, hM⟩
  obtain ⟨t, ht, hnt⟩ := G.lpRec_exists_return_ge hs hsym hc ρ h o (M + 1)
  have hle : t ≤ M := hM (show t ∈ {n | G.rotorWalk ρ o n = o} from ht)
  omega

/-- `p.live-path-recurrence` (lines 1840-1877 of `chapter-rotor-basic.tex` at 65beea4). -/
theorem isRecurrentWalk_and_circuitTime_lt_top_of_no_livePath (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) [Nontrivial V] (ρ : G.RotorConfig (∅ : Set V))
    (h : ¬ ∃ x : ℕ → V, G.IsInfiniteLivePath ρ x) (o : V) :
    G.IsRecurrentWalk ρ o ∧ ∀ n, G.circuitTime ρ o n < ⊤ := by
  have hinf := G.lpRec_returns_infinite hs hsym hc ρ h o
  refine ⟨?_, fun n => ?_⟩
  · unfold IsRecurrentWalk
    exact ⟨o, hinf⟩
  · -- the time of the `n deg o`th visit to `o` ends the `n`th circuit
    have hp : (setOf fun r => G.rotorWalk ρ o r = o).Infinite := hinf
    have hX : G.rotorWalk ρ o (Nat.nth (fun r => G.rotorWalk ρ o r = o) (n * G.deg o)) = o :=
      Nat.nth_mem_of_infinite hp _
    have hcnt : G.rotorOdometer ρ o (Nat.nth (fun r => G.rotorWalk ρ o r = o) (n * G.deg o)) o = n * G.deg o :=
      Nat.count_nth_of_infinite hp _
    have hend : G.IsCircuitEnd ρ o n (Nat.nth (fun r => G.rotorWalk ρ o r = o) (n * G.deg o)) :=
      ⟨hX, hcnt.ge⟩
    exact lt_of_le_of_lt (G.circuitTime_le_of_isCircuitEnd ρ o n _ hend) (ENat.coe_lt_top _)

end LaplacianGrowth.Digraph
