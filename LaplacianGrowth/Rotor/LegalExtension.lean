import LaplacianGrowth.Rotor.StartIndependentTools
import LaplacianGrowth.Rotor.RoutingExists

/-!
# Extending legal actuation sequences (tools for `l.rotor-recurrence-start-independent`)

`chapter-rotor-basic.tex`, lines 675-679. When some legal sequence from `s` ends stable, the abelian property
(`l.abelian-rotor`) bounds the length of every legal sequence from `s` (`length_le_of_isLegalAct`). So a particle "walks until
it is absorbed" in finitely many steps, every legal sequence extends to one that ends stable, and (`l.abelian-rotor` (b)) a
particle absorbed in `Z` along the way is still there in the common final state.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Routing the particle at `x` for `n` steps (outside `Z` before step `n`) is a legal list of length `n`. -/
theorem exists_isLegalAct_walk_length {Z : Set V} (s : G.PRState Z) (x : V) (hx1 : 1 ≤ s.σ x) (n : ℕ)
    (hn : ∀ k < n, (G.walkStep^[k] (s.ρ, x)).2 ∉ Z) :
    ∃ l : List {v : V // v ∉ Z}, l.length = n ∧ G.IsLegalAct s l ∧
      G.actuateList s l =
        ⟨s.σ - Pi.single x 1 + Pi.single (G.walkStep^[n] (s.ρ, x)).2 1, (G.walkStep^[n] (s.ρ, x)).1⟩ := by
  induction n with
  | zero =>
    refine ⟨[], rfl, trivial, ?_⟩
    simp only [Function.iterate_zero_apply, actuateList_nil]
    apply PRState.ext
    · funext y
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rfl
  | succ n ih =>
    have hn' : ∀ k < n, (G.walkStep^[k] (s.ρ, x)).2 ∉ Z := fun k hk => hn k (by omega)
    obtain ⟨l, hlen, hl, hlst⟩ := ih hn'
    have hy : (G.walkStep^[n] (s.ρ, x)).2 ∉ Z := hn n (by omega)
    have h1 : 1 ≤ (G.actuateList s l).σ (G.walkStep^[n] (s.ρ, x)).2 := by
      rw [hlst]
      dsimp only
      rw [Pi.add_apply, Pi.single_eq_same]
      omega
    refine ⟨l ++ [⟨(G.walkStep^[n] (s.ρ, x)).2, hy⟩], by simp [hlen],
      (G.isLegalAct_append s l _).2 ⟨hl, ?_⟩, ?_⟩
    · simp only [IsLegalAct, and_true]
      exact h1
    · rw [actuateList_append, hlst, actuateList_cons, actuateList_nil, Function.iterate_succ_apply',
        walkStep_eq_of_mem G _ hy]
      apply PRState.ext
      · funext z
        simp only [actuate, Pi.add_apply, Pi.sub_apply]
        omega
      · rfl

/-- Particles in `Z` never leave: an actuation removes a particle only from a vertex outside `Z`. -/
theorem sigma_le_actuateList_of_mem {Z : Set V} (s : G.PRState Z) (l : List {v : V // v ∉ Z}) {z : V} (hz : z ∈ Z) :
    s.σ z ≤ (G.actuateList s l).σ z := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons v l ih =>
    rw [actuateList_cons]
    refine le_trans ?_ (ih (G.actuate s v))
    have hzv : z ≠ v.1 := fun h => v.2 (h ▸ hz)
    simp only [actuate, Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hzv]
    omega

/-- If some legal sequence from `s` ends stable, every legal sequence from `s` extends to a legal one that ends stable. -/
theorem exists_isLegalAct_append_isStable {Z : Set V} (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z})
    (hxs : G.IsLegalAct s xs) (hst : (G.actuateList s xs).IsStable) (hys : G.IsLegalAct s ys) :
    ∃ zs, G.IsLegalAct s (ys ++ zs) ∧ (G.actuateList s (ys ++ zs)).IsStable := by
  suffices H : ∀ k : ℕ, ∀ ys' : List {v : V // v ∉ Z}, G.IsLegalAct s ys' → xs.length - ys'.length = k →
      ∃ zs, G.IsLegalAct s (ys' ++ zs) ∧ (G.actuateList s (ys' ++ zs)).IsStable from H _ ys hys rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro ys' hys' hk
    by_cases hs : (G.actuateList s ys').IsStable
    · exact ⟨[], by simpa using hys', by simpa using hs⟩
    · have hex : ∃ v : V, v ∉ Z ∧ (G.actuateList s ys').σ v ≠ 0 := by
        by_contra hc
        exact hs (fun v hv => by_contra fun h => hc ⟨v, hv, h⟩)
      obtain ⟨v, hv, hσ⟩ := hex
      let w : {v : V // v ∉ Z} := ⟨v, hv⟩
      have h1 : 1 ≤ (G.actuateList s ys').σ w.1 := Nat.one_le_iff_ne_zero.mpr hσ
      have hleg : G.IsLegalAct s (ys' ++ [w]) :=
        (G.isLegalAct_append s ys' [w]).2 ⟨hys', by simp only [IsLegalAct, and_true]; exact h1⟩
      have hlen := G.length_le_of_isLegalAct s xs (ys' ++ [w]) hxs hst hleg
      simp only [List.length_append, List.length_singleton] at hlen
      obtain ⟨zs', hzs', hst'⟩ := ih (xs.length - (ys' ++ [w]).length)
        (by simp only [List.length_append, List.length_singleton]; omega) (ys' ++ [w]) hleg rfl
      have heq : ys' ++ w :: zs' = (ys' ++ [w]) ++ zs' := by simp
      refine ⟨w :: zs', ?_, ?_⟩
      · rw [heq]; exact hzs'
      · rw [heq]; exact hst'

/-- A particle absorbed at `z ∈ Z` during a legal sequence is present in the stable final state. -/
theorem one_le_sigma_of_isLegalAct_of_isStable {Z : Set V} (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z})
    (hxs : G.IsLegalAct s xs) (hst : (G.actuateList s xs).IsStable) (hys : G.IsLegalAct s ys) {z : V} (hz : z ∈ Z)
    (h1 : 1 ≤ (G.actuateList s ys).σ z) : 1 ≤ (G.actuateList s xs).σ z := by
  obtain ⟨zs, hleg, hst'⟩ := G.exists_isLegalAct_append_isStable s xs ys hxs hst hys
  have h2 := G.sigma_le_actuateList_of_mem (G.actuateList s ys) zs hz
  rw [← actuateList_append] at h2
  have heq := G.actuateList_eq_of_isStable s xs (ys ++ zs) hxs hleg hst hst'
  rw [heq]
  omega

/-- After a legal sequence, the walk of a particle reaches `Z` in finitely many steps (when some legal sequence from `s`
ends stable). -/
theorem exists_walkStep_mem_of_isStable {Z : Set V} (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z})
    (hxs : G.IsLegalAct s xs) (hst : (G.actuateList s xs).IsStable) (hys : G.IsLegalAct s ys) (v : V)
    (hv : 1 ≤ (G.actuateList s ys).σ v) : ∃ n, (G.walkStep^[n] ((G.actuateList s ys).ρ, v)).2 ∈ Z := by
  by_contra hc
  have hn : ∀ k, (G.walkStep^[k] ((G.actuateList s ys).ρ, v)).2 ∉ Z := fun k hk => hc ⟨k, hk⟩
  obtain ⟨l, hlen, hl, _⟩ :=
    G.exists_isLegalAct_walk_length (G.actuateList s ys) v hv (xs.length + 1) (fun k _ => hn k)
  have hleg : G.IsLegalAct s (ys ++ l) := (G.isLegalAct_append s ys l).2 ⟨hys, hl⟩
  have hlen' := G.length_le_of_isLegalAct s xs (ys ++ l) hxs hst hleg
  simp only [List.length_append, hlen] at hlen'
  omega

end LaplacianGrowth.Digraph
