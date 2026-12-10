import LaplacianGrowth.Rotor.Abelian
import LaplacianGrowth.Rotor.HitsAbsorbing
import LaplacianGrowth.Rotor.Routing

/-!
# Routing exists and is unique

`σ(ρ)` is well defined (`chapter-rotor-basic.tex`, lines 296-304): route the particles one at a time with
`l.rotor-hits-absorbing-set`; any two complete routings agree by `l.abelian-rotor`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

theorem routesTo_unique {Z : Set V} {σ : V → ℕ} {ρ ρ₁ ρ₂ : G.RotorConfig Z} (h₁ : G.RoutesTo σ ρ ρ₁)
    (h₂ : G.RoutesTo σ ρ ρ₂) : ρ₁ = ρ₂ := by
  obtain ⟨l₁, hl₁, hs₁, hr₁⟩ := h₁
  obtain ⟨l₂, hl₂, hs₂, hr₂⟩ := h₂
  rw [← hr₁, ← hr₂, G.actuateList_eq_of_isStable ⟨σ, ρ⟩ l₁ l₂ hl₁ hl₂ hs₁ hs₂]

/-- A rotor walk step from a point outside `Z` advances the rotor there and moves the particle to its head. -/
theorem walkStep_eq_of_mem {Z : Set V} (p : G.RotorConfig Z × V) (hp : p.2 ∉ Z) :
    G.walkStep p = (G.advance p.1 ⟨p.2, hp⟩, G.head p.2 (G.advance p.1 ⟨p.2, hp⟩ ⟨p.2, hp⟩)) := by
  rw [walkStep, dif_pos hp]

/-- Moving one particle from `x ∉ Z` into `Z` lowers the number of particles outside `Z` by one. -/
theorem sum_outside_step [Fintype V] {Z : Set V} [DecidablePred (· ∉ Z)] (σ : V → ℕ) (x z : V) (hx : x ∉ Z)
    (hz : z ∈ Z) (h1 : 1 ≤ σ x) :
    ∑ v ∈ Finset.univ.filter (· ∉ Z), (σ - (Pi.single x 1 : V → ℕ) + (Pi.single z 1 : V → ℕ) : V → ℕ) v + 1 =
      ∑ v ∈ Finset.univ.filter (· ∉ Z), σ v := by
  have hF : ∀ v ∈ Finset.univ.filter (· ∉ Z),
      (σ - (Pi.single x 1 : V → ℕ) + (Pi.single z 1 : V → ℕ) : V → ℕ) v = σ v - (Pi.single x 1 : V → ℕ) v := by
    intro v hv
    have hvz : v ≠ z := fun h => (Finset.mem_filter.1 hv).2 (h ▸ hz)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply, if_neg hvz, add_zero]
  have hG : ∀ v ∈ Finset.univ.filter (· ∉ Z),
      σ v - (Pi.single x 1 : V → ℕ) v + (Pi.single x 1 : V → ℕ) v = σ v := by
    intro v _
    by_cases hvx : v = x
    · subst hvx
      simp only [Pi.single_eq_same]
      omega
    · simp only [Pi.single_apply, if_neg hvx]
      omega
  have hsum : ∑ v ∈ Finset.univ.filter (· ∉ Z), (σ v - (Pi.single x 1 : V → ℕ) v) +
      ∑ v ∈ Finset.univ.filter (· ∉ Z), (Pi.single x 1 : V → ℕ) v =
        ∑ v ∈ Finset.univ.filter (· ∉ Z), σ v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hG
  have hδ : ∑ v ∈ Finset.univ.filter (· ∉ Z), (Pi.single x 1 : V → ℕ) v = 1 := by
    simp [Pi.single_apply, hx]
  rw [Finset.sum_congr rfl hF]
  omega

/-- Walking one particle from `x ∉ Z` for `n` steps (while it stays outside `Z`) is a legal actuation list that moves
that particle and updates the rotors as `walkStep` does. -/
theorem exists_isLegalAct_walk {Z : Set V} (s : G.PRState Z) (x : V) (hx1 : 1 ≤ s.σ x) (n : ℕ)
    (hn : ∀ k < n, (G.walkStep^[k] (s.ρ, x)).2 ∉ Z) :
    ∃ l, G.IsLegalAct s l ∧
      G.actuateList s l = ⟨s.σ - Pi.single x 1 + Pi.single (G.walkStep^[n] (s.ρ, x)).2 1, (G.walkStep^[n] (s.ρ, x)).1⟩ := by
  induction n with
  | zero =>
    refine ⟨[], trivial, ?_⟩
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
    obtain ⟨l, hl, hlst⟩ := ih hn'
    have hy : (G.walkStep^[n] (s.ρ, x)).2 ∉ Z := hn n (by omega)
    have h1 : 1 ≤ (G.actuateList s l).σ (G.walkStep^[n] (s.ρ, x)).2 := by
      rw [hlst]
      dsimp only
      rw [Pi.add_apply, Pi.single_eq_same]
      omega
    refine ⟨l ++ [⟨(G.walkStep^[n] (s.ρ, x)).2, hy⟩], (G.isLegalAct_append s l _).2 ⟨hl, ?_⟩, ?_⟩
    · simp only [IsLegalAct, and_true]
      exact h1
    · rw [actuateList_append, hlst, actuateList_cons, actuateList_nil, Function.iterate_succ_apply',
        walkStep_eq_of_mem G _ hy]
      apply PRState.ext
      · funext z
        simp only [actuate, Pi.add_apply, Pi.sub_apply]
        omega
      · rfl

theorem exists_isLegalAct_isStable [Fintype V] (Z : Set V) (hZ : Z.Nonempty)
    (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) (s : G.PRState Z) :
    ∃ l, G.IsLegalAct s l ∧ (G.actuateList s l).IsStable := by
  classical
  suffices H : ∀ k : ℕ, ∀ t : G.PRState Z, ∑ v ∈ Finset.univ.filter (· ∉ Z), t.σ v ≤ k →
      ∃ l, G.IsLegalAct t l ∧ (G.actuateList t l).IsStable from H _ s le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro t ht
    by_cases hex : ∃ x, x ∉ Z ∧ 1 ≤ t.σ x
    · obtain ⟨x, hx, hx1⟩ := hex
      have hreach := G.exists_iterate_walkStep_mem Z hZ hpath t.ρ x
      have hn : ∀ j < Nat.find hreach, (G.walkStep^[j] (t.ρ, x)).2 ∉ Z :=
        fun j hj => Nat.find_min hreach hj
      obtain ⟨l₁, hl₁, hact₁⟩ := G.exists_isLegalAct_walk t x hx1 (Nat.find hreach) hn
      have hz : (G.walkStep^[Nat.find hreach] (t.ρ, x)).2 ∈ Z := Nat.find_spec hreach
      have hsum : ∑ v ∈ Finset.univ.filter (· ∉ Z), (G.actuateList t l₁).σ v + 1 =
          ∑ v ∈ Finset.univ.filter (· ∉ Z), t.σ v := by
        rw [hact₁]
        exact sum_outside_step t.σ x _ hx hz hx1
      obtain ⟨l₂, hl₂, hst₂⟩ :=
        ih (∑ v ∈ Finset.univ.filter (· ∉ Z), (G.actuateList t l₁).σ v) (by omega) (G.actuateList t l₁) le_rfl
      exact ⟨l₁ ++ l₂, (G.isLegalAct_append t l₁ l₂).2 ⟨hl₁, hl₂⟩, by rw [actuateList_append]; exact hst₂⟩
    · refine ⟨[], trivial, ?_⟩
      intro v hv
      by_contra hc
      simp only [actuateList_nil] at hc
      exact hex ⟨v, hv, by omega⟩

theorem exists_routesTo [Fintype V] (Z : Set V) (hZ : Z.Nonempty) (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z)
    (σ : V → ℕ) (ρ : G.RotorConfig Z) : ∃ ρ', G.RoutesTo σ ρ ρ' := by
  obtain ⟨l, hl, hs⟩ := G.exists_isLegalAct_isStable Z hZ hpath ⟨σ, ρ⟩
  refine ⟨(G.actuateList ⟨σ, ρ⟩ l).ρ, ?_⟩
  unfold RoutesTo
  exact ⟨l, hl, hs, rfl⟩

end LaplacianGrowth.Digraph
