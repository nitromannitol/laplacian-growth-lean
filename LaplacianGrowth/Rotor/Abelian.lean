import LaplacianGrowth.Rotor.Actuate

/-!
# The abelian property of rotor walk (`l.abelian-rotor`)

`chapter-rotor-basic.tex` at 65beea4, lines 163-178. (a), lines 164-173 (`count_le_of_isLegalAct`, `count_le_all_aux`):
the first actuation of the second sequence that exceeds the count of the first, at `x`; every vertex has sent `x` at
most as many particles, so `x` holds none and the actuation is not legal. (b), lines 175-177
(`actuateList_eq_of_isStable`): (a) both ways; the counts determine rotors and particles.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V) {Z : Set V}

/-- Helper for `count_le_of_isLegalAct`, for all vertices at once (the induction needs every count of the prefix). -/
theorem count_le_all_aux (s : G.PRState Z) (xs : List {v : V // v ∉ Z}) (hxs : G.IsLegalAct s xs)
    (hst : (G.actuateList s xs).IsStable) (ys : List {v : V // v ∉ Z}) :
    G.IsLegalAct s ys → ∀ w, ys.count w ≤ xs.count w := by
  induction ys using List.reverseRecOn with
  | nil => intro _ w; simp
  | append_singleton pre y ih =>
    intro hys
    obtain ⟨hpre, hy⟩ := (G.isLegalAct_append s pre [y]).1 hys
    have hpre' : ∀ w, pre.count w ≤ xs.count w := ih hpre
    have h1 : 1 ≤ (G.actuateList s pre).σ y.1 := by
      simp only [IsLegalAct, and_true] at hy
      exact hy
    have hlt : pre.count y < xs.count y := by
      by_contra hcon
      have heq : pre.count y = xs.count y := le_antisymm (hpre' y) (by omega)
      have hS1 : ∀ u ∈ pre, u ∈ (xs ++ pre).toFinset := fun u hu => by simp [hu]
      have hS2 : ∀ u ∈ xs, u ∈ (xs ++ pre).toFinset := fun u hu => by simp [hu]
      have e1 := G.actuateList_σ_aux s y.1 pre hpre _ hS1
      have e2 := G.actuateList_σ_aux s y.1 xs hxs _ hS2
      have hmono : ∑ u ∈ (xs ++ pre).toFinset, (G.nu u (s.ρ u) (pre.count u) y.1 : ℤ) ≤
          ∑ u ∈ (xs ++ pre).toFinset, (G.nu u (s.ρ u) (xs.count u) y.1 : ℤ) :=
        Finset.sum_le_sum fun u _ => Nat.cast_le.mpr (G.nu_mono u (s.ρ u) y.1 (hpre' u))
      rw [dif_pos y.2] at e1
      rw [dif_pos y.2] at e2
      have heq' : pre.count ⟨y.1, y.2⟩ = xs.count ⟨y.1, y.2⟩ := heq
      rw [heq'] at e1
      have h1' : (1 : ℤ) ≤ ((G.actuateList s pre).σ y.1 : ℤ) := by exact_mod_cast h1
      have h0 : ((G.actuateList s xs).σ y.1 : ℤ) = 0 := by exact_mod_cast hst y.1 y.2
      linarith
    intro w
    rw [List.count_append]
    by_cases hw : w = y
    · rw [hw, List.count_singleton_self]
      omega
    · have hz : [y].count w = 0 := List.count_eq_zero.2 (fun h => hw (List.mem_singleton.1 h))
      have hpw := hpre' w
      omega

/-- (a): if a legal sequence `xs` ends stable, a legal sequence `ys` actuates each vertex at most as often. -/
theorem count_le_of_isLegalAct (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z}) (hxs : G.IsLegalAct s xs)
    (hst : (G.actuateList s xs).IsStable) (hys : G.IsLegalAct s ys) (v : {v : V // v ∉ Z}) :
    ys.count v ≤ xs.count v :=
  G.count_le_all_aux s xs hxs hst ys hys v

/-- (b): two legal sequences that both end stable end at the same state. -/
theorem actuateList_eq_of_isStable (s : G.PRState Z) (xs ys : List {v : V // v ∉ Z}) (hxs : G.IsLegalAct s xs)
    (hys : G.IsLegalAct s ys) (hstx : (G.actuateList s xs).IsStable) (hsty : (G.actuateList s ys).IsStable) :
    G.actuateList s xs = G.actuateList s ys := by
  have hc : ∀ v, xs.count v = ys.count v := fun v =>
    le_antisymm (G.count_le_of_isLegalAct s ys xs hys hsty hxs v)
      (G.count_le_of_isLegalAct s xs ys hxs hstx hys v)
  apply PRState.ext
  · funext x
    have hS1 : ∀ u ∈ xs, u ∈ (xs ++ ys).toFinset := fun u hu => by simp [hu]
    have hS2 : ∀ u ∈ ys, u ∈ (xs ++ ys).toFinset := fun u hu => by simp [hu]
    have e1 := G.actuateList_σ_aux s x xs hxs _ hS1
    have e2 := G.actuateList_σ_aux s x ys hys _ hS2
    have h : ((G.actuateList s xs).σ x : ℤ) = ((G.actuateList s ys).σ x : ℤ) := by
      rw [e1, e2]
      simp only [hc]
    exact_mod_cast h
  · funext v
    rw [actuateList_ρ, actuateList_ρ, hc v]

end LaplacianGrowth.Digraph
