import LaplacianGrowth.Rotor.Circuit

/-!
# Directed forests toward a set; sorting the out-edges (tools for `p.circuitconverse`, Step 1)

`chapter-rotor-basic.tex`, lines 1126-1131: "choose the cyclic order so that the edges from `y` into `S_n` are consecutive",
and "the vertices in `S_{n+1} ∖ (S_n ∪ ∂S_n)` form a directed forest pointing towards `S_n ∪ ∂S_n`. This is possible
because `S_{n+1}` is connected."
-/

namespace LaplacianGrowth

/-- Helper: if `k` indices satisfy `P`, some permutation of `Fin m` lists them first. -/
theorem forest_perm_of_card (m k : ℕ) (P : Fin m → Prop) [DecidablePred P]
    (hA : Fintype.card {a // P a} = k) :
    ∃ π : Equiv.Perm (Fin m), ∀ i, P (π i) ↔ (i : ℕ) < k := by
  have hkm : k ≤ m := by
    have h := Fintype.card_subtype_le P
    rw [hA, Fintype.card_fin] at h
    exact h
  have hB : Fintype.card {a // ¬ P a} = m - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hA]
  let e1 : {a // P a} ≃ Fin k := Fintype.equivFinOfCardEq hA
  let e2 : {a // ¬ P a} ≃ Fin (m - k) := Fintype.equivFinOfCardEq hB
  let J : Fin (k + (m - k)) ≃ Fin m := finCongr (by omega)
  let F : Fin (k + (m - k)) ≃ Fin k ⊕ Fin (m - k) := finSumFinEquiv.symm
  let H : Fin k ⊕ Fin (m - k) ≃ Fin m := (Equiv.sumCongr e1 e2).symm.trans (Equiv.sumCompl P)
  let E : Equiv.Perm (Fin m) := J.symm.trans (F.trans H)
  refine ⟨E, fun i => ?_⟩
  have hi : (i : ℕ) < m := i.isLt
  by_cases h : (i : ℕ) < k
  · have hF : F (J.symm i) = Sum.inl ⟨i, h⟩ := by
      show finSumFinEquiv.symm (J.symm i) = _
      rw [Equiv.symm_apply_eq]
      exact Fin.ext rfl
    have hE : E i = (e1.symm ⟨i, h⟩ : {a // P a}).1 := by
      show H (F (J.symm i)) = _
      rw [hF]
      rfl
    have hP : P (E i) := by
      rw [hE]
      exact (e1.symm ⟨i, h⟩).2
    exact iff_of_true hP h
  · have hF : F (J.symm i) = Sum.inr ⟨(i : ℕ) - k, by omega⟩ := by
      show finSumFinEquiv.symm (J.symm i) = _
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      show (i : ℕ) = k + ((i : ℕ) - k)
      omega
    have hE : E i = (e2.symm ⟨(i : ℕ) - k, by omega⟩ : {a // ¬ P a}).1 := by
      show H (F (J.symm i)) = _
      rw [hF]
      rfl
    have hNP : ¬ P (E i) := by
      rw [hE]
      exact (e2.symm ⟨(i : ℕ) - k, by omega⟩).2
    exact iff_of_false hNP h

/-- A permutation of `Fin m` listing the indices satisfying `P` first. -/
theorem exists_perm_fin_prop_first (m : ℕ) (P : Fin m → Prop) [DecidablePred P] :
    ∃ π : Equiv.Perm (Fin m), ∀ i, P (π i) ↔ (i : ℕ) < (Finset.univ.filter P).card :=
  forest_perm_of_card m _ P (Fintype.card_subtype P)

namespace Digraph

/-- `forest_good G R T n x`: some path of `n` steps from `x` ends in `T`, and every vertex on it lies in `R`. -/
def forest_good {V : Type*} (G : Digraph V) (R T : Set V) : ℕ → V → Prop
  | 0, x => x ∈ R ∧ x ∈ T
  | n + 1, x => x ∈ R ∧ ∃ y, G.Adj x y ∧ forest_good G R T n y

theorem forest_good_zero {V : Type*} (G : Digraph V) (R T : Set V) (x : V) :
    forest_good G R T 0 x ↔ x ∈ R ∧ x ∈ T := Iff.rfl

theorem forest_good_succ {V : Type*} (G : Digraph V) (R T : Set V) (n : ℕ) (x : V) :
    forest_good G R T (n + 1) x ↔ x ∈ R ∧ ∃ y, G.Adj x y ∧ forest_good G R T n y := Iff.rfl

theorem forest_good_mem {V : Type*} {G : Digraph V} {R T : Set V} {n : ℕ} {x : V}
    (h : forest_good G R T n x) : x ∈ R := by
  cases n with
  | zero => exact ((forest_good_zero G R T x).1 h).1
  | succ n => exact ((forest_good_succ G R T n x).1 h).1

/-- The least number of steps from `x` into `T`, staying in `R`. -/
noncomputable def forest_dist {V : Type*} (G : Digraph V) (R T : Set V) (x : V) : ℕ :=
  sInf {n | forest_good G R T n x}

theorem forest_dist_le {V : Type*} {G : Digraph V} {R T : Set V} {n : ℕ} {x : V}
    (h : forest_good G R T n x) : forest_dist G R T x ≤ n :=
  Nat.sInf_le (s := {n | forest_good G R T n x}) h

theorem forest_dist_good {V : Type*} {G : Digraph V} {R T : Set V} {x : V}
    (h : ∃ n, forest_good G R T n x) : forest_good G R T (forest_dist G R T x) x :=
  Nat.sInf_mem (s := {n | forest_good G R T n x}) h

/-- In a connected region `R` containing `t ∈ T`, every vertex of `R` has a path into `T` inside `R`. -/
theorem forest_exists_good {V : Type*} {G : Digraph V} {R T : Set V}
    (hR : G.IsConnectedSet R) {t : V} (htT : t ∈ T) (htR : t ∈ R) :
    ∀ x ∈ R, ∃ n, forest_good G R T n x := by
  intro x hx
  have key : ∀ a, Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ G.Adj a b) a t →
      ∃ n, forest_good G R T n a := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, (forest_good_zero G R T t).2 ⟨htR, htT⟩⟩
    | head hstep _ ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨haR, _, hac⟩ := hstep
      exact ⟨n + 1, (forest_good_succ G R T n _).2 ⟨haR, _, hac, hn⟩⟩
  exact key x (hR x hx t htR)

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- In a connected region `R` containing a vertex of the target `T`, each vertex of `R ∖ T` has a parent: a neighbour in `R`,
such that following parents from any vertex of `R ∖ T` stays in `R` and reaches `T`. -/
theorem exists_parent_toward (R T : Set V) (hR : G.IsConnectedSet R) (hT : (T ∩ R).Nonempty) :
    ∃ par : V → V, (∀ x ∈ R, x ∉ T → G.Adj x (par x) ∧ par x ∈ R) ∧
      ∀ x ∈ R, ∃ k, par^[k] x ∈ T ∧ ∀ j ≤ k, par^[j] x ∈ R := by
  obtain ⟨t, htT, htR⟩ := hT
  have hex : ∀ x ∈ R, ∃ n, forest_good G R T n x :=
    forest_exists_good hR htT htR
  -- one step of a shortest path: a neighbour in `R` one step closer to `T`
  have hstep : ∀ x : V, ∃ y : V, x ∈ R → x ∉ T →
      G.Adj x y ∧ y ∈ R ∧ forest_dist G R T y < forest_dist G R T x := by
    intro x
    by_cases hx : x ∈ R ∧ x ∉ T
    · obtain ⟨hxR, hxT⟩ := hx
      have hg : forest_good G R T (forest_dist G R T x) x := forest_dist_good (hex x hxR)
      have hpos : forest_dist G R T x ≠ 0 := by
        intro h0
        rw [h0, forest_good_zero] at hg
        exact hxT hg.2
      obtain ⟨m, hm⟩ : ∃ m, forest_dist G R T x = m + 1 := ⟨forest_dist G R T x - 1, by omega⟩
      rw [hm, forest_good_succ] at hg
      obtain ⟨_, y, hxy, hgy⟩ := hg
      refine ⟨y, fun _ _ => ⟨hxy, forest_good_mem hgy, ?_⟩⟩
      have hle : forest_dist G R T y ≤ m := forest_dist_le hgy
      omega
    · exact ⟨x, fun h1 h2 => absurd ⟨h1, h2⟩ hx⟩
  choose par hpar using hstep
  refine ⟨par, fun x hx hxT => ⟨(hpar x hx hxT).1, (hpar x hx hxT).2.1⟩, ?_⟩
  -- induction on a bound for the distance to `T`
  have main : ∀ n : ℕ, ∀ x ∈ R, forest_dist G R T x ≤ n →
      ∃ k, par^[k] x ∈ T ∧ ∀ j ≤ k, par^[j] x ∈ R := by
    intro n
    induction n with
    | zero =>
      intro x hx hd
      have hg : forest_good G R T (forest_dist G R T x) x := forest_dist_good (hex x hx)
      have h0 : forest_dist G R T x = 0 := by omega
      rw [h0, forest_good_zero] at hg
      refine ⟨0, hg.2, fun j hj => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hx
    | succ n ih =>
      intro x hx hd
      by_cases hxT : x ∈ T
      · refine ⟨0, hxT, fun j hj => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hx
      · obtain ⟨_, hpR, hlt⟩ := hpar x hx hxT
        obtain ⟨k, hk, hkR⟩ := ih (par x) hpR (by omega)
        refine ⟨k + 1, ?_, fun j hj => ?_⟩
        · rw [Function.iterate_succ_apply]
          exact hk
        · cases j with
          | zero => simpa using hx
          | succ j =>
            rw [Function.iterate_succ_apply]
            exact hkR j (by omega)
  intro x hx
  exact main (forest_dist G R T x) x hx le_rfl

end Digraph

end LaplacianGrowth
