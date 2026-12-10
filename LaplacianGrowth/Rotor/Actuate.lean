import LaplacianGrowth.Rotor.Basic

/-!
# Actuation lists: rotors and particles after a sequence of actuations

The rotor at `v` after `l` depends only on how often `v` actuated; the `j`-th departure from `v` (counting from `0`) goes
along the out-edge `finRotate^[j + 1] (ρ v)`, so particle counts are given by the departure counts `nu` (the book's
`ν_k(v, x)`, proof of `l.abelian-rotor`, line 168).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V) {Z : Set V}

@[simp] theorem actuateList_nil (s : G.PRState Z) : G.actuateList s [] = s := rfl

@[simp] theorem actuateList_cons (s : G.PRState Z) (v : {v : V // v ∉ Z}) (l : List {v : V // v ∉ Z}) :
    G.actuateList s (v :: l) = G.actuateList (G.actuate s v) l := rfl

theorem actuateList_append (s : G.PRState Z) (l₁ l₂ : List {v : V // v ∉ Z}) :
    G.actuateList s (l₁ ++ l₂) = G.actuateList (G.actuateList s l₁) l₂ := by
  unfold actuateList
  exact List.foldl_append

theorem isLegalAct_append (s : G.PRState Z) (l₁ l₂ : List {v : V // v ∉ Z}) :
    G.IsLegalAct s (l₁ ++ l₂) ↔ G.IsLegalAct s l₁ ∧ G.IsLegalAct (G.actuateList s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => simp [IsLegalAct]
  | cons v l ih => simp only [List.cons_append, IsLegalAct, actuateList_cons, ih, and_assoc]

/-- The rotors after `l` depend only on the counts. -/
theorem actuateList_ρ (s : G.PRState Z) (l : List {v : V // v ∉ Z}) (v : {v : V // v ∉ Z}) :
    (G.actuateList s l).ρ v = (finRotate _)^[l.count v] (s.ρ v) := by
  induction l generalizing s with
  | nil => simp
  | cons w l ih =>
    have hρ : (G.actuate s w).ρ = G.advance s.ρ w := rfl
    rw [actuateList_cons, ih, hρ]
    by_cases hvw : v = w
    · subst hvw
      simp [advance, Function.iterate_succ_apply]
    · have hvw' : ¬ (w.1 = v.1) := fun h => hvw (Subtype.ext h.symm)
      simp [advance, hvw, hvw', List.count_cons]

/-- The number of the first `k` departures from `v` (rotor `r` at the start) that go to `x`. -/
def nu (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (k : ℕ) (x : V) : ℕ :=
  ((List.range k).filter (fun j => G.head v.1 ((finRotate _)^[j + 1] r) = x)).length

theorem nu_zero (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (x : V) : G.nu v r 0 x = 0 := by
  simp [nu]

theorem nu_succ (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (k : ℕ) (x : V) :
    G.nu v r (k + 1) x = G.nu v r k x + if G.head v.1 ((finRotate _)^[k + 1] r) = x then 1 else 0 := by
  unfold nu
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  split_ifs <;> simp_all

theorem nu_mono (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (x : V) : Monotone (fun k => G.nu v r k x) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show G.nu v r k x ≤ G.nu v r (k + 1) x
  rw [nu_succ]
  exact Nat.le_add_right _ _

theorem advance_actuateList (s : G.PRState Z) (l : List {v : V // v ∉ Z}) (v : {v : V // v ∉ Z}) :
    G.advance (G.actuateList s l).ρ v v = (finRotate _)^[l.count v + 1] (s.ρ v) := by
  simp [advance, actuateList_ρ, Function.iterate_succ_apply']

theorem sigma_actuate (t : G.PRState Z) (v : {v : V // v ∉ Z}) (hv : 1 ≤ t.σ v.1) (x : V) :
    ((G.actuate t v).σ x : ℤ) =
      t.σ x - (if x = v.1 then 1 else 0) + (if G.head v.1 (G.advance t.ρ v v) = x then 1 else 0) := by
  simp only [actuate, Pi.add_apply, Pi.sub_apply, Pi.single_apply,
    eq_comm (a := G.head v.1 (G.advance t.ρ v v))]
  rcases eq_or_ne x v.1 with hxv | hxv
  · subst hxv
    split_ifs <;> omega
  · simp only [hxv, if_false, sub_zero]
    split_ifs <;> omega

open Classical in
theorem actuateList_σ_aux (s : G.PRState Z) (x : V) (l : List {v : V // v ∉ Z}) :
    G.IsLegalAct s l → ∀ S : Finset {v : V // v ∉ Z}, (∀ u ∈ l, u ∈ S) →
      ((G.actuateList s l).σ x : ℤ) =
        s.σ x - (if hx : x ∉ Z then (l.count ⟨x, hx⟩ : ℤ) else 0) +
          ∑ v ∈ S, (G.nu v (s.ρ v) (l.count v) x : ℤ) := by
  induction l using List.reverseRecOn with
  | nil =>
    intro _ S _
    simp [nu_zero]
  | append_singleton pre v ih =>
    intro hl S hS
    obtain ⟨hpre, hv⟩ := (G.isLegalAct_append s pre [v]).1 hl
    have h1 : 1 ≤ (G.actuateList s pre).σ v.1 := by
      simp only [IsLegalAct, and_true] at hv
      exact hv
    have hT : G.actuateList s (pre ++ [v]) = G.actuate (G.actuateList s pre) v := by
      rw [actuateList_append]
      rfl
    have hI := ih hpre S (fun _ hu => hS _ (List.mem_append_left _ hu))
    have hvS : v ∈ S := hS v (List.mem_append_right _ (List.mem_singleton_self v))
    have hsum : ∑ u ∈ S, (G.nu u (s.ρ u) ((pre ++ [v]).count u) x : ℤ) =
        ∑ u ∈ S, (G.nu u (s.ρ u) (pre.count u) x : ℤ) +
          (if G.head v.1 ((finRotate _)^[pre.count v + 1] (s.ρ v)) = x then 1 else 0) := by
      have key : ∀ u ∈ S, (G.nu u (s.ρ u) ((pre ++ [v]).count u) x : ℤ) =
          (G.nu u (s.ρ u) (pre.count u) x : ℤ) +
            (if u = v then (if G.head v.1 ((finRotate _)^[pre.count v + 1] (s.ρ v)) = x then 1 else 0) else 0) := by
        intro u _
        by_cases huv : u = v
        · subst huv
          simp [List.count_append, nu_succ]
        · simp [List.count_append, huv, Ne.symm huv]
      rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq' S v, if_pos hvS]
    have hcnt : (if hx : x ∉ Z then (((pre ++ [v]).count ⟨x, hx⟩ : ℕ) : ℤ) else 0) =
        (if hx : x ∉ Z then ((pre.count ⟨x, hx⟩ : ℕ) : ℤ) else 0) + (if x = v.1 then 1 else 0) := by
      by_cases hx : x ∈ Z
      · have hxv : x ≠ v.1 := fun h => v.2 (h ▸ hx)
        simp [hx, hxv]
      · simp only [hx, not_false_eq_true, dite_true]
        by_cases hxv : x = v.1
        · subst hxv
          simp [List.count_append]
        · simp [List.count_append, hxv, Subtype.ext_iff, eq_comm]
    rw [hT, G.sigma_actuate (G.actuateList s pre) v h1 x, advance_actuateList, hI, hsum, hcnt]
    ring

open Classical in
/-- Particles after a legal sequence: start, minus departures, plus arrivals. -/
theorem actuateList_σ (s : G.PRState Z) (l : List {v : V // v ∉ Z}) (hl : G.IsLegalAct s l) (x : V) :
    ((G.actuateList s l).σ x : ℤ) =
      s.σ x - (if hx : x ∉ Z then (l.count ⟨x, hx⟩ : ℤ) else 0) +
        ∑ v ∈ l.toFinset, (G.nu v (s.ρ v) (l.count v) x : ℤ) :=
  G.actuateList_σ_aux s x l hl l.toFinset (fun _ hu => List.mem_toFinset.mpr hu)

end LaplacianGrowth.Digraph
