import Mathlib

/-!
# First-return maps of permutations

For a permutation `π` of a finite type and a set `A`, sending `a ∈ A` to the first later point of its orbit in `A` is a
permutation of `A`. (Used for `l.bij`: the particle addition operator is a first-return map of rotor walk.)
-/

namespace LaplacianGrowth

/-- First return time to `A` of `x` under `σ`: the least `k ≥ 1` with `σ^[k] x ∈ A`.
Meaningful for `x` whose orbit meets `A` (see `firstReturnTime_spec`). -/
noncomputable def firstReturnTime {X : Type*} (σ : Equiv.Perm X) (A : Set X) (x : X) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ σ^[k] x ∈ A}

/-- Every point of a permutation returns to itself after `orderOf σ` steps. -/
lemma firstReturn_iterate_orderOf {X : Type*} (σ : Equiv.Perm X) (x : X) : σ^[orderOf σ] x = x := by
  rw [Equiv.Perm.iterate_eq_pow]
  simp

/-- For `a ∈ A` (and `X` finite), the first return time is at least `1` and the return point lies in `A`. -/
lemma firstReturnTime_spec {X : Type*} [Finite X] (σ : Equiv.Perm X) (A : Set X) {a : X} (ha : a ∈ A) :
    1 ≤ firstReturnTime σ A a ∧ σ^[firstReturnTime σ A a] a ∈ A := by
  have hne : ({k : ℕ | 1 ≤ k ∧ σ^[k] a ∈ A} : Set ℕ).Nonempty :=
    ⟨orderOf σ, orderOf_pos σ, by rw [firstReturn_iterate_orderOf]; exact ha⟩
  exact Nat.sInf_mem hne

/-- No point strictly before the first return time lies in `A`. -/
lemma notMem_of_lt_firstReturnTime {X : Type*} (σ : Equiv.Perm X) (A : Set X) (a : X) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j < firstReturnTime σ A a) : σ^[j] a ∉ A := by
  intro h
  have hle : firstReturnTime σ A a ≤ j := Nat.sInf_le ⟨hj1, h⟩
  omega

/-- Walking back `j ≤ k` steps from `σ^[k] a` is walking `k - j` steps forward from `a`. -/
lemma firstReturn_symm_iterate_iterate {X : Type*} (σ : Equiv.Perm X) (a : X) {j k : ℕ} (hj : j ≤ k) :
    σ.symm^[j] (σ^[k] a) = σ^[k - j] a := by
  obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
  rw [Nat.add_sub_cancel_left, Function.iterate_add_apply]
  exact Function.LeftInverse.iterate (show Function.LeftInverse σ.symm σ from σ.symm_apply_apply) j _

lemma firstReturn_symm_iterate_comp {X : Type*} (σ : Equiv.Perm X) (n : ℕ) (x : X) :
    σ.symm^[n] (σ^[n] x) = x :=
  Function.LeftInverse.iterate (show Function.LeftInverse σ.symm σ from σ.symm_apply_apply) n x

lemma firstReturn_iterate_symm_comp {X : Type*} (σ : Equiv.Perm X) (n : ℕ) (x : X) :
    σ^[n] (σ.symm^[n] x) = x :=
  Function.LeftInverse.iterate (show Function.LeftInverse σ σ.symm from σ.apply_symm_apply) n x

/-- Reversing the first-return walk: from `b = σ^[k] a` with `k` the first return time of `a`, walking back under
`σ.symm` first returns to `A` at the same time `k`, landing on `a`. -/
lemma firstReturnTime_symm_iterate {X : Type*} [Finite X] (σ : Equiv.Perm X) (A : Set X) {a : X} (ha : a ∈ A) :
    firstReturnTime σ.symm A (σ^[firstReturnTime σ A a] a) = firstReturnTime σ A a := by
  obtain ⟨h1, h2⟩ := firstReturnTime_spec σ A ha
  have hle : firstReturnTime σ.symm A (σ^[firstReturnTime σ A a] a) ≤ firstReturnTime σ A a :=
    Nat.sInf_le ⟨h1, by rw [firstReturn_symm_iterate_comp]; exact ha⟩
  refine le_antisymm hle ?_
  by_contra hlt
  have hlt' : firstReturnTime σ.symm A (σ^[firstReturnTime σ A a] a) < firstReturnTime σ A a := not_le.mp hlt
  obtain ⟨ht1, ht2⟩ := firstReturnTime_spec σ.symm A h2
  rw [firstReturn_symm_iterate_iterate σ a hlt'.le] at ht2
  exact notMem_of_lt_firstReturnTime σ A a (by omega) (by omega) ht2

/-- The first-return map of `σ` on `A`. -/
noncomputable def firstReturnMap {X : Type*} [Finite X] (σ : Equiv.Perm X) (A : Set X) (a : A) : A :=
  ⟨σ^[firstReturnTime σ A a.1] a.1, (firstReturnTime_spec σ A a.2).2⟩

theorem exists_firstReturn_equiv {X : Type*} [Finite X] (π : Equiv.Perm X) (A : Set X) :
    ∃ e : A ≃ A, ∀ a : A, ∃ k, 1 ≤ k ∧ (π^[k] a.1 = (e a).1) ∧ ∀ j, 1 ≤ j → j < k → π^[j] a.1 ∉ A := by
  refine ⟨⟨firstReturnMap π A, firstReturnMap π.symm A, ?_, ?_⟩, ?_⟩
  · intro b
    apply Subtype.ext
    have h := firstReturnTime_symm_iterate π A b.2
    show π.symm^[firstReturnTime π.symm A (π^[firstReturnTime π A b.1] b.1)]
        (π^[firstReturnTime π A b.1] b.1) = b.1
    rw [h, firstReturn_symm_iterate_comp]
  · intro b
    apply Subtype.ext
    have h := firstReturnTime_symm_iterate π.symm A b.2
    rw [Equiv.symm_symm] at h
    show π^[firstReturnTime π A (π.symm^[firstReturnTime π.symm A b.1] b.1)]
        (π.symm^[firstReturnTime π.symm A b.1] b.1) = b.1
    rw [h, firstReturn_iterate_symm_comp]
  · intro a
    exact ⟨firstReturnTime π A a.1, (firstReturnTime_spec π A a.2).1, rfl,
      fun j hj1 hj => notMem_of_lt_firstReturnTime π A a.1 hj1 hj⟩

end LaplacianGrowth
