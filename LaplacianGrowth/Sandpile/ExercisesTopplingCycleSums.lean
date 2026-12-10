import LaplacianGrowth.Sandpile.ExercisesTopplingDefs
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The reflection process on a cycle: the sequence of partial sums

Exercise `x.pentagon.problem` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2379-2391), first paragraph of its
solution (`chapter-solutions.tex`, lines 3936-3941): "Extend the labels periodically by `a_{i+N} = a_i`, and let
`p_0 = 0` and `p_i - p_{i-1} = a_i` for every integer `i`, so that `p_{i+N} = p_i + S`. If `a_i < 0`, then the
replacement centered at `a_i` swaps `p_{i-1+kN}` and `p_{i+kN}` for every integer `k`."

* `IsLift p a`: `p_i - p_{i-1} = a_i` for every integer `i`, the labels being extended periodically through the cast
  `ℤ → ZMod N`;
* `liftAux a`: the sequence with `p_0 = 0`; `isLift_liftAux`;
* `IsLift.add_period`: `p_{i+N} = p_i + S`;
* `swapAt c`: the map `φ` of the integers that exchanges `i - 1 + kN` and `i + kN` for every `k`, where `i` has class `c`;
* `IsLift.comp_swapAt`: the replacement centered at `c` turns `p` into `p ∘ φ`.
-/

namespace LaplacianGrowth.CycleReflection

variable {N : ℕ}

theorem cast_pred (j : ℤ) : ((j - 1 : ℤ) : ZMod N) = (j : ZMod N) - 1 := by
  rw [Int.cast_sub, Int.cast_one]

theorem cast_succ (j : ℤ) : ((j + 1 : ℤ) : ZMod N) = (j : ZMod N) + 1 := by
  rw [Int.cast_add, Int.cast_one]

theorem cast_add_period (j : ℤ) : ((j + N : ℤ) : ZMod N) = (j : ZMod N) := by
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]

/-- On a cycle with at least three vertices, `1 ≠ 0` in `ZMod N`. -/
theorem one_ne_zero_of_three_le (hN : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  intro h
  have h' : ((1 : ℕ) : ZMod N) = 0 := by rw [Nat.cast_one]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

/-- On a cycle with at least three vertices, `2 ≠ 0` in `ZMod N`: the two neighbors of a vertex are distinct. -/
theorem two_ne_zero_of_three_le (hN : 3 ≤ N) : (2 : ZMod N) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod N) = 0 := by rw [Nat.cast_ofNat]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by omega) h'
  omega

theorem reflect_of_adj (a : ZMod N → ℝ) {c x : ZMod N} (hx : x ≠ c) (ho : x = c - 1 ∨ x = c + 1) :
    reflect a c x = a x + a c := by
  unfold reflect
  rw [if_neg hx, if_pos ho]

theorem reflect_of_ne (a : ZMod N → ℝ) {c x : ZMod N} (hx : x ≠ c) (ho : ¬(x = c - 1 ∨ x = c + 1)) :
    reflect a c x = a x := by
  unfold reflect
  rw [if_neg hx, if_neg ho]

/-- `p_i - p_{i-1} = a_i` for every integer `i`, with the labels extended periodically
(`chapter-solutions.tex`, lines 3937-3939). -/
def IsLift (p : ℤ → ℝ) (a : ZMod N → ℝ) : Prop :=
  ∀ i : ℤ, p i - p (i - 1) = a (i : ZMod N)

/-- The sequence with `p_0 = 0` and `p_i - p_{i-1} = a_i` (`chapter-solutions.tex`, lines 3938-3939). -/
noncomputable def liftAux (a : ZMod N → ℝ) (i : ℤ) : ℝ :=
  if 0 ≤ i then ∑ k ∈ Finset.range i.toNat, a ((k : ZMod N) + 1)
  else -∑ k ∈ Finset.range (-i).toNat, a (-(k : ZMod N))

theorem liftAux_natCast (a : ZMod N → ℝ) (n : ℕ) :
    liftAux a (n : ℤ) = ∑ k ∈ Finset.range n, a ((k : ZMod N) + 1) := by
  rw [liftAux, if_pos (Int.natCast_nonneg n), Int.toNat_natCast]

theorem liftAux_neg (a : ZMod N → ℝ) (n : ℕ) :
    liftAux a (-(n : ℤ)) = -∑ k ∈ Finset.range n, a (-(k : ZMod N)) := by
  cases n with
  | zero => simp [liftAux]
  | succ n =>
    have h : ¬ (0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ) := by omega
    rw [liftAux, if_neg h, neg_neg, Int.toNat_natCast]

theorem isLift_liftAux (a : ZMod N → ℝ) : IsLift (liftAux a) a := by
  intro i
  rcases Int.eq_nat_or_neg i with ⟨n, rfl | rfl⟩
  · cases n with
    | zero =>
      have e : ((0 : ℕ) : ℤ) - 1 = -((1 : ℕ) : ℤ) := by omega
      rw [e, liftAux_natCast, liftAux_neg]
      simp
    | succ n =>
      have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [e, liftAux_natCast, liftAux_natCast, Finset.sum_range_succ]
      push_cast
      ring
  · have e : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    rw [e, liftAux_neg, liftAux_neg, Finset.sum_range_succ]
    push_cast
    ring

/-- The classes of `0, …, N - 1` are the vertices of the cycle, each once. -/
theorem sum_range_natCast [NeZero N] (f : ZMod N → ℝ) :
    ∑ k ∈ Finset.range N, f (k : ZMod N) = ∑ x, f x := by
  refine Finset.sum_bij (fun k _ => (k : ZMod N)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · intro k hk l hl h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rwa [Nat.mod_eq_of_lt (Finset.mem_range.1 hk), Nat.mod_eq_of_lt (Finset.mem_range.1 hl)] at h
  · intro x _
    exact ⟨x.val, Finset.mem_range.2 (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩

/-- The classes of `1, …, N` are the vertices of the cycle, each once. -/
theorem sum_range_natCast_succ [NeZero N] (f : ZMod N → ℝ) :
    ∑ k ∈ Finset.range N, f ((k : ZMod N) + 1) = ∑ x, f x := by
  exact (sum_range_natCast fun x => f (x + 1)).trans (Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl))

/-- `p_{i+N} = p_i + S` (`chapter-solutions.tex`, line 3939). -/
theorem IsLift.add_period [NeZero N] {p : ℤ → ℝ} {a : ZMod N → ℝ} (hp : IsLift p a) (i : ℤ) :
    p (i + N) = p i + ∑ x, a x := by
  have hstep : ∀ i : ℤ, p (i + N) - p i = p (i - 1 + N) - p (i - 1) := by
    intro i
    have h1 := hp (i + N)
    have h2 := hp i
    rw [cast_add_period, show i + (N : ℤ) - 1 = i - 1 + N by ring] at h1
    linarith
  have hN : p N - p 0 = ∑ x, a x := by
    have h : ∑ k ∈ Finset.range N, (p ((k + 1 : ℕ) : ℤ) - p (k : ℤ)) = p (N : ℤ) - p ((0 : ℕ) : ℤ) :=
      Finset.sum_range_sub (fun k : ℕ => p (k : ℤ)) N
    have h' : ∀ k ∈ Finset.range N, p ((k + 1 : ℕ) : ℤ) - p (k : ℤ) = a ((k : ZMod N) + 1) := by
      intro k _
      have := hp ((k : ℤ) + 1)
      rw [add_sub_cancel_right, Int.cast_add, Int.cast_natCast, Int.cast_one] at this
      rw [Nat.cast_add, Nat.cast_one]
      exact this
    rw [Finset.sum_congr rfl h', sum_range_natCast_succ, Nat.cast_zero] at h
    exact h.symm
  have hall : ∀ i : ℤ, p (i + N) - p i = p N - p 0 := by
    intro i
    refine Int.induction_on i ?_ ?_ ?_
    · rw [zero_add]
    · intro k ih
      have := hstep ((k : ℤ) + 1)
      rw [add_sub_cancel_right] at this
      rw [this]
      exact ih
    · intro k ih
      have := hstep (-(k : ℤ))
      rw [← this]
      exact ih
  have := hall i
  linarith

/-- The map `φ` of the integers that exchanges `i - 1 + kN` and `i + kN` for every integer `k`, where `i` is of class
`c` modulo `N` (`chapter-solutions.tex`, lines 3940-3941 and 3947-3948). -/
def swapAt (c : ZMod N) (j : ℤ) : ℤ :=
  if (j : ZMod N) = c then j - 1 else if (j : ZMod N) = c - 1 then j + 1 else j

theorem swapAt_of_eq {c : ZMod N} {j : ℤ} (h : (j : ZMod N) = c) : swapAt c j = j - 1 :=
  if_pos h

theorem swapAt_of_eq_sub (h1 : (1 : ZMod N) ≠ 0) {c : ZMod N} {j : ℤ} (h : (j : ZMod N) = c - 1) :
    swapAt c j = j + 1 := by
  have hne : (j : ZMod N) ≠ c := by
    rw [h]
    intro h'
    exact h1 (by linear_combination -h')
  unfold swapAt
  rw [if_neg hne, if_pos h]

theorem swapAt_of_ne {c : ZMod N} {j : ℤ} (h : (j : ZMod N) ≠ c) (h' : (j : ZMod N) ≠ c - 1) : swapAt c j = j := by
  unfold swapAt
  rw [if_neg h, if_neg h']

theorem swapAt_swapAt (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) (j : ℤ) : swapAt c (swapAt c j) = j := by
  by_cases h : (j : ZMod N) = c
  · rw [swapAt_of_eq h, swapAt_of_eq_sub h1 (show ((j - 1 : ℤ) : ZMod N) = c - 1 by rw [cast_pred, h])]
    ring
  · by_cases h' : (j : ZMod N) = c - 1
    · rw [swapAt_of_eq_sub h1 h', swapAt_of_eq (show ((j + 1 : ℤ) : ZMod N) = c by rw [cast_succ, h']; ring)]
      ring
    · rw [swapAt_of_ne h h', swapAt_of_ne h h']

theorem swapAt_bijective (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) : Function.Bijective (swapAt c) :=
  Function.Involutive.bijective (swapAt_swapAt h1 c)

/-- `φ` commutes with the translation by `N`. -/
theorem swapAt_add_period (c : ZMod N) (j : ℤ) : swapAt c (j + N) = swapAt c j + N := by
  unfold swapAt
  rw [cast_add_period]
  split_ifs <;> ring

/-- The replacement centered at the vertex `c` turns `p` into `p ∘ φ` (`chapter-solutions.tex`, lines 3940-3941 and
3946-3948): the partial sums of the new labels are those of the old labels with `p_{i-1+kN}` and `p_{i+kN}` exchanged.
FILL: the solution states this without the computation, which is the check of the four cases `j ≡ c`, `j ≡ c - 1`,
`j ≡ c + 1` and the other `j`. -/
theorem IsLift.comp_swapAt (h1 : (1 : ZMod N) ≠ 0) (h2 : (2 : ZMod N) ≠ 0) {p : ℤ → ℝ} {a : ZMod N → ℝ}
    (hp : IsLift p a) (c : ZMod N) : IsLift (p ∘ swapAt c) (reflect a c) := by
  intro j
  have hj : p j - p (j - 1) = a (j : ZMod N) := hp j
  have hj1 : p (j - 1) - p (j - 1 - 1) = a ((j : ZMod N) - 1) := by
    have := hp (j - 1)
    rwa [cast_pred] at this
  have hj' : p (j + 1) - p j = a ((j : ZMod N) + 1) := by
    have := hp (j + 1)
    rwa [show j + 1 - 1 = j by ring, cast_succ] at this
  show p (swapAt c j) - p (swapAt c (j - 1)) = reflect a c (j : ZMod N)
  by_cases h : (j : ZMod N) = c
  · rw [swapAt_of_eq h, swapAt_of_eq_sub h1 (show ((j - 1 : ℤ) : ZMod N) = c - 1 by rw [cast_pred, h]),
      show j - 1 + 1 = j by ring, h, reflect_apply_self]
    rw [h] at hj
    linarith
  · by_cases h' : (j : ZMod N) = c - 1
    · have e1 : ((j - 1 : ℤ) : ZMod N) ≠ c := by
        rw [cast_pred, h']
        intro e
        exact h2 (by linear_combination -e)
      have e2 : ((j - 1 : ℤ) : ZMod N) ≠ c - 1 := by
        rw [cast_pred, h']
        intro e
        exact h1 (by linear_combination -e)
      have e3 : (j : ZMod N) + 1 = c := by rw [h']; ring
      rw [swapAt_of_eq_sub h1 h', swapAt_of_ne e1 e2, reflect_of_adj a h (Or.inl h')]
      rw [e3] at hj'
      linarith
    · by_cases h'' : (j : ZMod N) = c + 1
      · have e3 : (j : ZMod N) - 1 = c := by rw [h'']; ring
        rw [swapAt_of_ne h h', swapAt_of_eq (show ((j - 1 : ℤ) : ZMod N) = c by rw [cast_pred, e3]),
          reflect_of_adj a h (Or.inr h'')]
        rw [e3] at hj1
        linarith
      · have e1 : ((j - 1 : ℤ) : ZMod N) ≠ c := by
          rw [cast_pred]
          intro e
          exact h'' (by linear_combination e)
        have e2 : ((j - 1 : ℤ) : ZMod N) ≠ c - 1 := by
          rw [cast_pred]
          intro e
          exact h (by linear_combination e)
        rw [swapAt_of_ne h h', swapAt_of_ne e1 e2, reflect_of_ne a h (fun ho => ho.elim h' h'')]
        exact hj

end LaplacianGrowth.CycleReflection
