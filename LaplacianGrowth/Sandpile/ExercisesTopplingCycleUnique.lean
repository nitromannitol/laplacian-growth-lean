import LaplacianGrowth.Sandpile.ExercisesTopplingCyclePairs
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.Monotone.Basic

/-!
# The reflection process on a cycle: termination and uniqueness of the final labels

Exercise `x.pentagon.problem` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2379-2391), on the route of its
solution (`chapter-solutions.tex`, lines 3935-3965).

* Lines 3955-3956, "every sequence of replacements terminates": `exists_perm` (each replacement lowers the number of
  pairs out of order by one), `length_le_disorder`.
* Lines 3958-3960, "the periodic adjacent swaps preserve the multiset `{p_i : i ∈ ℤ}` and the sum `∑_{i=1}^N p_i`":
  after a sequence of replacements the partial sums are `p ∘ Φ` with `Φ` a bijection of `ℤ` (`exists_perm`), and
  `sumWindow_comp_swapAt`.
* Lines 3961-3962, "a nondecreasing enumeration of `{p_i : i ∈ ℤ}` is unique up to an index shift": `exists_shift`
  (FILL: the solution states this without proof; the proof counts, for `t ≤ t'`, the indices with `t ≤ p_i < t'`).
* Lines 3962-3963, "shifting by one index changes this sum by `S`, so its invariance determines the shift":
  `sumWindow_shift_one`, `sumWindow_shift`.
* Lines 3963-3964, "the final nondecreasing sequence is unique, and so are its successive differences, which are the
  final labels": `reflectList_eq_of_terminal`.
-/

namespace LaplacianGrowth.CycleReflection

variable {N : ℕ}

/-- The sum `∑_{i=1}^N p_i` (`chapter-solutions.tex`, line 3959). -/
noncomputable def sumWindow (N : ℕ) (p : ℤ → ℝ) : ℝ := ∑ k ∈ Finset.range N, p ((k : ℤ) + 1)

/-- "The periodic adjacent swaps preserve … the sum `∑_{i=1}^N p_i`" (`chapter-solutions.tex`, lines 3958-3960). In the
period `1, …, N` the swap changes two terms, one of each of the classes `c` and `c - 1`: the first by `-a_c` and the
second by `a_c` (when the two are not adjacent in the period, this is the solution's "one term loses `S` and another
gains `S`"). -/
theorem sumWindow_comp_swapAt [NeZero N] (h1 : (1 : ZMod N) ≠ 0) {p : ℤ → ℝ} {a : ZMod N → ℝ} (hp : IsLift p a)
    (c : ZMod N) : sumWindow N (p ∘ swapAt c) = sumWindow N p := by
  have hcc : c ≠ c - 1 := fun e => h1 (by linear_combination e)
  have hdiff : ∀ j : ℤ, p (swapAt c j) - p j =
      (if (j : ZMod N) = c then -a c else 0) + (if (j : ZMod N) = c - 1 then a c else 0) := by
    intro j
    by_cases h : (j : ZMod N) = c
    · have hj := hp j
      rw [h] at hj
      rw [swapAt_of_eq h, if_pos h, if_neg (show ¬ (j : ZMod N) = c - 1 by rw [h]; exact hcc)]
      linarith
    · by_cases h' : (j : ZMod N) = c - 1
      · have hj := hp (j + 1)
        rw [show j + 1 - 1 = j by ring, cast_succ, h', show c - 1 + 1 = c by ring] at hj
        rw [swapAt_of_eq_sub h1 h', if_neg h, if_pos h']
        linarith
      · rw [swapAt_of_ne h h', if_neg h, if_neg h']
        ring
  have hsum : ∑ x : ZMod N, ((if x = c then -a c else 0) + (if x = c - 1 then a c else 0)) = 0 := by
    rw [Finset.sum_add_distrib]
    simp
  have e : ∀ k ∈ Finset.range N, (p ∘ swapAt c) ((k : ℤ) + 1) - p ((k : ℤ) + 1) =
      (fun x : ZMod N => (if x = c then -a c else 0) + (if x = c - 1 then a c else 0)) ((k : ZMod N) + 1) := by
    intro k _
    show p (swapAt c ((k : ℤ) + 1)) - p ((k : ℤ) + 1) = _
    rw [hdiff, cast_succ, Int.cast_natCast]
  have h0 : sumWindow N (p ∘ swapAt c) - sumWindow N p = 0 := by
    unfold sumWindow
    rw [← Finset.sum_sub_distrib]
    exact ((Finset.sum_congr rfl e).trans (sum_range_natCast_succ (N := N)
      (fun x : ZMod N => (if x = c then -a c else 0) + (if x = c - 1 then a c else 0)))).trans hsum
  linarith

/-- "Shifting by one index changes this sum by `S`" (`chapter-solutions.tex`, lines 3962-3963). -/
theorem sumWindow_shift_one {q : ℤ → ℝ} {S : ℝ} (hq : ∀ i : ℤ, q (i + N) = q i + S) :
    sumWindow N (fun i => q (i + 1)) = sumWindow N q + S := by
  have h : ∑ k ∈ Finset.range N, (q (((k + 1 : ℕ) : ℤ) + 1) - q ((k : ℤ) + 1)) = q ((N : ℤ) + 1) - q (((0 : ℕ) : ℤ) + 1) :=
    Finset.sum_range_sub (fun k : ℕ => q ((k : ℤ) + 1)) N
  have e : ∀ k ∈ Finset.range N, q (((k + 1 : ℕ) : ℤ) + 1) - q ((k : ℤ) + 1) = q ((k : ℤ) + 1 + 1) - q ((k : ℤ) + 1) := by
    intro k _
    rw [Nat.cast_add, Nat.cast_one]
  have hN1 : q ((N : ℤ) + 1) = q 1 + S := by
    rw [add_comm (N : ℤ) 1]
    exact hq 1
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Nat.cast_zero, zero_add, hN1] at h
  show ∑ k ∈ Finset.range N, q ((k : ℤ) + 1 + 1) = ∑ k ∈ Finset.range N, q ((k : ℤ) + 1) + S
  linarith

/-- Shifting the index by `s` changes the sum by `s S`. -/
theorem sumWindow_shift {q : ℤ → ℝ} {S : ℝ} (hq : ∀ i : ℤ, q (i + N) = q i + S) (s : ℤ) :
    sumWindow N (fun i => q (i + s)) = sumWindow N q + s * S := by
  have hper : ∀ t : ℤ, ∀ i : ℤ, (fun i => q (i + t)) (i + N) = (fun i => q (i + t)) i + S := by
    intro t i
    show q (i + N + t) = q (i + t) + S
    rw [show i + (N : ℤ) + t = i + t + N by ring, hq]
  refine Int.induction_on s ?_ ?_ ?_
  · simp
  · intro k ih
    have h : sumWindow N (fun i : ℤ => q (i + 1 + (k : ℤ))) = sumWindow N (fun i : ℤ => q (i + (k : ℤ))) + S :=
      sumWindow_shift_one (q := fun i : ℤ => q (i + (k : ℤ))) (hper (k : ℤ))
    have e : (fun i : ℤ => q (i + 1 + (k : ℤ))) = fun i : ℤ => q (i + ((k : ℤ) + 1)) := by
      funext i
      rw [show i + 1 + (k : ℤ) = i + (k + 1) by ring]
    rw [e, ih] at h
    rw [h]
    push_cast
    ring
  · intro k ih
    have h : sumWindow N (fun i : ℤ => q (i + 1 + (-(k : ℤ) - 1))) =
        sumWindow N (fun i : ℤ => q (i + (-(k : ℤ) - 1))) + S :=
      sumWindow_shift_one (q := fun i : ℤ => q (i + (-(k : ℤ) - 1))) (hper (-(k : ℤ) - 1))
    have e : (fun i : ℤ => q (i + 1 + (-(k : ℤ) - 1))) = fun i : ℤ => q (i + -(k : ℤ)) := by
      funext i
      rw [show i + 1 + (-(k : ℤ) - 1) = i + -(k : ℤ) by ring]
    rw [e, ih] at h
    push_cast at h ⊢
    linarith

/-- For a nondecreasing sequence with `q_{i+N} = q_i + S`, `S > 0`, the indices with `q_i < t` are those below a
threshold. -/
theorem exists_threshold {S : ℝ} (hS : 0 < S) {q : ℤ → ℝ} (hmono : Monotone q)
    (hq : ∀ i : ℤ, q (i + N) = q i + S) (t : ℝ) : ∃ α : ℤ, ∀ i : ℤ, q i < t ↔ i < α := by
  have hmul := add_mul_period hq 0
  have Hinh : ∃ z : ℤ, t ≤ q z := by
    obtain ⟨m, hm⟩ := exists_int_gt ((t - q 0) / S)
    rw [div_lt_iff₀ hS] at hm
    exact ⟨0 + m * N, by rw [hmul]; linarith⟩
  have Hbdd : ∃ b : ℤ, ∀ z : ℤ, t ≤ q z → b ≤ z := by
    obtain ⟨m, hm⟩ := exists_int_lt ((t - q 0) / S)
    rw [lt_div_iff₀ hS] at hm
    refine ⟨0 + m * N, fun z hz => ?_⟩
    by_contra hlt
    have h1 : q z ≤ q (0 + m * N) := hmono (not_le.1 hlt).le
    rw [hmul] at h1
    linarith
  obtain ⟨α, hα, hmin⟩ := Int.exists_least_of_bdd (P := fun z => t ≤ q z) Hbdd Hinh
  have hα' : t ≤ q α := hα
  refine ⟨α, fun i => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hge
    have := hmono (not_lt.1 hge)
    linarith
  · by_contra hge
    have := hmin i (not_lt.1 hge)
    omega

theorem threshold_mono {q : ℤ → ℝ} {t t' : ℝ} {α α' : ℤ} (hα : ∀ i : ℤ, q i < t ↔ i < α)
    (hα' : ∀ i : ℤ, q i < t' ↔ i < α') (htt : t ≤ t') : α ≤ α' := by
  by_contra h
  have h1 : q α' < t := (hα α').2 (not_le.1 h)
  have h2 : ¬ q α' < t' := fun h' => lt_irrefl _ ((hα' α').1 h')
  linarith [not_lt.1 h2]

/-- The number of the indices `x` with `t ≤ p_x < t'`, counted through an enumeration `p ∘ Φ` whose values below `t`
and below `t'` are those at the indices below `α` and below `α'`. -/
theorem ncard_between {p : ℤ → ℝ} {Φ : ℤ → ℤ} (hΦ : Function.Bijective Φ) {t t' : ℝ} {α α' : ℤ}
    (hα : ∀ i : ℤ, p (Φ i) < t ↔ i < α) (hα' : ∀ i : ℤ, p (Φ i) < t' ↔ i < α') :
    {x : ℤ | t ≤ p x ∧ p x < t'}.ncard = (α' - α).toNat := by
  have himg : Φ '' Set.Ico α α' = {x : ℤ | t ≤ p x ∧ p x < t'} := by
    ext x
    constructor
    · rintro ⟨i, ⟨hi1, hi2⟩, rfl⟩
      exact ⟨not_lt.1 fun h => absurd ((hα i).1 h) (not_lt.2 hi1), (hα' i).2 hi2⟩
    · rintro ⟨hx1, hx2⟩
      obtain ⟨i, rfl⟩ := hΦ.2 x
      exact ⟨i, ⟨not_lt.1 fun h => absurd ((hα i).2 h) (not_lt.2 hx1), (hα' i).1 hx2⟩, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ hΦ.1, ← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico]

/-- "A nondecreasing enumeration of `{p_i : i ∈ ℤ}` is unique up to an index shift" (`chapter-solutions.tex`,
lines 3961-3962). FILL: the solution does not prove this. Two nondecreasing enumerations `p ∘ Φ₁` and `p ∘ Φ₂` have,
between any two levels `t ≤ t'`, the same number of indices, so their thresholds differ by a constant `s`. -/
theorem exists_shift {S : ℝ} (hS : 0 < S) {p : ℤ → ℝ} {Φ₁ Φ₂ : ℤ → ℤ} (h₁ : Function.Bijective Φ₁)
    (h₂ : Function.Bijective Φ₂) (m₁ : Monotone (p ∘ Φ₁)) (m₂ : Monotone (p ∘ Φ₂))
    (q₁ : ∀ i : ℤ, (p ∘ Φ₁) (i + N) = (p ∘ Φ₁) i + S) (q₂ : ∀ i : ℤ, (p ∘ Φ₂) (i + N) = (p ∘ Φ₂) i + S) :
    ∃ s : ℤ, ∀ i : ℤ, p (Φ₂ i) = p (Φ₁ (i + s)) := by
  choose α₁ hα₁ using fun t => exists_threshold hS m₁ q₁ t
  choose α₂ hα₂ using fun t => exists_threshold hS m₂ q₂ t
  have key : ∀ t t' : ℝ, t ≤ t' → α₁ t' - α₁ t = α₂ t' - α₂ t := by
    intro t t' htt
    have c1 := ncard_between h₁ (hα₁ t) (hα₁ t')
    have c2 := ncard_between h₂ (hα₂ t) (hα₂ t')
    have n1 := threshold_mono (hα₁ t) (hα₁ t') htt
    have n2 := threshold_mono (hα₂ t) (hα₂ t') htt
    rw [c1] at c2
    omega
  have hs : ∀ t : ℝ, α₁ t = α₂ t + (α₁ 0 - α₂ 0) := by
    intro t
    rcases le_total 0 t with h | h
    · have := key 0 t h
      omega
    · have := key t 0 h
      omega
  refine ⟨α₁ 0 - α₂ 0, fun i => le_antisymm ?_ ?_⟩
  · by_contra h
    have h' : p (Φ₁ (i + (α₁ 0 - α₂ 0))) < p (Φ₂ i) := not_le.1 h
    have h3 := (hα₁ (p (Φ₂ i)) (i + (α₁ 0 - α₂ 0))).1 h'
    have h4 := hs (p (Φ₂ i))
    exact lt_irrefl _ ((hα₂ (p (Φ₂ i)) i).2 (by omega))
  · by_contra h
    have h' : p (Φ₂ i) < p (Φ₁ (i + (α₁ 0 - α₂ 0))) := not_le.1 h
    have h3 := (hα₂ (p (Φ₁ (i + (α₁ 0 - α₂ 0)))) i).1 h'
    have h4 := hs (p (Φ₁ (i + (α₁ 0 - α₂ 0))))
    exact lt_irrefl _ ((hα₁ (p (Φ₁ (i + (α₁ 0 - α₂ 0)))) (i + (α₁ 0 - α₂ 0))).2 (by omega))

/-- After a sequence of replacements the partial sums are `p ∘ Φ` for a bijection `Φ` of `ℤ` that commutes with the
translation by `N` (`chapter-solutions.tex`, lines 3946-3948, one swap for each replacement; the multiset
`{p_i : i ∈ ℤ}` is preserved, line 3958), the sum `∑_{i=1}^N p_i` is the same (lines 3958-3960), and the number of
pairs out of order, up to translation, has decreased by the number of replacements (lines 3955-3956). -/
theorem exists_perm [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (h2 : (2 : ZMod N) ≠ 0) {S : ℝ} (hS : 0 < S) :
    ∀ (l : List (ZMod N)) (a : ZMod N → ℝ) (p : ℤ → ℝ), IsLift p a → (∀ i : ℤ, p (i + N) = p i + S) →
      IsReflectionSeq a l →
      ∃ Φ : ℤ → ℤ, Function.Bijective Φ ∧ (∀ i : ℤ, Φ (i + N) = Φ i + N) ∧ IsLift (p ∘ Φ) (reflectList a l) ∧
        sumWindow N (p ∘ Φ) = sumWindow N p ∧ disorder N (p ∘ Φ) + l.length = disorder N p := by
  intro l
  induction l with
  | nil =>
    intro a p hp _ _
    exact ⟨id, Function.bijective_id, fun _ => rfl, hp, rfl, rfl⟩
  | cons c l ih =>
    intro a p hp hper hseq
    obtain ⟨hc, hseq'⟩ : a c < 0 ∧ IsReflectionSeq (reflect a c) l := hseq
    have hneg : ∀ m : ℤ, (m : ZMod N) = c → p m < p (m - 1) := by
      intro m hm
      have := hp m
      rw [hm] at this
      linarith
    have hper' : ∀ i : ℤ, (p ∘ swapAt c) (i + N) = (p ∘ swapAt c) i + S := by
      intro i
      show p (swapAt c (i + N)) = p (swapAt c i) + S
      rw [swapAt_add_period, hper]
    obtain ⟨Φ, hΦ, hΦN, hlift, hsum, hdis⟩ := ih (reflect a c) (p ∘ swapAt c) (hp.comp_swapAt h1 h2 c) hper' hseq'
    have hstep := disorder_comp_swapAt h1 c hS hper hneg
    refine ⟨swapAt c ∘ Φ, (swapAt_bijective h1 c).comp hΦ, ?_, hlift, ?_, ?_⟩
    · intro i
      show swapAt c (Φ (i + N)) = swapAt c (Φ i) + N
      rw [hΦN, swapAt_add_period]
    · exact hsum.trans (sumWindow_comp_swapAt h1 hp c)
    · have hdis' : disorder N (p ∘ (swapAt c ∘ Φ)) + l.length = disorder N (p ∘ swapAt c) := hdis
      rw [List.length_cons]
      omega

/-- "Every sequence of replacements terminates" (`chapter-solutions.tex`, lines 3955-3956): a sequence of
replacements is not longer than the number of pairs out of order, up to translation, at the start. -/
theorem length_le_disorder [NeZero N] (hN : 3 ≤ N) (a : ZMod N → ℝ) (ha : 0 < ∑ i, a i) (l : List (ZMod N))
    (hl : IsReflectionSeq a l) : l.length ≤ disorder N (liftAux a) := by
  obtain ⟨Φ, -, -, -, -, hdis⟩ := exists_perm (one_ne_zero_of_three_le hN) (two_ne_zero_of_three_le hN) ha l a
    (liftAux a) (isLift_liftAux a) (isLift_liftAux a).add_period hl
  omega

/-- A sequence of replacements can be continued at `i` exactly when the label at `i` is negative. FILL for the exercise's
"terminates with all labels nonnegative" (`chapter-sandpile.tex`, lines 2379-2391), which the solution leaves implicit: a
sequence that cannot be continued ends with no negative label. -/
theorem isReflectionSeq_append_singleton (i : ZMod N) :
    ∀ (l : List (ZMod N)) (a : ZMod N → ℝ),
      IsReflectionSeq a (l ++ [i]) ↔ IsReflectionSeq a l ∧ reflectList a l i < 0 := by
  intro l
  induction l with
  | nil =>
    intro a
    show (a i < 0 ∧ True) ↔ True ∧ a i < 0
    exact and_comm
  | cons c l ih =>
    intro a
    show (a c < 0 ∧ IsReflectionSeq (reflect a c) (l ++ [i])) ↔
      (a c < 0 ∧ IsReflectionSeq (reflect a c) l) ∧ reflectList (reflect a c) l i < 0
    rw [ih, and_assoc]

/-- The final labels are unique (`chapter-solutions.tex`, lines 3958-3964). -/
theorem reflectList_eq_of_terminal [NeZero N] (hN : 3 ≤ N) (a : ZMod N → ℝ) (ha : 0 < ∑ i, a i)
    (l₁ l₂ : List (ZMod N)) (hl₁ : IsReflectionSeq a l₁) (hl₂ : IsReflectionSeq a l₂)
    (hb₁ : ∀ i, 0 ≤ reflectList a l₁ i) (hb₂ : ∀ i, 0 ≤ reflectList a l₂ i) :
    reflectList a l₁ = reflectList a l₂ := by
  have h1 := one_ne_zero_of_three_le hN
  have h2 := two_ne_zero_of_three_le hN
  have hper := (isLift_liftAux a).add_period
  obtain ⟨Φ₁, hΦ₁, hN₁, hlift₁, hsum₁, -⟩ := exists_perm h1 h2 ha l₁ a (liftAux a) (isLift_liftAux a) hper hl₁
  obtain ⟨Φ₂, hΦ₂, hN₂, hlift₂, hsum₂, -⟩ := exists_perm h1 h2 ha l₂ a (liftAux a) (isLift_liftAux a) hper hl₂
  have mono : ∀ {Φ : ℤ → ℤ} {b : ZMod N → ℝ}, IsLift (liftAux a ∘ Φ) b → (∀ i, 0 ≤ b i) →
      Monotone (liftAux a ∘ Φ) := by
    intro Φ b hlift hb
    refine monotone_int_of_le_succ fun n => ?_
    have := hlift (n + 1)
    rw [add_sub_cancel_right] at this
    have := hb ((n + 1 : ℤ) : ZMod N)
    linarith
  have per : ∀ {Φ : ℤ → ℤ}, (∀ i : ℤ, Φ (i + N) = Φ i + N) →
      ∀ i : ℤ, (liftAux a ∘ Φ) (i + N) = (liftAux a ∘ Φ) i + ∑ x, a x := by
    intro Φ hΦN i
    show liftAux a (Φ (i + N)) = liftAux a (Φ i) + ∑ x, a x
    rw [hΦN, hper]
  obtain ⟨s, hs⟩ := exists_shift ha hΦ₁ hΦ₂ (mono hlift₁ hb₁) (mono hlift₂ hb₂) (per hN₁) (per hN₂)
  have hfun : (liftAux a ∘ Φ₂) = fun i => (liftAux a ∘ Φ₁) (i + s) := funext hs
  have hshift := sumWindow_shift (per hN₁) s
  rw [← hfun, hsum₂, hsum₁] at hshift
  have hs0 : s = 0 := by
    have h0 : (s : ℝ) * ∑ x, a x = 0 := by linarith
    rcases mul_eq_zero.1 h0 with h | h
    · exact_mod_cast h
    · exact absurd h ha.ne'
  funext x
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  have e₁ := hlift₁ j
  have e₂ := hlift₂ j
  have a₁ := hs j
  have a₂ := hs (j - 1)
  rw [hs0, add_zero] at a₁ a₂
  rw [← e₁, ← e₂]
  show liftAux a (Φ₁ j) - liftAux a (Φ₁ (j - 1)) = liftAux a (Φ₂ j) - liftAux a (Φ₂ (j - 1))
  rw [a₁, a₂]

/-- `x.pentagon.problem` (solution: `chapter-solutions.tex`, lines 3935-3965): a sequence of replacements is not longer
than the number of pairs out of order of the partial sums, up to translation (`length_le_disorder`); when no
replacement is possible every label is nonnegative (FILL: the solution leaves this step implicit;
`isReflectionSeq_append_singleton`); the final labels are unique (`reflectList_eq_of_terminal`). -/
theorem x_pentagon_problem :
    ∀ (N : ℕ) [NeZero N], 3 ≤ N → ∀ a : ZMod N → ℝ, 0 < ∑ i, a i →
      (∀ f : ℕ → ZMod N, ∃ k : ℕ, ¬ IsReflectionSeq a ((List.range k).map f)) ∧
      (∀ l : List (ZMod N), IsReflectionSeq a l → (∀ i, ¬ IsReflectionSeq a (l ++ [i])) →
        ∀ i, 0 ≤ reflectList a l i) ∧
      (∀ l₁ l₂ : List (ZMod N), IsReflectionSeq a l₁ → IsReflectionSeq a l₂ →
        (∀ i, ¬ IsReflectionSeq a (l₁ ++ [i])) → (∀ i, ¬ IsReflectionSeq a (l₂ ++ [i])) →
          reflectList a l₁ = reflectList a l₂) := by
  intro N _ hN a ha
  have hterm : ∀ l : List (ZMod N), IsReflectionSeq a l → (∀ i, ¬ IsReflectionSeq a (l ++ [i])) →
      ∀ i, 0 ≤ reflectList a l i := by
    intro l hl hstop i
    by_contra hneg
    exact hstop i ((isReflectionSeq_append_singleton i l a).2 ⟨hl, not_le.1 hneg⟩)
  refine ⟨fun f => ?_, hterm, fun l₁ l₂ hl₁ hl₂ hs₁ hs₂ => ?_⟩
  · refine ⟨disorder N (liftAux a) + 1, fun h => ?_⟩
    have hlen := length_le_disorder hN a ha _ h
    rw [List.length_map, List.length_range] at hlen
    omega
  · exact reflectList_eq_of_terminal hN a ha l₁ l₂ hl₁ hl₂ (hterm l₁ hl₁ hs₁) (hterm l₂ hl₂ hs₂)

end LaplacianGrowth.CycleReflection
