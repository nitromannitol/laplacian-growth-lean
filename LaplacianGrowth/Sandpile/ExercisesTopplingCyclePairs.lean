import LaplacianGrowth.Sandpile.ExercisesTopplingCycleSums
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The reflection process on a cycle: the pairs out of order

Exercise `x.pentagon.problem` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2379-2391), second paragraph of its
solution (`chapter-solutions.tex`, lines 3943-3956): the set of pairs of integers `j < ℓ` with `p_j > p_ℓ` is invariant
under translation by `N` and has finitely many elements up to this translation; a replacement centered at `a_i < 0`
turns `p` into `p ∘ φ`, and `{j, ℓ} ↦ {φ j, φ ℓ}` maps the pairs out of order for `p ∘ φ` bijectively onto the pairs out
of order for `p` other than `{i - 1 + kN, i + kN}`; hence each replacement lowers the number of pairs out of order, up
to translation, by one.

* `outReps N p`: the pairs out of order for `p`, one in each class under translation by `N` (the one whose smaller
  element is in `{0, …, N - 1}`); `disorder N p` is their number;
* `outReps_finite` (FILL: the solution states the finiteness "since `S > 0`" without the estimate);
* `normSwap N c`: the map `(j, ℓ) ↦ (φ j, φ ℓ)`, followed by the translation that brings the first element back to
  `{0, …, N - 1}`;
* `disorder_comp_swapAt`: a replacement lowers the number of pairs out of order, up to translation, by one.
-/

namespace LaplacianGrowth.CycleReflection

variable {N : ℕ}

/-- `p_{x + tN} = p_x + tS` for every integer `t`. -/
theorem add_mul_period {p : ℤ → ℝ} {S : ℝ} (hp : ∀ i : ℤ, p (i + N) = p i + S) (x t : ℤ) :
    p (x + t * N) = p x + t * S := by
  refine Int.induction_on t ?_ ?_ ?_
  · simp
  · intro k ih
    rw [show x + ((k : ℤ) + 1) * N = x + k * N + N by ring, hp, ih]
    push_cast
    ring
  · intro k ih
    have h := hp (x + (-(k : ℤ) - 1) * N)
    rw [show x + (-(k : ℤ) - 1) * N + N = x + -(k : ℤ) * N by ring, ih] at h
    push_cast at h ⊢
    linarith

theorem cast_add_mul_period (x t : ℤ) : ((x + t * N : ℤ) : ZMod N) = (x : ZMod N) := by
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]

/-- `φ` commutes with the translations by the multiples of `N`. -/
theorem swapAt_add_mul (c : ZMod N) (x t : ℤ) : swapAt c (x + t * N) = swapAt c x + t * N := by
  unfold swapAt
  rw [cast_add_mul_period]
  split_ifs <;> ring

theorem swapAt_le (c : ZMod N) (j : ℤ) : swapAt c j ≤ j + 1 := by
  unfold swapAt
  split_ifs <;> omega

theorem swapAt_ge (c : ZMod N) (j : ℤ) : j - 1 ≤ swapAt c j := by
  unfold swapAt
  split_ifs <;> omega

theorem swapAt_ge_of_ne {c : ZMod N} {j : ℤ} (h : (j : ZMod N) ≠ c) : j ≤ swapAt c j := by
  unfold swapAt
  rw [if_neg h]
  split_ifs <;> omega

/-- "The map `φ` preserves the order of every pair of integers other than the pairs `{i - 1 + kN, i + kN}`"
(`chapter-solutions.tex`, lines 3948-3949). -/
theorem swapAt_lt (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) {j l : ℤ} (hjl : j < l)
    (hnp : ¬((l : ZMod N) = c ∧ j = l - 1)) : swapAt c j < swapAt c l := by
  have hle : swapAt c j ≤ swapAt c l := by
    by_cases h : l = j + 1
    · have hlc : (l : ZMod N) ≠ c := fun e => hnp ⟨e, by omega⟩
      have h3 := swapAt_ge_of_ne hlc
      have h4 := swapAt_le c j
      omega
    · have h3 := swapAt_le c j
      have h4 := swapAt_ge c l
      omega
  have hne : swapAt c j ≠ swapAt c l := fun e => (ne_of_lt hjl) ((swapAt_bijective h1 c).1 e)
  omega

/-- A sequence with `g_{i+N} = g_i` is bounded. -/
theorem exists_abs_le (hN : 0 < N) {g : ℤ → ℝ} (hg : ∀ i : ℤ, g (i + N) = g i) : ∃ K : ℝ, ∀ i, |g i| ≤ K := by
  obtain ⟨r₀, -, hmax⟩ := Finset.exists_max_image (Finset.range N) (fun r : ℕ => |g r|)
    ⟨0, Finset.mem_range.2 hN⟩
  refine ⟨|g r₀|, fun i => ?_⟩
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  have e : i % N + i / N * N = i := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv i N
  have h1 : g i = g (i % N) := by
    have := add_mul_period (N := N) (p := g) (S := 0) (fun j => by rw [hg j, add_zero]) (i % N) (i / N)
    rw [e, mul_zero, add_zero] at this
    exact this
  have h0 : 0 ≤ i % (N : ℤ) := Int.emod_nonneg i hNz.ne'
  have h2 : i % (N : ℤ) < N := Int.emod_lt_of_pos i hNz
  have e2 : ((i % (N : ℤ)).toNat : ℤ) = i % N := Int.toNat_of_nonneg h0
  rw [h1, ← e2]
  exact hmax (i % (N : ℤ)).toNat (Finset.mem_range.2 ((Int.toNat_lt h0).2 h2))

/-- FILL for "since `S > 0` it has only finitely many elements up to this translation" (`chapter-solutions.tex`,
lines 3944-3946): the sequence `p_i - i S / N` is periodic, hence bounded, so `p_ℓ ≥ p_j` for all `j < N` and all
large `ℓ`. -/
theorem exists_bound (hN : 0 < N) {S : ℝ} (hS : 0 < S) {p : ℤ → ℝ} (hp : ∀ i : ℤ, p (i + N) = p i + S) :
    ∃ B : ℤ, ∀ j l : ℤ, j < N → B ≤ l → p j ≤ p l := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : 0 < S / N := div_pos hS hNr
  have hcN : S / N * N = S := by
    rw [div_mul_eq_mul_div, mul_div_assoc, div_self hNr.ne', mul_one]
  obtain ⟨K, hK⟩ := exists_abs_le hN (g := fun i => p i - (i : ℝ) * (S / N)) (fun i => by
    show p (i + N) - ((i + N : ℤ) : ℝ) * (S / N) = p i - (i : ℝ) * (S / N)
    have e : ((i + N : ℤ) : ℝ) * (S / N) = (i : ℝ) * (S / N) + S := by
      rw [Int.cast_add, Int.cast_natCast, add_mul, mul_comm (N : ℝ) (S / N), hcN]
    rw [hp i, e]
    ring)
  obtain ⟨n, hn⟩ := exists_int_gt (2 * K / (S / N))
  rw [div_lt_iff₀ hc] at hn
  refine ⟨N + n, fun j l hj hl => ?_⟩
  have h1 : |p j - (j : ℝ) * (S / N)| ≤ K := hK j
  have h2 : |p l - (l : ℝ) * (S / N)| ≤ K := hK l
  have h1' := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  have h3 : (n : ℝ) ≤ (l : ℝ) - j := by
    have : n ≤ l - j := by omega
    exact_mod_cast this
  have h4 : (n : ℝ) * (S / N) ≤ (l : ℝ) * (S / N) - (j : ℝ) * (S / N) := by
    have := mul_le_mul_of_nonneg_right h3 hc.le
    rwa [sub_mul] at this
  linarith

/-- The pairs `j < ℓ` out of order for `p` (`p_j > p_ℓ`), one in each class under translation by `N`: those with
`0 ≤ j < N` (`chapter-solutions.tex`, lines 3943-3946). -/
def outReps (N : ℕ) (p : ℤ → ℝ) : Set (ℤ × ℤ) :=
  {x | 0 ≤ x.1 ∧ x.1 < N ∧ x.1 < x.2 ∧ p x.2 < p x.1}

/-- "Since `S > 0` it has only finitely many elements up to this translation" (`chapter-solutions.tex`,
lines 3944-3946). -/
theorem outReps_finite (hN : 0 < N) {S : ℝ} (hS : 0 < S) {p : ℤ → ℝ} (hp : ∀ i : ℤ, p (i + N) = p i + S) :
    (outReps N p).Finite := by
  obtain ⟨B, hB⟩ := exists_bound hN hS hp
  refine ((Finset.Ico (0 : ℤ) N ×ˢ Finset.Ico (0 : ℤ) B).finite_toSet).subset ?_
  rintro ⟨j, l⟩ hx
  obtain ⟨h0, h1, h2, h3⟩ : 0 ≤ j ∧ j < N ∧ j < l ∧ p l < p j := hx
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  exact ⟨⟨h0, h1⟩, le_of_lt (lt_of_le_of_lt h0 h2),
    lt_of_not_ge fun hge => absurd (hB j l h1 hge) (not_le.2 h3)⟩

/-- The number of pairs out of order, up to translation (`chapter-solutions.tex`, lines 3955-3956). -/
noncomputable def disorder (N : ℕ) (p : ℤ → ℝ) : ℕ := (outReps N p).ncard

/-- The map `{j, ℓ} ↦ {φ j, φ ℓ}` (`chapter-solutions.tex`, line 3950) on the pairs up to translation: the pair
`(φ j, φ ℓ)` translated by the multiple of `N` that brings its first element to `{0, …, N - 1}`. -/
def normSwap (N : ℕ) (c : ZMod N) (x : ℤ × ℤ) : ℤ × ℤ :=
  (swapAt c x.1 % N, swapAt c x.2 - swapAt c x.1 / N * N)

theorem normSwap_fst (c : ZMod N) (j l : ℤ) :
    (normSwap N c (j, l)).1 = swapAt c j + -(swapAt c j / N) * N := by
  show swapAt c j % N = _
  rw [Int.emod_def]
  ring

theorem normSwap_snd (c : ZMod N) (j l : ℤ) :
    (normSwap N c (j, l)).2 = swapAt c l + -(swapAt c j / N) * N := by
  show swapAt c l - swapAt c j / N * N = _
  ring

/-- If `φ j < φ ℓ` and the pair `(φ j, φ ℓ)` is out of order for `r`, its translate is one of the chosen pairs out of
order for `r`. -/
theorem normSwap_mem (hN : 0 < N) (c : ZMod N) {r : ℤ → ℝ} {S : ℝ}
    (hr : ∀ x t : ℤ, r (x + t * N) = r x + t * S) {j l : ℤ} (hlt : swapAt c j < swapAt c l)
    (hv : r (swapAt c l) < r (swapAt c j)) : normSwap N c (j, l) ∈ outReps N r := by
  have hNz : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨Int.emod_nonneg _ hNz.ne', Int.emod_lt_of_pos _ hNz, ?_, ?_⟩
  · rw [normSwap_fst, normSwap_snd]
    linarith
  · rw [normSwap_fst, normSwap_snd, hr, hr]
    linarith

/-- The map on the pairs up to translation is its own inverse. -/
theorem normSwap_normSwap (h1 : (1 : ZMod N) ≠ 0) (hN : 0 < N) (c : ZMod N) {j l : ℤ} (h0 : 0 ≤ j) (hj : j < N) :
    normSwap N c (normSwap N c (j, l)) = (j, l) := by
  have hNz : (N : ℤ) ≠ 0 := by omega
  apply Prod.ext
  · show swapAt c (normSwap N c (j, l)).1 % N = j
    rw [normSwap_fst, swapAt_add_mul, swapAt_swapAt h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 hj]
  · show swapAt c (normSwap N c (j, l)).2 - swapAt c (normSwap N c (j, l)).1 / N * N = l
    rw [normSwap_fst, normSwap_snd, swapAt_add_mul, swapAt_add_mul, swapAt_swapAt h1, swapAt_swapAt h1,
      Int.add_mul_ediv_right _ _ hNz, Int.ediv_eq_zero_of_lt h0 hj]
    ring

/-- The pair `{i - 1, i}` with `i` of class `c` and `0 ≤ i - 1 < N`: the chosen translate of the pairs
`{i - 1 + kN, i + kN}` (`chapter-solutions.tex`, lines 3951-3954). -/
noncomputable def swapPair (c : ZMod N) : ℤ × ℤ := (((c - 1).val : ℤ), ((c - 1).val : ℤ) + 1)

/-- "These pairs are out of order for `p`" (`chapter-solutions.tex`, lines 3952-3953). -/
theorem swapPair_mem [NeZero N] (c : ZMod N) {p : ℤ → ℝ} (hneg : ∀ m : ℤ, (m : ZMod N) = c → p m < p (m - 1)) :
    swapPair c ∈ outReps N p := by
  have hlt : ((c - 1).val : ℤ) < N := by exact_mod_cast ZMod.val_lt (c - 1)
  have hcast : ((((c - 1).val : ℤ) + 1 : ℤ) : ZMod N) = c := by
    rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]
    ring
  have h := hneg (((c - 1).val : ℤ) + 1) hcast
  rw [add_sub_cancel_right] at h
  exact ⟨Int.natCast_nonneg _, hlt, lt_add_one _, h⟩

/-- A pair `(ℓ - 1, ℓ)` with `ℓ` of class `c` and `0 ≤ ℓ - 1 < N` is the chosen one. -/
theorem eq_swapPair [NeZero N] (c : ZMod N) {j l : ℤ} (h0 : 0 ≤ j) (hj : j < N) (hl : (l : ZMod N) = c)
    (hjl : j = l - 1) : (j, l) = swapPair c := by
  have hj1 : ((j : ℤ) : ZMod N) = c - 1 := by rw [hjl, cast_pred, hl]
  have hval : (((c - 1 : ZMod N).val : ℕ) : ℤ) = j := by
    rw [← hj1, ZMod.val_intCast, Int.emod_eq_of_lt h0 hj]
  refine Prod.ext ?_ ?_
  · show j = (((c - 1 : ZMod N).val : ℕ) : ℤ)
    exact hval.symm
  · show l = (((c - 1 : ZMod N).val : ℕ) : ℤ) + 1
    rw [hval]
    omega

/-- The image of a pair out of order for `p ∘ φ` is a pair out of order for `p` other than the pairs
`{i - 1 + kN, i + kN}` (`chapter-solutions.tex`, lines 3949-3952). -/
theorem normSwap_mem_diff [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) {p : ℤ → ℝ} {S : ℝ}
    (hp : ∀ i : ℤ, p (i + N) = p i + S) (hneg : ∀ m : ℤ, (m : ZMod N) = c → p m < p (m - 1)) {x : ℤ × ℤ}
    (hx : x ∈ outReps N (p ∘ swapAt c)) : normSwap N c x ∈ outReps N p \ {swapPair c} := by
  obtain ⟨j, l⟩ := x
  obtain ⟨h0, hj, hjl, hv⟩ : 0 ≤ j ∧ j < N ∧ j < l ∧ p (swapAt c l) < p (swapAt c j) := hx
  have hnp : ¬((l : ZMod N) = c ∧ j = l - 1) := by
    rintro ⟨hl, hjl'⟩
    have hj1 : ((j : ℤ) : ZMod N) = c - 1 := by rw [hjl', cast_pred, hl]
    rw [swapAt_of_eq hl, swapAt_of_eq_sub h1 hj1, hjl', show l - 1 + 1 = l by ring] at hv
    exact absurd (hneg l hl) (not_lt.2 hv.le)
  have hlt := swapAt_lt h1 c hjl hnp
  refine ⟨normSwap_mem (NeZero.pos N) c (add_mul_period hp) hlt hv, ?_⟩
  intro heq
  have heq' : normSwap N c (j, l) = swapPair c := heq
  have e1 : swapAt c j + -(swapAt c j / N) * N = ((c - 1).val : ℤ) :=
    (normSwap_fst c j l).symm.trans (congrArg Prod.fst heq')
  have e2 : swapAt c l + -(swapAt c j / N) * N = ((c - 1).val : ℤ) + 1 :=
    (normSwap_snd c j l).symm.trans (congrArg Prod.snd heq')
  have hc1 : ((swapAt c j : ℤ) : ZMod N) = c - 1 := by
    rw [← cast_add_mul_period (swapAt c j) (-(swapAt c j / N)), e1, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hjj := swapAt_of_eq_sub h1 hc1
  rw [swapAt_swapAt h1] at hjj
  have hl' : swapAt c l = j := by linarith
  have h3 := congrArg (swapAt c) hl'
  rw [swapAt_swapAt h1] at h3
  omega

/-- A pair out of order for `p` other than the pairs `{i - 1 + kN, i + kN}` is the image of a pair out of order for
`p ∘ φ` (`chapter-solutions.tex`, lines 3949-3952): its own image is such a pair. -/
theorem normSwap_mem_of_diff [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) {p : ℤ → ℝ} {S : ℝ}
    (hp : ∀ i : ℤ, p (i + N) = p i + S) {x : ℤ × ℤ} (hx : x ∈ outReps N p \ {swapPair c}) :
    normSwap N c x ∈ outReps N (p ∘ swapAt c) := by
  obtain ⟨j, l⟩ := x
  obtain ⟨⟨h0, hj, hjl, hv⟩, hne⟩ :
    (0 ≤ j ∧ j < N ∧ j < l ∧ p l < p j) ∧ (j, l) ∉ ({swapPair c} : Set (ℤ × ℤ)) := hx
  have hnp : ¬((l : ZMod N) = c ∧ j = l - 1) := fun h => hne (eq_swapPair c h0 hj h.1 h.2)
  have hlt := swapAt_lt h1 c hjl hnp
  refine normSwap_mem (NeZero.pos N) c (r := p ∘ swapAt c) (S := S) (fun x t => ?_) hlt ?_
  · show p (swapAt c (x + t * N)) = p (swapAt c x) + t * S
    rw [swapAt_add_mul, add_mul_period hp]
  · show p (swapAt c (swapAt c l)) < p (swapAt c (swapAt c j))
    rw [swapAt_swapAt h1, swapAt_swapAt h1]
    exact hv

/-- "Each replacement lowers the number of pairs out of order, up to translation, by one"
(`chapter-solutions.tex`, lines 3955-3956). -/
theorem disorder_comp_swapAt [NeZero N] (h1 : (1 : ZMod N) ≠ 0) (c : ZMod N) {p : ℤ → ℝ} {S : ℝ} (hS : 0 < S)
    (hp : ∀ i : ℤ, p (i + N) = p i + S) (hneg : ∀ m : ℤ, (m : ZMod N) = c → p m < p (m - 1)) :
    disorder N (p ∘ swapAt c) + 1 = disorder N p := by
  have hfin : (outReps N p).Finite := outReps_finite (NeZero.pos N) hS hp
  have hone := Set.ncard_sdiff_singleton_add_one (swapPair_mem c hneg) hfin
  have hbij : (outReps N (p ∘ swapAt c)).ncard = (outReps N p \ {swapPair c}).ncard := by
    refine Set.ncard_congr (fun x _ => normSwap N c x) (fun x hx => normSwap_mem_diff h1 c hp hneg hx) ?_ ?_
    · intro x y hx hy hxy
      obtain ⟨j, l⟩ := x
      obtain ⟨j', l'⟩ := y
      have hxy' : normSwap N c (j, l) = normSwap N c (j', l') := hxy
      exact ((normSwap_normSwap h1 (NeZero.pos N) c (j := j) (l := l) hx.1 hx.2.1).symm.trans
        (congrArg (normSwap N c) hxy')).trans
        (normSwap_normSwap h1 (NeZero.pos N) c (j := j') (l := l') hy.1 hy.2.1)
    · intro y hy
      refine ⟨normSwap N c y, normSwap_mem_of_diff h1 c hp hy, ?_⟩
      obtain ⟨j, l⟩ := y
      exact normSwap_normSwap h1 (NeZero.pos N) c (j := j) (l := l) hy.1.1 hy.1.2.1
  unfold disorder
  omega

end LaplacianGrowth.CycleReflection
