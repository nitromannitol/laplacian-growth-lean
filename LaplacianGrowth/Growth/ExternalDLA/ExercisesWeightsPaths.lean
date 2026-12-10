import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Paths on `ℤ` that avoid `0`: the reflection principle (solution of `x.central-binomial-weights` (a))

`chapter-solutions.tex` at `65beea4`, lines 3720-3731. A path of length `N` is a sequence `β : Fin N → Bool` of steps
(`true` is `+1` and the other value is `-1`); `ps β m` is the sum of its first `m` steps.

* `card_ps_eq`: there are `C(N, k)` paths with `k` steps `+1`, that is, with `ps β N = 2k - N`;
* `card_hit_eq` (the reflection principle, lines 3722-3724): the paths of length `N` from `1` to `b > 0` that visit `0`
  are in bijection with the paths from `-1` to `b`: reflect the path before its first visit to `0`;
* `card_avoid` (lines 3724-3729): the paths of length `2l + 1` from `1` that never visit `0` number
  `∑_k (C(2l+1, k) - C(2l+1, k+1)) = C(2l+1, l+1)`, the sum over their numbers `k ≥ l + 1` of steps `+1` (the endpoint
  `2r = 2(k - l)` of the solution) telescoping;
* `card_nonzero` (lines 3719-3722 and 3730-3731): by symmetry the paths of length `2l + 2` from `0` that do not return to
  `0` are twice the positive ones, which step to `1` and then avoid `0`: `2 C(2l+1, l+1) = C(2l+2, l+1)` of them.
-/

namespace LaplacianGrowth.WeightsPaths

open Finset Classical

/-- A step `±1`: `true` is `+1` and the other value is `-1`. -/
def stepZ (b : Bool) : ℤ := if b then 1 else -1

theorem stepZ_not (b : Bool) : stepZ (!b) = -stepZ b := by cases b <;> simp [stepZ]

variable {N : ℕ}

/-- The `i`-th step of the path `β` as an integer, `0` after the end of the path. -/
def ext (β : Fin N → Bool) (i : ℕ) : ℤ := if h : i < N then stepZ (β ⟨i, h⟩) else 0

/-- The position `∑_{i < m} ε_i` after `m` steps of the path `β` from `0`. -/
def ps (β : Fin N → Bool) (m : ℕ) : ℤ := ∑ i ∈ range m, ext β i

theorem ps_zero (β : Fin N → Bool) : ps β 0 = 0 := by simp [ps]

theorem ps_succ (β : Fin N → Bool) (m : ℕ) : ps β (m + 1) = ps β m + ext β m := sum_range_succ _ _

theorem ext_le (β : Fin N → Bool) (i : ℕ) : ext β i ≤ 1 ∧ -1 ≤ ext β i := by
  unfold ext stepZ
  split_ifs <;> norm_num

/-- A walk with steps `±1` from `a < 0` that ends at or above `0` visits `0`. -/
theorem exists_zero_up (β : Fin N → Bool) (a : ℤ) (ha : a < 0) :
    ∀ M : ℕ, 0 ≤ a + ps β M → ∃ m, m ≤ M ∧ a + ps β m = 0 := by
  intro M
  induction M with
  | zero => intro h; simp [ps_zero] at h; omega
  | succ M ih =>
    intro h
    by_cases hM : 0 ≤ a + ps β M
    · obtain ⟨m, hm, hz⟩ := ih hM
      exact ⟨m, by omega, hz⟩
    · refine ⟨M + 1, le_rfl, ?_⟩
      rw [ps_succ] at h ⊢
      have := (ext_le β M).1
      omega

/-- A walk with steps `±1` from `a > 0` that ends at or below `0` visits `0`. -/
theorem exists_zero_down (β : Fin N → Bool) (a : ℤ) (ha : 0 < a) :
    ∀ M : ℕ, a + ps β M ≤ 0 → ∃ m, m ≤ M ∧ a + ps β m = 0 := by
  intro M
  induction M with
  | zero => intro h; simp [ps_zero] at h; omega
  | succ M ih =>
    intro h
    by_cases hM : a + ps β M ≤ 0
    · obtain ⟨m, hm, hz⟩ := ih hM
      exact ⟨m, by omega, hz⟩
    · refine ⟨M + 1, le_rfl, ?_⟩
      rw [ps_succ] at h ⊢
      have := (ext_le β M).2
      omega

/-! ### Counting all paths -/

/-- `ps β N = 2k - N` with `k` the number of steps `+1`. -/
theorem ps_end (β : Fin N → Bool) :
    ps β N = 2 * ((univ.filter fun i => β i = true).card : ℤ) - N := by
  have h1 : ps β N = ∑ i : Fin N, stepZ (β i) := by
    unfold ps
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    simp [ext, i.isLt]
  have h2 : ∑ i : Fin N, stepZ (β i) =
      ((univ.filter fun i => β i = true).card : ℤ) - ((univ.filter fun i => ¬ β i = true).card : ℤ) := by
    have : ∀ i : Fin N, stepZ (β i) = if β i = true then 1 else -1 := fun i => by cases β i <;> rfl
    rw [sum_congr rfl fun i _ => this i, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
      mul_neg, mul_one, sub_eq_add_neg]
  have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun i => β i = true)
  rw [card_univ, Fintype.card_fin] at h3
  rw [h1, h2]
  have h3' : ((univ.filter fun i => β i = true).card : ℤ) + ((univ.filter fun i => ¬ β i = true).card : ℤ) = N := by
    exact_mod_cast h3
  linarith

/-- There are `C(N, k)` paths of length `N` with `k` steps `+1`. -/
theorem card_up (k : ℕ) :
    (univ.filter fun β : Fin N → Bool => (univ.filter fun i => β i = true).card = k).card = N.choose k := by
  have hc : N.choose k = (powersetCard k (univ : Finset (Fin N))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [hc]
  refine card_nbij' (fun β => univ.filter fun i => β i = true) (fun s i => decide (i ∈ s)) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hβ
    simp [mem_powersetCard, hβ]
  · intro s hs
    simp only [mem_coe, mem_powersetCard] at hs
    simp only [mem_coe, mem_filter, mem_univ, true_and, decide_eq_true_eq]
    rw [filter_mem_eq_inter, univ_inter]
    exact hs.2
  · intro β _
    funext i
    cases h : β i <;> simp [h]
  · intro s _
    ext i
    simp

/-- There are `C(N, k)` paths of length `N` from `0` to `2k - N`. -/
theorem card_ps_eq (k : ℕ) :
    (univ.filter fun β : Fin N → Bool => ps β N = 2 * (k : ℤ) - N).card = N.choose k := by
  rw [← card_up k]
  congr 1
  ext β
  simp only [mem_filter, mem_univ, true_and, ps_end]
  constructor <;> intro h <;> omega

/-! ### The reflection principle -/

/-- The path `β` with its first `t` steps reflected. -/
def refl (t : ℕ) (β : Fin N → Bool) : Fin N → Bool := fun i => if (i : ℕ) < t then !β i else β i

theorem refl_refl (t : ℕ) (β : Fin N → Bool) : refl t (refl t β) = β := by
  funext i
  unfold refl
  split_ifs <;> simp

theorem ext_refl (t : ℕ) (β : Fin N → Bool) (i : ℕ) :
    ext (refl t β) i = if i < t then -ext β i else ext β i := by
  unfold ext refl
  by_cases hi : i < N
  · simp only [dif_pos hi]
    split_ifs <;> simp [stepZ_not]
  · simp [hi]

/-- Reflecting the first `t` steps: `S'_m = S_m - 2 S_{min(m, t)}`. -/
theorem ps_refl (t : ℕ) (β : Fin N → Bool) (m : ℕ) : ps (refl t β) m = ps β m - 2 * ps β (min m t) := by
  unfold ps
  have h : ∀ i, ext (refl t β) i = ext β i - 2 * (if i < t then ext β i else 0) := fun i => by
    rw [ext_refl]
    split_ifs <;> ring
  have hs : (range m).filter (fun i => i < t) = range (min m t) := by
    ext i
    simp only [mem_filter, mem_range]
    omega
  rw [sum_congr rfl fun i _ => h i, sum_sub_distrib, ← mul_sum, ← sum_filter, hs]

open Classical in
/-- The first visit to `0` of the walk `a + S`, `0` if there is none by time `N`. -/
noncomputable def hitT (a : ℤ) (β : Fin N → Bool) : ℕ :=
  if h : ∃ m, m ≤ N ∧ a + ps β m = 0 then Nat.find h else 0

theorem hitT_spec (a : ℤ) (β : Fin N → Bool) (h : ∃ m, m ≤ N ∧ a + ps β m = 0) :
    hitT a β ≤ N ∧ a + ps β (hitT a β) = 0 ∧ ∀ m < hitT a β, a + ps β m ≠ 0 := by
  classical
  unfold hitT
  rw [dif_pos h]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun m hm hz => Nat.find_min h hm ⟨by
    have := (Nat.find_spec h).1
    omega, hz⟩⟩

theorem hitT_eq (a : ℤ) (β : Fin N → Bool) (t : ℕ) (ht : t ≤ N) (hz : a + ps β t = 0)
    (hmin : ∀ m < t, a + ps β m ≠ 0) : hitT a β = t := by
  obtain ⟨h1, h2, h3⟩ := hitT_spec a β ⟨t, ht, hz⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hmin _ hlt h2
  · exact h3 t hgt hz

/-- The reflection of the path before its first visit to `0` (lines 3722-3724), seen from `a` and from `a' = -a`:
it is the same time for the reflected path seen from `a'`, and the endpoint is unchanged. -/
theorem refl_hit (a a' : ℤ) (haa : a + a' = 0) (β : Fin N → Bool) (h : ∃ m, m ≤ N ∧ a + ps β m = 0) :
    hitT a' (refl (hitT a β) β) = hitT a β ∧
      a' + ps (refl (hitT a β) β) N = a + ps β N := by
  obtain ⟨h1, h2, h3⟩ := hitT_spec a β h
  set t := hitT a β
  have hle : ∀ m ≤ t, a' + ps (refl t β) m = -(a + ps β m) := by
    intro m hm
    rw [ps_refl, min_eq_left hm]
    linarith
  have hge : ∀ m, t ≤ m → a' + ps (refl t β) m = a + ps β m := by
    intro m hm
    rw [ps_refl, min_eq_right hm]
    linarith
  refine ⟨hitT_eq a' _ t h1 (by rw [hle t le_rfl, h2, neg_zero]) fun m hm hz => ?_, hge N h1⟩
  rw [hle m hm.le] at hz
  exact h3 m hm (neg_eq_zero.1 hz)

/-- The reflection principle (lines 3722-3724): the paths of length `N` from `1` to `b > 0` that visit `0` are as many
as the paths from `-1` to `b`. -/
theorem card_hit_eq (b : ℤ) (hb : 0 < b) :
    (univ.filter fun β : Fin N → Bool => 1 + ps β N = b ∧ ∃ m, m ≤ N ∧ 1 + ps β m = 0).card =
      (univ.filter fun β : Fin N → Bool => -1 + ps β N = b).card := by
  refine card_nbij' (fun β => refl (hitT 1 β) β) (fun β => refl (hitT (-1) β) β) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hβ ⊢
    rw [(refl_hit 1 (-1) (by norm_num) β hβ.2).2]
    exact hβ.1
  · intro β hβ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hβ ⊢
    have hh : ∃ m, m ≤ N ∧ -1 + ps β m = 0 := exists_zero_up β (-1) (by norm_num) N (by omega)
    obtain ⟨-, e2⟩ := refl_hit (-1) 1 (by norm_num) β hh
    refine ⟨by rw [e2]; exact hβ, hitT (-1) β, (hitT_spec (-1) β hh).1, ?_⟩
    have := (hitT_spec (-1) β hh).2.1
    rw [ps_refl, min_self]
    linarith
  · intro β hβ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hβ
    dsimp only
    rw [(refl_hit 1 (-1) (by norm_num) β hβ.2).1, refl_refl]
  · intro β hβ
    simp only [mem_coe, mem_filter, mem_univ, true_and] at hβ
    have hh : ∃ m, m ≤ N ∧ -1 + ps β m = 0 := exists_zero_up β (-1) (by norm_num) N (by omega)
    dsimp only
    rw [(refl_hit (-1) 1 (by norm_num) β hh).1, refl_refl]

/-! ### Paths that avoid `0` -/

/-- Lines 3724-3729: among the paths of length `N` from `1` with `k` steps `+1`, ending at `2k + 1 - N > 0`, those
that never visit `0` number `C(N, k) - C(N, k + 1)`. -/
theorem card_avoid_up (k : ℕ) (hk : (N : ℤ) < 2 * k + 1) :
    (univ.filter fun β : Fin N → Bool =>
        (univ.filter fun i => β i = true).card = k ∧ ∀ m, m ≤ N → 1 + ps β m ≠ 0).card + N.choose (k + 1) =
      N.choose k := by
  have hsplit := card_filter_add_card_filter_not
    (s := univ.filter fun β : Fin N → Bool => (univ.filter fun i => β i = true).card = k)
    (fun β => ∃ m, m ≤ N ∧ 1 + ps β m = 0)
  rw [card_up, filter_filter, filter_filter] at hsplit
  have e1 : (univ.filter fun β : Fin N → Bool =>
        (univ.filter fun i => β i = true).card = k ∧ ¬ ∃ m, m ≤ N ∧ 1 + ps β m = 0) =
      univ.filter fun β : Fin N → Bool =>
        (univ.filter fun i => β i = true).card = k ∧ ∀ m, m ≤ N → 1 + ps β m ≠ 0 := by
    ext β
    simp only [mem_filter, mem_univ, true_and, not_exists, not_and]
  have e2 : (univ.filter fun β : Fin N → Bool =>
        (univ.filter fun i => β i = true).card = k ∧ ∃ m, m ≤ N ∧ 1 + ps β m = 0) =
      univ.filter fun β : Fin N → Bool => 1 + ps β N = 2 * (k : ℤ) + 1 - N ∧ ∃ m, m ≤ N ∧ 1 + ps β m = 0 := by
    ext β
    simp only [mem_filter, mem_univ, true_and, ps_end]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1]; ring, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have e3 : (univ.filter fun β : Fin N → Bool => -1 + ps β N = 2 * (k : ℤ) + 1 - N) =
      univ.filter fun β : Fin N → Bool => ps β N = 2 * ((k + 1 : ℕ) : ℤ) - N := by
    ext β
    simp only [mem_filter, mem_univ, true_and]
    push_cast
    omega
  rw [e1, e2, card_hit_eq (2 * (k : ℤ) + 1 - N) (by omega), e3, card_ps_eq] at hsplit
  omega

/-- Lines 3724-3729: the paths of length `2l + 1` from `1` that never visit `0` number `C(2l + 1, l + 1)`. -/
theorem card_avoid (l : ℕ) :
    (univ.filter fun β : Fin (2 * l + 1) → Bool => ∀ m, m ≤ 2 * l + 1 → 1 + ps β m ≠ 0).card =
      (2 * l + 1).choose (l + 1) := by
  set N := 2 * l + 1 with hN
  set S := univ.filter fun β : Fin N → Bool => ∀ m, m ≤ N → 1 + ps β m ≠ 0
  -- such a path ends above `0`, so it has `k ≥ l + 1` steps `+1` (and `k ≤ N`)
  have hmaps : ∀ β ∈ S, (univ.filter fun i => β i = true).card ∈ Ico (l + 1) (N + 1) := by
    intro β hβ
    simp only [S, mem_filter, mem_univ, true_and] at hβ
    rw [mem_Ico]
    refine ⟨?_, Nat.lt_succ_of_le ?_⟩
    · by_contra hlt
      have hend : 1 + ps β N ≤ 0 := by
        rw [ps_end]
        omega
      obtain ⟨m, hm, hz⟩ := exists_zero_down β 1 one_pos N hend
      exact hβ m hm hz
    · calc (univ.filter fun i => β i = true).card ≤ (univ : Finset (Fin N)).card := card_filter_le _ _
        _ = N := by rw [card_univ, Fintype.card_fin]
  rw [card_eq_sum_card_fiberwise hmaps]
  -- each fiber: `C(N, k) - C(N, k + 1)`, in `ℤ`
  have hfib : ∀ k ∈ Ico (l + 1) (N + 1), (((S.filter fun β => (univ.filter fun i => β i = true).card = k).card : ℕ) : ℤ) =
      (N.choose k : ℤ) - (N.choose (k + 1) : ℤ) := by
    intro k hk
    rw [mem_Ico] at hk
    have e : S.filter (fun β => (univ.filter fun i => β i = true).card = k) =
        univ.filter fun β : Fin N → Bool =>
          (univ.filter fun i => β i = true).card = k ∧ ∀ m, m ≤ N → 1 + ps β m ≠ 0 := by
      ext β
      simp only [S, mem_filter, mem_univ, true_and]
      exact and_comm
    have := card_avoid_up (N := N) k (by omega)
    rw [e]
    omega
  have hsum : ((∑ k ∈ Ico (l + 1) (N + 1), (S.filter fun β => (univ.filter fun i => β i = true).card = k).card : ℕ) : ℤ)
      = ∑ k ∈ Ico (l + 1) (N + 1), ((N.choose k : ℤ) - (N.choose (k + 1) : ℤ)) := by
    push_cast
    exact sum_congr rfl hfib
  -- the sum telescopes (line 3729)
  have htel : ∑ k ∈ Ico (l + 1) (N + 1), ((N.choose k : ℤ) - (N.choose (k + 1) : ℤ)) = N.choose (l + 1) := by
    rw [sum_Ico_eq_sum_range, show N + 1 - (l + 1) = l + 1 by omega]
    have e : ∀ i, (N.choose (l + 1 + i + 1) : ℤ) = (N.choose (l + 1 + (i + 1)) : ℤ) := fun i => by
      rw [← add_assoc]
    simp only [e]
    rw [sum_range_sub' (fun i => (N.choose (l + 1 + i) : ℤ)) (l + 1), add_zero,
      Nat.choose_eq_zero_of_lt (show N < l + 1 + (l + 1) by omega), Nat.cast_zero, sub_zero]
  exact_mod_cast hsum.trans htel

/-! ### Paths from `0` that do not return to `0` -/

theorem ext_cons_zero (b : Bool) (γ : Fin N → Bool) : ext (Fin.cons b γ : Fin (N + 1) → Bool) 0 = stepZ b := by
  simp [ext]

theorem ext_cons_succ (b : Bool) (γ : Fin N → Bool) (i : ℕ) :
    ext (Fin.cons b γ : Fin (N + 1) → Bool) (i + 1) = ext γ i := by
  unfold ext
  by_cases hi : i < N
  · rw [dif_pos (show i + 1 < N + 1 by omega), dif_pos hi]
    show stepZ ((Fin.cons b γ : Fin (N + 1) → Bool) (Fin.succ ⟨i, hi⟩)) = _
    rw [Fin.cons_succ]
  · rw [dif_neg (show ¬ i + 1 < N + 1 by omega), dif_neg hi]

theorem ps_cons (b : Bool) (γ : Fin N → Bool) (m : ℕ) :
    ps (Fin.cons b γ : Fin (N + 1) → Bool) (m + 1) = stepZ b + ps γ m := by
  unfold ps
  rw [sum_range_succ', ext_cons_zero, add_comm, sum_congr rfl fun i _ => ext_cons_succ b γ i]

theorem ps_not (β : Fin N → Bool) (m : ℕ) : ps (fun i => !β i) m = -ps β m := by
  unfold ps
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold ext
  split_ifs
  · exact stepZ_not _
  · simp

/-- Lines 3719-3722 and 3730-3731: the paths of length `2l + 2` from `0` that do not return to `0` number
`2 C(2l + 1, l + 1) = C(2l + 2, l + 1)`: by symmetry twice the positive ones, which step to `1` and then avoid `0`. -/
theorem card_nonzero (l : ℕ) :
    (univ.filter fun β : Fin (2 * l + 1 + 1) → Bool => ∀ m, 1 ≤ m → m ≤ 2 * l + 1 + 1 → ps β m ≠ 0).card =
      Nat.centralBinom (l + 1) := by
  set A := univ.filter fun β : Fin (2 * l + 1 + 1) → Bool => ∀ m, 1 ≤ m → m ≤ 2 * l + 1 + 1 → ps β m ≠ 0
  have hsplit := card_filter_add_card_filter_not (s := A) (fun β => β 0 = true)
  -- the positive paths: first step `+1`, then a path from `1` avoiding `0`
  have hpos : (A.filter fun β => β 0 = true).card = (2 * l + 1).choose (l + 1) := by
    rw [← card_avoid l]
    refine card_nbij' (fun β => Fin.tail β) (fun γ => Fin.cons true γ) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hβ ⊢
      intro m hm hz
      have e := ps_cons (β 0) (Fin.tail β) m
      rw [Fin.cons_self_tail, hβ.2] at e
      exact hβ.1 (m + 1) (by omega) (by omega) (by rw [e]; simpa [stepZ] using hz)
    · intro γ hγ
      simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hγ ⊢
      refine ⟨fun m hm1 hm hz => ?_, rfl⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [ps_cons] at hz
      exact hγ m' (by omega) (by simpa [stepZ] using hz)
    · intro β hβ
      simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hβ
      dsimp only
      rw [← hβ.2, Fin.cons_self_tail]
    · intro γ _
      simp only [Fin.tail_cons]
  -- the negative paths are the reflections of the positive ones
  have hneg : (A.filter fun β => ¬ β 0 = true).card = (A.filter fun β => β 0 = true).card := by
    refine card_nbij' (fun β i => !β i) (fun β i => !β i) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hβ ⊢
      refine ⟨fun m hm1 hm hz => hβ.1 m hm1 hm ?_, by simpa using hβ.2⟩
      rw [ps_not] at hz
      exact neg_eq_zero.1 hz
    · intro β hβ
      simp only [A, mem_coe, mem_filter, mem_univ, true_and] at hβ ⊢
      refine ⟨fun m hm1 hm hz => hβ.1 m hm1 hm ?_, by simp [hβ.2]⟩
      rw [ps_not] at hz
      exact neg_eq_zero.1 hz
    · intro β _
      funext i
      simp
    · intro β _
      funext i
      simp
  rw [← hsplit, hneg, hpos, Nat.centralBinom_eq_two_mul_choose, show 2 * (l + 1) = 2 * l + 1 + 1 by omega,
    Nat.choose_succ_succ (2 * l + 1) l, Nat.choose_symm_half]

end LaplacianGrowth.WeightsPaths
