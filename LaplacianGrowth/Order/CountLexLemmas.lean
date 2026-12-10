import LaplacianGrowth.Order.CountLex

/-!
# Counting lemmas for `cntLE`, and a criterion for `CntLT`
-/

namespace LaplacianGrowth

theorem cntLE_add (s t : Multiset ℕ) (k : ℕ) : cntLE (s + t) k = cntLE s k + cntLE t k := by
  unfold cntLE
  rw [Multiset.filter_add, Multiset.card_add]

theorem cntLE_zero (k : ℕ) : cntLE 0 k = 0 := by
  simp [cntLE]

theorem cntLE_replicate (n a k : ℕ) : cntLE (Multiset.replicate n a) k = if a ≤ k then n else 0 := by
  induction n with
  | zero => simp [cntLE]
  | succ n ih =>
    rw [Multiset.replicate_succ, cntLE_cons, ih]
    split_ifs <;> omega

theorem cntLE_sum {ι : Type*} (F : Finset ι) (f : ι → Multiset ℕ) (k : ℕ) :
    cntLE (∑ i ∈ F, f i) k = ∑ i ∈ F, cntLE (f i) k := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [cntLE_zero]
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, cntLE_add, ih]

/-- If `t` has at least as many entries `≤ i` as `s` for every `i ≤ k`, and strictly more at `k`, then `CntLT t s`. -/
theorem cntLT_of_le_of_lt (s t : Multiset ℕ) (k : ℕ) (hle : ∀ i ≤ k, cntLE s i ≤ cntLE t i)
    (hlt : cntLE s k < cntLE t k) : CntLT t s := by
  classical
  have h : ∃ i, cntLE s i ≠ cntLE t i := ⟨k, hlt.ne⟩
  refine ⟨Nat.find h, fun i hi => ?_, ?_⟩
  · exact (not_not.mp (Nat.find_min h hi)).symm
  · have hk : Nat.find h ≤ k := Nat.find_min' h hlt.ne
    exact lt_of_le_of_ne (hle (Nat.find h) hk) (Nat.find_spec h)

end LaplacianGrowth
