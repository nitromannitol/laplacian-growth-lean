import Mathlib

/-!
# The ascending lexicographic order on multisets of naturals

`CntLT t s`: at the first `k` where the number of entries `≤ k` differs, `t` has more. For multisets of the same size
this is the lexicographic order of the sorted (ascending) lists, as in the proof of `l.finite-sandpile-stabilizes`. It
is well founded on multisets of a fixed size.
-/

namespace LaplacianGrowth

/-- The number of entries of `s` that are at most `k`. -/
def cntLE (s : Multiset ℕ) (k : ℕ) : ℕ := Multiset.card (s.filter (· ≤ k))

/-- `t` precedes `s`: at the first `k` where the counts of entries `≤ k` differ, `t` has more. -/
def CntLT (t s : Multiset ℕ) : Prop :=
  ∃ k, (∀ i < k, cntLE t i = cntLE s i) ∧ cntLE s k < cntLE t k

/-- Adding an entry `a` raises the count at `k` by one exactly when `a ≤ k`. -/
lemma cntLE_cons (a : ℕ) (r : Multiset ℕ) (k : ℕ) :
    cntLE (a ::ₘ r) k = cntLE r k + if a ≤ k then 1 else 0 := by
  unfold cntLE
  rw [Multiset.filter_cons]
  by_cases h : a ≤ k
  · simp [h]
  · simp [h]

lemma cntLE_le_card (s : Multiset ℕ) (k : ℕ) : cntLE s k ≤ Multiset.card s := by
  unfold cntLE
  exact Multiset.card_le_card (Multiset.filter_le _ _)

/-- If every entry of `s` is at least `m`, then no entry is at most `i < m`. -/
lemma cntLE_eq_zero_of_lt (s : Multiset ℕ) {m i : ℕ} (hm : ∀ x ∈ s, m ≤ x) (hi : i < m) :
    cntLE s i = 0 := by
  unfold cntLE
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro x hx hxi
  have hxi' : x ≤ i := hxi
  have := hm x hx
  omega

/-- An entry of `t` at most `k` is counted by `cntLE t k`. -/
lemma cntLE_pos_of_mem {t : Multiset ℕ} {x k : ℕ} (hx : x ∈ t) (hxk : x ≤ k) : 0 < cntLE t k := by
  unfold cntLE
  exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, Multiset.mem_filter.mpr ⟨hx, hxk⟩⟩

/-- A positive count at `k` comes from an entry at most `k`. -/
lemma exists_mem_of_cntLE_pos {t : Multiset ℕ} {k : ℕ} (h : 0 < cntLE t k) : ∃ x ∈ t, x ≤ k := by
  have h' : 0 < Multiset.card (t.filter (· ≤ k)) := h
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h'
  exact ⟨x, (Multiset.mem_filter.mp hx).1, (Multiset.mem_filter.mp hx).2⟩

/-- The least entry of a multiset of naturals (`0` if empty). -/
noncomputable def msMin (s : Multiset ℕ) : ℕ := sInf {x : ℕ | x ∈ s}

lemma msMin_mem {s : Multiset ℕ} (h : 0 < Multiset.card s) : msMin s ∈ s := by
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact Nat.sInf_mem (s := {y : ℕ | y ∈ s}) ⟨x, hx⟩

lemma msMin_le {s : Multiset ℕ} {x : ℕ} (hx : x ∈ s) : msMin s ≤ x :=
  Nat.sInf_le (s := {y : ℕ | y ∈ s}) hx

lemma card_erase_msMin {s : Multiset ℕ} {N : ℕ} (h : Multiset.card s = N + 1) :
    Multiset.card (s.erase (msMin s)) = N := by
  have hpos : 0 < Multiset.card s := by omega
  have := Multiset.card_erase_of_mem (msMin_mem hpos)
  rw [h] at this
  exact this

/-- Removing a common least entry `a` from both sides preserves `CntLT`. -/
lemma cntLT_of_cons {a : ℕ} {r r' : Multiset ℕ} (h : CntLT (a ::ₘ r') (a ::ₘ r)) : CntLT r' r := by
  unfold CntLT at h ⊢
  obtain ⟨k, hk1, hk2⟩ := h
  refine ⟨k, fun i hi => ?_, ?_⟩
  · have h1 := hk1 i hi
    rw [cntLE_cons, cntLE_cons] at h1
    split_ifs at h1 <;> omega
  · have h2 := hk2
    rw [cntLE_cons, cntLE_cons] at h2
    split_ifs at h2 <;> omega

/-- The key step: `CntLT t s` on multisets of size `N+1` either lowers the least entry, or keeps it and lowers
the tails. -/
lemma cntLT_step {N : ℕ} {t s : Multiset ℕ} (ht : Multiset.card t = N + 1)
    (hs : Multiset.card s = N + 1) (h : CntLT t s) :
    msMin t < msMin s ∨ (msMin t = msMin s ∧ CntLT (t.erase (msMin t)) (s.erase (msMin s))) := by
  have hC := h
  unfold CntLT at h
  obtain ⟨k, hk1, hk2⟩ := h
  have hbt : msMin t ∈ t := msMin_mem (by omega)
  have has : msMin s ∈ s := msMin_mem (by omega)
  have has' : ∀ x ∈ s, msMin s ≤ x := fun x hx => msMin_le hx
  rcases lt_or_ge k (msMin s) with hka | hka
  · -- k < msMin s: an entry of t is at most k, so msMin t < msMin s
    left
    have h0 : cntLE s k = 0 := cntLE_eq_zero_of_lt s has' hka
    obtain ⟨x, hxt, hxk⟩ := exists_mem_of_cntLE_pos (show 0 < cntLE t k by omega)
    have := msMin_le hxt
    omega
  · -- msMin s ≤ k: the least entries agree and the tails compare
    right
    have hba : msMin t = msMin s := by
      apply le_antisymm
      · have hpos : 0 < cntLE t (msMin s) := by
          rcases lt_or_eq_of_le hka with hlt | heq
          · have h1 := hk1 (msMin s) hlt
            have h2 : 0 < cntLE s (msMin s) := cntLE_pos_of_mem has (le_refl _)
            omega
          · rw [heq]
            omega
        obtain ⟨x, hxt, hxa⟩ := exists_mem_of_cntLE_pos hpos
        exact le_trans (msMin_le hxt) hxa
      · by_contra hlt
        have hlt' : msMin t < msMin s := not_le.mp hlt
        have h1 := hk1 (msMin t) (lt_of_lt_of_le hlt' hka)
        have h2 : cntLE s (msMin t) = 0 := cntLE_eq_zero_of_lt s has' hlt'
        have h3 : 0 < cntLE t (msMin t) := cntLE_pos_of_mem hbt (le_refl _)
        omega
    have hat : msMin s ∈ t := by
      rw [← hba]
      exact hbt
    have e1 := Multiset.cons_erase hat
    have e2 := Multiset.cons_erase has
    refine ⟨hba, ?_⟩
    rw [hba]
    apply cntLT_of_cons (a := msMin s)
    rw [e1, e2]
    exact hC

/-- Lexicographic pairs with equal first components reduce to the second component. -/
lemma prodLex_of_eq {N : ℕ} {p₁ p₂ : ℕ} {q₁ q₂ : {r : Multiset ℕ // Multiset.card r = N}}
    (h1 : p₁ = p₂) (h2 : CntLT q₁.1 q₂.1) :
    Prod.Lex (· < ·) (fun r r' : {r : Multiset ℕ // Multiset.card r = N} => CntLT r.1 r'.1)
      (p₁, q₁) (p₂, q₂) := by
  subst h1
  exact Prod.Lex.right _ h2

theorem wellFounded_cntLT (N : ℕ) :
    WellFounded (fun t s : {s : Multiset ℕ // Multiset.card s = N} => CntLT t.1 s.1) := by
  induction N with
  | zero =>
    refine ⟨fun a => ⟨a, fun b hba => ?_⟩⟩
    exfalso
    have hba' : CntLT b.1 a.1 := hba
    unfold CntLT at hba'
    obtain ⟨k, -, hk⟩ := hba'
    have h3 := a.2
    have h4 := b.2
    have h1 := cntLE_le_card a.1 k
    have h2 := cntLE_le_card b.1 k
    omega
  | succ N ih =>
    let f : {s : Multiset ℕ // Multiset.card s = N + 1} →
        ℕ × {r : Multiset ℕ // Multiset.card r = N} :=
      fun s => (msMin s.1, ⟨s.1.erase (msMin s.1), card_erase_msMin s.2⟩)
    have hwf := InvImage.wf f (WellFounded.prod_lex wellFounded_lt ih)
    refine Subrelation.wf ?_ hwf
    intro t s hts
    have hts' : CntLT t.1 s.1 := hts
    rcases cntLT_step t.2 s.2 hts' with h | ⟨h1, h2⟩
    · exact Prod.Lex.left _ _ h
    · exact prodLex_of_eq h1 h2

end LaplacianGrowth
