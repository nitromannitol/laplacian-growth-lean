import LaplacianGrowth.Percolation.Basic

/-!
# Step 1 of the solution of `x.percolation-annulus-cycle`: the duality of crossings

`chapter-solutions.tex` at `65beea4`, lines 5213-5217 (Step 1 of part (b)): for `R = [0, m] × [0, n]` with `m ≥ 1`, `n ≥ 0`, exactly one of
"`R` has a horizontal crossing" and "`R*` has a vertical crossing" occurs. Everything is deterministic.
-/

namespace LaplacianGrowth.Percolation

open Finset

/-! ### Walks indexed by `ℕ`, cutting -/

section Walks

/-- Cutting a walk (`chapter-solutions.tex` line 5204, "a crossing may be assumed to meet the two sides it joins only at its endpoints"): if
the function `f` goes from `lo` to `hi`, a piece of the walk goes from `lo` to `hi`, meeting `f = lo` and `f = hi` only at its endpoints. -/
theorem cut_walk (γ : ℕ → Vtx) (k : ℕ) (f : Vtx → ℤ) (lo hi : ℤ) (h0 : f (γ 0) = lo) (hk : f (γ k) = hi) :
    ∃ i j, i ≤ j ∧ j ≤ k ∧ f (γ i) = lo ∧ f (γ j) = hi ∧ (∀ t, i ≤ t → t ≤ j → f (γ t) = lo → t = i) ∧
      (∀ t, i ≤ t → t ≤ j → f (γ t) = hi → t = j) := by
  classical
  have hex : ∃ j, f (γ j) = hi := ⟨k, hk⟩
  set j := Nat.find hex with hj
  have hjk : j ≤ k := Nat.find_min' hex hk
  have hjspec : f (γ j) = hi := Nat.find_spec hex
  have hmin : ∀ t, t < j → f (γ t) ≠ hi := fun t ht => Nat.find_min hex ht
  set i := Nat.findGreatest (fun t => f (γ t) = lo) j with hi'
  have hij : i ≤ j := Nat.findGreatest_le j
  have hispec : f (γ i) = lo := Nat.findGreatest_spec (P := fun t => f (γ t) = lo) (Nat.zero_le j) h0
  refine ⟨i, j, hij, hjk, hispec, hjspec, fun t hit htj hft => ?_, fun t hit htj hft => ?_⟩
  · by_contra hne
    have : i < t := lt_of_le_of_ne hit (Ne.symm hne)
    exact Nat.findGreatest_is_greatest this htj hft
  · by_contra hne
    exact hmin t (lt_of_le_of_ne htj hne) hft

/-- The `ℕ`-indexed form of a `Fin`-indexed path. -/
def toNat {k : ℕ} (γ : Fin (k + 1) → Vtx) : ℕ → Vtx := fun t => γ ⟨min t k, by omega⟩

theorem toNat_of_le {k : ℕ} (γ : Fin (k + 1) → Vtx) {i : ℕ} (hi : i ≤ k) : toNat γ i = γ ⟨i, by omega⟩ := by
  unfold toNat
  congr 2
  omega

/-- A horizontal crossing out of an open walk (the path-cutting fact): an open path in `[a, b] × [c, d]` joining the sides `x = a` and `x = b`
contains a crossing, which meets these sides only at its endpoints. -/
theorem hcrossing_of_walk {ω : Config} {a b c d : ℤ} {l : ℕ} (π : ℕ → Vtx) (hπ : ∀ i ≤ l, InRect a b c d (π i))
    (hπs : ∀ i < l, VAdj (π i) (π (i + 1)) ∧ ω (edgeOf (π i) (π (i + 1))) = true) (h0 : (π 0).1 = a) (hl : (π l).1 = b) :
    HCrossing ω a b c d := by
  obtain ⟨i, j, hij, hjl, hi, hj, hlo, hhi⟩ := cut_walk π l Prod.fst a b h0 hl
  refine ⟨j - i, fun t => π (i + t.val), fun t => ?_, fun t => hπ _ (by have := t.2; omega), ?_, ?_, fun t ht => ?_, fun t ht => ?_⟩
  · have h := hπs (i + t.val) (by have := t.2; omega)
    simpa [Nat.add_assoc] using h
  · simpa using hi
  · simp only [Fin.val_last]
    rw [show i + (j - i) = j by omega]; exact hj
  · have := hlo (i + t.val) (by omega) (by have := t.2; omega) ht
    exact Fin.ext (by simpa using this)
  · have := hhi (i + t.val) (by omega) (by have := t.2; omega) ht
    exact Fin.ext (by simp only [Fin.val_last]; have := t.2; omega)

/-- The path-cutting fact in the form of `HCrossing`: an open path in `[a, b] × [c, d]` from the left side to the right side (which may meet these
sides many times) contains a horizontal crossing. -/
theorem hcrossing_of_isOpenPath {ω : Config} {a b c d : ℤ} {k : ℕ} (γ : Fin (k + 1) → Vtx) (hγ : IsOpenPath ω γ)
    (hr : ∀ i, InRect a b c d (γ i)) (h0 : (γ 0).1 = a) (hk : (γ (Fin.last k)).1 = b) : HCrossing ω a b c d := by
  refine hcrossing_of_walk (l := k) (toNat γ) (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · rw [toNat_of_le γ hi]; exact hr _
  · have := hγ ⟨i, hi⟩
    rw [toNat_of_le γ hi.le, toNat_of_le γ hi]
    exact this
  · rw [toNat_of_le γ (Nat.zero_le _)]; simpa using h0
  · rw [toNat_of_le γ le_rfl]; exact hk

end Walks

/-! ### Parity of the boundary crossings of a walk -/

section Parity

open Classical in
/-- A walk crosses the boundary of a set `S` an even number of times if it starts and ends on the same side. -/
theorem walk_boundary_parity {α : Type*} (γ : ℕ → α) (S : α → Prop) (k : ℕ) :
    (∑ i ∈ range k, (if (S (γ i) ↔ S (γ (i + 1))) then 0 else 1)) % 2 = if (S (γ 0) ↔ S (γ k)) then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    by_cases h0 : S (γ 0) <;> by_cases h1 : S (γ k) <;> by_cases h2 : S (γ (k + 1)) <;> simp_all <;> omega

open Classical in
/-- The same count in `ℤ / 2`. -/
theorem walk_boundary_parity2 {α : Type*} (γ : ℕ → α) (S : α → Prop) (k : ℕ) :
    (∑ i ∈ range k, (if (S (γ i) ↔ S (γ (i + 1))) then (0 : ZMod 2) else 1)) = if (S (γ 0) ↔ S (γ k)) then 0 else 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih]
    by_cases h0 : S (γ 0) <;> by_cases h1 : S (γ k) <;> by_cases h2 : S (γ (k + 1)) <;> simp_all <;> decide

end Parity

/-! ### The dual walk: the number of vertical dual steps crossing a row -/

section Exclusion

open Classical

/-- The number of steps of the (dual) walk `γ` that are vertical, at a column `< x`, and cross the row `y` (they cross the horizontal edge based
at `(a, y)`, for some column `a < x`). -/
def rowCount (k : ℕ) (γ : ℕ → Vtx) (x y : ℤ) : ℕ :=
  ∑ i ∈ range k, (if (γ i).1 = (γ (i + 1)).1 ∧ (γ i).1 < x ∧ max (γ i).2 (γ (i + 1)).2 = y then 1 else 0)

/-- A dual crossing of `R*` in the form needed for the exclusion: a walk of `k` steps in the dual vertices `[0, m - 1] × [-1, n]` whose steps
cross closed edges, from the bottom row to the top row. -/
structure DualWalk (ω : Config) (m n : ℤ) (k : ℕ) (γ : ℕ → Vtx) : Prop where
  mem : ∀ i ≤ k, 0 ≤ (γ i).1 ∧ (γ i).1 ≤ m - 1 ∧ -1 ≤ (γ i).2 ∧ (γ i).2 ≤ n
  step : ∀ i < k, VAdj (γ i) (γ (i + 1)) ∧ ω (dualCrossed (γ i) (γ (i + 1))) = false
  start : (γ 0).2 = -1
  stop : (γ k).2 = n

variable {ω : Config} {m n : ℤ} {k : ℕ} {γ : ℕ → Vtx}

theorem dualCrossed_vert {u v : Vtx} (h : VAdj u v) (h1 : u.1 = v.1) : dualCrossed u v = ((u.1, max u.2 v.2), true) := by
  unfold VAdj at h
  unfold dualCrossed
  rw [if_neg (by omega)]

theorem dualCrossed_horiz {u v : Vtx} (h : u.2 = v.2) : dualCrossed u v = ((max u.1 v.1, u.2), false) := by
  unfold dualCrossed
  rw [if_pos h]

/-- Crossing a vertical edge of `R` between rows does not change the parity of the number of crossings. -/
theorem rowCount_h (hγ : DualWalk ω m n k γ) (x y : ℤ) (hopen : ω ((x, y), true) = true) :
    rowCount k γ (x + 1) y = rowCount k γ x y := by
  unfold rowCount
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.1 hi
  obtain ⟨hadj, hcl⟩ := hγ.step i hi'
  by_cases hAB : (γ i).1 = (γ (i + 1)).1 ∧ max (γ i).2 (γ (i + 1)).2 = y
  · by_cases ha : (γ i).1 = x
    · exfalso
      have := dualCrossed_vert hadj hAB.1
      rw [this, hAB.2, ha] at hcl
      rw [hcl] at hopen
      exact absurd hopen (by simp)
    · have : ((γ i).1 < x + 1) ↔ ((γ i).1 < x) := by omega
      simp only [this]
  · have h1 : ¬ ((γ i).1 = (γ (i + 1)).1 ∧ (γ i).1 < x + 1 ∧ max (γ i).2 (γ (i + 1)).2 = y) := fun h => hAB ⟨h.1, h.2.2⟩
    have h2 : ¬ ((γ i).1 = (γ (i + 1)).1 ∧ (γ i).1 < x ∧ max (γ i).2 (γ (i + 1)).2 = y) := fun h => hAB ⟨h.1, h.2.2⟩
    rw [if_neg h1, if_neg h2]

theorem termV (x y : ℤ) (hopen : ω ((x, y), false) = true) (u v : Vtx) (hadj : VAdj u v)
    (hcl : ω (dualCrossed u v) = false) :
    (if ((u.1 < x ∧ u.2 = y) ↔ (v.1 < x ∧ v.2 = y)) then 0 else 1) =
      (if u.1 = v.1 ∧ u.1 < x ∧ max u.2 v.2 = y + 1 then 1 else 0) + (if u.1 = v.1 ∧ u.1 < x ∧ max u.2 v.2 = y then 1 else 0) := by
  have hadj' := hadj
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  unfold VAdj at hadj'
  dsimp only at hadj' ⊢
  by_cases hb : b = b'
  · have := dualCrossed_horiz (u := (a, b)) (v := (a', b')) hb
    rw [this] at hcl
    have hno : ¬ (b = y ∧ max a a' = x) := by
      rintro ⟨h1, h2⟩
      rw [h1, h2, hopen] at hcl
      exact absurd hcl (by simp)
    split_ifs <;> omega
  · split_ifs <;> omega

theorem rowCount_v (hγ : DualWalk ω m n k γ) (x y : ℤ) (hy0 : 0 ≤ y) (hyn : y < n) (hopen : ω ((x, y), false) = true) :
    rowCount k γ x (y + 1) % 2 = rowCount k γ x y % 2 := by
  have hpar := walk_boundary_parity γ (fun d => d.1 < x ∧ d.2 = y) k
  have hS0 : ¬ ((γ 0).1 < x ∧ (γ 0).2 = y) := by rw [hγ.start]; omega
  have hSk : ¬ ((γ k).1 < x ∧ (γ k).2 = y) := by rw [hγ.stop]; omega
  rw [if_pos (iff_of_false hS0 hSk)] at hpar
  have hsum : (∑ i ∈ range k, (if (((γ i).1 < x ∧ (γ i).2 = y) ↔ ((γ (i + 1)).1 < x ∧ (γ (i + 1)).2 = y)) then 0 else 1)) =
      rowCount k γ x (y + 1) + rowCount k γ x y := by
    unfold rowCount
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨hadj, hcl⟩ := hγ.step i (mem_range.1 hi)
    exact termV x y hopen _ _ hadj hcl
  have h3 : (rowCount k γ x (y + 1) + rowCount k γ x y) % 2 = 0 := by
    rw [← hsum]; convert hpar
  omega

theorem rowCount_right (hγ : DualWalk ω m n k γ) (y : ℤ) (hy0 : 0 ≤ y) (hyn : y ≤ n) : rowCount k γ m y % 2 = 1 := by
  have hpar := walk_boundary_parity γ (fun d => y ≤ d.2) k
  have hS0 : ¬ (y ≤ (γ 0).2) := by rw [hγ.start]; omega
  have hSk : (y ≤ (γ k).2) := by rw [hγ.stop]; omega
  rw [if_neg (by tauto)] at hpar
  have hsum : (∑ i ∈ range k, (if ((y ≤ (γ i).2) ↔ (y ≤ (γ (i + 1)).2)) then 0 else 1)) = rowCount k γ m y := by
    unfold rowCount
    refine sum_congr rfl fun i hi => ?_
    have hi' := mem_range.1 hi
    obtain ⟨hadj, -⟩ := hγ.step i hi'
    have h1 := hγ.mem i hi'.le
    have h2 := hγ.mem (i + 1) hi'
    unfold VAdj at hadj
    split_ifs <;> omega
  rw [← hsum]; convert hpar

theorem rowCount_left (y : ℤ) (hγ : DualWalk ω m n k γ) : rowCount k γ 0 y = 0 := by
  unfold rowCount
  refine sum_eq_zero fun i hi => ?_
  have h1 := hγ.mem i (mem_range.1 hi).le
  rw [if_neg]
  omega

theorem rowCount_step (hγ : DualWalk ω m n k γ) (u v : Vtx) (hu : InRect 0 m 0 n u) (hv : InRect 0 m 0 n v) (hadj : VAdj u v)
    (hopen : ω (edgeOf u v) = true) : rowCount k γ u.1 u.2 % 2 = rowCount k γ v.1 v.2 % 2 := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  have hadj' := hadj
  unfold VAdj at hadj'
  dsimp only at hadj' ⊢
  unfold InRect at hu hv
  dsimp only at hu hv
  rcases hadj' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · subst h1 h2
    have : edgeOf (a, b) (a + 1, b) = ((a, b), true) := by simp [edgeOf]
    rw [this] at hopen
    rw [rowCount_h hγ a b hopen]
  · subst h1 h2
    have : edgeOf (a' + 1, b) (a', b) = ((a', b), true) := by simp [edgeOf]
    rw [this] at hopen
    rw [rowCount_h hγ a' b hopen]
  · subst h1 h2
    have : edgeOf (a, b) (a, b + 1) = ((a, b), false) := by simp [edgeOf]
    rw [this] at hopen
    exact (rowCount_v hγ a b (by omega) (by omega) hopen).symm
  · subst h1 h2
    have : edgeOf (a, b' + 1) (a, b') = ((a, b'), false) := by simp [edgeOf]
    rw [this] at hopen
    exact rowCount_v hγ a b' (by omega) (by omega) hopen

/-- Both cannot occur (`chapter-solutions.tex` line 5213, first paragraph of Step 1): a dual walk from the bottom to the top of `R*` through
closed edges and an open path from the left side to the right side of `R` cannot coexist.

DIFFERENCE OF FORM (E-064): (P) at line 5213, proved for this instance by a mod-2 count of the vertical dual steps. -/
theorem no_open_path_of_dual_walk (hγ : DualWalk ω m n k γ) {l : ℕ} (π : ℕ → Vtx) (hπ : ∀ i ≤ l, InRect 0 m 0 n (π i))
    (hπs : ∀ i < l, VAdj (π i) (π (i + 1)) ∧ ω (edgeOf (π i) (π (i + 1))) = true) (h0 : (π 0).1 = 0) (hl : (π l).1 = m) : False := by
  have key : ∀ i ≤ l, rowCount k γ (π i).1 (π i).2 % 2 = rowCount k γ (π 0).1 (π 0).2 % 2 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      exact (rowCount_step hγ _ _ (hπ i (by omega)) (hπ (i + 1) hi) (hπs i (by omega)).1 (hπs i (by omega)).2).symm
  have h1 := key l le_rfl
  have h2 := rowCount_right hγ (π l).2 (hπ l le_rfl).2.2.1 (hπ l le_rfl).2.2.2
  rw [hl] at h1
  rw [h0, rowCount_left _ hγ] at h1
  omega

/-- Both cannot occur (`chapter-solutions.tex` line 5213, first paragraph of Step 1). -/
theorem not_hcrossing_and_dualVCrossing (m n : ℤ) (ω : Config) (h : HCrossing ω 0 m 0 n) (hd : DualVCrossing ω m n) : False := by
  obtain ⟨k, γ, hopen, hrect, h0, hl, -, -⟩ := h
  obtain ⟨k', γ', hdual, hrect', -, h0', hl', -, -⟩ := hd
  refine no_open_path_of_dual_walk (ω := ω) (m := m) (n := n) (γ := toNat γ') (k := k') ⟨?_, ?_, ?_, ?_⟩ (toNat γ) (l := k) ?_ ?_ ?_ ?_
  · intro i hi
    rw [toNat_of_le γ' hi]
    exact hrect' _
  · intro i hi
    have := hdual ⟨i, hi⟩
    rw [toNat_of_le γ' hi.le, toNat_of_le γ' hi]
    exact this
  · rw [toNat_of_le γ' (Nat.zero_le _)]
    simpa using h0'
  · rw [toNat_of_le γ' le_rfl]
    exact hl'
  · intro i hi
    rw [toNat_of_le γ hi]
    exact hrect _
  · intro i hi
    have := hopen ⟨i, hi⟩
    rw [toNat_of_le γ hi.le, toNat_of_le γ hi]
    exact this
  · rw [toNat_of_le γ (Nat.zero_le _)]
    simpa using h0
  · rw [toNat_of_le γ le_rfl]
    exact hl

end Exclusion

/-! ### One of them occurs -/

section Existence

open Classical

variable (ω : Config) (m n : ℤ)

/-- A step of the exploration of `M` (`chapter-solutions.tex` line 5215): an open edge of `R`, other than a vertical edge on the left or
right side. -/
def MStep (u v : Vtx) : Prop :=
  InRect 0 m 0 n u ∧ InRect 0 m 0 n v ∧ VAdj u v ∧ ω (edgeOf u v) = true ∧ ¬ (u.1 = v.1 ∧ (u.1 = 0 ∨ u.1 = m))

/-- The set `M`: vertices joined to the left side of `R` by open paths in `R` that use no vertical edge on the left or right side. -/
def MSet (v : Vtx) : Prop := ∃ u0, InRect 0 m 0 n u0 ∧ u0.1 = 0 ∧ Relation.ReflTransGen (MStep ω m n) u0 v

variable {ω m n}

theorem vadj_symm {u v : Vtx} (h : VAdj u v) : VAdj v u := by
  unfold VAdj at *; omega

theorem edgeOf_comm {u v : Vtx} (h : VAdj u v) : edgeOf u v = edgeOf v u := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases hb : b = b'
  · simp [edgeOf, hb, min_comm]
  · have ha : a = a' := by omega
    simp [edgeOf, hb, Ne.symm hb, ha, min_comm]

theorem dualCrossed_comm {u v : Vtx} (h : VAdj u v) : dualCrossed u v = dualCrossed v u := by
  obtain ⟨a, b⟩ := u
  obtain ⟨a', b'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases hb : b = b'
  · simp [dualCrossed, hb, max_comm]
  · have ha : a = a' := by omega
    simp [dualCrossed, hb, Ne.symm hb, ha, max_comm]

theorem vadj_irrefl (u : Vtx) : ¬ VAdj u u := by
  unfold VAdj; omega

theorem vadj_ends (e : Edge) : VAdj e.ends.1 e.ends.2 := by
  obtain ⟨⟨x, y⟩, h⟩ := e
  cases h <;> simp [Edge.ends, VAdj]

theorem edgeOf_ends_self (e : Edge) : edgeOf e.ends.1 e.ends.2 = e := by
  obtain ⟨⟨x, y⟩, h⟩ := e
  cases h <;> simp [Edge.ends, edgeOf]

theorem MSet_left (hm : 0 ≤ m) (y : ℤ) (hy0 : 0 ≤ y) (hy : y ≤ n) : MSet ω m n (0, y) :=
  ⟨(0, y), by unfold InRect; dsimp only; omega, rfl, Relation.ReflTransGen.refl⟩

theorem MSet_inRect {v : Vtx} (h : MSet ω m n v) : InRect 0 m 0 n v := by
  obtain ⟨u0, hu0, -, hr⟩ := h
  induction hr with
  | refl => exact hu0
  | tail _ hs _ => exact hs.2.1

theorem dc_h1 (a b : ℤ) : dualCrossed (a, b) (a + 1, b) = ((a + 1, b), false) := by
  unfold dualCrossed; simp
theorem dc_h2 (a b : ℤ) : dualCrossed (a + 1, b) (a, b) = ((a + 1, b), false) := by
  unfold dualCrossed; simp
theorem dc_v1 (a b : ℤ) : dualCrossed (a, b) (a, b + 1) = ((a, b + 1), true) := by
  unfold dualCrossed; simp
theorem dc_v2 (a b : ℤ) : dualCrossed (a, b + 1) (a, b) = ((a, b + 1), true) := by
  unfold dualCrossed; simp

variable (hno : ¬ HCrossing ω 0 m 0 n)
include hno

theorem MSet_right (y : ℤ) : ¬ MSet ω m n (m, y) := by
  intro h
  obtain ⟨u0, hu0, h0, hr⟩ := h
  obtain ⟨k, γ, hγ0, hγk, hs⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen hr
  apply hno
  refine hcrossing_of_walk γ (l := k) (fun i hi => ?_) (fun i hi => ?_) (by rw [hγ0]; exact h0) (by rw [hγk])
  · rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, hγ0]; exact hu0
    · have := (hs (i - 1) (by omega)).2.1
      rwa [show i - 1 + 1 = i by omega] at this
  · obtain ⟨-, -, hadj, hopen, -⟩ := hs i hi
    exact ⟨hadj, hopen⟩

theorem MSet_closed {u v : Vtx} (hu : InRect 0 m 0 n u) (hv : InRect 0 m 0 n v) (hadj : VAdj u v) (hopen : ω (edgeOf u v) = true) :
    MSet ω m n u ↔ MSet ω m n v := by
  by_cases hside : u.1 = v.1 ∧ (u.1 = 0 ∨ u.1 = m)
  · obtain ⟨h1, h2 | h2⟩ := hside
    · have hu' : u = (0, u.2) := Prod.ext h2 rfl
      have hv' : v = (0, v.2) := Prod.ext (by rw [← h1, h2]) rfl
      unfold InRect at hu hv
      exact iff_of_true (hu' ▸ MSet_left (by omega) _ hu.2.2.1 hu.2.2.2) (hv' ▸ MSet_left (by omega) _ hv.2.2.1 hv.2.2.2)
    · have hu' : u = (m, u.2) := Prod.ext h2 rfl
      have hv' : v = (m, v.2) := Prod.ext (by rw [← h1, h2]) rfl
      exact iff_of_false (hu' ▸ MSet_right hno _) (hv' ▸ MSet_right hno _)
  · constructor
    · intro h
      obtain ⟨u0, hu0, h0, hr⟩ := h
      exact ⟨u0, hu0, h0, hr.tail ⟨hu, hv, hadj, hopen, hside⟩⟩
    · intro h
      obtain ⟨u0, hu0, h0, hr⟩ := h
      refine ⟨u0, hu0, h0, hr.tail ⟨hv, hu, vadj_symm hadj, by rw [edgeOf_comm (vadj_symm hadj)]; exact hopen, ?_⟩⟩
      rintro ⟨h1, h2⟩
      exact hside ⟨h1.symm, by omega⟩

/-- `e` is an edge of `R` with exactly one endpoint in `M` (the set `∂M` of the solution). -/
def Bnd (ω : Config) (m n : ℤ) (e : Edge) : Prop :=
  EdgeInRect 0 m 0 n e ∧ ¬ (MSet ω m n e.ends.1 ↔ MSet ω m n e.ends.2)

/-- Adjacency in the graph `G` of the duals of the edges of `∂M`. -/
def Gadj (ω : Config) (m n : ℤ) (d d' : Vtx) : Prop := VAdj d d' ∧ Bnd ω m n (dualCrossed d d')

theorem Bnd_closed {e : Edge} (h : Bnd ω m n e) : ω e = false := by
  by_contra hne
  have hopen : ω e = true := by simpa using hne
  apply h.2
  refine MSet_closed hno h.1.1 h.1.2 (vadj_ends e) ?_
  rw [edgeOf_ends_self]
  exact hopen

theorem Bnd_vert {x y : ℤ} (h : Bnd ω m n ((x, y), false)) : 0 < x ∧ x < m ∧ 0 ≤ y ∧ y + 1 ≤ n := by
  have h1 : 0 ≤ x ∧ x ≤ m ∧ 0 ≤ y ∧ y + 1 ≤ n := by
    have := h.1
    unfold EdgeInRect InRect Edge.ends at this
    simp at this
    omega
  have hnb := h.2
  simp only [Edge.ends, Bool.false_eq_true, if_false] at hnb
  by_cases hx0 : x = 0
  · subst hx0
    exact absurd (iff_of_true (MSet_left (by omega) y (by omega) (by omega)) (MSet_left (by omega) (y + 1) (by omega) (by omega))) hnb
  · by_cases hxm : x = m
    · subst hxm
      exact absurd (iff_of_false (MSet_right hno y) (MSet_right hno (y + 1))) hnb
    · omega

omit hno in
theorem Bnd_horiz {x y : ℤ} (h : Bnd ω m n ((x, y), true)) : 0 ≤ x ∧ x + 1 ≤ m ∧ 0 ≤ y ∧ y ≤ n := by
  have h1 := h.1
  unfold EdgeInRect InRect Edge.ends at h1
  simp at h1
  omega

theorem Gadj_mem {d d' : Vtx} (h : Gadj ω m n d d') : InRect 0 (m - 1) (-1) n d ∧ InRect 0 (m - 1) (-1) n d' := by
  obtain ⟨hadj, hb⟩ := h
  obtain ⟨a, b⟩ := d
  obtain ⟨a', b'⟩ := d'
  have hadj' := hadj
  unfold VAdj at hadj'
  dsimp only at hadj'
  unfold InRect
  dsimp only
  rcases hadj' with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · subst h1 h2
    rw [dc_h1] at hb
    have := Bnd_vert hno hb
    omega
  · subst h1 h2
    rw [dc_h2] at hb
    have := Bnd_vert hno hb
    omega
  · subst h1 h2
    rw [dc_v1] at hb
    have := Bnd_horiz hb
    omega
  · subst h1 h2
    rw [dc_v2] at hb
    have := Bnd_horiz hb
    omega

omit hno in
theorem Gadj_symm {d d' : Vtx} (h : Gadj ω m n d d') : Gadj ω m n d' d :=
  ⟨vadj_symm h.1, by rw [dualCrossed_comm (vadj_symm h.1)]; exact h.2⟩

omit hno in
theorem gadj_right (a b : ℤ) : Gadj ω m n (a, b) (a + 1, b) ↔
    (0 ≤ a + 1 ∧ a + 1 ≤ m ∧ 0 ≤ b ∧ b + 1 ≤ n) ∧ ¬ (MSet ω m n (a + 1, b) ↔ MSet ω m n (a + 1, b + 1)) := by
  simp only [Gadj, Bnd, dc_h1, EdgeInRect, InRect, Edge.ends, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨(by unfold VAdj; dsimp only; omega : VAdj (a, b) (a + 1, b)), ⟨by omega, by omega⟩, h3⟩

omit hno in
theorem gadj_left (a b : ℤ) : Gadj ω m n (a, b) (a - 1, b) ↔
    (0 ≤ a ∧ a ≤ m ∧ 0 ≤ b ∧ b + 1 ≤ n) ∧ ¬ (MSet ω m n (a, b) ↔ MSet ω m n (a, b + 1)) := by
  have h := dc_h2 (a - 1) b
  rw [sub_add_cancel] at h
  simp only [Gadj, Bnd, h, EdgeInRect, InRect, Edge.ends, Bool.false_eq_true, if_false]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨(by unfold VAdj; dsimp only; omega : VAdj (a, b) (a - 1, b)), ⟨by omega, by omega⟩, h3⟩

omit hno in
theorem gadj_up (a b : ℤ) : Gadj ω m n (a, b) (a, b + 1) ↔
    (0 ≤ a ∧ a + 1 ≤ m ∧ 0 ≤ b + 1 ∧ b + 1 ≤ n) ∧ ¬ (MSet ω m n (a, b + 1) ↔ MSet ω m n (a + 1, b + 1)) := by
  simp only [Gadj, Bnd, dc_v1, EdgeInRect, InRect, Edge.ends, if_true]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨(by unfold VAdj; dsimp only; omega : VAdj (a, b) (a, b + 1)), ⟨by omega, by omega⟩, h3⟩

omit hno in
theorem gadj_down (a b : ℤ) : Gadj ω m n (a, b) (a, b - 1) ↔
    (0 ≤ a ∧ a + 1 ≤ m ∧ 0 ≤ b ∧ b ≤ n) ∧ ¬ (MSet ω m n (a, b) ↔ MSet ω m n (a + 1, b)) := by
  have h := dc_v2 a (b - 1)
  rw [sub_add_cancel] at h
  simp only [Gadj, Bnd, h, EdgeInRect, InRect, Edge.ends, if_true]
  constructor
  · rintro ⟨-, ⟨h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨(by unfold VAdj; dsimp only; omega : VAdj (a, b) (a, b - 1)), ⟨by omega, by omega⟩, h3⟩

/-- The dual vertices joined to the bottom row by paths in `G`. -/
def BSet (ω : Config) (m n : ℤ) (d : Vtx) : Prop :=
  ∃ d0, InRect 0 (m - 1) (-1) n d0 ∧ d0.2 = -1 ∧ Relation.ReflTransGen (Gadj ω m n) d0 d

theorem BSet_inRect {d : Vtx} (h : BSet ω m n d) : InRect 0 (m - 1) (-1) n d := by
  obtain ⟨d0, hd0, -, hr⟩ := h
  induction hr with
  | refl => exact hd0
  | tail _ hs _ => exact (Gadj_mem hno hs).2

omit hno in
theorem BSet_step {d d' : Vtx} (h : BSet ω m n d) (hg : Gadj ω m n d d') : BSet ω m n d' := by
  obtain ⟨d0, h1, h2, hr⟩ := h
  exact ⟨d0, h1, h2, hr.tail hg⟩

omit hno in
theorem BSet_bottom {d : Vtx} (h : InRect 0 (m - 1) (-1) n d) (h2 : d.2 = -1) : BSet ω m n d :=
  ⟨d, h, h2, Relation.ReflTransGen.refl⟩

/-- The finite set `B` of the dual vertices joined to the bottom row. -/
noncomputable def Bfin (ω : Config) (m n : ℤ) : Finset Vtx :=
  ((Finset.Icc (0 : ℤ) (m - 1)) ×ˢ (Finset.Icc (-1 : ℤ) n)).filter (BSet ω m n)

theorem mem_Bfin {d : Vtx} : d ∈ Bfin ω m n ↔ BSet ω m n d := by
  simp only [Bfin, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    have := BSet_inRect hno h
    unfold InRect at this
    exact ⟨⟨⟨this.1, this.2.1⟩, this.2.2.1, this.2.2.2⟩, h⟩

/-- The indicator of an edge of `G` in `ℤ / 2`. -/
noncomputable def gi (ω : Config) (m n : ℤ) (d d' : Vtx) : ZMod 2 := if Gadj ω m n d d' then 1 else 0

theorem sum_Bfin_eq (a b : ℤ) (hd : (a, b) ∈ Bfin ω m n) :
    ∑ d' ∈ Bfin ω m n, gi ω m n (a, b) d' =
      gi ω m n (a, b) (a + 1, b) + gi ω m n (a, b) (a - 1, b) + gi ω m n (a, b) (a, b + 1) + gi ω m n (a, b) (a, b - 1) := by
  set N : Finset Vtx := {(a + 1, b), (a - 1, b), (a, b + 1), (a, b - 1)} with hN
  have hdB := (mem_Bfin hno).1 hd
  have h1 : ∑ d' ∈ Bfin ω m n, gi ω m n (a, b) d' = ∑ d' ∈ Bfin ω m n ∪ N, gi ω m n (a, b) d' := by
    refine Finset.sum_subset Finset.subset_union_left fun x _ hx => ?_
    unfold gi
    rw [if_neg]
    intro hg
    exact hx ((mem_Bfin hno).2 (BSet_step hdB hg))
  have h2 : ∑ d' ∈ N, gi ω m n (a, b) d' = ∑ d' ∈ Bfin ω m n ∪ N, gi ω m n (a, b) d' := by
    refine Finset.sum_subset Finset.subset_union_right fun x _ hx => ?_
    unfold gi
    rw [if_neg]
    intro hg
    apply hx
    obtain ⟨a', b'⟩ := x
    have := hg.1
    unfold VAdj at this
    simp only [hN, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [h1, ← h2, hN]
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega

omit hno in
theorem four_even (P Q R S : Prop) :
    ((if ¬ (Q ↔ R) then 1 else 0) + (if ¬ (P ↔ S) then 1 else 0) + (if ¬ (S ↔ R) then 1 else 0) + (if ¬ (P ↔ Q) then 1 else 0) : ZMod 2) = 0 := by
  by_cases P <;> by_cases Q <;> by_cases R <;> by_cases S <;> simp [*] <;> decide

omit hno in
theorem deg_interior (a b : ℤ) (h1 : 0 ≤ a) (h2 : a ≤ m - 1) (h3 : 0 ≤ b) (h4 : b ≤ n - 1) :
    gi ω m n (a, b) (a + 1, b) + gi ω m n (a, b) (a - 1, b) + gi ω m n (a, b) (a, b + 1) + gi ω m n (a, b) (a, b - 1) = 0 := by
  unfold gi
  simp only [gadj_right, gadj_left, gadj_up, gadj_down]
  have c1 : 0 ≤ a + 1 ∧ a + 1 ≤ m ∧ 0 ≤ b ∧ b + 1 ≤ n := by omega
  have c2 : 0 ≤ a ∧ a ≤ m ∧ 0 ≤ b ∧ b + 1 ≤ n := by omega
  have c3 : 0 ≤ a ∧ a + 1 ≤ m ∧ 0 ≤ b + 1 ∧ b + 1 ≤ n := by omega
  have c4 : 0 ≤ a ∧ a + 1 ≤ m ∧ 0 ≤ b ∧ b ≤ n := by omega
  simp only [c1, c2, c3, c4, true_and]
  exact four_even _ _ _ _

omit hno in
theorem deg_bottom (a : ℤ) (h1 : 0 ≤ a) (h2 : a ≤ m - 1) (hn : 0 ≤ n) :
    gi ω m n (a, -1) (a + 1, -1) + gi ω m n (a, -1) (a - 1, -1) + gi ω m n (a, -1) (a, -1 + 1) + gi ω m n (a, -1) (a, -1 - 1) =
      if ¬ (MSet ω m n (a, 0) ↔ MSet ω m n (a + 1, 0)) then 1 else 0 := by
  have e1 : gi ω m n (a, -1) (a + 1, -1) = 0 := by
    unfold gi; rw [if_neg]; intro h; have := ((gadj_right a (-1)).1 h).1; omega
  have e2 : gi ω m n (a, -1) (a - 1, -1) = 0 := by
    unfold gi; rw [if_neg]; intro h; have := ((gadj_left a (-1)).1 h).1; omega
  have e4 : gi ω m n (a, -1) (a, -1 - 1) = 0 := by
    unfold gi; rw [if_neg]; intro h; have := ((gadj_down a (-1)).1 h).1; omega
  have e3 : gi ω m n (a, -1) (a, -1 + 1) = if ¬ (MSet ω m n (a, 0) ↔ MSet ω m n (a + 1, 0)) then 1 else 0 := by
    have := gadj_up (ω := ω) (m := m) (n := n) a (-1)
    simp only [show (-1 : ℤ) + 1 = 0 from rfl] at this ⊢
    unfold gi
    have c : 0 ≤ a ∧ a + 1 ≤ m ∧ 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ n := by omega
    simp only [this, c, true_and]
  rw [e1, e2, e3, e4]
  ring

omit hno in
/-- The sum of the degrees over `B`, counted in `ℤ / 2`, vanishes: each edge of `G` inside `B` is counted twice (handshake lemma). -/
theorem T_zero (B : Finset Vtx) : ∑ d ∈ B, ∑ d' ∈ B, gi ω m n d d' = 0 := by
  rw [← Finset.sum_product' (f := fun d d' => gi ω m n d d')]
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hne => ?_) (fun p hp => ?_) (fun p _ => Prod.swap_swap p)
  · by_cases hG : Gadj ω m n p.1 p.2
    · have hG' := Gadj_symm hG
      simp only [gi, Prod.fst_swap, Prod.snd_swap, hG, hG', if_true]
      decide
    · have hG' : ¬ Gadj ω m n p.2 p.1 := fun h => hG (Gadj_symm h)
      simp only [gi, Prod.fst_swap, Prod.snd_swap, hG, hG', if_false]
      decide
  · intro heq
    apply hne
    have h1 : p.2 = p.1 := by
      have := congrArg Prod.fst heq
      simpa using this
    have hG : ¬ Gadj ω m n p.1 p.2 := fun h => vadj_irrefl _ (by rw [h1] at h; exact h.1)
    simp [gi, hG]
  · rw [Finset.mem_product] at hp ⊢
    exact ⟨hp.2, hp.1⟩

theorem T_eq (hm : 0 ≤ m) (hn : 0 ≤ n) (htop : ∀ d ∈ Bfin ω m n, d.2 ≠ n) :
    ∑ d ∈ Bfin ω m n, ∑ d' ∈ Bfin ω m n, gi ω m n d d' =
      ∑ i ∈ range m.toNat, (if ¬ (MSet ω m n ((i : ℤ), 0) ↔ MSet ω m n ((i : ℤ) + 1, 0)) then (1 : ZMod 2) else 0) := by
  have h1 : ∀ d ∈ Bfin ω m n, ∑ d' ∈ Bfin ω m n, gi ω m n d d' =
      if d.2 = -1 then (if ¬ (MSet ω m n (d.1, 0) ↔ MSet ω m n (d.1 + 1, 0)) then (1 : ZMod 2) else 0) else 0 := by
    intro d hd
    obtain ⟨a, b⟩ := d
    have hdB := (mem_Bfin hno).1 hd
    have hr := BSet_inRect hno hdB
    unfold InRect at hr
    dsimp only at hr
    have hne := htop _ hd
    dsimp only at hne
    rw [sum_Bfin_eq hno a b hd]
    dsimp only
    by_cases hb : b = -1
    · subst hb
      rw [if_pos rfl]
      exact deg_bottom a hr.1 hr.2.1 hn
    · rw [if_neg hb]
      exact deg_interior a b hr.1 hr.2.1 (by omega) (by omega)
  have h2 : (Bfin ω m n).filter (fun d => d.2 = -1) = (range m.toNat).image (fun i : ℕ => ((i : ℤ), (-1 : ℤ))) := by
    ext ⟨a, b⟩
    constructor
    · intro h
      rw [Finset.mem_filter] at h
      obtain ⟨hd, hb⟩ := h
      have := BSet_inRect hno ((mem_Bfin hno).1 hd)
      unfold InRect at this
      dsimp only at this hb
      refine Finset.mem_image.2 ⟨a.toNat, Finset.mem_range.2 (by omega), ?_⟩
      simp only [Prod.mk.injEq]
      exact ⟨by omega, hb.symm⟩
    · intro h
      obtain ⟨i, hi, he⟩ := Finset.mem_image.1 h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hi' := Finset.mem_range.1 hi
      refine Finset.mem_filter.2 ⟨(mem_Bfin hno).2 (BSet_bottom ⟨?_, ?_, ?_, ?_⟩ rfl), rfl⟩ <;> simp <;> omega
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, h2, Finset.sum_image]
  · intro i _ j _ hij
    simpa using hij

/-- If `R` has no horizontal crossing, some dual vertex of the top row is joined to the bottom row by a path in `G`.
Step 1 of the solution of x.percolation-annulus-cycle (`chapter-solutions.tex` lines 5213-5217 at 65beea4). Line 5216
picks a component of `G` with an odd number of degree-one vertices of the bottom row (their total is odd, line 5215) and
applies the handshake count to it. Here the same count is summed over all components meeting the bottom row, i.e.
applied to their union `B`. If `B` missed the top row, the vertices of odd degree in `B` would be exactly the degree-one
vertices of the bottom row, so their number, the number of changes of membership in `M` along the bottom side (odd),
would be even. The conclusion is the printed one: a path of `G` from the bottom row to the top row. -/
theorem exists_top (hm : 0 ≤ m) (hn : 0 ≤ n) : ∃ d, BSet ω m n d ∧ d.2 = n := by
  by_contra h
  push Not at h
  have htop : ∀ d ∈ Bfin ω m n, d.2 ≠ n := fun d hd => h d ((mem_Bfin hno).1 hd)
  have T0 := T_zero (ω := ω) (m := m) (n := n) (Bfin ω m n)
  rw [T_eq hno hm hn htop] at T0
  have hpar := walk_boundary_parity2 (fun i : ℕ => ((i : ℤ), (0 : ℤ))) (MSet ω m n) m.toNat
  have hL := MSet_left (ω := ω) hm 0 le_rfl hn
  have hR := MSet_right hno 0
  have hmt : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg hm
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, hmt] at hpar
  rw [if_neg (by tauto)] at hpar
  have : (∑ i ∈ range m.toNat, (if ¬ (MSet ω m n ((i : ℤ), 0) ↔ MSet ω m n ((i : ℤ) + 1, 0)) then (1 : ZMod 2) else 0)) =
      ∑ i ∈ range m.toNat, (if (MSet ω m n ((i : ℤ), 0) ↔ MSet ω m n ((i : ℤ) + 1, 0)) then (0 : ZMod 2) else 1) :=
    Finset.sum_congr rfl fun i _ => by rw [ite_not]
  rw [this, hpar] at T0
  exact absurd T0 (by decide)

/-- If `R` has no horizontal crossing, `R*` has a vertical crossing, made of duals of edges of `∂M` (`chapter-solutions.tex` line 5217, "a path in it
contains a vertical crossing of `R*`"). -/
theorem dualVCrossing_of_no_hcrossing (hm : 0 ≤ m) (hn : 0 ≤ n) : DualVCrossing ω m n := by
  obtain ⟨d, ⟨d0, hd0, hd02, hr⟩, hd2⟩ := exists_top hno hm hn
  obtain ⟨k, γ, h0, hk, hs⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen hr
  have hmem : ∀ i ≤ k, InRect 0 (m - 1) (-1) n (γ i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]; exact hd0
    · have := (Gadj_mem hno (hs (i - 1) (by omega))).2
      rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨i, j, hij, hjk, hi, hj, hlo, hhi⟩ := cut_walk γ k Prod.snd (-1) n (by rw [h0]; exact hd02) (by rw [hk]; exact hd2)
  refine ⟨j - i, fun t => γ (i + t.val), fun t => ?_, fun t => hmem _ (by have := t.2; omega), fun t => ?_, ?_, ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · have h := hs (i + t.val) (by have := t.2; omega)
    refine ⟨?_, ?_⟩
    · simpa [Nat.add_assoc] using h.1
    · simpa [Nat.add_assoc] using Bnd_closed hno h.2
  · have h := hs (i + t.val) (by have := t.2; omega)
    simpa [Nat.add_assoc] using h.2.1
  · simpa using hi
  · simp only [Fin.val_last]
    rw [show i + (j - i) = j by omega]; exact hj
  · have := hlo (i + t.val) (by omega) (by have := t.2; omega) ht
    exact Fin.ext (by simpa using this)
  · have := hhi (i + t.val) (by omega) (by have := t.2; omega) ht
    exact Fin.ext (by simp only [Fin.val_last]; have := t.2; omega)

end Existence

/-- **Step 1** (`chapter-solutions.tex` line 5213): for `R = [0, m] × [0, n]` with `m ≥ 0` and `n ≥ 0` (the book has `m ≥ 1`), `R` has a
horizontal crossing if and only if `R*` has no vertical crossing. So exactly one of them occurs. -/
theorem hcrossing_iff_not_dualVCrossing {m n : ℤ} (hm : 0 ≤ m) (hn : 0 ≤ n) (ω : Config) :
    HCrossing ω 0 m 0 n ↔ ¬ DualVCrossing ω m n := by
  constructor
  · exact fun h hd => not_hcrossing_and_dualVCrossing m n ω h hd
  · intro h
    by_contra hno
    exact h (dualVCrossing_of_no_hcrossing hno hm hn)

/-! ### The by-product of Step 1: the set `M` and a crossing made of duals of edges of `∂M` -/

/-- If `R = [0, m] × [0, n]` has no horizontal crossing, there is a walk of dual vertices from the bottom row to the top row, meeting them only at its ends,
whose steps are the duals of edges of `∂M` (`chapter-solutions.tex` lines 5217 and 5231: "the duals of the edges with exactly one endpoint in `M_K` ...
contain a vertical crossing"). This is the proof of `dualVCrossing_of_no_hcrossing` with the conclusion that its steps lie in `∂M` (`Gadj`, i.e. `Bnd ω m n`, the edges of `R` with exactly one endpoint in `MSet ω m n`) kept; Step 3 applies it to the dual lattice (`Reflection.lean`, `exists_good`). -/
theorem exists_boundary_walk {ω : Config} {m n : ℤ} (hno : ¬ HCrossing ω 0 m 0 n) (hm : 0 ≤ m) (hn : 0 ≤ n) :
    ∃ (k : ℕ) (γ : ℕ → Vtx), (∀ i ≤ k, InRect 0 (m - 1) (-1) n (γ i)) ∧ (∀ i < k, Gadj ω m n (γ i) (γ (i + 1))) ∧
      (γ 0).2 = -1 ∧ (γ k).2 = n ∧ (∀ t ≤ k, (γ t).2 = -1 → t = 0) ∧ (∀ t ≤ k, (γ t).2 = n → t = k) := by
  obtain ⟨d, ⟨d0, hd0, hd02, hr⟩, hd2⟩ := exists_top hno hm hn
  obtain ⟨k, γ, h0, hk, hs⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen hr
  have hmem : ∀ i ≤ k, InRect 0 (m - 1) (-1) n (γ i) := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]; exact hd0
    · have := (Gadj_mem hno (hs (i - 1) (by omega))).2
      rwa [show i - 1 + 1 = i by omega] at this
  obtain ⟨i, j, hij, hjk, hi, hj, hlo, hhi⟩ := cut_walk γ k Prod.snd (-1) n (by rw [h0]; exact hd02) (by rw [hk]; exact hd2)
  refine ⟨j - i, fun t => γ (i + t), fun t ht => hmem _ (by omega), fun t ht => ?_, by simpa using hi, ?_, fun t ht h => ?_, fun t ht h => ?_⟩
  · have h := hs (i + t) (by omega)
    simpa [Nat.add_assoc] using h
  · simpa [show i + (j - i) = j by omega] using hj
  · have := hlo (i + t) (by omega) (by omega) h
    omega
  · have := hhi (i + t) (by omega) (by omega) h
    omega

end LaplacianGrowth.Percolation
