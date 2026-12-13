import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Group.Abs

/-!
# Reduction of an integer matrix to a diagonal matrix by integer row and column operations

Exercise `x.moduloh` of `chapter-sandpile.tex` (book pin `65beea4`), the step of its solution at
`chapter-solutions.tex`, lines 4025-4030: "To reduce `L'` to a diagonal matrix by integer row and column operations,
choose a nonzero entry as the pivot, and reduce the other entries of its row and column by division with remainder. A
nonzero remainder becomes a new pivot of smaller absolute value, so after finitely many steps the pivot's row and column
vanish off the diagonal, and we continue on the remaining submatrix."

* `Reach A B`: `B` is obtained from `A` by integer row and column operations (`B = P A Q`, with `det P` and `det Q`
  units of `ℤ`);
* `colOp j v`: the column operation that adds `v l` times column `j` to column `l` for every `l`; the row operations
  are its transposes;
* `Cleared T C`: for the pivots `t ∈ T` already treated, row `t` and column `t` of `C` vanish off the diagonal; the
  remaining submatrix is the one with rows and columns outside `T`;
* `IsMin T C m`: no matrix reached from `C` with `T` still cleared has a nonzero entry of absolute value less than `m`
  in the remaining submatrix. A pivot of least absolute value is the form in which "after finitely many steps" is
  written: a nonzero remainder would be a pivot of smaller absolute value (`exists_clear_row`);
* `exists_cleared_insert`: one more pivot; `exists_reach_diagonal`: the reduction.
-/

namespace LaplacianGrowth.IntegerPivot

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `B` is obtained from `A` by integer row and column operations (`chapter-solutions.tex`, lines 4025-4026): `B = P A Q`
with `P` and `Q` integer matrices whose determinants are units. -/
def Reach (A B : Matrix ι ι ℤ) : Prop :=
  ∃ P Q : Matrix ι ι ℤ, IsUnit P.det ∧ IsUnit Q.det ∧ B = P * A * Q

theorem Reach.refl (A : Matrix ι ι ℤ) : Reach A A :=
  ⟨1, 1, by simp, by simp, by simp⟩

theorem Reach.trans {A B C : Matrix ι ι ℤ} (h₁ : Reach A B) (h₂ : Reach B C) : Reach A C := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := h₁
  obtain ⟨P', Q', hP', hQ', rfl⟩ := h₂
  refine ⟨P' * P, Q * Q', ?_, ?_, ?_⟩
  · rw [det_mul]
    exact hP'.mul hP
  · rw [det_mul]
    exact hQ.mul hQ'
  · simp only [Matrix.mul_assoc]

/-- Row operations are the transposes of column operations. -/
theorem Reach.transpose {A B : Matrix ι ι ℤ} (h : Reach A B) : Reach Aᵀ Bᵀ := by
  obtain ⟨P, Q, hP, hQ, rfl⟩ := h
  refine ⟨Qᵀ, Pᵀ, by rwa [det_transpose], by rwa [det_transpose], ?_⟩
  simp only [transpose_mul, Matrix.mul_assoc]

/-- The column operation that adds `v l` times column `j` to column `l`, for every `l` (used with `v j = 0`), as the
matrix by which one multiplies on the right. -/
def colOp (j : ι) (v : ι → ℤ) : Matrix ι ι ℤ :=
  1 + Matrix.of fun x l => if x = j then v l else 0

theorem mul_colOp_apply (C : Matrix ι ι ℤ) (j : ι) (v : ι → ℤ) (x l : ι) :
    (C * colOp j v) x l = C x l + C x j * v l := by
  rw [colOp, Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp
  · intro z _ hz
    simp [hz]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- A column operation is invertible over `ℤ`: its inverse subtracts the same multiples. -/
theorem isUnit_det_colOp (j : ι) (v : ι → ℤ) (hv : v j = 0) : IsUnit (colOp j v).det := by
  have h : colOp j v * colOp j (-v) = 1 := by
    ext x l
    rw [mul_colOp_apply]
    simp only [colOp, Matrix.add_apply, Matrix.of_apply, Pi.neg_apply]
    by_cases hx : x = j
    · rw [if_pos hx, if_pos hx, hv, hx, one_apply_eq]
      ring
    · rw [if_neg hx, if_neg hx, one_apply_ne hx]
      ring
  exact IsUnit.of_mul_eq_one (colOp j (-v)).det (by rw [← det_mul, h, det_one])

/-- A column operation is an integer column operation in the sense of `Reach`. -/
theorem reach_mul_colOp (C : Matrix ι ι ℤ) (j : ι) (v : ι → ℤ) (hv : v j = 0) : Reach C (C * colOp j v) :=
  ⟨1, colOp j v, by simp, isUnit_det_colOp j v hv, by simp⟩

/-- The rows and the columns of the pivots `t ∈ T` vanish off the diagonal (`chapter-solutions.tex`, lines 4028-4029). -/
def Cleared (T : Finset ι) (C : Matrix ι ι ℤ) : Prop :=
  ∀ t ∈ T, ∀ x, x ≠ t → C t x = 0 ∧ C x t = 0

omit [Fintype ι] [DecidableEq ι] in
theorem Cleared.transpose {T : Finset ι} {C : Matrix ι ι ℤ} (h : Cleared T C) : Cleared T Cᵀ :=
  fun t ht x hx => ⟨(h t ht x hx).2, (h t ht x hx).1⟩

/-- A column operation within the remaining submatrix does not change the rows and the columns of the earlier pivots. -/
theorem Cleared.mul_colOp {T : Finset ι} {C : Matrix ι ι ℤ} (h : Cleared T C) {j : ι} (hj : j ∉ T) {v : ι → ℤ}
    (hv : ∀ t ∈ T, v t = 0) : Cleared T (C * colOp j v) := by
  intro t ht x hx
  have hjt : j ≠ t := fun e => hj (by rw [e]; exact ht)
  rw [mul_colOp_apply, mul_colOp_apply, (h t ht x hx).1, (h t ht x hx).2, (h t ht j hjt).1, hv t ht]
  simp

omit [Fintype ι] in
theorem Cleared.insert {T : Finset ι} {C : Matrix ι ι ℤ} (hc : Cleared T C) {i : ι}
    (h : ∀ x, x ≠ i → C i x = 0 ∧ C x i = 0) : Cleared (insert i T) C := by
  intro t ht x hx
  rcases Finset.mem_insert.1 ht with rfl | ht
  · exact h x hx
  · exact hc t ht x hx

/-- No matrix reached from `C` with `T` still cleared has, in the remaining submatrix, a nonzero entry of absolute value
less than `m`. -/
def IsMin (T : Finset ι) (C : Matrix ι ι ℤ) (m : ℕ) : Prop :=
  ∀ C', Reach C C' → Cleared T C' → ∀ x y, x ∉ T → y ∉ T → C' x y ≠ 0 → m ≤ (C' x y).natAbs

theorem IsMin.of_reach {T : Finset ι} {C C₁ : Matrix ι ι ℤ} {m : ℕ} (h : IsMin T C m) (hr : Reach C C₁) :
    IsMin T C₁ m :=
  fun C' h' => h C' (hr.trans h')

theorem IsMin.transpose {T : Finset ι} {C : Matrix ι ι ℤ} {m : ℕ} (h : IsMin T C m) : IsMin T Cᵀ m := by
  intro C' hr hc x y hx hy hne
  exact h C'ᵀ (by simpa using hr.transpose) hc.transpose y x hy hx hne

/-- The pivot (`chapter-solutions.tex`, lines 4026-4028): if the remaining submatrix of some matrix reached from `C` is
not zero, there is a reached matrix with a nonzero entry there of least absolute value. The printed descent (lines
4026-4029) is written as a least-pivot choice. -/
theorem exists_isMin {T : Finset ι} {C : Matrix ι ι ℤ}
    (h : ∃ C', Reach C C' ∧ Cleared T C' ∧ ∃ x y, x ∉ T ∧ y ∉ T ∧ C' x y ≠ 0) :
    ∃ C₀ i j, Reach C C₀ ∧ Cleared T C₀ ∧ i ∉ T ∧ j ∉ T ∧ C₀ i j ≠ 0 ∧ IsMin T C₀ (C₀ i j).natAbs := by
  classical
  have hex : ∃ m : ℕ, ∃ C' x y, Reach C C' ∧ Cleared T C' ∧ x ∉ T ∧ y ∉ T ∧ C' x y ≠ 0 ∧ (C' x y).natAbs = m := by
    obtain ⟨C', hr, hc, x, y, hx, hy, hne⟩ := h
    exact ⟨_, C', x, y, hr, hc, hx, hy, hne, rfl⟩
  obtain ⟨C₀, i, j, hr, hc, hi, hj, hne, hm⟩ := Nat.find_spec hex
  refine ⟨C₀, i, j, hr, hc, hi, hj, hne, ?_⟩
  intro C' hr' hc' x y hx hy hne'
  rw [hm]
  exact Nat.find_min' hex ⟨C', x, y, hr.trans hr', hc', hx, hy, hne', rfl⟩

/-- Division with remainder in the row of the pivot (`chapter-solutions.tex`, lines 4027-4028): a nonzero remainder
would be an entry of smaller absolute value, so the pivot of least absolute value divides its row. -/
theorem pivot_dvd_row {T : Finset ι} {C : Matrix ι ι ℤ} {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (hc : Cleared T C)
    (hmin : IsMin T C (C i j).natAbs) (hne : C i j ≠ 0) (l : ι) (hl : l ∉ T) (hlj : l ≠ j) : C i j ∣ C i l := by
  by_contra hnd
  have hvj : (Pi.single l (-(C i l / C i j)) : ι → ℤ) j = 0 := Pi.single_eq_of_ne (Ne.symm hlj) _
  have hvT : ∀ t ∈ T, (Pi.single l (-(C i l / C i j)) : ι → ℤ) t = 0 := fun t ht =>
    Pi.single_eq_of_ne (fun e => hl (by rw [← e]; exact ht)) _
  have hval : (C * colOp j (Pi.single l (-(C i l / C i j)))) i l = C i l % C i j := by
    rw [mul_colOp_apply, Pi.single_eq_same, Int.emod_def]
    ring
  have hr0 : C i l % C i j ≠ 0 := fun e => hnd (Int.dvd_of_emod_eq_zero e)
  have hlt : (C i l % C i j).natAbs < (C i j).natAbs := by
    have h1 := Int.emod_nonneg (C i l) hne
    have h2 := Int.emod_lt (C i l) hne
    omega
  have := hmin (C * colOp j (Pi.single l (-(C i l / C i j))))
    (reach_mul_colOp C j (Pi.single l (-(C i l / C i j))) hvj)
    (hc.mul_colOp hj hvT) i l hi hl (by rw [hval]; exact hr0)
  rw [hval] at this
  omega

/-- The row of the pivot is reduced to the pivot alone by column operations, which do not change the column of the
pivot (`chapter-solutions.tex`, lines 4026-4029). -/
theorem exists_clear_row {T : Finset ι} {C : Matrix ι ι ℤ} {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (hc : Cleared T C)
    (hmin : IsMin T C (C i j).natAbs) (hne : C i j ≠ 0) :
    ∃ C₁, Reach C C₁ ∧ Cleared T C₁ ∧ (∀ l, l ≠ j → C₁ i l = 0) ∧ ∀ x, C₁ x j = C x j := by
  have hvT : ∀ t ∈ T, (fun l => if l = j then 0 else -(C i l / C i j)) t = 0 := by
    intro t ht
    have htj : t ≠ j := fun e => hj (by rw [← e]; exact ht)
    have h0 : C i t = 0 := (hc t ht i (fun e => hi (by rw [e]; exact ht))).2
    simp [htj, h0]
  have hvj : (fun l => if l = j then 0 else -(C i l / C i j)) j = 0 := if_pos rfl
  refine ⟨C * colOp j (fun l => if l = j then 0 else -(C i l / C i j)),
    reach_mul_colOp C j (fun l => if l = j then 0 else -(C i l / C i j)) hvj, hc.mul_colOp hj hvT, ?_, ?_⟩
  · intro l hlj
    simp only [mul_colOp_apply, if_neg hlj]
    by_cases hl : l ∈ T
    · have h0 : C i l = 0 := (hc l hl i (fun e => hi (by rw [e]; exact hl))).2
      rw [h0]
      simp
    · obtain ⟨k, hk⟩ := pivot_dvd_row hi hj hc hmin hne l hl hlj
      rw [hk, Int.mul_ediv_cancel_left _ hne]
      ring
  · intro x
    simp [mul_colOp_apply]

/-- The pivot is brought to the diagonal, with its row reduced to the pivot alone. If the pivot is at `(i, j)` with
`j ≠ i`, its row is first reduced to the entry at `j`; adding column `j` to column `i` puts the same entry at `(i, i)`,
and the row is reduced again. FILL: the solution's "vanish off the diagonal" (`chapter-solutions.tex`, lines
4029-4030) leaves this step implicit. -/
theorem exists_pivot_row {T : Finset ι} {C : Matrix ι ι ℤ} {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (hc : Cleared T C)
    (hmin : IsMin T C (C i j).natAbs) (hne : C i j ≠ 0) :
    ∃ C₂, Reach C C₂ ∧ Cleared T C₂ ∧ C₂ i i ≠ 0 ∧ IsMin T C₂ (C₂ i i).natAbs ∧ ∀ l, l ≠ i → C₂ i l = 0 := by
  obtain ⟨C₁, hr₁, hc₁, hrow₁, hcol₁⟩ := exists_clear_row hi hj hc hmin hne
  by_cases hij : i = j
  · subst hij
    exact ⟨C₁, hr₁, hc₁, by rw [hcol₁]; exact hne, by rw [hcol₁]; exact hmin.of_reach hr₁, hrow₁⟩
  · have hsj : (Pi.single i (1 : ℤ) : ι → ℤ) j = 0 := Pi.single_eq_of_ne (Ne.symm hij) _
    have hsT : ∀ t ∈ T, (Pi.single i (1 : ℤ) : ι → ℤ) t = 0 := fun t ht =>
      Pi.single_eq_of_ne (fun e => hi (by rw [← e]; exact ht)) _
    have hr₂ : Reach C₁ (C₁ * colOp j (Pi.single i 1)) := reach_mul_colOp C₁ j (Pi.single i 1) hsj
    have hc₂ : Cleared T (C₁ * colOp j (Pi.single i 1)) := hc₁.mul_colOp hj hsT
    have hp₂ : (C₁ * colOp j (Pi.single i 1)) i i = C i j := by
      rw [mul_colOp_apply, Pi.single_eq_same, mul_one, hrow₁ i hij, zero_add, hcol₁]
    have hmin₂ : IsMin T (C₁ * colOp j (Pi.single i 1)) ((C₁ * colOp j (Pi.single i 1)) i i).natAbs := by
      rw [hp₂]
      exact (hmin.of_reach hr₁).of_reach hr₂
    have hne₂ : (C₁ * colOp j (Pi.single i 1)) i i ≠ 0 := by
      rw [hp₂]
      exact hne
    obtain ⟨C₂, hr₃, hc₃, hrow₃, hcol₃⟩ := exists_clear_row hi hi hc₂ hmin₂ hne₂
    refine ⟨C₂, (hr₁.trans hr₂).trans hr₃, hc₃, ?_, ?_, hrow₃⟩
    · rw [hcol₃]
      exact hne₂
    · rw [hcol₃]
      exact hmin₂.of_reach hr₃

/-- One more pivot (`chapter-solutions.tex`, lines 4026-4030): if the rows and columns of the pivots in `T` vanish off
the diagonal and `T` is not everything, then after further row and column operations the same holds for one more
index. If the remaining submatrix stays zero, any index outside `T` will do. -/
theorem exists_cleared_insert {T : Finset ι} {C : Matrix ι ι ℤ} (hc : Cleared T C) {i₀ : ι} (hi₀ : i₀ ∉ T) :
    ∃ i, i ∉ T ∧ ∃ C', Reach C C' ∧ Cleared (insert i T) C' := by
  by_cases hz : ∃ C', Reach C C' ∧ Cleared T C' ∧ ∃ x y, x ∉ T ∧ y ∉ T ∧ C' x y ≠ 0
  · obtain ⟨C₀, i, j, hr₀, hc₀, hi, hj, hne, hmin⟩ := exists_isMin hz
    obtain ⟨C₂, hr₂, hc₂, hne₂, hmin₂, hrow₂⟩ := exists_pivot_row hi hj hc₀ hmin hne
    obtain ⟨D, hrD, hcD, hrowD, hcolD⟩ :=
      exists_clear_row (C := C₂ᵀ) (i := i) (j := i) hi hi hc₂.transpose hmin₂.transpose hne₂
    refine ⟨i, hi, Dᵀ, (hr₀.trans hr₂).trans (by simpa using hrD.transpose), hcD.transpose.insert ?_⟩
    intro x hx
    refine ⟨?_, hrowD x hx⟩
    show D x i = 0
    rw [hcolD x]
    exact hrow₂ x hx
  · refine ⟨i₀, hi₀, C, Reach.refl C, hc.insert ?_⟩
    intro x hx
    by_cases hxT : x ∈ T
    · exact ⟨(hc x hxT i₀ (Ne.symm hx)).2, (hc x hxT i₀ (Ne.symm hx)).1⟩
    · refine ⟨?_, ?_⟩
      · by_contra h0
        exact hz ⟨C, Reach.refl C, hc, i₀, x, hi₀, hxT, h0⟩
      · by_contra h0
        exact hz ⟨C, Reach.refl C, hc, x, i₀, hxT, hi₀, h0⟩

/-- "We continue on the remaining submatrix" (`chapter-solutions.tex`, lines 4029-4030): induction on the number of
indices that are not yet pivots. -/
theorem exists_cleared_univ (n : ℕ) : ∀ (T : Finset ι) (C : Matrix ι ι ℤ), Tᶜ.card = n → Cleared T C →
    ∃ C', Reach C C' ∧ Cleared Finset.univ C' := by
  induction n with
  | zero =>
    intro T C hT hc
    have hTu : T = Finset.univ := by
      rw [← Finset.compl_eq_empty_iff]
      exact Finset.card_eq_zero.1 hT
    exact ⟨C, Reach.refl C, hTu ▸ hc⟩
  | succ n ih =>
    intro T C hT hc
    have hne : Tᶜ.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨i, hi, C', hr, hc'⟩ := exists_cleared_insert hc (Finset.mem_compl.1 hi₀)
    have hcard : (insert i T)ᶜ.card = n := by
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.2 hi), hT]
      rfl
    obtain ⟨C'', hr', hc''⟩ := ih (insert i T) C' hcard hc'
    exact ⟨C'', hr.trans hr', hc''⟩

/-- The reduction of an integer matrix to a diagonal matrix by integer row and column operations
(`chapter-solutions.tex`, lines 4025-4030). -/
theorem exists_reach_diagonal (A : Matrix ι ι ℤ) : ∃ d : ι → ℤ, Reach A (diagonal d) := by
  obtain ⟨C, hr, hc⟩ := exists_cleared_univ (Finset.univ (α := ι)).card ∅ A (by simp) (fun t ht => by simp at ht)
  refine ⟨fun i => C i i, ?_⟩
  have hC : C = diagonal fun i => C i i := by
    ext x y
    by_cases hxy : x = y
    · subst hxy
      simp
    · rw [diagonal_apply_ne _ hxy]
      exact (hc x (Finset.mem_univ x) y (Ne.symm hxy)).1
  rw [← hC]
  exact hr

/-- The signs by which the rows are multiplied to make the diagonal entries nonnegative. -/
def signs (d : ι → ℤ) : ι → ℤ := fun i => if d i < 0 then -1 else 1

omit [Fintype ι] [DecidableEq ι] in
theorem signs_mul_self (d : ι → ℤ) (i : ι) : signs d i * signs d i = 1 := by
  unfold signs
  split_ifs <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem signs_mul (d : ι → ℤ) (i : ι) : signs d i * d i = |d i| := by
  unfold signs
  split_ifs with h
  · rw [abs_of_neg h]
    ring
  · rw [abs_of_nonneg (not_lt.1 h)]
    ring

/-- "Multiplying rows by `-1` makes the entries positive" (`chapter-solutions.tex`, lines 4031-4032). -/
theorem reach_diagonal_abs (d : ι → ℤ) : Reach (diagonal d) (diagonal fun i => |d i|) := by
  have hPP : diagonal (signs d) * diagonal (signs d) = 1 := by
    rw [diagonal_mul_diagonal, funext (signs_mul_self d), diagonal_one]
  refine ⟨diagonal (signs d), 1, IsUnit.of_mul_eq_one (diagonal (signs d)).det (by rw [← det_mul, hPP, det_one]),
    by simp, ?_⟩
  rw [Matrix.mul_one, diagonal_mul_diagonal, funext (signs_mul d)]

/-- The reduction with nonnegative diagonal entries (`chapter-solutions.tex`, lines 4025-4032). -/
theorem exists_reach_diagonal_nonneg (A : Matrix ι ι ℤ) : ∃ d : ι → ℤ, (∀ i, 0 ≤ d i) ∧ Reach A (diagonal d) := by
  obtain ⟨d, hd⟩ := exists_reach_diagonal A
  exact ⟨fun i => |d i|, fun i => abs_nonneg (d i), hd.trans (reach_diagonal_abs d)⟩

end LaplacianGrowth.IntegerPivot
