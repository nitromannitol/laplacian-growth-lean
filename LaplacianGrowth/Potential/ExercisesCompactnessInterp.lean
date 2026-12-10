import LaplacianGrowth.Potential.GreenZd
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring

/-!
# `x.harmonic-compactness`, second step: the multilinear interpolation (`chapter-solutions.tex`, pin `65beea4`)

Solution of `x.harmonic-compactness`, line 2533: "Hence the interpolations are Lipschitz on `K`, uniformly in `n`". The
interpolation is `eq:multilinear-interpolation` of `dirichlet-problem.tex` (lines 1042-1053, same pin): `mInterp` has the
body of the Book-level `Statement.multilinearInterp` (a library file cannot import a Book file; the two are identified
by `rfl` in the Book proof). This file has the facts about `mInterp` that the Lipschitz bound uses (FILL: the solution
says "hence"):

* `mInterp_lattice`: `𝓜_δ f = f` at lattice points (`dirichlet-problem.tex` line 1057);
* `sum_prod_wt`, `abs_mInterp_le`: the weights `∏_i p_i^{b_i}(1 - p_i)^{1 - b_i}` are nonnegative with sum `1`, so
  `𝓜_δ f(x)` is a convex combination of the `2^d` corner values;
* `mInterp_line`: along the coordinate `i`, `𝓜_δ f` is the linear interpolation of the values `G(m)` at the slices
  `x_i = δm` (`G` the interpolation in the other coordinates);
* `lip_1d`: a linear interpolation with increments `|G(m+1) - G(m)| ≤ Lδ` is `L`-Lipschitz;
* `lip_coord`: `|𝓜_δ f(x + s'e_i) - 𝓜_δ f(x + se_i)| ≤ L(s' - s)` when the lattice differences of `f` in the
  direction `e_i` at the corners met are at most `Lδ`.
-/

open Finset

namespace LaplacianGrowth.CompactnessInterp

open LaplacianGrowth

variable {d : ℕ}

/-- The multilinear interpolation `𝓜_δ f` (`eq:multilinear-interpolation`, `dirichlet-problem.tex` lines 1042-1053):
the body of the Book-level `Statement.multilinearInterp`. -/
noncomputable def mInterp (d : ℕ) (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  ∑ b : Fin d → Fin 2, f (WithLp.toLp 2 fun i => δ * ⌊x i / δ⌋ + δ * ((b i : ℕ) : ℝ)) *
    ∏ i, ((x i - δ * ⌊x i / δ⌋) / δ) ^ (b i : ℕ) * (1 - (x i - δ * ⌊x i / δ⌋) / δ) ^ (1 - (b i : ℕ))

/-- The weight `p^s (1 - p)^{1 - s}` of the corner bit `s ∈ {0, 1}`. -/
noncomputable def wt (s : Fin 2) (p : ℝ) : ℝ := p ^ (s : ℕ) * (1 - p) ^ (1 - (s : ℕ))

/-- `p_i = (x_i - δ⌊x_i/δ⌋)/δ`. -/
noncomputable def frac (δ t : ℝ) : ℝ := (t - δ * ⌊t / δ⌋) / δ

/-- The corner `x^- + δb`. -/
noncomputable def corner (δ : ℝ) (x : EucSpace d) (b : Fin d → Fin 2) : EucSpace d :=
  WithLp.toLp 2 fun i => δ * ⌊x i / δ⌋ + δ * ((b i : ℕ) : ℝ)

theorem mInterp_eq (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) :
    mInterp d δ f x = ∑ b : Fin d → Fin 2, f (corner δ x b) * ∏ i, wt (b i) (frac δ (x i)) := rfl

theorem wt_zero (p : ℝ) : wt 0 p = 1 - p := by simp [wt]

theorem wt_one (p : ℝ) : wt 1 p = p := by simp [wt]

theorem fin2_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> simp

theorem frac_mem (δ t : ℝ) (hδ : 0 < δ) : 0 ≤ frac δ t ∧ frac δ t < 1 := by
  have h1 : δ * ⌊t / δ⌋ ≤ t := by
    have := Int.floor_le (t / δ)
    calc δ * ⌊t / δ⌋ ≤ δ * (t / δ) := mul_le_mul_of_nonneg_left this hδ.le
      _ = t := by field_simp
  have h2 : t < δ * ⌊t / δ⌋ + δ := by
    have := Int.lt_floor_add_one (t / δ)
    calc t = δ * (t / δ) := by field_simp
      _ < δ * (⌊t / δ⌋ + 1) := mul_lt_mul_of_pos_left this hδ
      _ = δ * ⌊t / δ⌋ + δ := by ring
  unfold frac
  constructor
  · exact div_nonneg (by linarith) hδ.le
  · rw [div_lt_one hδ]
    linarith

theorem wt_nonneg {δ : ℝ} (hδ : 0 < δ) (s : Fin 2) (t : ℝ) : 0 ≤ wt s (frac δ t) := by
  have h := frac_mem δ t hδ
  rcases fin2_cases s with rfl | rfl
  · rw [wt_zero]
    linarith
  · rw [wt_one]
    exact h.1

/-- The weights of the `2^d` corners have sum `1`. -/
theorem sum_prod_wt (p : Fin d → ℝ) : ∑ b : Fin d → Fin 2, ∏ i, wt (b i) (p i) = 1 := by
  rw [← Fintype.prod_sum (fun i s => wt s (p i))]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Fin.sum_univ_two, wt_zero, wt_one]
  ring

/-- `|𝓜_δ f(x)| ≤ M` when `|f| ≤ M` at the `2^d` corners of `x` (a convex combination). -/
theorem abs_mInterp_le {δ : ℝ} (hδ : 0 < δ) {f : EucSpace d → ℝ} {x : EucSpace d} {M : ℝ}
    (hM : ∀ b, |f (corner δ x b)| ≤ M) : |mInterp d δ f x| ≤ M := by
  rw [mInterp_eq]
  have hw : ∀ b : Fin d → Fin 2, 0 ≤ ∏ i, wt (b i) (frac δ (x i)) := fun b =>
    Finset.prod_nonneg fun i _ => wt_nonneg hδ _ _
  calc |∑ b : Fin d → Fin 2, f (corner δ x b) * ∏ i, wt (b i) (frac δ (x i))|
      ≤ ∑ b : Fin d → Fin 2, |f (corner δ x b) * ∏ i, wt (b i) (frac δ (x i))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Fin d → Fin 2, M * ∏ i, wt (b i) (frac δ (x i)) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul, abs_of_nonneg (hw b)]
        exact mul_le_mul_of_nonneg_right (hM b) (hw b)
    _ = M := by rw [← Finset.mul_sum, sum_prod_wt, mul_one]

/-- `𝓜_δ f = f` at lattice points (`dirichlet-problem.tex` line 1057). -/
theorem mInterp_lattice {δ : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) {x : EucSpace d} (hx : x ∈ latticeDelta d δ) :
    mInterp d δ f x = f x := by
  choose z hz using hx
  have hfl : ∀ i, (⌊x i / δ⌋ : ℝ) = z i := fun i => by
    rw [hz i, mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast]
  have hfr : ∀ i, frac δ (x i) = 0 := fun i => by
    rw [frac, hfl i, hz i, sub_self, zero_div]
  rw [mInterp_eq, Finset.sum_eq_single (0 : Fin d → Fin 2)]
  · have hc : corner δ x 0 = x := by
      ext i
      simp [corner, hfl i, ← hz i]
    simp [hc, hfr, wt_zero]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    have hbi : b i = 1 := (fin2_cases (b i)).resolve_left hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hbi, wt_one, hfr]), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-! ### Along one coordinate -/

/-- `∑_b F(b) = ∑_{b_i = 0} (F(b) + F(b with b_i = 1))`. -/
theorem sum_split (i : Fin d) (F : (Fin d → Fin 2) → ℝ) :
    ∑ b, F b = ∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0), (F b + F (Function.update b i 1)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not univ (fun b : Fin d → Fin 2 => b i = 0)]
  congr 1
  refine Finset.sum_nbij' (fun b => Function.update b i 0) (fun b => Function.update b i 1) ?_ ?_ ?_ ?_ ?_
  · intro b _
    simp
  · intro b _
    simp
  · intro b hb
    have hb1 : b i = 1 := (fin2_cases (b i)).resolve_left (by simpa using hb)
    rw [Function.update_idem, ← hb1, Function.update_eq_self]
  · intro b hb
    have hb0 : b i = 0 := by simpa using hb
    rw [Function.update_idem, ← hb0, Function.update_eq_self]
  · intro b hb
    have hb1 : b i = 1 := (fin2_cases (b i)).resolve_left (by simpa using hb)
    rw [Function.update_idem, ← hb1, Function.update_eq_self]

/-- The product of the weights with `b_i` set to `s`: `wt(s, q_i) ∏_{j ≠ i} wt(b_j, q_j)`. -/
theorem prod_wt_update (i : Fin d) (b : Fin d → Fin 2) (s : Fin 2) (q : Fin d → ℝ) :
    ∏ j, wt (Function.update b i s j) (q j) = wt s (q i) * ∏ j ∈ univ.erase i, wt (b j) (q j) := by
  rw [← Finset.mul_prod_erase univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The weights of the corners with `b_i = 0` in the other coordinates have sum `1`. -/
theorem sum_prod_wt_erase (i : Fin d) (q : Fin d → ℝ) :
    ∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0), ∏ j ∈ univ.erase i, wt (b j) (q j) = 1 := by
  have h := sum_prod_wt (Function.update q i 0)
  rw [sum_split i] at h
  rw [← h]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : b i = 0 := by simpa using hb
  have hu : Function.update b i 0 = b := by rw [← hb0, Function.update_eq_self]
  have he : ∀ s : Fin 2, ∏ j ∈ univ.erase i, wt (b j) (Function.update q i 0 j) =
      ∏ j ∈ univ.erase i, wt (b j) (q j) := fun _ =>
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  conv_rhs => rw [← hu]
  rw [prod_wt_update, prod_wt_update, he 0, Function.update_self, wt_zero, wt_one]
  ring

/-- The corner of the slice `x_i = δm`: coordinate `i` is `δm`, coordinate `j ≠ i` is `δ⌊x_j/δ⌋ + δb_j`. -/
noncomputable def cornerAt (δ : ℝ) (x : EucSpace d) (i : Fin d) (m : ℤ) (b : Fin d → Fin 2) : EucSpace d :=
  WithLp.toLp 2 fun j => if j = i then δ * m else δ * ⌊x j / δ⌋ + δ * ((b j : ℕ) : ℝ)

/-- The interpolation of the corner values in the slice `x_i = δm` (in the coordinates `j ≠ i`). -/
noncomputable def slice (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) (i : Fin d) (m : ℤ) : ℝ :=
  ∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0),
    f (cornerAt δ x i m b) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j))

/-- Along the coordinate `i`: for `y` with `y_j = x_j` (`j ≠ i`), `𝓜_δ f(y) = (1 - p) G(k) + p G(k + 1)` with
`k = ⌊y_i/δ⌋`, `p = (y_i - δk)/δ` and `G` = `slice`. -/
theorem mInterp_line (δ : ℝ) (f : EucSpace d → ℝ) (x y : EucSpace d) (i : Fin d) (hy : ∀ j, j ≠ i → y j = x j) :
    mInterp d δ f y = (1 - frac δ (y i)) * slice δ f x i ⌊y i / δ⌋ + frac δ (y i) * slice δ f x i (⌊y i / δ⌋ + 1) := by
  rw [mInterp_eq, sum_split i, slice, slice, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : b i = 0 := by simpa using hb
  have hu : Function.update b i 0 = b := by rw [← hb0, Function.update_eq_self]
  have hprod : ∏ j ∈ univ.erase i, wt (b j) (frac δ (y j)) = ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)) :=
    Finset.prod_congr rfl fun j hj => by rw [hy j (Finset.ne_of_mem_erase hj)]
  have hc0 : corner δ y b = cornerAt δ x i ⌊y i / δ⌋ b := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [corner, cornerAt, hb0]
    · simp [corner, cornerAt, hj, hy j hj]
  have hc1 : corner δ y (Function.update b i 1) = cornerAt δ x i (⌊y i / δ⌋ + 1) b := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [corner, cornerAt]
      ring
    · simp [corner, cornerAt, hj, hy j hj]
  have hw0 : ∏ j, wt (b j) (frac δ (y j)) = wt 0 (frac δ (y i)) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (y j)) := by
    conv_lhs => rw [← hu]
    exact prod_wt_update i b 0 _
  rw [hc0, hc1, hw0, prod_wt_update, hprod, wt_zero, wt_one]
  ring

/-- The slices one step apart: `cornerAt (m + 1) = cornerAt m + δ e_i`. -/
theorem cornerAt_succ (δ : ℝ) (x : EucSpace d) (i : Fin d) (m : ℤ) (b : Fin d → Fin 2) :
    cornerAt δ x i (m + 1) b = cornerAt δ x i m b + δ • eucBasis d i := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [cornerAt, eucBasis]
    ring
  · simp [cornerAt, eucBasis, hj]

theorem cornerAt_mem (δ : ℝ) (x : EucSpace d) (i : Fin d) (m : ℤ) (b : Fin d → Fin 2) :
    cornerAt δ x i m b ∈ latticeDelta d δ := by
  intro j
  by_cases hj : j = i
  · exact ⟨m, by simp [cornerAt, hj]⟩
  · exact ⟨⌊x j / δ⌋ + (b j : ℕ), by simp [cornerAt, hj]; ring⟩

/-- `|G(m + 1) - G(m)| ≤ Lδ` when the differences `f(c + δe_i) - f(c)` at the corners `c` of the slice `δm` are at most
`Lδ` (the weights have sum `1`). -/
theorem abs_slice_succ_sub_le {δ L : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) (x : EucSpace d) (i : Fin d) (m : ℤ)
    (hf : ∀ b : Fin d → Fin 2, b i = 0 →
      |f (cornerAt δ x i m b + δ • eucBasis d i) - f (cornerAt δ x i m b)| ≤ L * δ) :
    |slice δ f x i (m + 1) - slice δ f x i m| ≤ L * δ := by
  have hw : ∀ b : Fin d → Fin 2, 0 ≤ ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)) := fun b =>
    Finset.prod_nonneg fun j _ => wt_nonneg hδ _ _
  rw [slice, slice, ← Finset.sum_sub_distrib]
  calc |∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0),
        (f (cornerAt δ x i (m + 1) b) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)) -
          f (cornerAt δ x i m b) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)))|
      ≤ ∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0),
        |f (cornerAt δ x i (m + 1) b) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)) -
          f (cornerAt δ x i m b) * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ b ∈ univ.filter (fun b : Fin d → Fin 2 => b i = 0), L * δ * ∏ j ∈ univ.erase i, wt (b j) (frac δ (x j)) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hb0 : b i = 0 := by simpa using hb
        rw [← sub_mul, abs_mul, abs_of_nonneg (hw b), cornerAt_succ]
        exact mul_le_mul_of_nonneg_right (hf b hb0) (hw b)
    _ = L * δ := by rw [← Finset.mul_sum, sum_prod_wt_erase, mul_one]

/-! ### The linear interpolation of a sequence -/

/-- The linear interpolation `I(t) = (1 - p) G(k) + p G(k + 1)`, `k = ⌊t/δ⌋`, `p = (t - δk)/δ`. -/
noncomputable def interp1 (δ : ℝ) (G : ℤ → ℝ) (t : ℝ) : ℝ :=
  (1 - frac δ t) * G ⌊t / δ⌋ + frac δ t * G (⌊t / δ⌋ + 1)

theorem interp1_lattice {δ : ℝ} (hδ : 0 < δ) (G : ℤ → ℝ) (m : ℤ) : interp1 δ G (δ * m) = G m := by
  have hfl : ⌊δ * m / δ⌋ = m := by rw [mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast]
  simp [interp1, frac, hfl]

theorem t_eq (δ t : ℝ) (hδ : 0 < δ) : t = δ * (⌊t / δ⌋ + frac δ t) := by
  unfold frac
  field_simp
  ring

/-- `lip_1d`, one step: from `a` to the next lattice point `c = δ(⌊a/δ⌋ + 1)`. -/
theorem interp1_step {δ L : ℝ} (hδ : 0 < δ) (G : ℤ → ℝ) (a : ℝ) (hG : |G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋| ≤ L * δ) :
    |interp1 δ G (δ * ((⌊a / δ⌋ + 1 : ℤ) : ℝ)) - interp1 δ G a| ≤ L * (δ * ((⌊a / δ⌋ + 1 : ℤ) : ℝ) - a) := by
  rw [interp1_lattice hδ]
  have ha := t_eq δ a hδ
  have hp := frac_mem δ a hδ
  have e : G (⌊a / δ⌋ + 1) - interp1 δ G a = (1 - frac δ a) * (G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋) := by
    unfold interp1
    ring
  have e2 : δ * ((⌊a / δ⌋ + 1 : ℤ) : ℝ) - a = (1 - frac δ a) * δ := by
    unfold frac
    push_cast
    field_simp
    ring
  rw [e, e2, abs_mul, abs_of_nonneg (by linarith [hp.2])]
  calc (1 - frac δ a) * |G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋| ≤ (1 - frac δ a) * (L * δ) :=
        mul_le_mul_of_nonneg_left hG (by linarith [hp.2])
    _ = L * ((1 - frac δ a) * δ) := by ring

/-- `lip_1d`, inside one cell: `⌊a/δ⌋ = ⌊b/δ⌋`. -/
theorem interp1_same_cell {δ L : ℝ} (hδ : 0 < δ) (G : ℤ → ℝ) {a b : ℝ} (hab : a ≤ b) (hk : ⌊b / δ⌋ = ⌊a / δ⌋)
    (hG : |G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋| ≤ L * δ) : |interp1 δ G b - interp1 δ G a| ≤ L * (b - a) := by
  have ha := t_eq δ a hδ
  have hb := t_eq δ b hδ
  rw [hk] at hb
  have e : interp1 δ G b - interp1 δ G a = (frac δ b - frac δ a) * (G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋) := by
    unfold interp1
    rw [hk]
    ring
  have e2 : b - a = δ * (frac δ b - frac δ a) := by linear_combination hb - ha
  have hpos : 0 ≤ frac δ b - frac δ a := (mul_nonneg_iff_of_pos_left hδ).1 (by linarith)
  rw [e, abs_mul, abs_of_nonneg hpos, e2]
  calc (frac δ b - frac δ a) * |G (⌊a / δ⌋ + 1) - G ⌊a / δ⌋| ≤ (frac δ b - frac δ a) * (L * δ) :=
        mul_le_mul_of_nonneg_left hG hpos
    _ = L * (δ * (frac δ b - frac δ a)) := by ring

/-- The linear interpolation of a sequence with increments at most `Lδ` between the cells of `a` and `b` is
`L`-Lipschitz on `[a, b]` (by induction on the number of lattice points crossed). -/
theorem lip_1d {δ L : ℝ} (hδ : 0 < δ) (G : ℤ → ℝ) (n : ℕ) :
    ∀ a b : ℝ, a ≤ b → ⌊b / δ⌋ - ⌊a / δ⌋ = n →
      (∀ m : ℤ, ⌊a / δ⌋ ≤ m → m ≤ ⌊b / δ⌋ → |G (m + 1) - G m| ≤ L * δ) →
      |interp1 δ G b - interp1 δ G a| ≤ L * (b - a) := by
  induction n with
  | zero =>
    intro a b hab hn hG
    have hk : ⌊b / δ⌋ = ⌊a / δ⌋ := by omega
    exact interp1_same_cell hδ G hab hk (hG _ le_rfl (by omega))
  | succ n ih =>
    intro a b hab hn hG
    set c : ℝ := δ * ((⌊a / δ⌋ + 1 : ℤ) : ℝ) with hc
    have hcfl : ⌊c / δ⌋ = ⌊a / δ⌋ + 1 := by rw [hc, mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast]
    have hac : a ≤ c := by
      have := (frac_mem δ a hδ).2
      have ha := t_eq δ a hδ
      rw [hc]
      push_cast
      nlinarith
    have hcb : c ≤ b := by
      have h1 : ⌊a / δ⌋ + 1 ≤ ⌊b / δ⌋ := by omega
      have h2 : ((⌊a / δ⌋ + 1 : ℤ) : ℝ) ≤ b / δ := le_trans (by exact_mod_cast h1) (Int.floor_le _)
      rw [hc]
      calc δ * ((⌊a / δ⌋ + 1 : ℤ) : ℝ) ≤ δ * (b / δ) := mul_le_mul_of_nonneg_left h2 hδ.le
        _ = b := by field_simp
    have h1 := interp1_step hδ G a (hG _ le_rfl (by omega))
    have h2 := ih c b hcb (by omega) fun m hm hm' => hG m (by omega) hm'
    calc |interp1 δ G b - interp1 δ G a|
        ≤ |interp1 δ G b - interp1 δ G c| + |interp1 δ G c - interp1 δ G a| := abs_sub_le _ _ _
      _ ≤ L * (b - c) + L * (c - a) := add_le_add h2 h1
      _ = L * (b - a) := by ring


/-- Sanity lemma for `Statement.multilinearInterp` (`eq:multilinear-interpolation`, `dirichlet-problem.tex` line 1057,
"it equals `f` at lattice points"), for its body `mInterp`: for `δ > 0` and a lattice point `x = δ z ∈ δℤ^d`,
`𝓜_δ f(x) = f(x)`. The Book file `Book/Potential/DiscreteExercisesCompactness.lean` restates it for
`Statement.multilinearInterp`. -/
theorem mInterp_toLp_lattice {δ : ℝ} (hδ : 0 < δ) (f : EucSpace d → ℝ) (z : Fin d → ℤ) :
    mInterp d δ f (WithLp.toLp 2 fun i => δ * (z i : ℝ)) = f (WithLp.toLp 2 fun i => δ * (z i : ℝ)) := by
  unfold mInterp
  simp only [mul_div_cancel_left₀ _ hδ.ne', Int.floor_intCast, sub_self, zero_div, one_pow, mul_one, sub_zero]
  rw [Finset.sum_eq_single (0 : Fin d → Fin 2)]
  · simp
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hb
    rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
    exact zero_pow fun h => hi (Fin.ext (by simpa using h))
  · intro h
    exact absurd (Finset.mem_univ _) h

end LaplacianGrowth.CompactnessInterp
