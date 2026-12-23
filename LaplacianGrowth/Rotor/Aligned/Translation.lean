import LaplacianGrowth.Rotor.Aligned.TranslationTools
import LaplacianGrowth.Rotor.Aligned.Circuit

/-!
# The translation lemma

`TranslationLemma_of`: the translation lemma from the averaged energy inequality; `TranslationLemma_holds`: the lemma itself.
Write `b = E + ∇V` with
`V = u/4 - P - l · x`. The averaged energy inequality is tested with `F(x) = j(x+v) - j(x) + K`, an integer field without
divergence, which equals `E(x+v) - E(x) + δ` up to the third derivative of `P`. The quadratic term is handled by a change of
variables; the term with `∇V` by summation by parts, the Poincaré inequality on a lattice square and the second differences
of the kernel. Testing with `±v` and with the quarter turn of `v` controls both components of the average of `b`.
-/

namespace AlignedRotor

open LaplacianGrowth Set MeasureTheory
open scoped Classical

namespace Translation

/-! ### The two sums -/

/-- The quadratic term: a change of variables and Cauchy–Schwarz. -/
lemma quad_bound (s : Finset Z2) (v : Z2) (w E e F : Z2 → ℝ) (A T r η Δ s1 δ : ℝ) (hA : 0 < A) (hT : 0 < T)
    (hr : 0 ≤ r) (hη0 : 0 ≤ η) (hη4 : η ≤ 4) (hs1 : 1 ≤ s1) (hδ : δ ^ 2 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hshift : ∀ f : Z2 → ℝ, ∑ x ∈ s, w x * f (x + v) = ∑ x ∈ s, w (x - v) * f x)
    (hwA : ∀ x, |w x| ≤ A / T ^ 2) (hdw : ∀ x, |w (x - v) - w x| ≤ A * r / T ^ 2)
    (hcard : (s.card : ℝ) ≤ (7 * T) ^ 2) (hE : ∑ x ∈ s, E x ^ 2 ≤ (s1 * T) ^ 2)
    (hEv : ∑ x ∈ s, E (x + v) ^ 2 ≤ (s1 * T) ^ 2) (he : ∀ x ∈ s, |e x| ≤ η)
    (hF : ∀ x, F x = E (x + v) - E x + δ + e x) :
    ∑ x ∈ s, w x * (E x * F x + F x ^ 2 / 2 - δ * E x) ≤
      (A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A) * (r + η + Δ) := by
  have hΔ0 : 0 ≤ Δ := (sq_nonneg _).trans hδ
  have hs10 : 0 < s1 := by linarith only [hs1]
  have hδa : |δ| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (hδ.trans hΔ1)
  have h7T : ∑ x ∈ s, (1 : ℝ) ^ 2 ≤ (7 * T) ^ 2 := by simpa using hcard
  have hee : ∑ x ∈ s, e x ^ 2 ≤ (7 * η * T) ^ 2 := by
    have h1 : ∀ x ∈ s, e x ^ 2 ≤ η ^ 2 := fun x hx => by
      have := pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2
      rwa [sq_abs] at this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by ring)
  have hdec : ∑ x ∈ s, w x * (E x * F x + F x ^ 2 / 2 - δ * E x) =
      (∑ x ∈ s, (w (x - v) - w x) * E x ^ 2) / 2 + δ * (∑ x ∈ s, (w (x - v) - w x) * E x) +
      (∑ x ∈ s, w x * e x * E (x + v)) + ∑ x ∈ s, w x * ((δ + e x) ^ 2 / 2) := by
    have h1 : ∑ x ∈ s, (w (x - v) - w x) * E x ^ 2 = ∑ x ∈ s, w x * (E (x + v) ^ 2 - E x ^ 2) := by
      have s1' := hshift (fun y => E y ^ 2)
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, s1']
    have h2 : ∑ x ∈ s, (w (x - v) - w x) * E x = ∑ x ∈ s, w x * (E (x + v) - E x) := by
      have s2' := hshift E
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, s2']
    rw [h1, h2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hF]; ring
  have t1 : (∑ x ∈ s, (w (x - v) - w x) * E x ^ 2) / 2 ≤ A * s1 ^ 2 / 2 * r := by
    have h1 : ∑ x ∈ s, (w (x - v) - w x) * E x ^ 2 ≤ ∑ x ∈ s, A * r / T ^ 2 * E x ^ 2 :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hdw x)) (sq_nonneg _)
    rw [← Finset.mul_sum] at h1
    have h2 := h1.trans (mul_le_mul_of_nonneg_left hE (show 0 ≤ A * r / T ^ 2 by positivity))
    have h3 : A * r / T ^ 2 * (s1 * T) ^ 2 = A * s1 ^ 2 * r := by field_simp
    linarith only [h2, h3]
  have t2 : δ * (∑ x ∈ s, (w (x - v) - w x) * E x) ≤ 7 * s1 * A * r := by
    have h1 := cs3 s (fun _ => 1) E (fun x => w (x - v) - w x) (7 * T) (s1 * T) (A * r / T ^ 2)
      (by positivity) (by positivity) (by positivity) h7T hE (fun x _ => hdw x)
    have h2 : ∑ x ∈ s, (1 : ℝ) * E x * (w (x - v) - w x) = ∑ x ∈ s, (w (x - v) - w x) * E x :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    have h3 : 7 * T * (s1 * T) * (A * r / T ^ 2) = 7 * s1 * A * r := by field_simp
    refine (le_abs_self _).trans ?_
    rw [abs_mul, ← h3]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδa).trans h1
  have t3 : ∑ x ∈ s, w x * e x * E (x + v) ≤ 7 * s1 * A * η := by
    have h1 := cs3 s e (fun x => E (x + v)) w (7 * η * T) (s1 * T) (A / T ^ 2)
      (by positivity) (by positivity) (by positivity) hee hEv (fun x _ => hwA x)
    have h2 : ∑ x ∈ s, e x * E (x + v) * w x = ∑ x ∈ s, w x * e x * E (x + v) :=
      Finset.sum_congr rfl fun x _ => by ring
    rw [h2] at h1
    have h3 : 7 * η * T * (s1 * T) * (A / T ^ 2) = 7 * s1 * A * η := by field_simp
    exact (le_abs_self _).trans (h1.trans_eq h3)
  have t4 : ∑ x ∈ s, w x * ((δ + e x) ^ 2 / 2) ≤ 49 * A * (Δ + 4 * η) := by
    have h1 : ∀ x ∈ s, w x * ((δ + e x) ^ 2 / 2) ≤ A / T ^ 2 * (Δ + 4 * η) := by
      intro x hx
      refine mul_le_mul ((le_abs_self _).trans (hwA x)) ?_ (by positivity) (by positivity)
      have h2 : e x ^ 2 ≤ 4 * η := by
        have := pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2
        rw [sq_abs] at this
        refine this.trans ?_
        rw [sq]; exact mul_le_mul_of_nonneg_right hη4 hη0
      nlinarith only [sq_nonneg (δ - e x), h2, hδ]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h3 : (0 : ℝ) ≤ Δ + 4 * η := by positivity
    refine (mul_le_mul_of_nonneg_right hcard (mul_nonneg (by positivity) h3)).trans_eq ?_
    field_simp
    ring
  have c1 : 0 ≤ A * s1 ^ 2 / 2 := by positivity
  have c2 : 0 ≤ 7 * s1 * A := by positivity
  have m1 := mul_nonneg c1 (add_nonneg hη0 hΔ0)
  have m2 := mul_nonneg c2 hΔ0
  have m3 := mul_nonneg c2 (add_nonneg hr hΔ0)
  have m4 := mul_nonneg c2 hη0
  have m5 := mul_nonneg c2 hr
  have m6 := mul_nonneg hA.le hr
  have m7 := mul_nonneg hA.le hη0
  have m8 := mul_nonneg hA.le hΔ0
  rw [hdec]
  linarith only [t1, t2, t3, t4, m1, m2, m3, m4, m5, m6, m7, m8]

/-- The term with the potential, after summation by parts. -/
lemma parts_bound (s : Finset Z2) (v : Z2) (V Vv D E e H : Z2 → ℝ) (A T r η s1 s2 s3 : ℝ) (hA : 0 < A) (hT : 0 < T)
    (hr : 0 ≤ r) (hη0 : 0 ≤ η) (hs1 : 0 < s1) (hs2 : 0 < s2) (hs3 : 0 < s3)
    (hsh : ∑ x ∈ s, V x * D x * E (x + v) = ∑ x ∈ s, Vv x * D (x - v) * E x)
    (hD : ∀ x, |D x| ≤ A / T ^ 3) (hDD : ∀ x, |D (x - v) - D x| ≤ A * r / T ^ 3)
    (hE : ∑ x ∈ s, E x ^ 2 ≤ (s1 * T) ^ 2) (hV : ∑ x ∈ s, V x ^ 2 ≤ (s2 * T ^ 2) ^ 2)
    (hΔV : ∑ x ∈ s, (Vv x - V x) ^ 2 ≤ (s3 * r * T ^ 2) ^ 2) (hee : ∑ x ∈ s, e x ^ 2 ≤ (7 * η * T) ^ 2)
    (hH : ∀ x, H x = E (x + v) - E x + e x) :
    |∑ x ∈ s, V x * D x * H x| ≤ (7 * s2 * A + s1 * s3 * A + s1 * s2 * A) * (η + r) := by
  have hdec : ∑ x ∈ s, V x * D x * H x = (∑ x ∈ s, V x * e x * D x) + (∑ x ∈ s, E x * (Vv x - V x) * D (x - v)) +
      ∑ x ∈ s, E x * V x * (D (x - v) - D x) := by
    have h1 : ∑ x ∈ s, V x * D x * H x =
        ∑ x ∈ s, V x * D x * E (x + v) - ∑ x ∈ s, V x * D x * E x + ∑ x ∈ s, V x * e x * D x := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hH]; ring
    rw [h1, hsh, ← Finset.sum_sub_distrib, add_comm, add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  have t1 := cs3 s V e D (s2 * T ^ 2) (7 * η * T) (A / T ^ 3)
    (by positivity) (by positivity) (by positivity) hV hee (fun x _ => hD x)
  have t2 := cs3 s E (fun x => Vv x - V x) (fun x => D (x - v)) (s1 * T) (s3 * r * T ^ 2) (A / T ^ 3)
    (by positivity) (by positivity) (by positivity) hE hΔV (fun x _ => hD _)
  have t3 := cs3 s E V (fun x => D (x - v) - D x) (s1 * T) (s2 * T ^ 2) (A * r / T ^ 3)
    (by positivity) (by positivity) (by positivity) hE hV (fun x _ => hDD x)
  have e1 : s2 * T ^ 2 * (7 * η * T) * (A / T ^ 3) = 7 * s2 * A * η := by field_simp
  have e2 : s1 * T * (s3 * r * T ^ 2) * (A / T ^ 3) = s1 * s3 * A * r := by field_simp
  have e3 : s1 * T * (s2 * T ^ 2) * (A * r / T ^ 3) = s1 * s2 * A * r := by field_simp
  rw [hdec]
  refine (abs_add_le _ _).trans (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
  have m1 := mul_nonneg (show 0 ≤ 7 * s2 * A by positivity) hr
  have m2 := mul_nonneg (show 0 ≤ s1 * s3 * A by positivity) hη0
  have m3 := mul_nonneg (show 0 ≤ s1 * s2 * A by positivity) hη0
  linarith only [t1, t2, t3, e1, e2, e3, m1, m2, m3]

/-! ### Geometry of the lattice square -/

lemma mem_square (z : ℂ) (T : ℝ) (hT : 10 ≤ T) (x : Z2) (hx : ‖toC x - z‖ ≤ 16 / 5 * T) :
    (x 0, x 1) ∈ Finset.Icc (⌊z.re⌋ - ⌊33 / 10 * T⌋, ⌊z.im⌋ - ⌊33 / 10 * T⌋)
      (⌊z.re⌋ + ⌊33 / 10 * T⌋, ⌊z.im⌋ + ⌊33 / 10 * T⌋) := by
  have h1 := (Complex.abs_re_le_norm (toC x - z)).trans hx
  have h2 := (Complex.abs_im_le_norm (toC x - z)).trans hx
  simp only [toC, Complex.sub_re, Complex.sub_im, abs_le] at h1 h2
  have key : ∀ (n : ℤ) (c : ℝ), -(16 / 5 * T) ≤ (n : ℝ) - c → (n : ℝ) - c ≤ 16 / 5 * T →
      ⌊c⌋ - ⌊33 / 10 * T⌋ ≤ n ∧ n ≤ ⌊c⌋ + ⌊33 / 10 * T⌋ := by
    intro n c a1 a2
    have f1 := Int.floor_le c
    have f2 := Int.lt_floor_add_one c
    have g1 : n - ⌊c⌋ ≤ ⌊33 / 10 * T⌋ := Int.le_floor.2 (by push_cast; linarith only [a2, f2, hT])
    have g2 : ⌊c⌋ - n ≤ ⌊33 / 10 * T⌋ := Int.le_floor.2 (by push_cast; linarith only [a1, f1, hT])
    omega
  have k1 := key (x 0) z.re h1.1 h1.2
  have k2 := key (x 1) z.im h2.1 h2.2
  rw [Finset.mem_Icc, Prod.le_def, Prod.le_def]
  exact ⟨⟨k1.1, k2.1⟩, k1.2, k2.2⟩

lemma square_sub (z : ℂ) (T : ℝ) (hT : 10 ≤ T) (s : ℤ × ℤ)
    (hs : s ∈ Finset.Icc (⌊z.re⌋ - ⌊33 / 10 * T⌋, ⌊z.im⌋ - ⌊33 / 10 * T⌋)
      (⌊z.re⌋ + ⌊33 / 10 * T⌋, ⌊z.im⌋ + ⌊33 / 10 * T⌋)) :
    (![s.1, s.2] : Z2) ∈ latBall z (5 * T) := by
  rw [Finset.mem_Icc, Prod.le_def, Prod.le_def] at hs
  have f0 := Int.floor_le (33 / 10 * T)
  have key : ∀ (n : ℤ) (c : ℝ), ⌊c⌋ - ⌊33 / 10 * T⌋ ≤ n → n ≤ ⌊c⌋ + ⌊33 / 10 * T⌋ →
      ((n : ℝ) - c) ^ 2 ≤ (17 / 5 * T) ^ 2 := by
    intro n c a1 a2
    have f1 := Int.floor_le c
    have f2 := Int.lt_floor_add_one c
    have g1 : (⌊c⌋ : ℝ) - ⌊33 / 10 * T⌋ ≤ n := by exact_mod_cast a1
    have g2 : (n : ℝ) ≤ ⌊c⌋ + ⌊33 / 10 * T⌋ := by exact_mod_cast a2
    exact sq_le_sq' (by linarith only [g1, f0, f2, hT]) (by linarith only [g2, f0, f1, hT])
  have k1 := key s.1 z.re hs.1.1 hs.2.1
  have k2 := key s.2 z.im hs.1.2 hs.2.2
  rw [mem_latBall, ← sq_le_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, Complex.normSq_apply]
  simp only [toC, Complex.sub_re, Complex.sub_im, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith only [k1, k2, sq_nonneg T]

/-- Summation by parts against a field without divergence near the support of the weight. -/
lemma parts_zero (s B : Finset Z2) (w V : Z2 → ℝ) (F : Fin 2 → Z2 → ℤ) (H : Fin 2 → Z2 → ℝ) (δ : Fin 2 → ℝ)
    (hH : ∀ i x, H i x = (F i x : ℝ) - δ i)
    (hsupp : ∀ (i : Fin 2) (y : Z2), w y ≠ 0 → y ∈ s ∧ y - unitStep i ∈ s)
    (hB : ∀ x, w x ≠ 0 → x ∈ B) (hF0 : ∀ x ∈ B, divg (fun i y => (F i y : ℝ)) x = 0) :
    ∑ i, ∑ x ∈ s, (w (x + unitStep i) * V (x + unitStep i) - w x * V x) * H i x = 0 := by
  set g : Z2 → ℝ := fun x => w x * V x with hg
  have h1 : ∀ i, ∑ x ∈ s, g (x + unitStep i) * H i x = ∑ x ∈ s, g x * H i (x - unitStep i) := by
    intro i
    have h2 := sum_shift s (fun y => g y * H i (y - unitStep i)) (unitStep i) fun y hy =>
      hsupp i y (left_ne_zero_of_mul (left_ne_zero_of_mul hy))
    simpa only [add_sub_cancel_right] using h2
  have h4 : ∀ i, ∑ x ∈ s, (g (x + unitStep i) - g x) * H i x = ∑ x ∈ s, g x * (H i (x - unitStep i) - H i x) := by
    intro i
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h1]
  show ∑ i, ∑ x ∈ s, (g (x + unitStep i) - g x) * H i x = 0
  rw [Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← Finset.mul_sum]
  by_cases hx : w x = 0
  · simp only [hg, hx, zero_mul]
  have h6 : ∑ i, (H i (x - unitStep i) - H i x) = -divg (fun i y => (F i y : ℝ)) x := by
    unfold divg
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hH]; ring
  rw [h6, hF0 x (hB x hx), neg_zero, mul_zero]

/-- The size of the tested field. -/
lemma lhs_bound (s : Finset Z2) (v : Z2) (F E e : Z2 → ℝ) (δ T s1 : ℝ) (hcard : (s.card : ℝ) ≤ (5 * T) ^ 2)
    (hE : ∑ x ∈ s, E x ^ 2 ≤ (s1 * T) ^ 2) (hEv : ∑ x ∈ s, E (x + v) ^ 2 ≤ (s1 * T) ^ 2) (hδ : δ ^ 2 ≤ 1)
    (he : ∀ x ∈ s, |e x| ≤ 4) (hF : ∀ x, F x = E (x + v) - E x + δ + e x) :
    ∑ x ∈ s, (|F x| + F x ^ 2) ≤ (2575 + 12 * s1 ^ 2) * T ^ 2 := by
  have h2 : ∀ x ∈ s, |F x| + F x ^ 2 ≤ 103 + 6 * E (x + v) ^ 2 + 6 * E x ^ 2 := by
    intro x hx
    have h3 : F x ^ 2 ≤ 4 * (E (x + v) ^ 2 + E x ^ 2 + δ ^ 2 + e x ^ 2) := by
      rw [hF]
      nlinarith only [sq_nonneg (E (x + v) + E x), sq_nonneg (E (x + v) - δ), sq_nonneg (E (x + v) - e x),
        sq_nonneg (E x + δ), sq_nonneg (E x + e x), sq_nonneg (δ - e x)]
    have h4 : |F x| ≤ (1 + F x ^ 2) / 2 := by
      have := sq_nonneg (|F x| - 1)
      rw [sub_sq, sq_abs] at this
      linarith only [this]
    have h6 : e x ^ 2 ≤ 16 := by
      have := pow_le_pow_left₀ (abs_nonneg _) (he x hx) 2
      rw [sq_abs] at this
      linarith only [this]
    linarith only [h3, h4, hδ, h6]
  refine (Finset.sum_le_sum h2).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum]
  have h9 : (2575 + 12 * s1 ^ 2) * T ^ 2 = 103 * (5 * T) ^ 2 + 6 * (s1 * T) ^ 2 + 6 * (s1 * T) ^ 2 := by ring
  linarith only [hE, hEv, h9, hcard]

/-! ### The one-sided estimate -/

/-- The summation by parts, and the assembly of the one-sided estimate. -/
lemma key_parts
    (C₀ : ℝ) (hC₀ : 0 < C₀) (A : ℝ) (hA : 1 ≤ A) (CE : ℝ) (hCE0 : 0 < CE) (s1 : ℝ) (s2 : ℝ) (s3 : ℝ) (MF : ℝ)
    (K1 : ℝ) (K2 : ℝ) (hA0 : 0 < A) (hs10 : 0 < s1) (hs20 : 0 < s2) (hs30 : 0 < s3) (hK20 : 0 < K2) (T : ℝ) (κ : ℝ)
    (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ) (hT : 10 ≤ T) (v : Z2) (K : Z2) (δ : Fin 2 → ℝ) (hT0 : 0 < T)
    (nv : ℝ) (hvT : nv ≤ T / 10) (hnvn : ‖toC v‖ = nv) (hnv1 : 1 ≤ nv) (η : ℝ) (hη0 : 0 ≤ η) (w : Z2 → ℝ)
    (U : Z2 → ℝ) (V : Z2 → ℝ) (gV : Fin 2 → Z2 → ℝ)
    (hgVd : gV = fun (i : Fin 2) (x : Z2) => V (x + unitStep i) - V x) (b : Fin 2 → Z2 → ℝ) (E : Fin 2 → Z2 → ℝ)
    (F : Fin 2 → Z2 → ℤ) (e : Fin 2 → Z2 → ℝ) (B2 : Finset Z2) (hB2 : B2 = latBall z (2 * T)) (Big : Finset Z2)
    (hbF : ∀ (i : Fin 2) (x : Z2), (↑(F i x) : ℝ) = E i (x + v) - E i x + δ i + e i x)
    (hEBig : ∀ (i : Fin 2), ∑ x ∈ Big, E i x ^ 2 ≤ (s1 * T) ^ 2) (hw_ne : ∀ (x : Z2), w x ≠ 0 → ‖toC x - z‖ < T)
    (hin_Big : ∀ (x : Z2), ‖toC x - z‖ ≤ 3 * T → x ∈ Big)
    (hF0 : ∀ x ∈ B2, divg (fun (i : Fin 2) (y : Z2) => (↑(F i y) : ℝ)) x = 0)
    (hlow : -(2 * CE * MF / T) ≤ ∑ x ∈ B2, ∑ i : Fin 2, w x * (b i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2))
    (H : Fin 2 → Z2 → ℝ) (hHd : H = fun (i : Fin 2) (x : Z2) => (↑(F i x) : ℝ) - δ i) (R1 : Fin 2 → ℝ)
    (R2 : Fin 2 → ℝ) (hR2 : R2 = fun (i : Fin 2) => ∑ x ∈ Big, w x * gV i x * H i x) (Bm : Fin 2 → ℝ)
    (hsplit : ∑ x ∈ B2, ∑ i : Fin 2, w x * (b i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2) =
        ∑ i : Fin 2, (R1 i + R2 i + δ i * Bm i))
    (heBig : ∀ (i : Fin 2), ∑ x ∈ Big, e i x ^ 2 ≤ (7 * η * T) ^ 2) (Δ : ℝ) (hΔ : Δ = δ 0 ^ 2 + δ 1 ^ 2)
    (hR1b : ∀ (i : Fin 2), R1 i ≤ K1 * (nv / T + η + Δ)) (c : ℝ) (V' : Z2 → ℝ) (hV'd : V' = fun (x : Z2) => V x - c)
    (hVBig : ∀ (i : Fin 2), ∑ x ∈ Big, V' (x + unitStep i) ^ 2 ≤ (s2 * T ^ 2) ^ 2)
    (hΔV : ∀ (i : Fin 2), ∑ y ∈ Big, (V' (y - v + unitStep i) - V' (y + unitStep i)) ^ 2 ≤ (s3 * nv * T) ^ 2)
    (D : Fin 2 → Z2 → ℝ) (hDd : D = fun (i : Fin 2) (x : Z2) => w (x + unitStep i) - w x)
    (hDA : ∀ (i : Fin 2) (x : Z2), |D i x| ≤ A / T ^ 3)
    (hDD : ∀ (i : Fin 2) (x : Z2), |D i (x - v) - D i x| ≤ A * nv / T ^ 4)
    (hD_ne : ∀ (i : Fin 2) (x : Z2), D i x ≠ 0 → ‖toC x - z‖ < T + 1)
    (hs1 : s1 = 242 + 2 * C₀) (hs2 : s2 = 784 * C₀ + 1) (hs3 : s3 = 2 * C₀ + 1) (hMF : MF = 2575 + 12 * s1 ^ 2)
    (hK1 : K1 = A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A)
    (hK2 : K2 = 7 * s2 * A + s1 * s3 * A + s1 * s2 * A) (hnv : nv = zdNorm v) (hη : η = 4 * κ * T * nv)
    (hwd : w = fun x => psiT T (toC x - z)) (hUd : U = fun x => (u x : ℝ) / 4)
    (hVd : V = fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ))) (hbd : b = fun i x => errField u i x)
    (hEd : E = fun i x => b i x - gV i x) (hFd : F = fun i x => cur u i (x + v) - cur u i x + K i)
    (hed : e = fun i x => fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i)) -
    ((P (toC (x + v + unitStep i)) - P (toC (x + v))) - (P (toC (x + unitStep i)) - P (toC x))))
    (hBig : Big = latBall z (3 * T))
    (hR1 : R1 = fun i => ∑ x ∈ Big, w x * (E i x * F i x + (F i x : ℝ) ^ 2 / 2 - δ i * E i x))
    (hBm : Bm = fun i => ∑ x ∈ B2, w x * b i x) :
    -((2 * CE * MF + 2 * K1 + 2 * K2) * (Δ + nv / T + η)) ≤
  ∑ i : Fin 2, δ i * ∑ x ∈ B2, psiT T (toC x - z) * errField u i x := by
  subst hDd
  subst hV'd
  subst hΔ
  subst hBm
  subst hR2
  subst hR1
  subst hHd
  subst hBig
  subst hB2
  subst hed
  subst hFd
  subst hEd
  subst hbd
  subst hgVd
  subst hVd
  subst hUd
  subst hwd
  subst hη
  subst hnv
  subst hK2
  subst hK1
  subst hMF
  subst hs3
  subst hs2
  subst hs1
  set s1 : ℝ := 242 + 2 * C₀ with hs1
  set s2 : ℝ := 784 * C₀ + 1 with hs2
  set s3 : ℝ := 2 * C₀ + 1 with hs3
  set MF : ℝ := 2575 + 12 * s1 ^ 2 with hMF
  set K1 : ℝ := A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A with hK1
  set K2 : ℝ := 7 * s2 * A + s1 * s3 * A + s1 * s2 * A with hK2
  set nv : ℝ := zdNorm v with hnv
  set η : ℝ := 4 * κ * T * nv with hη
  set w : Z2 → ℝ := fun x => psiT T (toC x - z) with hwd
  set U : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hUd
  set V : Z2 → ℝ := fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ)) with hVd
  set gV : Fin 2 → Z2 → ℝ := fun i x => V (x + unitStep i) - V x with hgVd
  set b : Fin 2 → Z2 → ℝ := fun i x => errField u i x with hbd
  set E : Fin 2 → Z2 → ℝ := fun i x => b i x - gV i x with hEd
  set F : Fin 2 → Z2 → ℤ := fun i x => cur u i (x + v) - cur u i x + K i with hFd
  set e : Fin 2 → Z2 → ℝ := fun i x => fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i)) -
      ((P (toC (x + v + unitStep i)) - P (toC (x + v))) - (P (toC (x + unitStep i)) - P (toC x))) with hed
  set B2 := latBall z (2 * T) with hB2
  set Big := latBall z (3 * T) with hBig
  set H : Fin 2 → Z2 → ℝ := fun i x => (F i x : ℝ) - δ i with hHd
  set R1 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * (E i x * F i x + (F i x : ℝ) ^ 2 / 2 - δ i * E i x) with hR1
  set R2 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * gV i x * H i x with hR2
  set Bm : Fin 2 → ℝ := fun i => ∑ x ∈ B2, w x * b i x with hBm
  set Δ : ℝ := δ 0 ^ 2 + δ 1 ^ 2 with hΔ
  set V' : Z2 → ℝ := fun x => V x - c with hV'd
  set D : Fin 2 → Z2 → ℝ := fun i x => w (x + unitStep i) - w x with hDd
  -- summation by parts
  have hparts : ∑ i, ∑ x ∈ Big, (w (x + unitStep i) * V' (x + unitStep i) - w x * V' x) * H i x = 0 := by
    refine parts_zero Big B2 w V' F H δ (fun _ _ => rfl) (fun i y hy => ?_) (fun x hx => ?_) hF0
    · have h3 := hw_ne y hy
      refine ⟨hin_Big _ (by linarith only [h3, hT]), hin_Big _ ?_⟩
      rw [toC_sub, show toC y - toC (unitStep i) - z = (toC y - z) - toC (unitStep i) by ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_toC_unitStep]; linarith only [h3, hT]
    · have h3 := hw_ne x hx
      rw [hB2, mem_latBall]; linarith only [h3, hT0]
  have hR2eq : ∑ i, R2 i = -∑ i, ∑ x ∈ Big, V' (x + unitStep i) * D i x * H i x := by
    have h1 : ∀ i, R2 i = ∑ x ∈ Big, (w (x + unitStep i) * V' (x + unitStep i) - w x * V' x) * H i x -
        ∑ x ∈ Big, V' (x + unitStep i) * D i x * H i x := by
      intro i
      rw [hR2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hgVd, hV'd, hDd]; ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_sub_distrib, hparts, zero_sub]
  have hR2b : ∀ i, |∑ x ∈ Big, V' (x + unitStep i) * D i x * H i x| ≤ K2 * (η + nv / T) := by
    intro i
    have hsh : ∑ x ∈ Big, V' (x + unitStep i) * D i x * E i (x + v) =
        ∑ x ∈ Big, V' (x - v + unitStep i) * D i (x - v) * E i x := by
      have h1 := sum_shift Big (fun y => V' (y - v + unitStep i) * D i (y - v) * E i y) v fun y hy => by
        have h2 := hD_ne i (y - v) (right_ne_zero_of_mul (left_ne_zero_of_mul hy))
        refine ⟨hin_Big _ ?_, hin_Big _ (by linarith only [h2, hT])⟩
        have h3 := norm_add_le (toC (y - v) - z) (toC v)
        rw [show toC (y - v) - z + toC v = toC y - z by rw [toC_sub]; ring, hnvn] at h3
        linarith only [h2, h3, hvT, hT]
      simpa only [add_sub_cancel_right] using h1
    refine parts_bound Big v (fun x => V' (x + unitStep i)) (fun x => V' (x - v + unitStep i)) (D i) (E i) (e i)
      (H i) A T (nv / T) η s1 s2 s3 hA0 hT0 (by positivity) hη0 hs10 hs20 hs30 hsh (hDA i)
      (fun x => (hDD i x).trans_eq ?_) (hEBig i) (hVBig i) ((hΔV i).trans_eq ?_) (heBig i)
      (fun x => by simp only [hHd, hbF]; ring)
    · field_simp
    · field_simp
  have hR2t : ∑ i, R2 i ≤ 2 * (K2 * (η + nv / T)) := by
    rw [hR2eq, Fin.sum_univ_two]
    have a0 := (abs_le.1 (hR2b 0)).1
    have a1 := (abs_le.1 (hR2b 1)).1
    linarith only [a0, a1]
  -- assembly
  have h1T : 2 * CE * MF / T ≤ 2 * CE * MF * (nv / T) := by
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) hnv1) hT0.le
  have htot : ∑ i, (R1 i + R2 i + δ i * Bm i) = ∑ i, R1 i + ∑ i, R2 i + ∑ i, δ i * Bm i := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hR1t : ∑ i, R1 i ≤ 2 * (K1 * (nv / T + η + Δ)) := by
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (hR1b 0) (hR1b 1)
  have hfin := hlow.trans_eq (hsplit.trans htot)
  have hΔ0 : 0 ≤ Δ := by rw [hΔ]; positivity
  have hr : 0 ≤ nv / T := by positivity
  have m1 := mul_nonneg (show 0 ≤ 2 * CE * MF by positivity) (add_nonneg hΔ0 hη0)
  have m2 := mul_nonneg hK20.le hΔ0
  show -((2 * CE * MF + 2 * K1 + 2 * K2) * (Δ + nv / T + η)) ≤ ∑ i, δ i * Bm i
  linarith only [hfin, h1T, hR1t, hR2t, m1, m2]

/-- The differences of `V` under a translation by `v` are small in square mean over the larger ball. -/
lemma key_shift
    (C₀ : ℝ) (T : ℝ) (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ) (hT : 10 ≤ T) (v : Z2) (s3 : ℝ)
    (hs31 : s3 ≤ s3 ^ 2) (nv : ℝ) (hvT : nv ≤ T / 10) (hnvn : ‖toC v‖ = nv) (hnv1 : 1 ≤ nv) (hnv : nv = zdNorm v)
    (U : Z2 → ℝ) (V : Z2 → ℝ) (Big : Finset Z2) (G : ℤ × ℤ → ℝ) (m0 : ℤ) (m1 : ℤ) (Hs : ℤ) (Sq : Finset (ℤ × ℤ))
    (hSq : Sq = Finset.Icc (m0 - Hs, m1 - Hs) (m0 + Hs, m1 + Hs)) (pr : Z2 → ℤ × ℤ)
    (hpr : pr = fun (x : Z2) => (x 0, x 1)) (hGpr : ∀ (x : Z2), G (pr x) = V x)
    (hinSq : ∀ (x : Z2), ‖toC x - z‖ ≤ 16 / 5 * T → pr x ∈ Sq) (hEn : ∑ s ∈ Sq, en G s ≤ C₀ * T ^ 2) (c : ℝ)
    (V' : Z2 → ℝ) (hV'd : V' = fun (x : Z2) => V x - c)
    (hinj : ∀ (i : Fin 2), InjOn (fun (y : Z2) => pr (y + unitStep i)) (↑Big : Set Z2))
    (hnear : ∀ (i : Fin 2), ∀ y ∈ Big, ‖toC (y + unitStep i) - z‖ ≤ 3 * T + 1)
    (hs3 : s3 = 2 * C₀ + 1) (hUd : U = fun x => (u x : ℝ) / 4)
    (hVd : V = fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ))) (hBig : Big = latBall z (3 * T))
    (hGd : G = fun s => V ![s.1, s.2]) (hm0 : m0 = ⌊z.re⌋) (hm1 : m1 = ⌊z.im⌋) (hHs : Hs = ⌊33 / 10 * T⌋) :
    ∀ (i : Fin 2), ∑ y ∈ Big, (V' (y - v + unitStep i) - V' (y + unitStep i)) ^ 2 ≤ (s3 * nv * T) ^ 2 := by
  subst hV'd
  subst hpr
  subst hSq
  subst hHs
  subst hm1
  subst hm0
  subst hGd
  subst hBig
  subst hVd
  subst hUd
  subst hnv
  subst hs3
  set s3 : ℝ := 2 * C₀ + 1 with hs3
  set nv : ℝ := zdNorm v with hnv
  set U : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hUd
  set V : Z2 → ℝ := fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ)) with hVd
  set Big := latBall z (3 * T) with hBig
  set G : ℤ × ℤ → ℝ := fun s => V ![s.1, s.2] with hGd
  set m0 : ℤ := ⌊z.re⌋ with hm0
  set m1 : ℤ := ⌊z.im⌋ with hm1
  set Hs : ℤ := ⌊33 / 10 * T⌋ with hHs
  set Sq := Finset.Icc (m0 - Hs, m1 - Hs) (m0 + Hs, m1 + Hs) with hSq
  set pr : Z2 → ℤ × ℤ := fun x => (x 0, x 1) with hpr
  set V' : Z2 → ℝ := fun x => V x - c with hV'd
  intro i
  set S := Big.image (fun y => pr (y + unitStep i)) with hS
  have h1 : ∑ y ∈ Big, (V' (y - v + unitStep i) - V' (y + unitStep i)) ^ 2 =
      ∑ s ∈ S, (G (s - (v 0, v 1)) - G s) ^ 2 := by
    rw [hS, Finset.sum_image (hinj i)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h2 : pr (y + unitStep i) - (v 0, v 1) = pr (y - v + unitStep i) := by
      simp only [hpr, Prod.mk_sub_mk, Pi.add_apply, Pi.sub_apply, sub_add_eq_add_sub]
    rw [h2, hGpr, hGpr]
    simp only [hV'd]; ring
  have h3 : S ⊆ Sq := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    exact hinSq _ ((hnear i y hy).trans (by linarith only [hT]))
  have h4 : ∀ s ∈ S, s - (v 0, v 1) ∈ Sq := by
    intro s hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hs
    have h5 : pr (y + unitStep i) - (v 0, v 1) = pr (y + unitStep i - v) := rfl
    rw [h5]
    refine hinSq _ ?_
    rw [toC_sub, show toC (y + unitStep i) - toC v - z = (toC (y + unitStep i) - z) - toC v by ring]
    refine (norm_sub_le _ _).trans ?_
    have := hnear i y hy
    rw [hnvn]; linarith only [this, hvT, hT]
  have h6 := sum_sq_translate G _ _ S (v 0) (v 1) h3 h4
  rw [← hSq] at h6
  rw [h1]
  refine h6.trans ?_
  have h7 : ((v 0 : ℝ)) ^ 2 + (v 1 : ℝ) ^ 2 = nv ^ 2 := by
    rw [hnv]; unfold zdNorm
    rw [Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  rw [h7]
  have h8 := mul_le_mul_of_nonneg_left hEn (show 0 ≤ 2 * nv ^ 2 by positivity)
  refine h8.trans ?_
  have h9 : 2 * C₀ ≤ s3 ^ 2 := by linarith only [hs3, hs31]
  have h10 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ nv ^ 2 * T ^ 2 by positivity)
  nlinarith only [h10]

/-- The bounds on the lattice square, by the Poincaré inequality and the second differences. -/
lemma key_square
    (C₀ : ℝ) (hC₀ : 0 < C₀) (A : ℝ) (hA : 1 ≤ A) (CE : ℝ) (hCE0 : 0 < CE) (s1 : ℝ) (hs1 : s1 = 242 + 2 * C₀)
    (s2 : ℝ) (hs2 : s2 = 784 * C₀ + 1) (s3 : ℝ) (hs3 : s3 = 2 * C₀ + 1) (MF : ℝ) (hMF : MF = 2575 + 12 * s1 ^ 2)
    (K1 : ℝ) (hK1 : K1 = A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A) (K2 : ℝ)
    (hK2 : K2 = 7 * s2 * A + s1 * s3 * A + s1 * s2 * A) (hA0 : 0 < A) (hs10 : 0 < s1) (hs20 : 0 < s2)
    (hs30 : 0 < s3) (hs21 : s2 ≤ s2 ^ 2) (hs31 : s3 ≤ s3 ^ 2) (hK20 : 0 < K2) (T : ℝ) (κ : ℝ) (z : ℂ) (u : Z2 → ℤ)
    (P : ℂ → ℝ) (l : Fin 2 → ℝ) (hT : 10 ≤ T) (v : Z2) (K : Z2) (δ : Fin 2 → ℝ) (hT0 : 0 < T)
    (wsupp : ∀ (y : ℂ), T ≤ ‖y‖ → psiT T y = 0) (wlip : ∀ (y h : ℂ), |psiT T (y + h) - psiT T y| ≤ A * ‖h‖ / T ^ 3)
    (wsec : ∀ (y h k : ℂ),
        |psiT T (y + h + k) - psiT T (y + h) - psiT T (y + k) + psiT T y| ≤ A * ‖h‖ * ‖k‖ / T ^ 4)
    (nv : ℝ) (hvT : nv ≤ T / 10) (hnv : nv = zdNorm v) (hnvn : ‖toC v‖ = nv) (hnv1 : 1 ≤ nv) (η : ℝ)
    (hη : η = 4 * κ * T * nv) (hη0 : 0 ≤ η) (w : Z2 → ℝ) (hwd : w = fun (x : Z2) => psiT T (toC x - z)) (U : Z2 → ℝ)
    (hUd : U = fun (x : Z2) => (↑(u x) : ℝ) / 4) (V : Z2 → ℝ)
    (hVd : V = fun (x : Z2) => U x - P (toC x) - (l 0 * (↑(x 0) : ℝ) + l 1 * (↑(x 1) : ℝ))) (gV : Fin 2 → Z2 → ℝ)
    (hgVd : gV = fun (i : Fin 2) (x : Z2) => V (x + unitStep i) - V x) (b : Fin 2 → Z2 → ℝ)
    (hbd : b = fun (i : Fin 2) (x : Z2) => errField u i x) (E : Fin 2 → Z2 → ℝ)
    (hEd : E = fun (i : Fin 2) (x : Z2) => b i x - gV i x) (F : Fin 2 → Z2 → ℤ)
    (hFd : F = fun (i : Fin 2) (x : Z2) => cur u i (x + v) - cur u i x + K i) (e : Fin 2 → Z2 → ℝ)
    (hed : e = fun (i : Fin 2) (x : Z2) =>
        ((fderiv ℝ (fderiv ℝ P) z : ℂ → ℂ →L[ℝ] ℝ) (toC v) : ℂ → ℝ) (toC (unitStep i)) -
    (P (toC (x + v + unitStep i)) - P (toC (x + v)) - (P (toC (x + unitStep i)) - P (toC x)))) (B2 : Finset Z2)
    (hB2 : B2 = latBall z (2 * T)) (Big : Finset Z2) (hBig : Big = latBall z (3 * T)) (B5 : Finset Z2)
    (hbF : ∀ (i : Fin 2) (x : Z2), (↑(F i x) : ℝ) = E i (x + v) - E i x + δ i + e i x)
    (hgV5 : ∑ x ∈ B5, (gV 0 x ^ 2 + gV 1 x ^ 2) ≤ C₀ * T ^ 2)
    (hEBig : ∀ (i : Fin 2), ∑ x ∈ Big, E i x ^ 2 ≤ (s1 * T) ^ 2) (hw_ne : ∀ (x : Z2), w x ≠ 0 → ‖toC x - z‖ < T)
    (hin_Big : ∀ (x : Z2), ‖toC x - z‖ ≤ 3 * T → x ∈ Big)
    (hF0 : ∀ x ∈ B2, divg (fun (i : Fin 2) (y : Z2) => (↑(F i y) : ℝ)) x = 0)
    (hlow : -(2 * CE * MF / T) ≤ ∑ x ∈ B2, ∑ i : Fin 2, w x * (b i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2))
    (H : Fin 2 → Z2 → ℝ) (hHd : H = fun (i : Fin 2) (x : Z2) => (↑(F i x) : ℝ) - δ i) (R1 : Fin 2 → ℝ)
    (hR1 : R1 = fun (i : Fin 2) =>
        ∑ x ∈ Big, w x * (E i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2 - δ i * E i x))
    (R2 : Fin 2 → ℝ) (hR2 : R2 = fun (i : Fin 2) => ∑ x ∈ Big, w x * gV i x * H i x) (Bm : Fin 2 → ℝ)
    (hBm : Bm = fun (i : Fin 2) => ∑ x ∈ B2, w x * b i x)
    (hsplit : ∑ x ∈ B2, ∑ i : Fin 2, w x * (b i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2) =
        ∑ i : Fin 2, (R1 i + R2 i + δ i * Bm i))
    (heBig : ∀ (i : Fin 2), ∑ x ∈ Big, e i x ^ 2 ≤ (7 * η * T) ^ 2) (Δ : ℝ) (hΔ : Δ = δ 0 ^ 2 + δ 1 ^ 2)
    (hR1b : ∀ (i : Fin 2), R1 i ≤ K1 * (nv / T + η + Δ))
    (hB5 : B5 = latBall z (5 * T)) :
    -((2 * CE * MF + 2 * K1 + 2 * K2) * (Δ + nv / T + η)) ≤
  ∑ i : Fin 2, δ i * ∑ x ∈ B2, psiT T (toC x - z) * errField u i x := by
  subst hΔ
  subst hBm
  subst hR2
  subst hR1
  subst hHd
  subst hB5
  subst hBig
  subst hB2
  subst hed
  subst hFd
  subst hEd
  subst hbd
  subst hgVd
  subst hVd
  subst hUd
  subst hwd
  subst hη
  subst hnv
  subst hK2
  subst hK1
  subst hMF
  subst hs3
  subst hs2
  subst hs1
  set s1 : ℝ := 242 + 2 * C₀ with hs1
  set s2 : ℝ := 784 * C₀ + 1 with hs2
  set s3 : ℝ := 2 * C₀ + 1 with hs3
  set MF : ℝ := 2575 + 12 * s1 ^ 2 with hMF
  set K1 : ℝ := A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A with hK1
  set K2 : ℝ := 7 * s2 * A + s1 * s3 * A + s1 * s2 * A with hK2
  set nv : ℝ := zdNorm v with hnv
  set η : ℝ := 4 * κ * T * nv with hη
  set w : Z2 → ℝ := fun x => psiT T (toC x - z) with hwd
  set U : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hUd
  set V : Z2 → ℝ := fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ)) with hVd
  set gV : Fin 2 → Z2 → ℝ := fun i x => V (x + unitStep i) - V x with hgVd
  set b : Fin 2 → Z2 → ℝ := fun i x => errField u i x with hbd
  set E : Fin 2 → Z2 → ℝ := fun i x => b i x - gV i x with hEd
  set F : Fin 2 → Z2 → ℤ := fun i x => cur u i (x + v) - cur u i x + K i with hFd
  set e : Fin 2 → Z2 → ℝ := fun i x => fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i)) -
      ((P (toC (x + v + unitStep i)) - P (toC (x + v))) - (P (toC (x + unitStep i)) - P (toC x))) with hed
  set B2 := latBall z (2 * T) with hB2
  set Big := latBall z (3 * T) with hBig
  set B5 := latBall z (5 * T) with hB5
  set H : Fin 2 → Z2 → ℝ := fun i x => (F i x : ℝ) - δ i with hHd
  set R1 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * (E i x * F i x + (F i x : ℝ) ^ 2 / 2 - δ i * E i x) with hR1
  set R2 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * gV i x * H i x with hR2
  set Bm : Fin 2 → ℝ := fun i => ∑ x ∈ B2, w x * b i x with hBm
  set Δ : ℝ := δ 0 ^ 2 + δ 1 ^ 2 with hΔ
  -- the lattice square
  set G : ℤ × ℤ → ℝ := fun s => V ![s.1, s.2] with hGd
  set m0 : ℤ := ⌊z.re⌋ with hm0
  set m1 : ℤ := ⌊z.im⌋ with hm1
  set Hs : ℤ := ⌊33 / 10 * T⌋ with hHs
  have hHs0 : 0 ≤ Hs := Int.floor_nonneg.2 (by positivity)
  set Sq := Finset.Icc (m0 - Hs, m1 - Hs) (m0 + Hs, m1 + Hs) with hSq
  set pr : Z2 → ℤ × ℤ := fun x => (x 0, x 1) with hpr
  have hpr2 : ∀ x : Z2, (![x 0, x 1] : Z2) = x := fun x => by ext i; fin_cases i <;> rfl
  have hGpr : ∀ x, G (pr x) = V x := fun x => by simp only [hGd, hpr, hpr2]
  have hinSq : ∀ x : Z2, ‖toC x - z‖ ≤ 16 / 5 * T → pr x ∈ Sq := fun x hx => mem_square z T hT x hx
  have hSq5 : ∀ s ∈ Sq, (![s.1, s.2] : Z2) ∈ B5 := fun s hs => square_sub z T hT s hs
  have hEn : ∑ s ∈ Sq, en G s ≤ C₀ * T ^ 2 := by
    have h1 : ∀ s : ℤ × ℤ, en G s = (fun x => gV 0 x ^ 2 + gV 1 x ^ 2) ![s.1, s.2] := by
      intro s
      have e1 : (![s.1, s.2] : Z2) + unitStep 0 = ![s.1 + 1, s.2] := by
        ext i; fin_cases i <;> simp [unitStep]
      have e2 : (![s.1, s.2] : Z2) + unitStep 1 = ![s.1, s.2 + 1] := by
        ext i; fin_cases i <;> simp [unitStep]
      simp only [en, hGd, hgVd, e1, e2, Prod.fst_add, Prod.snd_add, add_zero]
    rw [Finset.sum_congr rfl fun s _ => h1 s]
    refine (sum_comp_le Sq B5 (fun s => (![s.1, s.2] : Z2)) (fun x => gV 0 x ^ 2 + gV 1 x ^ 2) hSq5
      (fun a _ c _ h => ?_) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).trans hgV5
    have a0 := congrFun h 0
    have a1 := congrFun h 1
    simp at a0 a1
    exact Prod.ext a0 a1
  obtain ⟨c, hc⟩ := poincare_square G m0 m1 Hs hHs0
  rw [← hSq] at hc
  have hHsT : (2 * Hs + 1 : ℝ) ≤ 7 * T := by
    have f0 := Int.floor_le (33 / 10 * T)
    rw [← hHs] at f0
    linarith only [f0, hT]
  have hV2 : ∑ s ∈ Sq, (G s - c) ^ 2 ≤ (s2 * T ^ 2) ^ 2 := by
    refine hc.trans ?_
    have h1 : (2 * Hs + 1 : ℝ) ^ 2 ≤ (7 * T) ^ 2 := by
      have : (0 : ℝ) ≤ Hs := by exact_mod_cast hHs0
      exact pow_le_pow_left₀ (by positivity) hHsT 2
    have h2 := mul_le_mul (mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 16 by norm_num)) hEn
      (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (by positivity)
    refine h2.trans ?_
    have h3 : 784 * C₀ ≤ s2 ^ 2 := by linarith only [hs2, hs21]
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ T ^ 4 by positivity)
    nlinarith only [h4]
  set V' : Z2 → ℝ := fun x => V x - c with hV'd
  have hinj : ∀ i : Fin 2, Set.InjOn (fun y => pr (y + unitStep i)) (Big : Set Z2) := by
    intro i a _ d _ h
    have h1 : a + unitStep i = d + unitStep i := by
      rw [← hpr2 (a + unitStep i), ← hpr2 (d + unitStep i)]
      simp only [hpr, Prod.mk.injEq] at h
      rw [h.1, h.2]
    exact add_right_cancel h1
  have hnear : ∀ i, ∀ y ∈ Big, ‖toC (y + unitStep i) - z‖ ≤ 3 * T + 1 := by
    intro i y hy
    rw [hBig, mem_latBall] at hy
    rw [toC_add, show toC y + toC (unitStep i) - z = (toC y - z) + toC (unitStep i) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_toC_unitStep]; linarith only [hy]
  have hVBig : ∀ i, ∑ x ∈ Big, V' (x + unitStep i) ^ 2 ≤ (s2 * T ^ 2) ^ 2 := by
    intro i
    have h1 : ∀ x, V' (x + unitStep i) ^ 2 = (fun s => (G s - c) ^ 2) (pr (x + unitStep i)) := by
      intro x
      simp only [hV'd, hGpr]
    rw [Finset.sum_congr rfl fun x _ => h1 x]
    exact (sum_comp_le Big Sq _ (fun s => (G s - c) ^ 2)
      (fun y hy => hinSq _ ((hnear i y hy).trans (by linarith only [hT]))) (hinj i) (fun _ => sq_nonneg _)).trans hV2
  have hΔV : ∀ i, ∑ y ∈ Big, (V' (y - v + unitStep i) - V' (y + unitStep i)) ^ 2 ≤ (s3 * nv * T) ^ 2 := by
    exact key_shift C₀ T z u P l hT v s3 hs31 nv hvT hnvn hnv1 hnv U V Big G m0 m1 Hs Sq hSq pr hpr hGpr hinSq hEn c
      V' hV'd hinj hnear hs3 hUd hVd hBig hGd hm0 hm1 hHs
  set D : Fin 2 → Z2 → ℝ := fun i x => w (x + unitStep i) - w x with hDd
  have hDA : ∀ i x, |D i x| ≤ A / T ^ 3 := by
    intro i x
    have h1 := wlip (toC x - z) (toC (unitStep i))
    rw [norm_toC_unitStep, mul_one, show toC x - z + toC (unitStep i) = toC (x + unitStep i) - z by
      rw [toC_add]; ring] at h1
    exact h1
  have hDD : ∀ i x, |D i (x - v) - D i x| ≤ A * nv / T ^ 4 := by
    intro i x
    have h1 := wsec (toC x - z) (-toC v) (toC (unitStep i))
    rw [norm_neg, hnvn, norm_toC_unitStep, mul_one] at h1
    have e1 : toC x - z + -toC v + toC (unitStep i) = toC (x - v + unitStep i) - z := by
      rw [toC_add, toC_sub]; ring
    have e2 : toC x - z + -toC v = toC (x - v) - z := by rw [toC_sub]; ring
    have e3 : toC x - z + toC (unitStep i) = toC (x + unitStep i) - z := by rw [toC_add]; ring
    rw [e1, e2, e3] at h1
    refine le_of_eq_of_le (congrArg abs ?_) h1
    simp only [hDd, hwd]; ring
  have hD_ne : ∀ i x, D i x ≠ 0 → ‖toC x - z‖ < T + 1 := by
    intro i x hx
    by_contra h
    push Not at h
    apply hx
    have h1 : w x = 0 := wsupp _ (by linarith only [h])
    have h2 : w (x + unitStep i) = 0 := by
      refine wsupp _ ?_
      have h3 := norm_sub_le (toC (x + unitStep i) - z) (toC (unitStep i))
      rw [show toC (x + unitStep i) - z - toC (unitStep i) = toC x - z by rw [toC_add]; ring,
        norm_toC_unitStep] at h3
      linarith only [h, h3]
    simp only [hDd, h1, h2, sub_self]
  exact key_parts C₀ hC₀ A hA CE hCE0 s1 s2 s3 MF K1 K2 hA0 hs10 hs20 hs30 hK20 T κ z u P l hT v K δ hT0 nv hvT hnvn
    hnv1 η hη0 w U V gV hgVd b E F e B2 hB2 Big hbF hEBig hw_ne hin_Big hF0 hlow H hHd R1 R2 hR2 Bm hsplit heBig Δ hΔ
    hR1b c V' hV'd hVBig hΔV D hDd hDA hDD hD_ne hs1 hs2 hs3 hMF hK1 hK2 hnv hη hwd hUd hVd hbd hEd hFd hed hBig hR1
    hBm

/-- The averaged energy inequality for the translated current, and the sums over the larger ball. -/
lemma key_energy
    (C₀ : ℝ) (hC₀ : 0 < C₀) (A : ℝ) (hA : 1 ≤ A) (CE : ℝ) (hCE0 : 0 < CE)
    (hCE : ∀ (T : ℝ) (z : ℂ) (u : Z2 → ℤ) (F : Fin 2 → Z2 → ℤ),
        10 ≤ T →
          AcyclicOn u {x : Z2 | ‖toC x - z‖ ≤ 2 * T} →
            (∀ x ∈ latBall z (2 * T), divg (fun (i : Fin 2) (y : Z2) => (↑(F i y) : ℝ)) x = 0) →
              -CE / T ^ 3 *
                  ∑ x ∈ latBall z (2 * T), ∑ i : Fin 2, (|(↑(F i x) : ℝ)| + (↑(F i x) : ℝ) ^ 2) ≤
                ∑ x ∈ latBall z (2 * T),
                  ∑ i : Fin 2,
                    psiT T (toC x - z) * (errField u i x * (↑(F i x) : ℝ) + (↑(F i x) : ℝ) ^ 2 / 2))
    (s1 : ℝ) (hs1 : s1 = 242 + 2 * C₀) (s2 : ℝ) (hs2 : s2 = 784 * C₀ + 1) (s3 : ℝ) (hs3 : s3 = 2 * C₀ + 1) (MF : ℝ)
    (hMF : MF = 2575 + 12 * s1 ^ 2) (K1 : ℝ) (hK1 : K1 = A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A)
    (K2 : ℝ) (hK2 : K2 = 7 * s2 * A + s1 * s3 * A + s1 * s2 * A) (hA0 : 0 < A) (hs10 : 0 < s1) (hs20 : 0 < s2)
    (hs30 : 0 < s3) (hs21 : s2 ≤ s2 ^ 2) (hs31 : s3 ≤ s3 ^ 2) (hMF0 : 0 < MF) (hK20 : 0 < K2) (T : ℝ) (κ : ℝ)
    (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ) (hT : 10 ≤ T) (hin : ∀ x ∈ latBall z (10 * T), inflow u x = 1)
    (hac : AcyclicOn u {x : Z2 | ‖toC x - z‖ ≤ 10 * T}) (v : Z2) (K : Z2) (δ : Fin 2 → ℝ)
    (hδ1 : δ 0 ^ 2 + δ 1 ^ 2 ≤ 1) (hT0 : 0 < T) (w0 : ∀ (y : ℂ), 0 ≤ psiT T y)
    (wle : ∀ (y : ℂ), psiT T y ≤ A / T ^ 2) (wsupp : ∀ (y : ℂ), T ≤ ‖y‖ → psiT T y = 0)
    (wlip : ∀ (y h : ℂ), |psiT T (y + h) - psiT T y| ≤ A * ‖h‖ / T ^ 3)
    (wsec : ∀ (y h k : ℂ),
        |psiT T (y + h + k) - psiT T (y + h) - psiT T (y + k) + psiT T y| ≤ A * ‖h‖ * ‖k‖ / T ^ 4)
    (nv : ℝ) (hvT : nv ≤ T / 10) (hnv : nv = zdNorm v) (hnvn : ‖toC v‖ = nv) (hnv1 : 1 ≤ nv) (η : ℝ)
    (hη : η = 4 * κ * T * nv) (hη0 : 0 ≤ η) (hη4 : η ≤ 4) (w : Z2 → ℝ)
    (_hwd : w = fun (x : Z2) => psiT T (toC x - z)) (U : Z2 → ℝ) (hUd : U = fun (x : Z2) => (↑(u x) : ℝ) / 4)
    (V : Z2 → ℝ) (hVd : V = fun (x : Z2) => U x - P (toC x) - (l 0 * (↑(x 0) : ℝ) + l 1 * (↑(x 1) : ℝ)))
    (gV : Fin 2 → Z2 → ℝ) (hgVd : gV = fun (i : Fin 2) (x : Z2) => V (x + unitStep i) - V x) (b : Fin 2 → Z2 → ℝ)
    (hbd : b = fun (i : Fin 2) (x : Z2) => errField u i x) (E : Fin 2 → Z2 → ℝ)
    (hEd : E = fun (i : Fin 2) (x : Z2) => b i x - gV i x) (F : Fin 2 → Z2 → ℤ)
    (hFd : F = fun (i : Fin 2) (x : Z2) => cur u i (x + v) - cur u i x + K i) (e : Fin 2 → Z2 → ℝ)
    (hed : e = fun (i : Fin 2) (x : Z2) =>
        ((fderiv ℝ (fderiv ℝ P) z : ℂ → ℂ →L[ℝ] ℝ) (toC v) : ℂ → ℝ) (toC (unitStep i)) -
    (P (toC (x + v + unitStep i)) - P (toC (x + v)) - (P (toC (x + unitStep i)) - P (toC x)))) (B2 : Finset Z2)
    (hB2 : B2 = latBall z (2 * T)) (Big : Finset Z2) (hBig : Big = latBall z (3 * T)) (B5 : Finset Z2)
    (hB5 : B5 = latBall z (5 * T)) (hB2B : B2 ⊆ Big) (hshift5 : ∀ x ∈ Big, x + v ∈ B5)
    (hcard : (↑Big.card : ℝ) ≤ (7 * T) ^ 2) (hcard2 : (↑B2.card : ℝ) ≤ (5 * T) ^ 2)
    (hbF : ∀ (i : Fin 2) (x : Z2), (↑(F i x) : ℝ) = E i (x + v) - E i x + δ i + e i x)
    (hE0 : ∀ (i : Fin 2) (x : Z2), E i x + gV i x = b i x) (he : ∀ (i : Fin 2), ∀ x ∈ Big, |e i x| ≤ η)
    (hgV5 : ∑ x ∈ B5, (gV 0 x ^ 2 + gV 1 x ^ 2) ≤ C₀ * T ^ 2)
    (hEBig : ∀ (i : Fin 2), ∑ x ∈ Big, E i x ^ 2 ≤ (s1 * T) ^ 2)
    (hEshift : ∀ (i : Fin 2), ∀ S ⊆ Big, ∑ x ∈ S, E i (x + v) ^ 2 ≤ (s1 * T) ^ 2) :
    -((2 * CE * MF + 2 * K1 + 2 * K2) * (δ 0 ^ 2 + δ 1 ^ 2 + nv / T + η)) ≤
  ∑ i : Fin 2, δ i * ∑ x ∈ B2, psiT T (toC x - z) * errField u i x := by
  subst hB5
  subst hBig
  subst hB2
  subst hed
  subst hFd
  subst hEd
  subst hbd
  subst hgVd
  subst hVd
  subst hUd
  subst _hwd
  subst hη
  subst hnv
  subst hK2
  subst hK1
  subst hMF
  subst hs3
  subst hs2
  subst hs1
  set s1 : ℝ := 242 + 2 * C₀ with hs1
  set s2 : ℝ := 784 * C₀ + 1 with hs2
  set s3 : ℝ := 2 * C₀ + 1 with hs3
  set MF : ℝ := 2575 + 12 * s1 ^ 2 with hMF
  set K1 : ℝ := A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A with hK1
  set K2 : ℝ := 7 * s2 * A + s1 * s3 * A + s1 * s2 * A with hK2
  set nv : ℝ := zdNorm v with hnv
  set η : ℝ := 4 * κ * T * nv with hη
  set w : Z2 → ℝ := fun x => psiT T (toC x - z) with hwd
  set U : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hUd
  set V : Z2 → ℝ := fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ)) with hVd
  set gV : Fin 2 → Z2 → ℝ := fun i x => V (x + unitStep i) - V x with hgVd
  set b : Fin 2 → Z2 → ℝ := fun i x => errField u i x with hbd
  set E : Fin 2 → Z2 → ℝ := fun i x => b i x - gV i x with hEd
  set F : Fin 2 → Z2 → ℤ := fun i x => cur u i (x + v) - cur u i x + K i with hFd
  set e : Fin 2 → Z2 → ℝ := fun i x => fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i)) -
      ((P (toC (x + v + unitStep i)) - P (toC (x + v))) - (P (toC (x + unitStep i)) - P (toC x))) with hed
  set B2 := latBall z (2 * T) with hB2
  set Big := latBall z (3 * T) with hBig
  set B5 := latBall z (5 * T) with hB5
  -- supports
  have hw_ne : ∀ x, w x ≠ 0 → ‖toC x - z‖ < T := fun x hx => by
    by_contra h
    exact hx (wsupp _ (not_lt.1 h))
  have hwA : ∀ x, |w x| ≤ A / T ^ 2 := fun x => by
    rw [abs_of_nonneg (w0 _)]; exact wle _
  have hin_Big : ∀ x, ‖toC x - z‖ ≤ 3 * T → x ∈ Big := fun x hx => by rw [hBig, mem_latBall]; exact hx
  -- the averaged energy inequality
  have hF0 : ∀ x ∈ B2, divg (fun i y => (F i y : ℝ)) x = 0 := by
    intro x hx
    have h1 : divg (fun i y => (F i y : ℝ)) x = divg (fun i y => (cur u i y : ℝ)) (x + v) -
        divg (fun i y => (cur u i y : ℝ)) x := by
      unfold divg
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hFd, sub_add_eq_add_sub]
      push_cast; ring
    have h2 : x ∈ latBall z (10 * T) := by
      rw [mem_latBall]; rw [hB2, mem_latBall] at hx; linarith only [hx, hT0]
    have h4 : x + v ∈ latBall z (10 * T) := by
      have := hshift5 x (hB2B hx)
      rw [hB5, mem_latBall] at this
      rw [mem_latBall]; linarith only [this, hT0]
    rw [h1, divg_cur, divg_cur, hin _ h2, hin _ h4, sub_self]
  have hEI := hCE T z u F hT (acyclic_mono (fun x (hx : ‖toC x - z‖ ≤ 2 * T) => show ‖toC x - z‖ ≤ 10 * T by linarith only [hx, hT0])
    hac) hF0
  rw [← hB2] at hEI
  have hLHS : ∑ x ∈ B2, ∑ i, (|(F i x : ℝ)| + (F i x : ℝ) ^ 2) ≤ 2 * (MF * T ^ 2) := by
    rw [Finset.sum_comm]
    have h1 : ∀ i, ∑ x ∈ B2, (|(F i x : ℝ)| + (F i x : ℝ) ^ 2) ≤ MF * T ^ 2 := by
      intro i
      have h5 : δ i ^ 2 ≤ 1 := by
        fin_cases i
        · exact (le_add_of_nonneg_right (sq_nonneg _)).trans hδ1
        · exact (le_add_of_nonneg_left (sq_nonneg _)).trans hδ1
      exact lhs_bound B2 v (fun x => (F i x : ℝ)) (E i) (e i) (δ i) T s1 hcard2
        ((Finset.sum_le_sum_of_subset_of_nonneg hB2B fun _ _ _ => sq_nonneg _).trans (hEBig i)) (hEshift i B2 hB2B)
        h5 (fun x hx => (he i x (hB2B hx)).trans hη4) (hbF i)
    rw [Fin.sum_univ_two, two_mul]
    exact add_le_add (h1 0) (h1 1)
  have hlow : -(2 * CE * MF / T) ≤ ∑ x ∈ B2, ∑ i, w x * (b i x * (F i x : ℝ) + (F i x : ℝ) ^ 2 / 2) := by
    refine le_trans ?_ hEI
    have h1 := mul_le_mul_of_nonneg_left hLHS (show 0 ≤ CE / T ^ 3 by positivity)
    have h2 : CE / T ^ 3 * (2 * (MF * T ^ 2)) = 2 * CE * MF / T := by field_simp
    rw [neg_div, neg_mul]
    linarith only [h1, h2]
  -- the sum over the larger ball
  have hsum_w : ∀ f : Z2 → ℝ, ∑ x ∈ B2, w x * f x = ∑ x ∈ Big, w x * f x := fun f => by
    refine Finset.sum_subset hB2B fun x _ hx => ?_
    have : w x = 0 := by
      by_contra h
      have h1 := hw_ne x h
      exact hx (by rw [hB2, mem_latBall]; linarith only [h1, hT0])
    rw [this, zero_mul]
  set H : Fin 2 → Z2 → ℝ := fun i x => (F i x : ℝ) - δ i with hHd
  set R1 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * (E i x * F i x + (F i x : ℝ) ^ 2 / 2 - δ i * E i x) with hR1
  set R2 : Fin 2 → ℝ := fun i => ∑ x ∈ Big, w x * gV i x * H i x with hR2
  set Bm : Fin 2 → ℝ := fun i => ∑ x ∈ B2, w x * b i x with hBm
  have hsplit : ∑ x ∈ B2, ∑ i, w x * (b i x * (F i x : ℝ) + (F i x : ℝ) ^ 2 / 2) =
      ∑ i, (R1 i + R2 i + δ i * Bm i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsum_w, hR1, hR2, hBm]
    dsimp only
    rw [hsum_w, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hE0 i x, hHd]; ring
  -- the quadratic term
  have hshiftw : ∀ f : Z2 → ℝ, ∑ x ∈ Big, w x * f (x + v) = ∑ x ∈ Big, w (x - v) * f x := fun f => by
    have h1 := sum_shift Big (fun y => w (y - v) * f y) v fun y hy => by
      have h2 := hw_ne _ (left_ne_zero_of_mul hy)
      refine ⟨hin_Big _ ?_, hin_Big _ (by linarith only [h2, hT0])⟩
      have h3 := norm_add_le (toC (y - v) - z) (toC v)
      rw [show toC (y - v) - z + toC v = toC y - z by rw [toC_sub]; ring, hnvn] at h3
      linarith only [h2, h3, hvT, hT]
    simpa only [add_sub_cancel_right] using h1
  have hdw : ∀ x, |w (x - v) - w x| ≤ A * nv / T ^ 3 := fun x => by
    have h1 := wlip (toC x - z) (-toC v)
    rw [norm_neg, hnvn] at h1
    have h2 : toC x - z + -toC v = toC (x - v) - z := by rw [toC_sub]; ring
    rw [h2] at h1
    exact h1
  have h7T : ∑ x ∈ Big, (1 : ℝ) ^ 2 ≤ (7 * T) ^ 2 := by
    simpa using hcard
  have heBig : ∀ i, ∑ x ∈ Big, e i x ^ 2 ≤ (7 * η * T) ^ 2 := by
    intro i
    have h1 : ∀ x ∈ Big, e i x ^ 2 ≤ η ^ 2 := fun x hx => by
      have := pow_le_pow_left₀ (abs_nonneg _) (he i x hx) 2
      rwa [sq_abs] at this
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by ring)
  set Δ : ℝ := δ 0 ^ 2 + δ 1 ^ 2 with hΔ
  have hR1b : ∀ i, R1 i ≤ K1 * (nv / T + η + Δ) := by
    intro i
    have hδi : δ i ^ 2 ≤ Δ := by
      rw [hΔ]; fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    refine quad_bound Big v w (E i) (e i) (fun x => (F i x : ℝ)) A T (nv / T) η Δ s1 (δ i) hA0 hT0 (by positivity)
      hη0 hη4 (by linarith only [hs1, hC₀]) hδi hδ1 hshiftw hwA (fun x => (hdw x).trans_eq ?_) hcard (hEBig i)
      (hEshift i Big subset_rfl) (he i) (hbF i)
    field_simp
  exact key_square C₀ hC₀ A hA CE hCE0 s1 hs1 s2 hs2 s3 hs3 MF hMF K1 hK1 K2 hK2 hA0 hs10 hs20 hs30 hs21 hs31 hK20 T κ
    z u P l hT v K δ hT0 wsupp wlip wsec nv hvT hnv hnvn hnv1 η hη hη0 w hwd U hUd V hVd gV hgVd b hbd E hEd F hFd e
    hed B2 hB2 Big hBig B5 hbF hgV5 hEBig hw_ne hin_Big hF0 hlow H hHd R1 hR1 R2 hR2 Bm hBm hsplit heBig Δ hΔ hR1b hB5

/-- Testing the averaged energy inequality with the translated current. -/
lemma key_estimate (hE : EnergyAverage) (C₀ : ℝ) (hC₀ : 0 < C₀) (A : ℝ) (hA : 1 ≤ A)
    (hw : ∀ T : ℝ, 0 < T → (∀ y, 0 ≤ psiT T y) ∧ (∀ y, psiT T y ≤ A / T ^ 2) ∧
      (∀ y : ℂ, T ≤ ‖y‖ → psiT T y = 0) ∧ (∀ y h : ℂ, |psiT T (y + h) - psiT T y| ≤ A * ‖h‖ / T ^ 3) ∧
      (∀ y h k : ℂ, |psiT T (y + h + k) - psiT T (y + h) - psiT T (y + k) + psiT T y| ≤ A * ‖h‖ * ‖k‖ / T ^ 4)) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ (T κ : ℝ) (z : ℂ) (u : Z2 → ℤ) (P : ℂ → ℝ) (l : Fin 2 → ℝ), 10 ≤ T → 0 ≤ κ →
      (∀ x ∈ latBall z (10 * T), inflow u x = 1) → AcyclicOn u {x | ‖toC x - z‖ ≤ 10 * T} →
      ContDiffOn ℝ 4 P (Metric.ball z (10 * T)) → (∀ x ∈ Metric.ball z (10 * T), ‖iteratedFDeriv ℝ 3 P x‖ ≤ κ) →
      localEnergy u P l z T ≤ C₀ → ∀ (v K : Z2) (δ : Fin 2 → ℝ), v ≠ 0 → zdNorm v ≤ T / 10 →
        (∀ i, δ i = (K i : ℝ) - fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i))) →
        δ 0 ^ 2 + δ 1 ^ 2 ≤ 1 → κ * T * zdNorm v ≤ 1 →
        -(C1 * (δ 0 ^ 2 + δ 1 ^ 2 + zdNorm v / T + 4 * κ * T * zdNorm v)) ≤
          ∑ i, δ i * ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u i x := by
  obtain ⟨CE, hCE0, hCE⟩ := hE
  set s1 : ℝ := 242 + 2 * C₀ with hs1
  set s2 : ℝ := 784 * C₀ + 1 with hs2
  set s3 : ℝ := 2 * C₀ + 1 with hs3
  set MF : ℝ := 2575 + 12 * s1 ^ 2 with hMF
  set K1 : ℝ := A * s1 ^ 2 / 2 + 7 * s1 * A + 7 * s1 * A + 196 * A with hK1
  set K2 : ℝ := 7 * s2 * A + s1 * s3 * A + s1 * s2 * A with hK2
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hs10 : 0 < s1 := by positivity
  have hs20 : 0 < s2 := by positivity
  have hs30 : 0 < s3 := by positivity
  have hs11 : s1 ≤ s1 ^ 2 := le_self_pow₀ (by linarith only [hs1, hC₀]) two_ne_zero
  have hs21 : s2 ≤ s2 ^ 2 := le_self_pow₀ (by linarith only [hs2, hC₀]) two_ne_zero
  have hs31 : s3 ≤ s3 ^ 2 := le_self_pow₀ (by linarith only [hs3, hC₀]) two_ne_zero
  have hMF0 : 0 < MF := by positivity
  have hK10 : 0 < K1 := by positivity
  have hK20 : 0 < K2 := by positivity
  refine ⟨2 * CE * MF + 2 * K1 + 2 * K2, by positivity, ?_⟩
  intro T κ z u P l hT hκ hin hac hP h3 hen v K δ hv hvT hδ hδ1 hκv
  have hT0 : 0 < T := by linarith only [hT]
  obtain ⟨w0, wle, wsupp, wlip, wsec⟩ := hw T hT0
  set nv : ℝ := zdNorm v with hnv
  have hnvn : ‖toC v‖ = nv := norm_toC v
  have hnv1 : 1 ≤ nv := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
    exact h1.trans (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm v i)
  set η : ℝ := 4 * κ * T * nv with hη
  have hη0 : 0 ≤ η := by positivity
  have hη4 : η ≤ 4 := by rw [hη]; linarith only [hκv]
  set w : Z2 → ℝ := fun x => psiT T (toC x - z) with hwd
  set U : Z2 → ℝ := fun x => (u x : ℝ) / 4 with hUd
  set V : Z2 → ℝ := fun x => U x - P (toC x) - (l 0 * (x 0 : ℝ) + l 1 * (x 1 : ℝ)) with hVd
  set gV : Fin 2 → Z2 → ℝ := fun i x => V (x + unitStep i) - V x with hgVd
  set b : Fin 2 → Z2 → ℝ := fun i x => errField u i x with hbd
  set E : Fin 2 → Z2 → ℝ := fun i x => b i x - gV i x with hEd
  set F : Fin 2 → Z2 → ℤ := fun i x => cur u i (x + v) - cur u i x + K i with hFd
  set e : Fin 2 → Z2 → ℝ := fun i x => fderiv ℝ (fderiv ℝ P) z (toC v) (toC (unitStep i)) -
    ((P (toC (x + v + unitStep i)) - P (toC (x + v))) - (P (toC (x + unitStep i)) - P (toC x))) with hed
  -- the balls
  set B2 := latBall z (2 * T) with hB2
  set Big := latBall z (3 * T) with hBig
  set B5 := latBall z (5 * T) with hB5
  have hB2B : B2 ⊆ Big := fun x hx => by
    rw [hBig, mem_latBall]; rw [hB2, mem_latBall] at hx; linarith only [hx, hT0]
  have hBig5 : ∀ x ∈ Big, x ∈ B5 := fun x hx => by
    rw [hB5, mem_latBall]; rw [hBig, mem_latBall] at hx; linarith only [hx, hT0]
  have hshift5 : ∀ x ∈ Big, x + v ∈ B5 := fun x hx => by
    rw [hB5, mem_latBall, toC_add, show toC x + toC v - z = (toC x - z) + toC v by ring]
    rw [hBig, mem_latBall] at hx
    refine (norm_add_le _ _).trans ?_
    rw [hnvn]; linarith only [hx, hvT, hT0]
  have hcard : (Big.card : ℝ) ≤ (7 * T) ^ 2 := by
    refine (card_latBall_le z _ (by linarith only [hT])).trans ?_
    exact pow_le_pow_left₀ (by linarith only [hT]) (by linarith only [hT]) 2
  have hcard2 : (B2.card : ℝ) ≤ (5 * T) ^ 2 := by
    refine (card_latBall_le z _ (by linarith only [hT])).trans ?_
    exact pow_le_pow_left₀ (by linarith only [hT]) (by linarith only [hT]) 2
  have hcard5 : (B5.card : ℝ) ≤ (11 * T) ^ 2 := by
    refine (card_latBall_le z _ (by linarith only [hT])).trans ?_
    exact pow_le_pow_left₀ (by linarith only [hT]) (by linarith only [hT]) 2
  -- the pieces
  have hbF : ∀ i x, (F i x : ℝ) = E i (x + v) - E i x + δ i + e i x := by
    intro i x
    simp only [hFd, hEd, hbd, hgVd, hVd, hUd, hed, errField, hδ i]
    have hl : ∀ y : Z2, l 0 * (((y + unitStep i) 0 : ℤ) : ℝ) + l 1 * (((y + unitStep i) 1 : ℤ) : ℝ) =
        l 0 * (y 0 : ℝ) + l 1 * (y 1 : ℝ) + l i := by
      intro y
      fin_cases i <;> simp [unitStep] <;> ring
    rw [hl, hl]
    push_cast
    ring
  have hE0 : ∀ i x, E i x + gV i x = b i x := fun i x => by simp only [hEd]; ring
  have hb1 : ∀ i x, |b i x| ≤ 1 := fun i x => (abs_errField_le_three_quarters u i x).trans (by norm_num)
  have he : ∀ i, ∀ x ∈ Big, |e i x| ≤ η := by
    intro i x hx
    rw [hBig, mem_latBall] at hx
    have h1 := second_difference_bound P z (toC v) (toC (unitStep i)) (toC x) T κ hT hκ hP h3 (hnvn ▸ hvT)
      (norm_toC_unitStep i) hx
    rw [hnvn] at h1
    simp only [hed, hη]
    rw [abs_sub_comm]
    simpa only [toC_add, add_right_comm (toC x) (toC v)] using h1
  have hgV5 : ∑ x ∈ B5, (gV 0 x ^ 2 + gV 1 x ^ 2) ≤ C₀ * T ^ 2 := by
    have h1 : localEnergy u P l z T = (∑ x ∈ B5, (gV 0 x ^ 2 + gV 1 x ^ 2)) / T ^ 2 := by
      unfold localEnergy
      rw [← hB5]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      have h2 : ∀ i, diff (fun y => (u y : ℝ) / 4 - P (toC y)) i x - l i = gV i x := by
        intro i
        simp only [diff, hgVd, hVd, hUd]
        fin_cases i <;> simp [unitStep] <;> ring
      rw [Fin.sum_univ_two, h2, h2]
    rw [h1, div_le_iff₀ (by positivity)] at hen
    exact hen
  have hgV : ∀ i, ∑ x ∈ B5, gV i x ^ 2 ≤ C₀ * T ^ 2 := by
    intro i
    refine le_trans (Finset.sum_le_sum fun x _ => ?_) hgV5
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hE5 : ∀ i, ∑ x ∈ B5, E i x ^ 2 ≤ (s1 * T) ^ 2 := by
    intro i
    have h1 : ∀ x ∈ B5, E i x ^ 2 ≤ 2 + 2 * gV i x ^ 2 := by
      intro x _
      have h2 : b i x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (hb1 i x)
      simp only [hEd]
      nlinarith only [h2, sq_nonneg (b i x + gV i x)]
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, mul_pow]
    have h3 := mul_le_mul_of_nonneg_right hs11 (sq_nonneg T)
    have h4 := hgV i
    have h5 : s1 * T ^ 2 = 242 * T ^ 2 + 2 * (C₀ * T ^ 2) := by rw [hs1]; ring
    nlinarith only [h3, h4, h5, hcard5]
  have hEBig : ∀ i, ∑ x ∈ Big, E i x ^ 2 ≤ (s1 * T) ^ 2 := fun i =>
    (Finset.sum_le_sum_of_subset_of_nonneg hBig5 fun _ _ _ => sq_nonneg _).trans (hE5 i)
  have hEshift : ∀ i, ∀ S : Finset Z2, S ⊆ Big → ∑ x ∈ S, E i (x + v) ^ 2 ≤ (s1 * T) ^ 2 := fun i S hS =>
    (sum_comp_le S B5 (fun x => x + v) (fun y => E i y ^ 2) (fun x hx => hshift5 x (hS hx))
      (fun a _ c _ h => add_right_cancel h) (fun _ => sq_nonneg _)).trans (hE5 i)
  exact key_energy C₀ hC₀ A hA CE hCE0 hCE s1 hs1 s2 hs2 s3 hs3 MF hMF K1 hK1 K2 hK2 hA0 hs10 hs20 hs30 hs21 hs31 hMF0
    hK20 T κ z u P l hT hin hac v K δ hδ1 hT0 w0 wle wsupp wlip wsec nv hvT hnv hnvn hnv1 η hη hη0 hη4 w hwd U hUd V
    hVd gV hgVd b hbd E hEd F hFd e hed B2 hB2 Big hBig B5 hB5 hB2B hshift5 hcard hcard2 hbF hE0 he hgV5 hEBig hEshift

end Translation

open Translation

theorem TranslationLemma_of (hE : EnergyAverage) : TranslationLemma := by
  intro C₀ hC₀
  obtain ⟨A, hA, hw⟩ := psiT_facts
  obtain ⟨C1, hC1, hkey⟩ := key_estimate hE C₀ hC₀ A hA hw
  refine ⟨8 * C1 + 25 * A, by positivity, ?_⟩
  intro T κ z u P l hT hκ hin hac hP h3 htr hen v K hv hvT hρ0 hρ1 i
  have hT0 : 0 < T := by linarith only [hT]
  set δC : ℂ := toC K - hessVec P z (toC v) with hδC
  set ρ : ℝ := ‖δC‖ with hρ
  set nv : ℝ := zdNorm v with hnv
  have hnv0 : 0 ≤ nv := Real.sqrt_nonneg _
  set Bm : Fin 2 → ℝ := fun j => ∑ x ∈ latBall z (2 * T), psiT T (toC x - z) * errField u j x with hBm
  change |Bm i| ≤ (8 * C1 + 25 * A) * (ρ + nv / (T * ρ) + κ * nv * T / ρ)
  have hq1 : 0 ≤ nv / (T * ρ) := by positivity
  have hq2 : 0 ≤ κ * nv * T / ρ := by positivity
  have hsum0 : 0 ≤ ρ + nv / (T * ρ) + κ * nv * T / ρ := by positivity
  rcases le_or_gt (κ * T * nv) 1 with hsm | hlarge
  swap
  · -- the bound is trivial
    have h1 : |Bm i| ≤ 25 * A := by
      obtain ⟨w0, wle, -⟩ := hw T hT0
      have h2 : ∀ x ∈ latBall z (2 * T), |psiT T (toC x - z) * errField u i x| ≤ A / T ^ 2 := by
        intro x _
        rw [abs_mul, abs_of_nonneg (w0 _)]
        have h3 := (abs_errField_le_three_quarters u i x).trans (by norm_num : (3 / 4 : ℝ) ≤ 1)
        exact (mul_le_of_le_one_right (w0 _) h3).trans (wle _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h2).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : ((latBall z (2 * T)).card : ℝ) ≤ (5 * T) ^ 2 := by
        refine (card_latBall_le z _ (by linarith only [hT])).trans ?_
        exact pow_le_pow_left₀ (by linarith only [hT]) (by linarith only [hT]) 2
      refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
      field_simp
      ring
    have h5 : 1 ≤ κ * nv * T / ρ := by
      rw [le_div_iff₀ hρ0, one_mul]
      exact hρ1.trans (hlarge.le.trans_eq (by ring))
    refine h1.trans ?_
    have h6 : 25 * A * 1 ≤ (8 * C1 + 25 * A) * (ρ + nv / (T * ρ) + κ * nv * T / ρ) :=
      mul_le_mul (by linarith only [hC1]) (by linarith only [hρ0, hq1, h5]) zero_le_one (by positivity)
    linarith only [h6]
  have hPz : ContDiffAt ℝ 4 P z :=
    hP.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith only [hT])))
  have hsymm : IsSymmSndFDerivAt ℝ P z :=
    hPz.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
  set Hs := fderiv ℝ (fderiv ℝ P) z with hHs
  have e0 : toC (unitStep 0) = 1 := by apply Complex.ext <;> simp [toC, unitStep]
  have e1 : toC (unitStep 1) = Complex.I := by apply Complex.ext <;> simp [toC, unitStep]
  set a : ℝ := Hs 1 1 with ha
  set m : ℝ := Hs 1 Complex.I with hm
  set c : ℝ := Hs Complex.I Complex.I with hc
  have hm' : Hs Complex.I 1 = m := hsymm.eq _ _
  have htr' : a + c = 1 := htr
  have hHv : ∀ y : Z2, Hs (toC y) 1 = y 0 * a + y 1 * m ∧ Hs (toC y) Complex.I = y 0 * m + y 1 * c := by
    intro y
    have h1 : toC y = (y 0 : ℝ) • (1 : ℂ) + (y 1 : ℝ) • Complex.I := by
      apply Complex.ext <;> simp [toC]
    rw [h1, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, smul_eq_mul]
    exact ⟨by rw [hm'], rfl⟩
  set d0 : ℝ := K 0 - (v 0 * a + v 1 * m) with hd0
  set d1 : ℝ := K 1 - (v 0 * m + v 1 * c) with hd1
  have hre : δC.re = d0 := by
    rw [hδC, Complex.sub_re]
    show (K 0 : ℝ) - Hs (toC v) 1 = d0
    rw [(hHv v).1]
  have him : δC.im = d1 := by
    rw [hδC, Complex.sub_im]
    show (K 1 : ℝ) - Hs (toC v) Complex.I = d1
    rw [(hHv v).2]
  have hρ2 : ρ ^ 2 = d0 ^ 2 + d1 ^ 2 := by
    rw [hρ, Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
  have hρ21 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
  set M : ℝ := C1 * (ρ ^ 2 + nv / T + 4 * κ * T * nv) with hMd
  -- the four tests
  have htest : ∀ (v' K' : Z2) (s0 s1 : ℝ), v' ≠ 0 → zdNorm v' = nv →
      s0 = K' 0 - (v' 0 * a + v' 1 * m) → s1 = K' 1 - (v' 0 * m + v' 1 * c) → s0 ^ 2 + s1 ^ 2 = ρ ^ 2 →
      -M ≤ s0 * Bm 0 + s1 * Bm 1 := by
    intro v' K' s0 s1 hv' hn h0 h1 hs
    have h2 := hkey T κ z u P l hT hκ hin hac hP h3 hen v' K' ![s0, s1] hv' (hn ▸ hvT)
      (fun j => by
        fin_cases j
        · show s0 = (K' 0 : ℝ) - Hs (toC v') (toC (unitStep 0))
          rw [e0, (hHv v').1, h0]
        · show s1 = (K' 1 : ℝ) - Hs (toC v') (toC (unitStep 1))
          rw [e1, (hHv v').2, h1])
      (by simpa [hs] using hρ21) (hn ▸ hsm)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.sum_univ_two] at h2
    rw [hs, hn] at h2
    exact h2
  set Jv : Z2 := ![-v 1, v 0] with hJv
  set JK : Z2 := ![-K 1, K 0] with hJK
  have hJn : zdNorm Jv = nv := by
    rw [hnv]; unfold zdNorm
    congr 1
    simp [hJv, Fin.sum_univ_two, add_comm]
  have hJ0 : Jv ≠ 0 := by
    intro h
    apply hv
    have a0 : -v 1 = 0 := by simpa [hJv] using congrFun h 0
    have a1 : v 0 = 0 := by simpa [hJv] using congrFun h 1
    funext j
    fin_cases j
    · exact a1
    · exact neg_eq_zero.1 a0
  have hnn : zdNorm (-v) = nv := by
    rw [hnv]; unfold zdNorm; congr 1; simp
  have hnJ : zdNorm (-Jv) = nv := by
    rw [← hJn]; unfold zdNorm; congr 1; simp
  have t1 := htest v K d0 d1 hv rfl hd0 hd1 hρ2.symm
  have t2 := htest (-v) (-K) (-d0) (-d1) (neg_ne_zero.2 hv) hnn
    (by simp only [hd0, Pi.neg_apply, Int.cast_neg]; ring) (by simp only [hd1, Pi.neg_apply, Int.cast_neg]; ring)
    (by rw [hρ2]; ring)
  have hq0 : d1 = ((Jv - JK) 0 : ℤ) - ((Jv 0 : ℤ) * a + (Jv 1 : ℤ) * m) := by
    simp only [hJv, hJK, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd1]
    push_cast
    linear_combination (-(v 1 : ℝ)) * htr'
  have hq1' : -d0 = ((Jv - JK) 1 : ℤ) - ((Jv 0 : ℤ) * m + (Jv 1 : ℤ) * c) := by
    simp only [hJv, hJK, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hd0]
    push_cast
    linear_combination (v 0 : ℝ) * htr'
  have t3 := htest Jv (Jv - JK) d1 (-d0) hJ0 hJn hq0 hq1' (by rw [hρ2]; ring)
  have t4 := htest (-Jv) (-(Jv - JK)) (-d1) d0 (neg_ne_zero.2 hJ0) hnJ
    (by rw [hq0]; simp only [Pi.neg_apply, Int.cast_neg]; ring)
    (by
      have h1 : d0 = -(((Jv - JK) 1 : ℤ) - ((Jv 0 : ℤ) * m + (Jv 1 : ℤ) * c) : ℝ) := by rw [← hq1', neg_neg]
      rw [h1]; simp only [Pi.neg_apply, Int.cast_neg]; ring)
    (by rw [hρ2]; ring)
  set X : ℝ := d0 * Bm 0 + d1 * Bm 1 with hX
  set Y : ℝ := d1 * Bm 0 - d0 * Bm 1 with hY
  have hXM : |X| ≤ M := by
    rw [abs_le]; constructor
    · exact t1
    · rw [hX]; linarith only [t2]
  have hYM : |Y| ≤ M := by
    rw [abs_le]; constructor
    · rw [hY]; linarith only [t3]
    · rw [hY]; linarith only [t4]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hXM
  have hd0ρ : |d0| ≤ ρ := hre ▸ Complex.abs_re_le_norm δC
  have hd1ρ : |d1| ≤ ρ := him ▸ Complex.abs_im_le_norm δC
  have hBi : ρ ^ 2 * |Bm i| ≤ 2 * ρ * M := by
    have key : ∀ p q : ℝ, |p| ≤ ρ → |q| ≤ ρ → |p * X + q * Y| ≤ 2 * ρ * M := by
      intro p q hp hq
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul hp hXM (abs_nonneg _) hρ0.le
      have h2 := mul_le_mul hq hYM (abs_nonneg _) hρ0.le
      linarith only [h1, h2]
    rw [← abs_of_nonneg (sq_nonneg ρ), ← abs_mul]
    fin_cases i
    · have h1 : ρ ^ 2 * Bm 0 = d0 * X + d1 * Y := by rw [hρ2, hX, hY]; ring
      show |ρ ^ 2 * Bm 0| ≤ 2 * ρ * M
      rw [h1]; exact key _ _ hd0ρ hd1ρ
    · have h1 : ρ ^ 2 * Bm 1 = d1 * X + (-d0) * Y := by rw [hρ2, hX, hY]; ring
      show |ρ ^ 2 * Bm 1| ≤ 2 * ρ * M
      rw [h1]; exact key _ _ hd1ρ (by rwa [abs_neg])
  have h1 : |Bm i| ≤ 2 * M / ρ := by
    rw [le_div_iff₀ hρ0]
    have h2 : ρ * (|Bm i| * ρ) ≤ ρ * (2 * M) := by
      have h3 : ρ * (|Bm i| * ρ) = ρ ^ 2 * |Bm i| := by ring
      linarith only [h3, hBi]
    exact le_of_mul_le_mul_left h2 hρ0
  refine h1.trans ?_
  have h2 : 2 * M / ρ = 2 * C1 * (ρ + nv / (T * ρ) + 4 * (κ * nv * T / ρ)) := by
    rw [hMd]; field_simp
  rw [h2]
  have h3 : 2 * C1 * (ρ + nv / (T * ρ) + 4 * (κ * nv * T / ρ)) ≤ 8 * C1 * (ρ + nv / (T * ρ) + κ * nv * T / ρ) := by
    have m1 := mul_nonneg hC1.le hρ0.le
    have m2 := mul_nonneg hC1.le hq1
    linarith only [m1, m2]
  refine h3.trans (mul_le_mul_of_nonneg_right ?_ hsum0)
  have := hA
  linarith only [this]

theorem TranslationLemma_holds : TranslationLemma := TranslationLemma_of EnergyAverage_holds

end AlignedRotor
