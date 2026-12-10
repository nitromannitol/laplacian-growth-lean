import LaplacianGrowth.Potential.ExercisesStoppingGenerating

/-!
# The generating function of a hitting time: the roots of the characteristic equation

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.hitting-generating-function`, the steps of its
solution in the printed order: the characteristic equation `λ² - (2/s) λ + 1 = 0` of the recurrence of the hint has
the roots `λ_± = (1 ± √(1 - s²)) / s`, with `0 < λ_- < 1 < λ_+` and `λ_- λ_+ = 1`; since `u` is bounded as
`j → -∞` and `u(b) = 1`, `u(j) = λ_+^{j-b}`; at zero, `E[s^{τ_b}] = λ_+^{-b} = λ_-^b`.
-/

namespace LaplacianGrowth.ExercisesStopping

/-- The root `λ_+ = (1 + √(1 - s²)) / s` of the characteristic equation (`λ_-` is `lam`). -/
noncomputable def lamP (s : ℝ) : ℝ := (1 + Real.sqrt (1 - s ^ 2)) / s

/-- `λ_-` is a root of the characteristic equation `λ² - (2/s) λ + 1 = 0`. -/
theorem lam_char {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : lam s ^ 2 - 2 / s * lam s + 1 = 0 := by
  have hq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs : s ≠ 0 := hs0.ne'
  have e : ((1 - Real.sqrt (1 - s ^ 2)) / s) ^ 2 - 2 / s * ((1 - Real.sqrt (1 - s ^ 2)) / s) + 1 =
      (Real.sqrt (1 - s ^ 2) ^ 2 - (1 - s ^ 2)) / s ^ 2 := by
    field_simp
    ring
  rw [hq, sub_self, zero_div] at e
  exact e

/-- `λ_+` is a root of the characteristic equation `λ² - (2/s) λ + 1 = 0`. -/
theorem lamP_char {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : lamP s ^ 2 - 2 / s * lamP s + 1 = 0 := by
  have hq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs : s ≠ 0 := hs0.ne'
  have e : ((1 + Real.sqrt (1 - s ^ 2)) / s) ^ 2 - 2 / s * ((1 + Real.sqrt (1 - s ^ 2)) / s) + 1 =
      (Real.sqrt (1 - s ^ 2) ^ 2 - (1 - s ^ 2)) / s ^ 2 := by
    field_simp
    ring
  rw [hq, sub_self, zero_div] at e
  exact e

/-- `0 < λ_-`. -/
theorem lam_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < lam s := by
  have hq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hq0 := Real.sqrt_nonneg (1 - s ^ 2)
  have hq1 : Real.sqrt (1 - s ^ 2) < 1 := by nlinarith
  exact div_pos (by linarith) hs0

/-- `λ_- < 1`. -/
theorem lam_lt_one {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : lam s < 1 := by
  have h : 1 - s < Real.sqrt (1 - s ^ 2) := (Real.lt_sqrt (by linarith)).2 (by nlinarith)
  unfold lam
  rw [div_lt_one hs0]
  linarith

/-- `1 < λ_+`. -/
theorem one_lt_lamP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 1 < lamP s := by
  have hq0 := Real.sqrt_nonneg (1 - s ^ 2)
  unfold lamP
  rw [one_lt_div hs0]
  linarith

/-- `λ_- λ_+ = 1`. -/
theorem lam_mul_lamP {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : lam s * lamP s = 1 := by
  have hq : Real.sqrt (1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs : s ≠ 0 := hs0.ne'
  have e : (1 - Real.sqrt (1 - s ^ 2)) / s * ((1 + Real.sqrt (1 - s ^ 2)) / s) =
      (1 - Real.sqrt (1 - s ^ 2) ^ 2) / s ^ 2 := by
    field_simp
    ring
  unfold lam lamP
  rw [e, hq]
  field_simp
  ring

/-- FILL: a solution of the recurrence of the hint on `j ≤ b` is a combination of the powers of the two roots of the
characteristic equation: `u(b - k) = A λ_-^k + B λ_+^k`, that is `u(j) = A λ_+^{j-b} + B λ_-^{j-b}`. -/
theorem genU_general {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (b : ℤ) :
    ∃ A B : ℝ, ∀ k : ℕ, genU s b (b - k) = A * lam s ^ k + B * lamP s ^ k := by
  have hs : s ≠ 0 := hs0.ne'
  have hc1 : lam s ^ 2 = 2 / s * lam s - 1 := by linarith [lam_char hs0 hs1]
  have hc2 : lamP s ^ 2 = 2 / s * lamP s - 1 := by linarith [lamP_char hs0 hs1]
  have hne : lamP s - lam s ≠ 0 := by linarith [lam_lt_one hs0 hs1, one_lt_lamP hs0 hs1]
  have hrec : ∀ k : ℕ, genU s b (b - ((k + 1 + 1 : ℕ) : ℤ)) =
      2 / s * genU s b (b - ((k + 1 : ℕ) : ℤ)) - genU s b (b - ((k : ℕ) : ℤ)) := by
    intro k
    have h1 := genU_step hs0.le hs1.le b (b - ((k + 1 : ℕ) : ℤ)) (by omega)
    have e1 : b - ((k + 1 : ℕ) : ℤ) + 1 = b - ((k : ℕ) : ℤ) := by push_cast; ring
    have e2 : b - ((k + 1 : ℕ) : ℤ) - 1 = b - ((k + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, e2] at h1
    have h2 : 2 / s * genU s b (b - ((k + 1 : ℕ) : ℤ)) =
        genU s b (b - ((k : ℕ) : ℤ)) + genU s b (b - ((k + 1 + 1 : ℕ) : ℤ)) := by
      rw [h1]
      field_simp
    linarith
  refine ⟨1 - (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s),
    (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s), ?_⟩
  have key : ∀ k : ℕ,
      genU s b (b - ((k : ℕ) : ℤ)) = (1 - (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s)) * lam s ^ k +
        (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s) * lamP s ^ k ∧
      genU s b (b - ((k + 1 : ℕ) : ℤ)) =
        (1 - (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s)) * lam s ^ (k + 1) +
        (genU s b (b - ((1 : ℕ) : ℤ)) - lam s) / (lamP s - lam s) * lamP s ^ (k + 1) := by
    intro k
    induction k with
    | zero =>
      constructor
      · rw [Nat.cast_zero, sub_zero, genU_self, pow_zero, pow_zero]
        ring
      · rw [zero_add, pow_one, pow_one]
        field_simp
        ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have e1 : lam s ^ (k + 1 + 1) = lam s ^ k * (2 / s * lam s - 1) := by
        rw [← hc1]
        ring
      have e2 : lamP s ^ (k + 1 + 1) = lamP s ^ k * (2 / s * lamP s - 1) := by
        rw [← hc2]
        ring
      rw [hrec k, ih.1, ih.2, e1, e2]
      ring
  exact fun k => (key k).1

/-- "Since `u` is bounded as `j → -∞` and `u(b) = 1`, we have `u(j) = λ_+^{j-b}`", in the form
`u(b - k) = λ_-^k`. FILL: in `u(b - k) = A λ_-^k + B λ_+^k` the coefficient `B` vanishes because `|u| ≤ 1`,
`0 < λ_- < 1` and `λ_+^k → ∞`; then `A = u(b) = 1`. -/
theorem genU_eq_lam_pow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (b : ℤ) (k : ℕ) :
    genU s b (b - k) = lam s ^ k := by
  obtain ⟨A, B, hAB⟩ := genU_general hs0 hs1 b
  have hl0 := (lam_pos hs0 hs1).le
  have hl1 := (lam_lt_one hs0 hs1).le
  have hP1 := one_lt_lamP hs0 hs1
  have hP0 : 0 ≤ lamP s := by linarith
  have hBk : ∀ k : ℕ, |B| * lamP s ^ k ≤ 1 + |A| := by
    intro k
    have h1 := abs_le.1 (abs_genU_le hs0.le hs1.le b (b - k))
    have h2 : |A * lam s ^ k| ≤ |A| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hl0 _)]
      exact mul_le_of_le_one_right (abs_nonneg A) (pow_le_one₀ hl0 hl1)
    have h3 := abs_le.1 h2
    have e : B * lamP s ^ k = genU s b (b - k) - A * lam s ^ k := by
      rw [hAB k]
      ring
    calc |B| * lamP s ^ k = |B * lamP s ^ k| := by rw [abs_mul, abs_of_nonneg (pow_nonneg hP0 _)]
      _ = |genU s b (b - k) - A * lam s ^ k| := by rw [e]
      _ ≤ 1 + |A| := abs_le.2 ⟨by linarith, by linarith⟩
  have hB : B = 0 := by
    by_contra hB
    have hBpos : 0 < |B| := abs_pos.2 hB
    obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hP1).eventually_gt_atTop ((1 + |A|) / |B|)).exists
    have h1 := (div_lt_iff₀ hBpos).1 hn
    have h2 := hBk n
    linarith [mul_comm |B| (lamP s ^ n)]
  have hA : A = 1 := by
    have h0 := hAB 0
    rw [Nat.cast_zero, sub_zero, genU_self, pow_zero, pow_zero, hB] at h0
    linarith
  rw [hAB k, hA, hB]
  ring

/-- `λ_+^{-k} = λ_-^k`, since `λ_- λ_+ = 1`. -/
theorem lamP_zpow_neg {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) : lamP s ^ (-(k : ℤ)) = lam s ^ k := by
  rw [zpow_neg, zpow_natCast]
  refine (eq_inv_of_mul_eq_one_left ?_).symm
  rw [← mul_pow, lam_mul_lamP hs0 hs1, one_pow]

/-- `u(j) = λ_+^{j-b}` for `j ≤ b`. -/
theorem genU_eq_lamP_zpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (b j : ℤ) (hj : j ≤ b) :
    genU s b j = lamP s ^ (j - b) := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hj)
  have e1 : j = b - (k : ℤ) := by
    have hk' : b - j = (k : ℤ) := hk
    omega
  have e2 : j - b = -(k : ℤ) := by omega
  rw [e2, lamP_zpow_neg hs0 hs1, e1]
  exact genU_eq_lam_pow hs0 hs1 b k

/-- Solution of `x.hitting-generating-function`: evaluating `u(j) = λ_+^{j-b}` at zero,
`E_0[s^{τ_b}] = λ_+^{-b} = λ_-^b = ((1 - √(1 - s²)) / s)^b`. -/
theorem generating_function (b : ℕ) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    ∫ ω, (if Digraph.hitTime ({fun _ => (b : ℤ)} : Set (Fin 1 → ℤ)) ((zd 1).walkPath 0 ω) = ⊤ then 0
      else s ^ (Digraph.hitTime ({fun _ => (b : ℤ)} : Set (Fin 1 → ℤ)) ((zd 1).walkPath 0 ω)).toNat) ∂driverLaw =
      ((1 - Real.sqrt (1 - s ^ 2)) / s) ^ b := by
  have h := genU_eq_lamP_zpow hs0 hs1 (b : ℤ) 0 (Int.natCast_nonneg b)
  rw [zero_sub, lamP_zpow_neg hs0 hs1] at h
  exact h

end LaplacianGrowth.ExercisesStopping
