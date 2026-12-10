import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Lattice.Properties

/-!
# The path argument for the Green function of a ball

The lattice part of the solution of the exercise `x.greenball` of `chapter-discrete-potential-theory.tex` (book pin
`65beea4`; `chapter-solutions.tex`, lines 2271-2289): from a site `x`, move toward the origin, changing at each step a
coordinate of largest absolute value; each step decreases the Euclidean norm by at least a positive constant
depending only on `d` (here `1/(2d)`, for `|x| ≥ d`); a nonnegative function which is superharmonic along the path
changes at most by the factor `2d` at each step.

The statements are for a nonnegative function `u` with `Δu ≤ 0` on the ball; they are applied to
`u = 𝒢_B(0, ·)`, which is harmonic on `B ∖ {0}` and has `Δu(0) = -1`.
-/

namespace LaplacianGrowth.ExercisesBall

open LaplacianGrowth

variable {d : ℕ}

/-- `Δu(x) = ∑_i (u(x + e_i) + u(x - e_i)) - 2d u(x)`. -/
theorem laplacian_eq_sum_sub (u : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian u x = ∑ j : Fin d, (u (x + Pi.single j 1) + u (x - Pi.single j 1)) - 2 * d * u x := by
  rw [zd_laplacian_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

/-- "Successive values differ by at most a factor `2d`" (`chapter-solutions.tex`, lines 2277-2278): if `u ≥ 0` and
`Δu(x) ≤ 0` then `u(x ± e_i) ≤ 2d u(x)`. FILL: the one-line reason, `2d u(x) ≥ ∑_{y ∼ x} u(y) ≥ u(x ± e_i)`. -/
theorem neighbor_le (u : (Fin d → ℤ) → ℝ) (hu : ∀ z, 0 ≤ u z) (x : Fin d → ℤ) (hx : (zd d).laplacian u x ≤ 0)
    (i : Fin d) : u (x + Pi.single i 1) ≤ 2 * d * u x ∧ u (x - Pi.single i 1) ≤ 2 * d * u x := by
  rw [laplacian_eq_sum_sub] at hx
  have h2 : u (x + Pi.single i 1) + u (x - Pi.single i 1) ≤
      ∑ j : Fin d, (u (x + Pi.single j 1) + u (x - Pi.single j 1)) :=
    Finset.single_le_sum (f := fun j : Fin d => u (x + Pi.single j 1) + u (x - Pi.single j 1))
      (fun j _ => add_nonneg (hu _) (hu _)) (Finset.mem_univ i)
  have h3 := hu (x + Pi.single i 1)
  have h4 := hu (x - Pi.single i 1)
  constructor <;> linarith

/-- If `u ≥ 0` and `Δu(x) = -1` then `2d u(x) ≥ 1`. -/
theorem one_le_of_laplacian_eq (u : (Fin d → ℤ) → ℝ) (hu : ∀ z, 0 ≤ u z) (x : Fin d → ℤ)
    (hx : (zd d).laplacian u x = -1) : 1 ≤ 2 * d * u x := by
  rw [laplacian_eq_sum_sub] at hx
  have h2 : 0 ≤ ∑ j : Fin d, (u (x + Pi.single j 1) + u (x - Pi.single j 1)) :=
    Finset.sum_nonneg fun j _ => add_nonneg (hu _) (hu _)
  linarith

/-- The step toward the origin in the coordinate `i`, `x i ≠ 0`: a neighbour `x'` of `x` with
`|x'|² = |x|² - 2|x_i| + 1`. -/
theorem exists_toward (x : Fin d → ℤ) (i : Fin d) (hi : x i ≠ 0) :
    ∃ x' : Fin d → ℤ, (x' = x + Pi.single i 1 ∨ x' = x - Pi.single i 1) ∧
      BallExit.nsq x' = BallExit.nsq x - 2 * |((x i : ℤ) : ℝ)| + 1 := by
  rcases lt_or_gt_of_ne hi with h | h
  · refine ⟨x + Pi.single i 1, Or.inl rfl, ?_⟩
    have h' : ((x i : ℤ) : ℝ) < 0 := by exact_mod_cast h
    rw [BallExit.nsq_add_single, abs_of_neg h']
    ring
  · refine ⟨x - Pi.single i 1, Or.inr rfl, ?_⟩
    have h' : (0 : ℝ) < ((x i : ℤ) : ℝ) := by exact_mod_cast h
    rw [BallExit.nsq_sub_single, abs_of_pos h']

/-- A coordinate of largest absolute value: `|x|² ≤ d x_i²`. -/
theorem exists_big_coord (hd : 1 ≤ d) (x : Fin d → ℤ) : ∃ i : Fin d, BallExit.nsq x ≤ d * ((x i : ℤ) : ℝ) ^ 2 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : Fin d => ((x j : ℤ) : ℝ) ^ 2)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  unfold BallExit.nsq
  calc ∑ j : Fin d, ((x j : ℤ) : ℝ) ^ 2 ≤ ∑ _j : Fin d, ((x i : ℤ) : ℝ) ^ 2 :=
        Finset.sum_le_sum fun j hj => hi j hj
    _ = d * ((x i : ℤ) : ℝ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- One step of the path (`chapter-solutions.tex`, lines 2271-2275): for `|x| ≥ d`, changing a coordinate of largest
absolute value gives a neighbour `x'` with `|x| - 1 ≤ |x'| ≤ |x| - 1/(2d)`, and `u(x') ≤ 2d u(x)` when `u ≥ 0` and
`Δu(x) ≤ 0`. FILL: the computation `|x'|² = |x|² - 2|x_i| + 1 ≤ |x|² - 2|x|/d + 1 ≤ (|x| - 1/(2d))²`, from
`|x_i| ≥ |x|/d`. -/
theorem exists_step_inward (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℝ) (hu : ∀ z, 0 ≤ u z) (x : Fin d → ℤ)
    (hx : (zd d).laplacian u x ≤ 0) (hxd : (d : ℝ) ≤ zdNorm x) :
    ∃ x' : Fin d → ℤ, u x' ≤ 2 * d * u x ∧ zdNorm x' ≤ zdNorm x - 1 / (2 * d) ∧ zdNorm x - 1 ≤ zdNorm x' := by
  obtain ⟨i, hi⟩ := exists_big_coord hd x
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = zdNorm x := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = |((x i : ℤ) : ℝ)| := ⟨_, rfl⟩
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / (2 * (d : ℝ)) := ⟨_, rfl⟩
  rw [← ht] at hxd ⊢
  rw [← hδdef]
  have ht0 : 0 < t := by linarith
  have hsqt : t ^ 2 = BallExit.nsq x := by
    rw [ht]
    exact BallExit.zdNorm_sq x
  have hab : b ≤ t := by
    rw [ht, hb]
    exact ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm x i
  have hb0 : 0 ≤ b := by
    rw [hb]
    exact abs_nonneg _
  have hsq : ((x i : ℤ) : ℝ) ^ 2 = b ^ 2 := by
    rw [hb, sq_abs]
  have h3 : t * t ≤ d * b * t := by
    calc t * t = t ^ 2 := (pow_two t).symm
      _ = BallExit.nsq x := hsqt
      _ ≤ d * ((x i : ℤ) : ℝ) ^ 2 := hi
      _ = d * b * b := by
          rw [hsq]
          ring
      _ ≤ d * b * t := mul_le_mul_of_nonneg_left hab (mul_nonneg (by linarith) hb0)
  have h1 : t ≤ d * b := le_of_mul_le_mul_right h3 ht0
  have hi0 : x i ≠ 0 := by
    intro h0
    have hbz : b = 0 := by
      rw [hb, h0]
      simp
    rw [hbz, mul_zero] at h1
    linarith
  obtain ⟨x', hx', hn⟩ := exists_toward x i hi0
  rw [← hb, ← hsqt] at hn
  have hux : u x' ≤ 2 * d * u x := by
    rcases hx' with rfl | rfl
    · exact (neighbor_le u hu x hx i).1
    · exact (neighbor_le u hu x hx i).2
  have hn' := BallExit.zdNorm_sq x'
  have hn0 := BallExit.zdNorm_nonneg x'
  have hδ : 0 < δ := by
    rw [hδdef]
    exact div_pos one_pos (by linarith)
  have hdδ : (d : ℝ) * δ = 1 / 2 := by
    rw [hδdef, one_div, mul_inv, ← mul_assoc, mul_comm (d : ℝ) 2⁻¹, mul_assoc,
      mul_inv_cancel₀ (by linarith : (d : ℝ) ≠ 0), mul_one, one_div]
  have hδ1 : δ ≤ (d : ℝ) * δ := le_mul_of_one_le_left hδ.le hdR
  refine ⟨x', hux, ?_, ?_⟩
  · by_contra hcon
    rw [not_le] at hcon
    have h5 : (t - δ) ^ 2 < zdNorm x' ^ 2 := pow_lt_pow_left₀ hcon (by linarith) (by norm_num)
    rw [hn', hn] at h5
    have h6 : t * δ ≤ b / 2 := by
      calc t * δ ≤ d * b * δ := mul_le_mul_of_nonneg_right h1 hδ.le
        _ = b * ((d : ℝ) * δ) := by ring
        _ = b / 2 := by
            rw [hdδ]
            ring
    have h7 : (d : ℝ) * δ ≤ t * δ := mul_le_mul_of_nonneg_right hxd hδ.le
    nlinarith [sq_nonneg δ]
  · by_contra hcon
    rw [not_le] at hcon
    have h5 : zdNorm x' ^ 2 < (t - 1) ^ 2 := pow_lt_pow_left₀ hcon hn0 (by norm_num)
    rw [hn', hn] at h5
    nlinarith

/-- FILL ("adjusting the constants for bounded `r`", `chapter-solutions.tex`, line 2289): the path from `x` to the
origin which decreases one nonzero coordinate at a time stays in the ball and has at most `|x|²` steps, so
`u(0) ≤ (2d)^n u(x)` when `|x|² ≤ n`, for `u ≥ 0` with `Δu ≤ 0` on the ball. -/
theorem origin_le_pow_mul (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℝ) (hu : ∀ z, 0 ≤ u z) (r : ℝ)
    (hsuper : ∀ x, zdNorm x < r → (zd d).laplacian u x ≤ 0) :
    ∀ n : ℕ, ∀ x : Fin d → ℤ, zdNorm x < r → BallExit.nsq x ≤ n → u 0 ≤ (2 * d) ^ n * u x := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (1 : ℝ) ≤ 2 * d := by linarith
  have e : ∀ y : Fin d → ℤ, zdNorm y = Real.sqrt (BallExit.nsq y) := fun y => rfl
  intro n
  induction n with
  | zero =>
    intro x _ hn
    by_cases h0 : x = 0
    · rw [h0, pow_zero, one_mul]
    · exfalso
      have h1 := BallGreens.one_le_zdNorm h0
      have h2 := BallExit.zdNorm_sq x
      rw [Nat.cast_zero] at hn
      nlinarith
  | succ n ih =>
    intro x hxr hn
    by_cases h0 : x = 0
    · rw [h0]
      exact le_mul_of_one_le_left (hu 0) (one_le_pow₀ h2d)
    · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 h0
      obtain ⟨x', hx', hnx⟩ := exists_toward x i hi
      have hb : (1 : ℝ) ≤ |((x i : ℤ) : ℝ)| := by
        have := Int.one_le_abs hi
        exact_mod_cast this
      have hle : BallExit.nsq x' ≤ BallExit.nsq x := by linarith
      have hxr' : zdNorm x' < r := by
        have h := Real.sqrt_le_sqrt hle
        rw [← e, ← e] at h
        exact lt_of_le_of_lt h hxr
      have hcast : BallExit.nsq x' ≤ n := by
        rw [Nat.cast_add, Nat.cast_one] at hn
        linarith
      have h1 := ih x' hxr' hcast
      have h2 : u x' ≤ 2 * d * u x := by
        rcases hx' with rfl | rfl
        · exact (neighbor_le u hu x (hsuper x hxr) i).1
        · exact (neighbor_le u hu x (hsuper x hxr) i).2
      calc u 0 ≤ (2 * d) ^ n * u x' := h1
        _ ≤ (2 * d) ^ n * (2 * d * u x) := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by linarith) n)
        _ = (2 * d) ^ (n + 1) * u x := by ring

/-- The path argument (`chapter-solutions.tex`, lines 2271-2279): for `r ≥ 2K + d`, if `u ≥ c₂` at the sites `y` of
`r/2 ≤ |y| < r` with `r + 1 - |y| ≥ K`, then after `m` steps of the path `u(x) ≥ (2d)^{-m} c₂` at the sites with
`r + 1 - |x| ≥ K - m/(2d)`. The path stays in `|y| ≥ r/2`, outside `𝔹^∙(0, r/3)`. -/
theorem path_lower (hd : 1 ≤ d) (u : (Fin d → ℤ) → ℝ) (hu : ∀ z, 0 ≤ u z) {r K c₂ : ℝ}
    (hr : 2 * K + d ≤ r) (hsuper : ∀ x, zdNorm x < r → (zd d).laplacian u x ≤ 0)
    (hbase : ∀ x, zdNorm x < r → r / 2 ≤ zdNorm x → K ≤ r + 1 - zdNorm x → c₂ ≤ u x) :
    ∀ m : ℕ, ∀ x : Fin d → ℤ, zdNorm x < r → r / 2 ≤ zdNorm x → K - m / (2 * d) ≤ r + 1 - zdNorm x →
      c₂ ≤ (2 * d) ^ m * u x := by
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2d : (1 : ℝ) ≤ 2 * d := by linarith
  intro m
  induction m with
  | zero =>
    intro x h1 h2 h3
    rw [Nat.cast_zero, zero_div, sub_zero] at h3
    rw [pow_zero, one_mul]
    exact hbase x h1 h2 h3
  | succ m ih =>
    intro x h1 h2 h3
    by_cases hs : K ≤ r + 1 - zdNorm x
    · exact (hbase x h1 h2 hs).trans (le_mul_of_one_le_left (hu x) (one_le_pow₀ h2d))
    · rw [not_le] at hs
      obtain ⟨x', hux, hle, hge⟩ := exists_step_inward hd u hu x (hsuper x h1) (by linarith)
      have hδ : 0 < 1 / (2 * (d : ℝ)) := div_pos one_pos (by linarith)
      have h3' : K - (m : ℝ) / (2 * d) ≤ r + 1 - zdNorm x' := by
        have e : ((m + 1 : ℕ) : ℝ) / (2 * d) = m / (2 * d) + 1 / (2 * d) := by
          rw [Nat.cast_add, Nat.cast_one, add_div]
        rw [e] at h3
        linarith
      have h4 := ih x' (by linarith) (by linarith) h3'
      calc c₂ ≤ (2 * d) ^ m * u x' := h4
        _ ≤ (2 * d) ^ m * (2 * d * u x) := mul_le_mul_of_nonneg_left hux (pow_nonneg (by linarith) m)
        _ = (2 * d) ^ (m + 1) * u x := by ring

end LaplacianGrowth.ExercisesBall
