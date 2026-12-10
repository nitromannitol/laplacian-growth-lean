import LaplacianGrowth.Growth.IDLA.Defs
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Internal DLA is close to a ball (`c.idla-hausdorff`)

`chapter-idla-single-source.tex` at book pin `65beea4`: the statement of `c.idla-hausdorff` is lines 822-836 and its
proof lines 838-866. Line numbers below are lines of that file.

The theorem the proof applies, `t.idlaweak` (lines 722-745), is taken as a hypothesis `hweak` with the body of the
frozen statement `Book.Statement.t_idlaweak` copied verbatim, so that `Book.Statement.c_idla_hausdorff` follows from
`idla_hausdorff` applied to the Book theorem. The conclusion of `idla_hausdorff` is the body of
`Book.Statement.c_idla_hausdorff`.

The proof follows the book.

* The choices (lines 839-846): `K ≥ 1`, `ρ = ⌈K (r_n ℓ(r_n) log(e + r_n))^{1/3}⌉` and `m = ⌈(K ρ r_n^{d-1})^{1/d}⌉`;
  `K` is at least the constant `C` of `t.idlaweak`, and `c K ≥ 2d + ω_d²` (so that "`(e + r_n)^{-cK³}` is at most
  `n^{-2}` once `K` is large", lines 850-851).
* The hypotheses of `t.idlaweak` for large `n` (lines 847-848): `ρ ≥ 1` and `m ≥ 1`, `ρ³ ≥ K³ r ℓ(r) log(e + r)`
  (`cube_le_natCeil_cube`, the inequality of line 849), `ρ ≤ r/2` (`natCeil_rho_le_half`), `m^d ≥ K ρ r^{d-1}`
  (`le_natCeil_rpow_pow`).
* The first term (lines 848-851): `idla_first_term_le`.
* The second term (lines 851-853): `m ≥ r^{(d-1)/d}` (`rpow_le_natCeil_m`), and the term is at most `n^{-2}` for large
  `n` (`idla_second_term_le`).
* Borel-Cantelli (lines 853-856), through Mathlib's `ae_eventually_notMem`, and the comparison of the widths (lines
  858-865): `natCeil_rho_le_width`, `natCeil_m_le_width`; the main theorem is `idla_hausdorff`.

FILLs (steps the book leaves to the reader):
* `ρ ≤ r/2` for large `n` (lines 847-848, "for large `n` these choices satisfy its hypotheses"): from
  `log(e + r)² ≤ 4(e + r)` (`log_exp_one_add_sq_le`), `r ℓ(r) log(e + r) ≤ 8r² ≤ (r/(4K))³` once `r ≥ 512 K³`, and
  `r ≥ 4`; also `ρ ≥ 1` and `m ≥ 1` (`ρ` and `m` are ceilings of positive numbers).
* "The second term decays faster than every power of `n`" (lines 852-853), used for the power `n^{-2}`: with
  `ρ ≤ r/2` we get `m ≤ (K + 1) r` (`natCeil_m_le`), and with `m ≥ r^{(d-1)/d} ≥ √r` the term is at most
  `C (K + 2)^{d-1} r^{d-1} e^{-c√r}`, which is at most `n^{-2} = ω_d^{-2} r^{-2d}` for large `r` since
  `s^k e^{-cs} → 0` (`tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero`).
* The summability of `2 n^{-2}` and the conversion of the bound to Mathlib's Borel-Cantelli (line 853).
* The width comparisons use `(r ℓ(r) log(e + r))^{1/3} ≥ 1` (for `ρ ≤ (K + 1)(…)^{1/3}`, line 859) and
  `r^{1-2/(3d)} (log(e + r))^{2/(3d)} ≥ 1` (for the `+1` of the ceiling in `m`, line 862), both for `r ≥ 1`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.IDLA

variable {d : ℕ}

/-! ### Elementary facts about the widths -/

/-- `log(e + r) ≥ 1` for `r ≥ 0`. -/
theorem one_le_log_exp_one_add {r : ℝ} (hr : 0 ≤ r) : 1 ≤ Real.log (Real.exp 1 + r) := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  linarith

/-- `log(e + r)² ≤ 4(e + r)` for `r ≥ 0` (FILL, used for `ρ ≤ r/2` at lines 847-848): `log x = 2 log √x ≤ 2√x`. -/
theorem log_exp_one_add_sq_le {r : ℝ} (hr : 0 ≤ r) : Real.log (Real.exp 1 + r) ^ 2 ≤ 4 * (Real.exp 1 + r) := by
  have hx0 : 0 < Real.exp 1 + r := by positivity
  have hL0 : 0 ≤ Real.log (Real.exp 1 + r) := le_trans zero_le_one (one_le_log_exp_one_add hr)
  have h1 : Real.log (√(Real.exp 1 + r)) ≤ √(Real.exp 1 + r) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx0)
  rw [Real.log_sqrt hx0.le] at h1
  have h2 : Real.log (Real.exp 1 + r) ≤ 2 * √(Real.exp 1 + r) := by linarith
  calc Real.log (Real.exp 1 + r) ^ 2 ≤ (2 * √(Real.exp 1 + r)) ^ 2 := pow_le_pow_left₀ hL0 h2 2
    _ = 4 * (Real.exp 1 + r) := by rw [mul_pow, Real.sq_sqrt hx0.le]; norm_num

/-- `(y^{1/n})^n = y` for `y ≥ 0` and `n ≠ 0`. -/
theorem rpow_one_div_natCast_pow {y : ℝ} (hy : 0 ≤ y) {n : ℕ} (hn : n ≠ 0) : (y ^ (1 / (n : ℝ))) ^ n = y := by
  rw [one_div]
  exact Real.rpow_inv_natCast_pow hy hn

/-- `(x^{1/3})³ = x` for `x ≥ 0`. -/
theorem rpow_one_third_pow_three {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
  have h := rpow_one_div_natCast_pow hx (n := 3) (by norm_num)
  simp only [Nat.cast_ofNat] at h
  exact h

/-- `r ℓ(r) log(e + r) ≥ 1` for `r ≥ 1`. -/
theorem one_le_idla_width_base {r : ℝ} (hr : 1 ≤ r) :
    1 ≤ r * idlaLogFactor d r * Real.log (Real.exp 1 + r) :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr (one_le_idlaLogFactor d (by linarith)))
    (one_le_log_exp_one_add (by linarith))

/-! ### The choice of `ρ` (line 842) -/

/-- `ρ³ ≥ K³ x` for `ρ = ⌈K x^{1/3}⌉` (line 849, with `x = r_n ℓ(r_n) log(e + r_n)`). -/
theorem cube_le_natCeil_cube {K x : ℝ} (hK : 0 ≤ K) (hx : 0 ≤ x) :
    K ^ 3 * x ≤ (⌈K * x ^ (1 / 3 : ℝ)⌉₊ : ℝ) ^ 3 := by
  have h0 : 0 ≤ K * x ^ (1 / 3 : ℝ) := mul_nonneg hK (Real.rpow_nonneg hx _)
  calc K ^ 3 * x = (K * x ^ (1 / 3 : ℝ)) ^ 3 := by rw [mul_pow, rpow_one_third_pow_three hx]
    _ ≤ _ := pow_le_pow_left₀ h0 (Nat.le_ceil _) 3

/-- `ρ ≤ r/2` for `ρ = ⌈K (r ℓ(r) log(e + r))^{1/3}⌉` once `r ≥ 4` and `r ≥ 512 K³` (lines 847-848, "for large `n`
these choices satisfy its hypotheses"; FILL): `r ℓ(r) log(e + r) ≤ r log(e + r)² ≤ 8r² ≤ (r/(4K))³`, so
`ρ < r/4 + 1 ≤ r/2`. -/
theorem natCeil_rho_le_half {K r : ℝ} (hK : 1 ≤ K) (hr4 : 4 ≤ r) (hrK : 512 * K ^ 3 ≤ r) :
    (⌈K * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ)⌉₊ : ℝ) ≤ r / 2 := by
  have hr0 : 0 ≤ r := by linarith
  have hK0 : 0 < K := by linarith
  have hL1 := one_le_log_exp_one_add hr0
  have hℓ1 := one_le_idlaLogFactor d hr0
  have hℓL := idlaLogFactor_le_log d hr0
  have hL2 : Real.log (Real.exp 1 + r) ^ 2 ≤ 8 * r := by
    have h := log_exp_one_add_sq_le hr0
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    linarith
  generalize Real.log (Real.exp 1 + r) = L at *
  generalize idlaLogFactor d r = ℓ at *
  have hx0 : 0 ≤ r * ℓ * L := by positivity
  have hxle : r * ℓ * L ≤ (r / (4 * K)) ^ 3 := by
    have h1 : r * ℓ * L ≤ r * L ^ 2 := by
      have : ℓ * L ≤ L * L := mul_le_mul_of_nonneg_right hℓL (by linarith)
      calc r * ℓ * L = r * (ℓ * L) := by ring
        _ ≤ r * (L * L) := mul_le_mul_of_nonneg_left this hr0
        _ = r * L ^ 2 := by ring
    have h2 : r * L ^ 2 ≤ 8 * r ^ 2 := by nlinarith
    have h3 : 8 * r ^ 2 ≤ (r / (4 * K)) ^ 3 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc 8 * r ^ 2 * (4 * K) ^ 3 = r ^ 2 * (512 * K ^ 3) := by ring
        _ ≤ r ^ 2 * r := mul_le_mul_of_nonneg_left hrK (by positivity)
        _ = r ^ 3 := by ring
    linarith
  have ha0 : 0 ≤ (r * ℓ * L) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hx0 _
  have haK : (r * ℓ * L) ^ (1 / 3 : ℝ) ≤ r / (4 * K) := by
    rw [← pow_le_pow_iff_left₀ ha0 (by positivity) (by norm_num : (3 : ℕ) ≠ 0), rpow_one_third_pow_three hx0]
    exact hxle
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hK0.le ha0)
  have hKa : K * (r * ℓ * L) ^ (1 / 3 : ℝ) ≤ r / 4 := by
    calc K * (r * ℓ * L) ^ (1 / 3 : ℝ) ≤ K * (r / (4 * K)) := mul_le_mul_of_nonneg_left haK hK0.le
      _ = r / 4 := by field_simp
  linarith

/-- `ρ ≤ (K + 1)(r ℓ(r) log(e + r))^{1/3}` for `r ≥ 1` (line 859; the cube root is at least `1`). -/
theorem natCeil_rho_le_width {K r : ℝ} (hK : 0 ≤ K) (hr : 1 ≤ r) :
    (⌈K * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ)⌉₊ : ℝ) ≤
      (K + 1) * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) := by
  have ha1 : 1 ≤ (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) :=
    Real.one_le_rpow (one_le_idla_width_base hr) (by norm_num)
  generalize (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) = a at *
  have := Nat.ceil_lt_add_one (mul_nonneg hK (by linarith : (0 : ℝ) ≤ a))
  linarith

/-! ### The choice of `m` (line 844) -/

/-- `m^d ≥ y` for `m = ⌈y^{1/d}⌉` (lines 844 and 847-848, with `y = K ρ r_n^{d-1}`). -/
theorem le_natCeil_rpow_pow (hd : 1 ≤ d) {y : ℝ} (hy : 0 ≤ y) : y ≤ (⌈y ^ (1 / (d : ℝ))⌉₊ : ℝ) ^ d := by
  calc y = (y ^ (1 / (d : ℝ))) ^ d := (rpow_one_div_natCast_pow hy (by omega)).symm
    _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg hy _) (Nat.le_ceil _) d

/-- `m ≥ r^{(d-1)/d}` for `m = ⌈(K ρ r^{d-1})^{1/d}⌉` with `K ≥ 1` and `ρ ≥ 1` (lines 851-852, "since `ρ ≥ 1`, we have
`m ≥ r_n^{(d-1)/d}`"). -/
theorem rpow_le_natCeil_m (hd : 1 ≤ d) {K r ρ : ℝ} (hK : 1 ≤ K) (hρ : 1 ≤ ρ) (hr : 0 ≤ r) :
    r ^ (((d : ℝ) - 1) / d) ≤ (⌈(K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊ : ℝ) := by
  have hpow : 0 ≤ r ^ (d - 1) := pow_nonneg hr _
  have h1 : r ^ (d - 1) ≤ K * ρ * r ^ (d - 1) := by
    have : 1 ≤ K * ρ := one_le_mul_of_one_le_of_one_le hK hρ
    nlinarith
  calc r ^ (((d : ℝ) - 1) / d) = (r ^ (d - 1)) ^ (1 / (d : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr, Nat.cast_sub hd, Nat.cast_one]
        ring_nf
    _ ≤ (K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ)) := Real.rpow_le_rpow hpow h1 (by positivity)
    _ ≤ _ := Nat.le_ceil _

/-- `m ≤ (K + 1) r` for `m = ⌈(K ρ r^{d-1})^{1/d}⌉` with `ρ ≤ r/2` and `r ≥ 1` (FILL, for "the second term decays
faster than every power of `n`", lines 852-853): `K ρ r^{d-1} ≤ K r^d ≤ (K r)^d`. -/
theorem natCeil_m_le (hd : 1 ≤ d) {K r ρ : ℝ} (hK : 1 ≤ K) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ r / 2) (hr : 1 ≤ r) :
    (⌈(K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊ : ℝ) ≤ (K + 1) * r := by
  have hr0 : 0 ≤ r := by linarith
  have hK0 : 0 ≤ K := by linarith
  have hy0 : 0 ≤ K * ρ * r ^ (d - 1) := by positivity
  have hyK : K * ρ * r ^ (d - 1) ≤ (K * r) ^ d := by
    have hrd : r ^ d = r * r ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    have h1 : K * ρ * r ^ (d - 1) ≤ K * r ^ d := by
      rw [hrd]
      have : ρ ≤ r := by linarith
      calc K * ρ * r ^ (d - 1) ≤ K * r * r ^ (d - 1) := by gcongr
        _ = K * (r * r ^ (d - 1)) := by ring
    have h2 : K * r ^ d ≤ K ^ d * r ^ d :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hK (by omega)) (by positivity)
    rw [mul_pow]
    linarith
  have hx : (K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ)) ≤ K * r := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hy0 _) (by positivity) (by omega : d ≠ 0),
      rpow_one_div_natCast_pow hy0 (by omega)]
    exact hyK
  have := Nat.ceil_lt_add_one (Real.rpow_nonneg hy0 (1 / (d : ℝ)))
  nlinarith

/-- `m ≤ ((K(K + 1))^{1/d} + 1) r^{1-2/(3d)} (log(e + r))^{2/(3d)}` (lines 858-864), for
`m = ⌈(K ρ r^{d-1})^{1/d}⌉` with `ρ ≤ (K + 1)(r ℓ(r) log(e + r))^{1/3}` and `r ≥ 1`: from `ℓ(r) ≤ log(e + r)`,
`(r ℓ(r) log(e + r))^{1/3} ≤ r^{1/3} (log(e + r))^{2/3}`, so `K ρ r^{d-1} ≤ K(K + 1) r^{d - 2/3} (log(e + r))^{2/3}`,
whose `d`th root is `(K(K + 1))^{1/d} r^{1-2/(3d)} (log(e + r))^{2/(3d)}`; the `+1` of the ceiling is at most
`r^{1-2/(3d)} (log(e + r))^{2/(3d)}`, which is at least `1`. -/
theorem natCeil_m_le_width (hd : 2 ≤ d) {K r ρ : ℝ} (hK : 1 ≤ K) (hr : 1 ≤ r) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ (K + 1) * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ)) :
    (⌈(K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊ : ℝ) ≤
      ((K * (K + 1)) ^ (1 / (d : ℝ)) + 1) *
        (r ^ (1 - 2 / (3 * (d : ℝ))) * Real.log (Real.exp 1 + r) ^ (2 / (3 * (d : ℝ)))) := by
  have hr0 : 0 < r := by linarith
  have hK0 : 0 < K := by linarith
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hL1 := one_le_log_exp_one_add hr0.le
  have hℓL := idlaLogFactor_le_log d hr0.le
  have hℓ1 := one_le_idlaLogFactor d hr0.le
  generalize Real.log (Real.exp 1 + r) = L at *
  generalize idlaLogFactor d r = ℓ at *
  have hL0 : 0 ≤ L := by linarith
  have hb0 : 0 ≤ r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by positivity
  have hb3 : (r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) ^ 3 = r * L ^ 2 := by
    rw [mul_pow, rpow_one_third_pow_three hr0.le, ← Real.rpow_mul_natCast hL0]
    norm_num
  have hx0 : 0 ≤ r * ℓ * L := by positivity
  have hab : (r * ℓ * L) ^ (1 / 3 : ℝ) ≤ r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hx0 _) hb0 (by norm_num : (3 : ℕ) ≠ 0),
      rpow_one_third_pow_three hx0, hb3]
    have : ℓ * L ≤ L * L := mul_le_mul_of_nonneg_right hℓL hL0
    nlinarith
  have hW1 : 1 ≤ r ^ (1 - 2 / (3 * (d : ℝ))) * L ^ (2 / (3 * (d : ℝ))) := by
    have he : 0 ≤ 1 - 2 / (3 * (d : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hr he) (Real.one_le_rpow hL1 (by positivity))
  have hWd : (r ^ (1 - 2 / (3 * (d : ℝ))) * L ^ (2 / (3 * (d : ℝ)))) ^ d =
      r ^ (d - 1) * (r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hr0.le, ← Real.rpow_mul_natCast hL0]
    have e1 : (1 - 2 / (3 * (d : ℝ))) * (d : ℝ) = ((d - 1 : ℕ) : ℝ) + 1 / 3 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      field_simp
      ring
    have e2 : 2 / (3 * (d : ℝ)) * (d : ℝ) = 2 / 3 := by
      field_simp
    rw [e1, e2, Real.rpow_add hr0, Real.rpow_natCast]
    ring
  generalize r ^ (1 - 2 / (3 * (d : ℝ))) * L ^ (2 / (3 * (d : ℝ))) = W at *
  have hy0 : 0 ≤ K * ρ * r ^ (d - 1) := by positivity
  have hA0 : 0 ≤ (K * (K + 1)) ^ (1 / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hyW : K * ρ * r ^ (d - 1) ≤ ((K * (K + 1)) ^ (1 / (d : ℝ)) * W) ^ d := by
    rw [mul_pow, rpow_one_div_natCast_pow (by positivity) (by omega), hWd]
    have hρb : ρ ≤ (K + 1) * (r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ)) :=
      le_trans hρ (mul_le_mul_of_nonneg_left hab (by linarith))
    calc K * ρ * r ^ (d - 1) = K * r ^ (d - 1) * ρ := by ring
      _ ≤ K * r ^ (d - 1) * ((K + 1) * (r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hρb (by positivity)
      _ = K * (K + 1) * (r ^ (d - 1) * (r ^ (1 / 3 : ℝ) * L ^ (2 / 3 : ℝ))) := by ring
  have hx : (K * ρ * r ^ (d - 1)) ^ (1 / (d : ℝ)) ≤ (K * (K + 1)) ^ (1 / (d : ℝ)) * W := by
    rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg hy0 _) (by positivity) (by omega : d ≠ 0),
      rpow_one_div_natCast_pow hy0 (by omega)]
    exact hyW
  have := Nat.ceil_lt_add_one (Real.rpow_nonneg hy0 (1 / (d : ℝ)))
  nlinarith

/-! ### The two terms of `t.idlaweak` (lines 848-853) -/

/-- The first term (lines 848-851): if `ρ³ ≥ K³ r ℓ(r) log(e + r)` (line 849), then
`exp(-c ρ³/(r ℓ(r))) ≤ (e + r)^{-cK³}`, and this is at most `n^{-2}`, `n = ω_d r^d`, once `c K ≥ 2d + ω_d²` ("once `K`
is large"; then `(e + r)^{cK³} ≥ e^{ω_d²} (e + r)^{2d} ≥ ω_d² r^{2d}`). -/
theorem idla_first_term_le {c K r n ρ : ℝ} (hc : 0 < c) (hK : 1 ≤ K)
    (hKc : 2 * d + unitBallVolume d ^ 2 ≤ c * K) (hr : 1 ≤ r) (hn : unitBallVolume d * r ^ d = n)
    (hρ : K ^ 3 * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ≤ ρ ^ 3) :
    Real.exp (-c * (ρ ^ 3 / (r * idlaLogFactor d r))) ≤ (Real.exp 1 + r) ^ (-(c * K ^ 3)) ∧
      (Real.exp 1 + r) ^ (-(c * K ^ 3)) ≤ 1 / n ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hω := GreenContinuum.unitBallVolume_pos d
  have hpos : 0 < Real.exp 1 + r := by positivity
  have hexpL : Real.exp (Real.log (Real.exp 1 + r)) = Real.exp 1 + r := Real.exp_log hpos
  have hL1 := one_le_log_exp_one_add hr0.le
  have hℓ1 := one_le_idlaLogFactor d hr0.le
  rw [Real.rpow_def_of_pos hpos]
  generalize Real.log (Real.exp 1 + r) = L at *
  generalize idlaLogFactor d r = ℓ at *
  have hrℓ : 0 < r * ℓ := by positivity
  constructor
  · apply Real.exp_le_exp.2
    have h1 : K ^ 3 * L ≤ ρ ^ 3 / (r * ℓ) := by
      rw [le_div_iff₀ hrℓ]
      calc K ^ 3 * L * (r * ℓ) = K ^ 3 * (r * ℓ * L) := by ring
        _ ≤ ρ ^ 3 := hρ
    have h2 := mul_le_mul_of_nonneg_left h1 hc.le
    linarith
  · have hn0 : 0 < n := by rw [← hn]; positivity
    have hK3 : K ≤ K ^ 3 := le_self_pow₀ hK (by norm_num)
    have hcK : 2 * d + unitBallVolume d ^ 2 ≤ c * K ^ 3 :=
      le_trans hKc (mul_le_mul_of_nonneg_left hK3 hc.le)
    have hω2 : unitBallVolume d ^ 2 ≤ Real.exp (unitBallVolume d ^ 2 * L) := by
      have h1 := Real.add_one_le_exp (unitBallVolume d ^ 2 * L)
      have h2 : unitBallVolume d ^ 2 ≤ unitBallVolume d ^ 2 * L := le_mul_of_one_le_right (by positivity) hL1
      linarith
    have hexp : n ^ 2 ≤ Real.exp (L * (c * K ^ 3)) := by
      calc n ^ 2 = unitBallVolume d ^ 2 * r ^ (2 * d) := by rw [← hn]; ring
        _ ≤ Real.exp (unitBallVolume d ^ 2 * L) * (Real.exp 1 + r) ^ (2 * d) :=
            mul_le_mul hω2 (pow_le_pow_left₀ hr0.le (by linarith [Real.exp_pos 1]) _) (by positivity)
              (Real.exp_pos _).le
        _ = Real.exp (unitBallVolume d ^ 2 * L) * Real.exp (((2 * d : ℕ) : ℝ) * L) := by
            rw [Real.exp_nat_mul, hexpL]
        _ = Real.exp (L * (2 * d + unitBallVolume d ^ 2)) := by
            rw [← Real.exp_add]
            push_cast
            ring_nf
        _ ≤ Real.exp (L * (c * K ^ 3)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcK (by linarith))
    rw [show L * -(c * K ^ 3) = -(L * (c * K ^ 3)) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) hexp

/-- The second term (lines 851-853; the decay "faster than every power of `n`" is a FILL, used for the power `2`):
there is `R ≥ 1` such that for `r ≥ R`, `n = ω_d r^d` and every `m` with `r^{(d-1)/d} ≤ m ≤ (K + 1) r`,
`C (r + m)^{d-1} e^{-cm} ≤ n^{-2}`. With `s = √r ≤ r^{(d-1)/d} ≤ m` the term is at most
`C (K + 2)^{d-1} s^{2(d-1)} e^{-cs}`, and `s^{2(d-1)+4d} e^{-cs} → 0`. -/
theorem idla_second_term_le (hd : 2 ≤ d) {c C K : ℝ} (hc : 0 < c) (hC : 0 < C) (hK : 1 ≤ K) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ r : ℝ, R ≤ r → ∀ m n : ℝ, r ^ (((d : ℝ) - 1) / d) ≤ m → m ≤ (K + 1) * r →
      unitBallVolume d * r ^ d = n → C * (r + m) ^ (d - 1) * Real.exp (-c * m) ≤ 1 / n ^ 2 := by
  have hω := GreenContinuum.unitBallVolume_pos d
  have hM0 : 0 < C * (K + 2) ^ (d - 1) * unitBallVolume d ^ 2 :=
    mul_pos (mul_pos hC (pow_pos (by linarith) _)) (pow_pos hω 2)
  have hT : Tendsto (fun s : ℝ => s ^ (2 * (d - 1) + 4 * d) * Real.exp (-c * s)) atTop (𝓝 0) := by
    have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((2 * (d - 1) + 4 * d : ℕ) : ℝ) c hc
    simp only [Real.rpow_natCast] at h
    exact h
  obtain ⟨S, hS⟩ := eventually_atTop.1 (hT.eventually (eventually_lt_nhds (inv_pos.2 hM0)))
  refine ⟨max 1 (S ^ 2), le_max_left _ _, fun r hr m n hm hmK hn => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr0 : 0 ≤ r := by linarith
  have hs0 : 0 ≤ √r := Real.sqrt_nonneg r
  have hsr : √r ^ 2 = r := Real.sq_sqrt hr0
  have hSs : S ≤ √r :=
    calc S ≤ |S| := le_abs_self S
      _ = √(S ^ 2) := (Real.sqrt_sq_eq_abs S).symm
      _ ≤ √r := Real.sqrt_le_sqrt (le_trans (le_max_right _ _) hr)
  have hsm : √r ≤ m := by
    calc √r = r ^ (1 / (2 : ℝ)) := Real.sqrt_eq_rpow r
      _ ≤ r ^ (((d : ℝ) - 1) / d) := by
          apply Real.rpow_le_rpow_of_exponent_le hr1
          have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]
          linarith
      _ ≤ m := hm
  have hkey := hS (√r) hSs
  have hn0 : 0 < n := by rw [← hn]; positivity
  rw [le_div_iff₀ (by positivity), ← hn]
  generalize √r = s at hs0 hsr hsm hkey
  subst hsr
  have h1 : (s ^ 2 + m) ^ (d - 1) ≤ ((K + 2) * s ^ 2) ^ (d - 1) :=
    pow_le_pow_left₀ (by nlinarith) (by nlinarith) _
  have h2 : Real.exp (-c * m) ≤ Real.exp (-c * s) := Real.exp_le_exp.2 (by nlinarith)
  have h3 : (s ^ 2 + m) ^ (d - 1) * Real.exp (-c * m) ≤ ((K + 2) * s ^ 2) ^ (d - 1) * Real.exp (-c * s) :=
    mul_le_mul h1 h2 (Real.exp_pos _).le (pow_nonneg (by nlinarith) _)
  calc C * (s ^ 2 + m) ^ (d - 1) * Real.exp (-c * m) * (unitBallVolume d * (s ^ 2) ^ d) ^ 2
      = (C * (unitBallVolume d * (s ^ 2) ^ d) ^ 2) * ((s ^ 2 + m) ^ (d - 1) * Real.exp (-c * m)) := by ring
    _ ≤ (C * (unitBallVolume d * (s ^ 2) ^ d) ^ 2) * (((K + 2) * s ^ 2) ^ (d - 1) * Real.exp (-c * s)) :=
        mul_le_mul_of_nonneg_left h3 (mul_nonneg hC.le (sq_nonneg _))
    _ = (C * (K + 2) ^ (d - 1) * unitBallVolume d ^ 2) * (s ^ (2 * (d - 1) + 4 * d) * Real.exp (-c * s)) := by
        rw [mul_pow (K + 2) (s ^ 2) (d - 1), ← pow_mul s 2 (d - 1)]
        ring
    _ ≤ (C * (K + 2) ^ (d - 1) * unitBallVolume d ^ 2) * (C * (K + 2) ^ (d - 1) * unitBallVolume d ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hkey.le hM0.le
    _ = 1 := mul_inv_cancel₀ hM0.ne'

/-- FILL (lines 847-848, "for large `n` these choices satisfy its hypotheses"): for `r ≥ 4` and `r ≥ 512 K³`, the choices
`ρ = ⌈K (r ℓ(r) log(e + r))^{1/3}⌉` and `m = ⌈(K ρ r^{d-1})^{1/d}⌉` of lines 841-846 have `ρ ≥ 1`, `m ≥ 1` (ceilings of
positive numbers) and `ρ ≤ r/2` (`natCeil_rho_le_half`). -/
theorem idla_choice_facts {K r : ℝ} (hK1 : 1 ≤ K) (hr4 : 4 ≤ r) (hrK : 512 * K ^ 3 ≤ r) {ρ m : ℕ}
    (hρdef : ρ = ⌈K * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ)⌉₊)
    (hmdef : m = ⌈(K * (ρ : ℝ) * r ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊) :
    1 ≤ ρ ∧ 1 ≤ m ∧ (ρ : ℝ) ≤ r / 2 := by
  have hK0 : 0 < K := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hρ1 : 1 ≤ ρ := by
    rw [hρdef]
    exact Nat.one_le_ceil_iff.2 (mul_pos hK0 (Real.rpow_pos_of_pos
      (lt_of_lt_of_le one_pos (one_le_idla_width_base hr1)) _))
  refine ⟨hρ1, ?_, ?_⟩
  · rw [hmdef]
    have hρ1' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
    exact Nat.one_le_ceil_iff.2 (Real.rpow_pos_of_pos (by positivity) _)
  · rw [hρdef]
    exact natCeil_rho_le_half hK1 hr4 hrK

/-- Borel-Cantelli (lines 853-856, FILL: the summability of `2 n^{-2}` and the conversion to Mathlib's
`ae_eventually_notMem`): if `P(E_n) ≤ 2 n^{-2}` for `n ≥ n_0`, then almost surely `E_n` fails for all large `n`. -/
theorem ae_eventually_notMem_of_le_two_div_sq {E : ℕ → Set (ℕ → ℕ → ℝ)} {n0 : ℕ}
    (hbound : ∀ n : ℕ, n0 ≤ n → (walksLaw (E n)).toReal ≤ 2 * (1 / (n : ℝ) ^ 2)) :
    ∀ᵐ ω ∂walksLaw, ∀ᶠ n in atTop, ω ∉ E n := by
  have hsum : Summable fun n => (walksLaw (E n)).toReal := by
    refine Summable.of_norm_bounded_eventually_nat ((Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2) ?_
    filter_upwards [eventually_ge_atTop n0] with n hn
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact hbound n hn
  have htsum : ∑' n, walksLaw (E n) ≠ ∞ := by
    have h : ∀ n, walksLaw (E n) = ENNReal.ofReal (walksLaw (E n)).toReal :=
      fun n => (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
    rw [tsum_congr h, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) hsum]
    exact ENNReal.ofReal_ne_top
  exact ae_eventually_notMem htsum

/-- The widths (lines 858-865): if `𝔹_{r-ρ} ⊂ A ⊂ 𝔹_{r+m}` with `ρ` and `m` the choices of lines 841-846, then, since
`ρ ≤ (K + 1)(r ℓ(r) log(e + r))^{1/3}` (`natCeil_rho_le_width`) and
`m ≤ ((K(K + 1))^{1/d} + 1) r^{1-2/(3d)} (log(e + r))^{2/(3d)}` (`natCeil_m_le_width`), the inclusions of the statement
hold with `C = (K(K + 1))^{1/d} + K + 1`. -/
theorem idla_widths (hd : 2 ≤ d) {K r : ℝ} (hK1 : 1 ≤ K) (hr1 : 1 ≤ r) {ρ m : ℕ}
    (hρdef : ρ = ⌈K * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ)⌉₊)
    (hmdef : m = ⌈(K * (ρ : ℝ) * r ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊) {A : Finset (Fin d → ℤ)}
    (hin : zdBall d (r - (ρ : ℕ)) ⊆ ↑A) (hout : ↑A ⊆ zdBall d (r + (m : ℕ))) :
    (∀ x : Fin d → ℤ, x ∉ A →
      r - ((K * (K + 1)) ^ (1 / (d : ℝ)) + K + 1) * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) ≤
        zdNorm x) ∧
    (∀ x ∈ A, zdNorm x < r + ((K * (K + 1)) ^ (1 / (d : ℝ)) + K + 1) * r ^ (1 - 2 / (3 * (d : ℝ))) *
      Real.log (Real.exp 1 + r) ^ (2 / (3 * (d : ℝ)))) := by
  have hK0 : 0 < K := by linarith
  have hA0 : 0 ≤ (K * (K + 1)) ^ (1 / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
  have hρw := natCeil_rho_le_width (d := d) hK0.le hr1
  rw [← hρdef] at hρw
  constructor
  · intro x hx
    have hxB : x ∉ zdBall d (r - (ρ : ℕ)) := fun h => hx (Finset.mem_coe.1 (hin h))
    have h1 : r - (ρ : ℕ) ≤ zdNorm x := not_lt.1 hxB
    have ha0 : 0 ≤ (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by
          linarith [one_le_idla_width_base (d := d) hr1]) _
    nlinarith
  · intro x hx
    have h1 : zdNorm x < r + (m : ℕ) := hout (Finset.mem_coe.2 hx)
    have hmw := natCeil_m_le_width hd hK1 hr1 (Nat.cast_nonneg ρ) hρw
    rw [← hmdef] at hmw
    have hW0 : 0 ≤ r ^ (1 - 2 / (3 * (d : ℝ))) * Real.log (Real.exp 1 + r) ^ (2 / (3 * (d : ℝ))) := by
      have hL1 := one_le_log_exp_one_add (le_trans zero_le_one hr1)
      exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg (by linarith) _)
    nlinarith

/-! ### The corollary (lines 822-866) -/

/-- `c.idla-hausdorff` (lines 822-836; proof lines 838-866). Let `d ≥ 2`, `A_n` the IDLA cluster of `n` particles
started at `0` (`idlaCluster d (fun _ => 0) ω n` under `walksLaw`) and `r_n = (n/ω_d)^{1/d}`. There is a constant `C`
such that, almost surely, for all large `n`, every `x ∉ A_n` has `|x| ≥ r_n - C (r_n ℓ(r_n) log(e + r_n))^{1/3}` and
every `x ∈ A_n` has `|x| < r_n + C r_n^{1-2/(3d)} (log(e + r_n))^{2/(3d)}`.

The hypothesis `hweak` is the body of `Book.Statement.t_idlaweak` (lines 722-745), verbatim; its constants are `c` and
`Cw`. The proof (lines 839-865): `K = max(1, Cw, (2d + ω_d²)/c)`; for `n` with `r_n` large, `ρ` and `m` of lines
842-844 satisfy the hypotheses of `t.idlaweak` (lines 847-848, `idla_choice_facts`) and its two terms are each at most `n^{-2}` (lines
848-853, `idla_first_term_le`, `idla_second_term_le`); Borel-Cantelli (`ae_eventually_notMem_of_le_two_div_sq`, line 853) gives
`𝔹_{r_n-ρ} ⊂ A_n ⊂ 𝔹_{r_n+m}` for all large `n` almost surely (lines 853-856); the widths compare as on lines 858-865
(`idla_widths`, with `natCeil_rho_le_width`, `natCeil_m_le_width`) with `C = (K(K + 1))^{1/d} + K + 1`. -/
theorem idla_hausdorff
    (hweak : ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n →
        ∀ ρ m : ℕ, 1 ≤ ρ → 1 ≤ m →
          C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3 → (ρ : ℝ) ≤ r / 2 →
          C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d →
            (walksLaw {ω | ¬ (zdBall d (r - ρ) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
                ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m))}).toReal ≤
              Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) + C * (r + m) ^ (d - 1) * Real.exp (-c * m)) :
    ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ᵐ ω ∂walksLaw, ∃ N : ℕ, ∀ n ≥ N,
      ∀ r : ℝ, r = pointSourceRadius d n →
        (∀ x : Fin d → ℤ, x ∉ idlaCluster d (fun _ => 0) ω n →
          r - C * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) ≤ zdNorm x) ∧
        (∀ x ∈ idlaCluster d (fun _ => 0) ω n,
          zdNorm x < r + C * r ^ (1 - 2 / (3 * (d : ℝ))) * Real.log (Real.exp 1 + r) ^ (2 / (3 * (d : ℝ)))) := by
  intro d hd
  obtain ⟨c, Cw, hc, hCw, H⟩ := hweak d hd
  have hω := GreenContinuum.unitBallVolume_pos d
  -- the constant `K` (lines 839, 847, 851)
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max (max 1 Cw) ((2 * d + unitBallVolume d ^ 2) / c) := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := hKdef ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  have hKC : Cw ≤ K := hKdef ▸ le_trans (le_max_right _ _) (le_max_left _ _)
  have hKc : 2 * d + unitBallVolume d ^ 2 ≤ c * K := by
    have h := hKdef ▸ le_max_right (max 1 Cw) ((2 * d + unitBallVolume d ^ 2) / c)
    rw [div_le_iff₀ hc] at h
    linarith
  have hK0 : 0 < K := by linarith
  -- "for large `n`": a threshold on the radius
  obtain ⟨R1, hR11, hR1⟩ := idla_second_term_le hd hc hCw hK1
  obtain ⟨n0, hn01, hn0⟩ := exists_nat_le_idla_radius (d := d) (by omega) (max (max 4 (512 * K ^ 3)) R1)
  have hmono : ∀ n : ℕ, n0 ≤ n → max (max 4 (512 * K ^ 3)) R1 ≤ pointSourceRadius d n := by
    intro n hn
    refine le_trans hn0 ?_
    unfold pointSourceRadius
    exact Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) hω.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hn) hω.le) (by positivity)
  -- the choices of `ρ` and `m` (lines 841-846)
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ → ℕ, ∀ n : ℕ,
      ρ n = ⌈K * (pointSourceRadius d n * idlaLogFactor d (pointSourceRadius d n) *
        Real.log (Real.exp 1 + pointSourceRadius d n)) ^ (1 / 3 : ℝ)⌉₊ := ⟨_, fun _ => rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ → ℕ, ∀ n : ℕ,
      m n = ⌈(K * (ρ n : ℝ) * pointSourceRadius d n ^ (d - 1)) ^ (1 / (d : ℝ))⌉₊ := ⟨_, fun _ => rfl⟩
  -- the events `(𝔹_{r-ρ} ⊂ A_n ⊂ 𝔹_{r+m})^c`
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Set (ℕ → ℕ → ℝ), ∀ n : ℕ, E n =
      {ω | ¬ (zdBall d (pointSourceRadius d n - (ρ n : ℕ)) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
        ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (pointSourceRadius d n + (m n : ℕ)))} := ⟨_, fun _ => rfl⟩
  -- facts on `r`, `ρ`, `m` for `n ≥ n0`
  have hfacts : ∀ n : ℕ, n0 ≤ n →
      1 ≤ pointSourceRadius d n ∧ 1 ≤ ρ n ∧ 1 ≤ m n ∧ (ρ n : ℝ) ≤ pointSourceRadius d n / 2 := by
    intro n hn
    have hR := hmono n hn
    have hr4 : 4 ≤ pointSourceRadius d n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
    exact ⟨by linarith, idla_choice_facts hK1 hr4 (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR)
      (hρdef n) (hmdef n)⟩
  -- each probability is at most `2 n^{-2}` for `n ≥ n0` (lines 847-853)
  have hbound : ∀ n : ℕ, n0 ≤ n → (walksLaw (E n)).toReal ≤ 2 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    obtain ⟨hr1, hρ1, hm1, hρr⟩ := hfacts n hn
    have hR := hmono n hn
    have hn' : unitBallVolume d * pointSourceRadius d n ^ d = n :=
      unitBallVolume_mul_pointSourceRadius_pow (by omega) (Nat.cast_nonneg _)
    have hρ3 : K ^ 3 * (pointSourceRadius d n * idlaLogFactor d (pointSourceRadius d n) *
        Real.log (Real.exp 1 + pointSourceRadius d n)) ≤ (ρ n : ℝ) ^ 3 := by
      rw [hρdef]
      exact cube_le_natCeil_cube hK0.le (by linarith [one_le_idla_width_base (d := d) hr1])
    have hρ1' : (1 : ℝ) ≤ ρ n := by exact_mod_cast hρ1
    have hcond1 : Cw * pointSourceRadius d n * idlaLogFactor d (pointSourceRadius d n) *
        Real.log (Real.exp 1 + pointSourceRadius d n) ≤ (ρ n : ℝ) ^ 3 := by
      have hK3 : Cw ≤ K ^ 3 := le_trans hKC (le_self_pow₀ hK1 (by norm_num))
      have hx := one_le_idla_width_base (d := d) hr1
      nlinarith
    have hmd : K * (ρ n : ℝ) * pointSourceRadius d n ^ (d - 1) ≤ (m n : ℝ) ^ d := by
      rw [hmdef]
      exact le_natCeil_rpow_pow (by omega) (by positivity)
    have hcond2 : Cw * (ρ n : ℝ) * pointSourceRadius d n ^ (d - 1) ≤ (m n : ℝ) ^ d := by
      have : 0 ≤ (ρ n : ℝ) * pointSourceRadius d n ^ (d - 1) := by positivity
      nlinarith
    have hH := H n (le_trans hn01 hn) _ rfl (ρ n) (m n) hρ1 hm1 hcond1 hρr hcond2
    have hT1 := idla_first_term_le hc hK1 hKc hr1 hn' hρ3
    have hT2 := hR1 (pointSourceRadius d n) (le_trans (le_max_right _ _) hR) (m n) n
      (by rw [hmdef]; exact rpow_le_natCeil_m (by omega) hK1 hρ1' (by linarith))
      (by rw [hmdef]; exact natCeil_m_le (by omega) hK1 (by positivity) hρr hr1) hn'
    rw [hE n]
    calc _ ≤ _ := hH
      _ ≤ 1 / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := add_le_add (hT1.1.trans hT1.2) hT2
      _ = 2 * (1 / (n : ℝ) ^ 2) := by ring
  -- Borel-Cantelli (line 853) and the widths (lines 856-865)
  refine ⟨(K * (K + 1)) ^ (1 / (d : ℝ)) + K + 1, ?_⟩
  filter_upwards [ae_eventually_notMem_of_le_two_div_sq hbound] with ω hω'
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hω'
  refine ⟨max N1 n0, fun n hn r hr => ?_⟩
  have hnE := hN1 n (le_of_max_le_left hn)
  obtain ⟨hr1, -, -, -⟩ := hfacts n (le_of_max_le_right hn)
  rw [hE n, Set.mem_setOf_eq, not_not] at hnE
  subst hr
  exact idla_widths hd hK1 hr1 (hρdef n) (hmdef n) hnE.1 hnE.2

end LaplacianGrowth.IDLA
