import LaplacianGrowth.Potential.KilledGreenConvergence
import LaplacianGrowth.Potential.BallGreenContinuous

/-!
# The discrete Harnack inequality: the comparison of killed Green functions near the inner sphere

`l.discrete-harnack` (`chapter-discrete-potential-theory.tex`, pin `65beea4`, lemma lines 1523-1536, proof lines 1538-1626).
This file proves `eq:harnack-bulk-green-comparison` (lines 1572-1595): with `A = 𝔹^∙(0, 7R/8)`, `B = 𝔹^∙(0, 15R/16)` and
`U = 𝔹(0, 15/16)` (lines 1539-1547), for all sufficiently large `R`, every `x, y ∈ 𝔹^∙(0, R/2)` and every `q` with
`27/32 ≤ |q|/R < 7/8` (the bound of lines 1566-1571 for `q ∈ A` with a neighbour outside `A`),
`𝒢_B(x, q) ≤ 4^d 𝒢_B(y, q)`.

* `isCompact_halfBall_prod_shell`, `halfBall_prod_shell_subset`, `halfBall_prod_shell_ne`: the set
  `𝔹̄(0, 1/2) × {v ∈ ℝ^d : 27/32 ≤ |v| ≤ 7/8}` is compact, lies in `U × U` and avoids the diagonal (lines 1583-1588).
* `exists_pos_min_ballGreen`: by `l.continuous-killed-green`(a) (`BallGreenContinuous.ballGreen_pos`,
  `BallGreenContinuous.continuousOn_ballGreen`), the kernel `𝒢_U` has a positive minimum `m` on this set (lines 1581-1588).
* `bulk_comparison_arith`: the inequality behind "since `(43/11)^d < 4^d`" (lines 1588-1590).
* `bulk_green_comparison`: `eq:harnack-bulk-green-comparison` (lines 1588-1595), from `l.continuous-killed-green`(b) with `s = 1/2`,
  `t = 27/32` (lines 1572-1580, the hypothesis `hH`), the positive minimum, and the uniform convergence of
  `l.killed-green-convergence` (`KilledGreenConvergence.killed_green_convergence`) with `r = 15/16`, the compact set above, and the pole
  `q` as the second argument.

The continuous kernel `𝒢_U(ξ, p) = 𝒢(ξ - p) - h_p(ξ)` of the book is `BallGreenContinuous.ballGreen d (15/16) ξ p`, with
`h_p = ImageGreen.imageGreen d (15/16) p`; this family is the one given to `l.killed-green-convergence` (lines 1546-1547, "so that `𝒢_U`
is the kernel of Lemma `l.killed-green-convergence` with `r = 15/16`"), whose kernel is then `ballGreen` by definition.
The hypothesis `hH` of `bulk_green_comparison` is `l.continuous-killed-green`(b) for this family
(`BallGreenContinuous.continuous_killed_green_right` with `h := ImageGreen.imageGreen d r`).

FILLs (the book states these without proof; marked in the docstrings):
* the compactness of the set, its inclusion in `U × U`, and that it avoids the diagonal (lines 1583-1588);
* the nonemptiness of the set (for the minimum to exist; `d ≥ 1`);
* the scaling bookkeeping `|x/R| ≤ 1/2`, `27/32 ≤ |q/R| ≤ 7/8` and `x, y, q ∈ B` for `x, y ∈ 𝔹^∙(0, R/2)`, `27R/32 ≤ |q| < 7R/8`;
* the explicit inequality and the explicit threshold for "for all sufficiently large `R`" (lines 1589-1590):
  `R₁ = max 32 (max R₀' (|C| (4^d + 1) / ((4^d - (43/11)^d) m)))`, with `C`, `R₀'` the constants of `l.killed-green-convergence`
  and `m` the positive minimum; `R₁ ≥ 32` is the condition `R ≥ 32` of line 1539.
-/

open Set Metric

namespace LaplacianGrowth.DiscreteHarnack

open BallGreenContinuous

variable {d : ℕ}

/-! ### The compact set `𝔹̄(0, 1/2) × {27/32 ≤ |v| ≤ 7/8}` (lines 1581-1588) -/

/-- The set `𝔹̄(0, 1/2) × {v ∈ ℝ^d : 27/32 ≤ |v| ≤ 7/8}` of lines 1584-1585 is compact (FILL, "the compact set", line 1582):
a product of a closed ball and a closed subset of the closed ball `𝔹̄(0, 7/8)`. -/
theorem isCompact_halfBall_prod_shell :
    IsCompact (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | 27 / 32 ≤ ‖v‖ ∧ ‖v‖ ≤ 7 / 8}) := by
  refine (isCompact_closedBall _ _).prod ?_
  have h1 : IsClosed {v : EucSpace d | (27 / 32 : ℝ) ≤ ‖v‖} := isClosed_le continuous_const continuous_norm
  have h2 : IsClosed {v : EucSpace d | ‖v‖ ≤ (7 / 8 : ℝ)} := isClosed_le continuous_norm continuous_const
  exact (isCompact_closedBall (0 : EucSpace d) (7 / 8)).of_isClosed_subset (h1.inter h2) fun v hv =>
    mem_closedBall_zero_iff.2 hv.2

/-- The set of lines 1584-1585 lies in `U × U`, `U = 𝔹(0, 15/16)` (line 1585, FILL): `1/2 < 15/16` and `7/8 < 15/16`. -/
theorem halfBall_prod_shell_subset :
    closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | 27 / 32 ≤ ‖v‖ ∧ ‖v‖ ≤ 7 / 8} ⊆
      ball (0 : EucSpace d) (15 / 16) ×ˢ ball (0 : EucSpace d) (15 / 16) := by
  rintro ⟨ξ, v⟩ ⟨hξ, hv⟩
  have h1 : ‖ξ‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hξ
  have h2 : ‖v‖ ≤ 7 / 8 := hv.2
  exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩

/-- The set of lines 1584-1585 avoids the diagonal (line 1588, "which avoids the diagonal"; FILL): `|ξ| ≤ 1/2 < 27/32 ≤ |v|`. -/
theorem halfBall_prod_shell_ne :
    ∀ p ∈ closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | 27 / 32 ≤ ‖v‖ ∧ ‖v‖ ≤ 7 / 8}, p.1 ≠ p.2 := by
  rintro ⟨ξ, v⟩ ⟨hξ, hv⟩ hξv
  have h1 : ‖ξ‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hξ
  have h2 : 27 / 32 ≤ ‖v‖ := hv.1
  have h3 : ξ = v := hξv
  rw [h3] at h1
  linarith

/-- The positive minimum of `𝒢_U` (lines 1581-1588): "By Lemma `l.continuous-killed-green`(a), the kernel `𝒢_U` has a positive
minimum on the compact set `𝔹̄(0, 1/2) × {v ∈ ℝ^d : 27/32 ≤ |v| ≤ 7/8} ⊂ U × U`, which avoids the diagonal."
`𝒢_U = ballGreen d (15/16)` is continuous on `{(ξ, p) ∈ U × U : ξ ≠ p}` (`continuousOn_ballGreen`), so it attains its minimum on
the compact set (`IsCompact.exists_isMinOn`; the set is nonempty, FILL: it contains `(0, (27/32) 𝐞₁)`), and the minimum is
positive (`ballGreen_pos`). -/
theorem exists_pos_min_ballGreen (hd : 2 ≤ d) :
    ∃ m : ℝ, 0 < m ∧ ∀ ξ ∈ closedBall (0 : EucSpace d) (1 / 2), ∀ v : EucSpace d, 27 / 32 ≤ ‖v‖ → ‖v‖ ≤ 7 / 8 →
      m ≤ ballGreen d (15 / 16) ξ v := by
  have hne : (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | 27 / 32 ≤ ‖v‖ ∧ ‖v‖ ≤ 7 / 8}).Nonempty := by
    have hn : ‖(27 / 32 : ℝ) • eucBasis d ⟨0, by omega⟩‖ = 27 / 32 := by
      rw [norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    refine ⟨(0, (27 / 32 : ℝ) • eucBasis d ⟨0, by omega⟩), mem_closedBall_self (by norm_num), ?_, ?_⟩
    · exact hn.ge
    · change ‖(27 / 32 : ℝ) • eucBasis d ⟨0, by omega⟩‖ ≤ 7 / 8
      rw [hn]
      norm_num
  have hcont : ContinuousOn (fun q : EucSpace d × EucSpace d => ballGreen d (15 / 16) q.1 q.2)
      (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | 27 / 32 ≤ ‖v‖ ∧ ‖v‖ ≤ 7 / 8}) :=
    (continuousOn_ballGreen (by norm_num)).mono fun q hq =>
      ⟨(halfBall_prod_shell_subset hq).1, (halfBall_prod_shell_subset hq).2, halfBall_prod_shell_ne q hq⟩
  obtain ⟨p₀, hp₀, hmin⟩ := isCompact_halfBall_prod_shell.exists_isMinOn hne hcont
  have hp₀B := halfBall_prod_shell_subset hp₀
  refine ⟨ballGreen d (15 / 16) p₀.1 p₀.2,
    ballGreen_pos hd (by norm_num) (mem_ball_zero_iff.1 hp₀B.2) hp₀B.1 (halfBall_prod_shell_ne p₀ hp₀),
    fun ξ hξ v hv1 hv2 => isMinOn_iff.1 hmin (ξ, v) ⟨hξ, hv1, hv2⟩⟩

/-! ### The comparison (lines 1588-1595) -/

/-- The inequality behind "Since `(43/11)^d < 4^d`, it follows from the uniform convergence ..." (lines 1588-1590; FILL, the book
gives no computation). With `κ = (43/11)^d < L = 4^d`, `G_u = R^{d-2} 𝒢_B(u, q)` and `g_u = 𝒢_U(u/R, q/R)` for `u ∈ {x, y}`:
if `|G_x - g_x| ≤ e`, `|G_y - g_y| ≤ e` (uniform convergence), `g_x ≤ κ g_y` (part (b)), `m ≤ g_y` (the positive minimum) and
`(L + 1) e ≤ (L - κ) m` (`R` large), then `G_x ≤ L G_y`, since
`L G_y - G_x ≥ L (g_y - e) - (g_x + e) ≥ (L - κ) g_y - (L + 1) e ≥ (L - κ) m - (L + 1) e ≥ 0`. -/
theorem bulk_comparison_arith {κ L m e Gx Gy gx gy : ℝ} (hκL : κ < L) (hL : 0 ≤ L) (hx : |Gx - gx| ≤ e)
    (hy : |Gy - gy| ≤ e) (hg : gx ≤ κ * gy) (hm : m ≤ gy) (he : (L + 1) * e ≤ (L - κ) * m) : Gx ≤ L * Gy := by
  have hx' := (abs_le.1 hx).2
  have hy' := (abs_le.1 hy).1
  have a1 : L * (gy - e) ≤ L * Gy := mul_le_mul_of_nonneg_left (by linarith) hL
  have a2 : (L - κ) * m ≤ (L - κ) * gy := mul_le_mul_of_nonneg_left hm (sub_nonneg.2 hκL.le)
  nlinarith

/-- `eq:harnack-bulk-green-comparison` (lines 1572-1595): there is `R₁ ≥ 32` such that for every `R ≥ R₁`, all
`x, y ∈ 𝔹^∙(0, R/2)` and every `q` with `27R/32 ≤ |q| < 7R/8`, `𝒢_B(x, q) ≤ 4^d 𝒢_B(y, q)`, `B = 𝔹^∙(0, 15R/16)`.
The hypothesis `hH` is `l.continuous-killed-green`(b) for `𝒢_U = ballGreen d r` (`continuous_killed_green_right` with
`h := ImageGreen.imageGreen d r`).

The proof, following the book:
* lines 1572-1580: (b) with `s = 1/2`, `t = 27/32`, `r = 15/16`: `𝒢_U(ξ, p) ≤ (43/11)^d 𝒢_U(η, p)` for `27/32 ≤ |p| ≤ 7/8` and
  `|ξ|, |η| ≤ 1/2`, with `(27/32 + 1/2)/(27/32 - 1/2) = 43/11`;
* lines 1581-1588: the positive minimum `m` of `𝒢_U` on `𝔹̄(0, 1/2) × {27/32 ≤ |v| ≤ 7/8}` (`exists_pos_min_ballGreen`);
* lines 1588-1590: the uniform convergence of `l.killed-green-convergence` (`KilledGreenConvergence.killed_green_convergence` with
  `r = 15/16`, the same compact set, the family `h := ImageGreen.imageGreen d (15/16)` (lines 1546-1547), the pole `q` as the second
  argument) gives `C`, `R₀'` with `|R^{d-2} 𝒢_B(u, q) - 𝒢_U(u/R, q/R)| ≤ C/R` for `u ∈ {x, y}`;
* "for all sufficiently large `R`" (lines 1589-1590; FILL): `R₁ = max 32 (max R₀' (|C| (4^d + 1) / ((4^d - (43/11)^d) m)))`, for which
  `(4^d + 1) C/R ≤ (4^d - (43/11)^d) m`, and `bulk_comparison_arith` gives `R^{d-2} 𝒢_B(x, q) ≤ 4^d R^{d-2} 𝒢_B(y, q)`; divide by
  `R^{d-2} > 0`. The scaling bookkeeping `|x/R| ≤ 1/2`, `27/32 ≤ |q/R| ≤ 7/8`, `x, y, q ∈ B` is a FILL. -/
theorem bulk_green_comparison (hd : 2 ≤ d)
    (hH : ∀ {s t r : ℝ}, 0 < s → s < t → t < r → ∀ {p : EucSpace d}, p ∈ ball (0 : EucSpace d) r → t ≤ ‖p‖ →
      ∀ {ξ η : EucSpace d}, ξ ∈ closedBall (0 : EucSpace d) s → η ∈ closedBall (0 : EucSpace d) s →
        BallGreenContinuous.ballGreen d r ξ p ≤ ((t + s) / (t - s)) ^ d * BallGreenContinuous.ballGreen d r η p) :
    ∃ R₁ : ℝ, 32 ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2),
      ∀ q : Fin d → ℤ, 27 / 32 * R ≤ zdNorm q → zdNorm q < 7 / 8 * R →
        (zdKilledGreen d (zdBall d (15 / 16 * R)) x q).toReal ≤
          4 ^ d * (zdKilledGreen d (zdBall d (15 / 16 * R)) y q).toReal := by
  -- (b) with `s = 1/2`, `t = 27/32` (lines 1572-1580)
  have hb : ∀ {p : EucSpace d}, p ∈ ball (0 : EucSpace d) (15 / 16) → 27 / 32 ≤ ‖p‖ →
      ∀ {ξ η : EucSpace d}, ξ ∈ closedBall (0 : EucSpace d) (1 / 2) → η ∈ closedBall (0 : EucSpace d) (1 / 2) →
        ballGreen d (15 / 16) ξ p ≤ (43 / 11) ^ d * ballGreen d (15 / 16) η p := by
    intro p hp htp ξ η hξ hη
    have h := hH (s := 1 / 2) (t := 27 / 32) (r := 15 / 16) (by norm_num) (by norm_num) (by norm_num) hp htp hξ hη
    have e : ((27 / 32 : ℝ) + 1 / 2) / (27 / 32 - 1 / 2) = 43 / 11 := by norm_num
    rwa [e] at h
  -- the positive minimum (lines 1581-1588)
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_ballGreen hd
  -- the uniform convergence (lines 1588-1590), for the family `h_p = imageGreen d (15/16) p` (lines 1546-1547)
  obtain ⟨C, R₀', hconv⟩ := KilledGreenConvergence.killed_green_convergence d hd (15 / 16) (by norm_num) _
    isCompact_halfBall_prod_shell halfBall_prod_shell_subset halfBall_prod_shell_ne
  have hfam : ∀ y ∈ ball (0 : EucSpace d) (15 / 16),
      ContinuousOn (ImageGreen.imageGreen d (15 / 16) y) (closedBall 0 (15 / 16)) ∧
        IsHarmonicR d (ball 0 (15 / 16)) (ImageGreen.imageGreen d (15 / 16) y) ∧
          ∀ x ∈ sphere (0 : EucSpace d) (15 / 16), ImageGreen.imageGreen d (15 / 16) y x = contGreen d (x - y) :=
    fun y hy => ⟨ImageGreen.imageGreen_continuousOn_closedBall (by norm_num) (mem_ball_zero_iff.1 hy),
      ImageGreen.imageGreen_isHarmonicR_ball (by norm_num) (mem_ball_zero_iff.1 hy),
      fun x hx => ImageGreen.imageGreen_sphere (by norm_num) y (mem_sphere_zero_iff_norm.1 hx)⟩
  -- `(43/11)^d < 4^d` (line 1588)
  have hκL : (43 / 11 : ℝ) ^ d < 4 ^ d := pow_lt_pow_left₀ (by norm_num) (by norm_num) (by omega)
  have hgap : 0 < ((4 : ℝ) ^ d - (43 / 11) ^ d) * m := mul_pos (sub_pos.2 hκL) hm
  -- the threshold (FILL, lines 1589-1590)
  refine ⟨max 32 (max R₀' (|C| * (4 ^ d + 1) / (((4 : ℝ) ^ d - (43 / 11) ^ d) * m))), le_max_left _ _, ?_⟩
  intro R hR x hx y hy q hq1 hq2
  have hR32 : 32 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : R₀' ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRC : |C| * (4 ^ d + 1) / (((4 : ℝ) ^ d - (43 / 11) ^ d) * m) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := by linarith
  -- the scaling bookkeeping (FILL)
  have hxR : zdNorm x < R / 2 := hx
  have hyR : zdNorm y < R / 2 := hy
  have hxB : x ∈ zdBall d (15 / 16 * R) := show zdNorm x < 15 / 16 * R by linarith
  have hyB : y ∈ zdBall d (15 / 16 * R) := show zdNorm y < 15 / 16 * R by linarith
  have hqB : q ∈ zdBall d (15 / 16 * R) := show zdNorm q < 15 / 16 * R by linarith
  have hhalf : ∀ u : Fin d → ℤ, zdNorm u < R / 2 → R⁻¹ • zdToEuc d u ∈ closedBall (0 : EucSpace d) (1 / 2) := by
    intro u hu
    rw [mem_closedBall_zero_iff, KilledGreenScaling.norm_inv_smul_zdToEuc hR0, inv_mul_le_iff₀ hR0]
    linarith
  have hxs := hhalf x hxR
  have hys := hhalf y hyR
  have hq1' : 27 / 32 ≤ ‖R⁻¹ • zdToEuc d q‖ := by
    rw [KilledGreenScaling.norm_inv_smul_zdToEuc hR0, le_inv_mul_iff₀ hR0]
    linarith
  have hq2' : ‖R⁻¹ • zdToEuc d q‖ ≤ 7 / 8 := by
    rw [KilledGreenScaling.norm_inv_smul_zdToEuc hR0, inv_mul_le_iff₀ hR0]
    linarith
  have hpU : R⁻¹ • zdToEuc d q ∈ ball (0 : EucSpace d) (15 / 16) := mem_ball_zero_iff.2 (by linarith)
  -- `|R^{d-2} 𝒢_B(u, q) - 𝒢_U(u/R, q/R)| ≤ C/R` for `u = x, y`
  have ex : |R ^ (d - 2) * (zdKilledGreen d (zdBall d (15 / 16 * R)) x q).toReal -
      ballGreen d (15 / 16) (R⁻¹ • zdToEuc d x) (R⁻¹ • zdToEuc d q)| ≤ C / R :=
    hconv (ImageGreen.imageGreen d (15 / 16)) hfam R hR0 hR₀ x q hxB hqB ⟨hxs, hq1', hq2'⟩
  have ey : |R ^ (d - 2) * (zdKilledGreen d (zdBall d (15 / 16 * R)) y q).toReal -
      ballGreen d (15 / 16) (R⁻¹ • zdToEuc d y) (R⁻¹ • zdToEuc d q)| ≤ C / R :=
    hconv (ImageGreen.imageGreen d (15 / 16)) hfam R hR0 hR₀ y q hyB hqB ⟨hys, hq1', hq2'⟩
  -- `(4^d + 1) C/R ≤ (4^d - (43/11)^d) m` for `R ≥ R₁`
  have he : ((4 : ℝ) ^ d + 1) * (C / R) ≤ ((4 : ℝ) ^ d - (43 / 11) ^ d) * m := by
    have h1 : ((4 : ℝ) ^ d + 1) * (C / R) ≤ ((4 : ℝ) ^ d + 1) * (|C| / R) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self C) hR0.le) (by positivity)
    have h2 : |C| * (4 ^ d + 1) ≤ R * (((4 : ℝ) ^ d - (43 / 11) ^ d) * m) := (div_le_iff₀ hgap).1 hRC
    have h3 : ((4 : ℝ) ^ d + 1) * (|C| / R) ≤ ((4 : ℝ) ^ d - (43 / 11) ^ d) * m := by
      rw [mul_div_assoc', div_le_iff₀ hR0]
      linarith
    exact h1.trans h3
  have key := bulk_comparison_arith hκL (by positivity) ex ey (hb hpU hq1' hxs hys) (hmin _ hys _ hq1' hq2') he
  -- divide by `R^{d-2} > 0`
  have hRpow : 0 < R ^ (d - 2) := pow_pos hR0 _
  rw [mul_left_comm] at key
  exact le_of_mul_le_mul_left key hRpow

end LaplacianGrowth.DiscreteHarnack
