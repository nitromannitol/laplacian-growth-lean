import LaplacianGrowth.Potential.DiscreteHarnack
import LaplacianGrowth.Potential.KilledGreenFacts

/-!
# The discrete Harnack inequality with the constant `(3 + ε)^d` (exercise `x.discrete-harnack-improved-constant`)

`chapter-solutions.tex` (pin `65beea4`), solution of `x.discrete-harnack-improved-constant`, lines 2495-2525. The
solution reruns the proof of `l.discrete-harnack` (`chapter-discrete-potential-theory.tex`, same pin, proof lines
1538-1626) with `27/32`, `7R/8`, `15R/16` and `4^d` replaced by `t`, `sR`, `ρR` and `(3 + ε)^d`. This file follows the
solution in its order:

* lines 2496-2500: the choice `1/2 < t < s < ρ < 1` with `(t + 1/2)/(t - 1/2) < 3 + ε`, possible since the ratio tends
  to `3` as `t ↑ 1` (`exists_radii`);
* line 2501: "By translation we may take `z = 0`" (`harnack_translate_gen`, used last in `discrete_harnack_improved`);
* lines 2501-2505: `A_R = 𝔹^∙(0, sR)`, `B_R = 𝔹^∙(0, ρR)`; for large `R`, `s - 1/R ≥ t`, `Ā_R ⊂ B_R`, `B̄_R ⊂ 𝔹^∙(0, R)`,
  and every `q ∈ A_R` with a neighbour outside `A_R` has `t ≤ |q|/R < s` (`shell_norm_bounds_gen`,
  `closure_subset_gen`, `half_subset_gen`);
* lines 2507-2512: the Green function of `𝔹(0, ρ)` has a positive minimum on `𝔹̄(0, 1/2) × {t ≤ |v| ≤ s}`
  (`exists_pos_min_ballGreen_gen`);
* lines 2512-2514: Theorem `t.harnack` applied in `𝔹(0, t)` gives the ratio bound `((t + 1/2)/(t - 1/2))^d < (3 + ε)^d`
  (the library lemma `DiscreteHarnack.ballGreen_harnack_bound`, `l.continuous-killed-green`(b), proved by `t.harnack`
  applied to `z ↦ 𝒢_U(tz, p)` in `𝔹(0, 1)`, that is in `𝔹(0, t)`);
* lines 2514-2520: the uniform convergence of `l.killed-green-convergence` gives `𝒢_{B_R}(x, q) ≤ (3 + ε)^d 𝒢_{B_R}(y, q)`
  for `x, y ∈ 𝔹^∙(0, R/2)` and every such `q`, for large `R` (`bulk_green_comparison_gen`);
* lines 2520-2523: "The rest of the proof of `l.discrete-harnack`, with `A_R`, `B_R` and `(3 + ε)^d` in place of `A`, `B`
  and `4^d`": the comparison on the shell by the minimum principle (`green_comparison_shell_gen`, book lines 1597-1606),
  the exit distribution summed over the last step and the Dirichlet problem (book lines 1608-1625), in
  `discrete_harnack_improved_zero`;
* lines 2523-2524: "Taking the supremum over `x` and the infimum over `y`": the statement is pointwise in `x`, `y`.
-/

open Set Metric

namespace LaplacianGrowth.ExercisesCompactnessHarnack

open BallExit KilledGreen BallGreenContinuous DiscreteHarnack

variable {d : ℕ}

/-! ### The radii (solution lines 2496-2500) -/

/-- Solution lines 2496-2500: there are `1/2 < t < s < ρ < 1` with `(t + 1/2)/(t - 1/2) < 3 + ε`; "this is possible
since the ratio tends to `3` as `t ↑ 1`": the ratio is continuous at `t = 1` with value `3`, so it tends to `3` along
`t ↑ 1` and is eventually below `3 + ε`, where also `1/2 < t < 1`. FILL (minimal; no reason is printed for `s`, `ρ`):
`s`, `ρ` are the midpoints `(t + 1)/2`, `(s + 1)/2`. -/
theorem exists_radii {ε : ℝ} (hε : 0 < ε) :
    ∃ t s ρ : ℝ, 1 / 2 < t ∧ t < s ∧ s < ρ ∧ ρ < 1 ∧ (t + 1 / 2) / (t - 1 / 2) < 3 + ε := by
  -- the ratio tends to `3` as `t ↑ 1`
  have hlim : Filter.Tendsto (fun t : ℝ => (t + 1 / 2) / (t - 1 / 2)) (nhdsWithin 1 (Iio 1)) (nhds 3) := by
    have hc : ContinuousAt (fun t : ℝ => (t + 1 / 2) / (t - 1 / 2)) 1 := by fun_prop (disch := norm_num)
    have h3 : (fun t : ℝ => (t + 1 / 2) / (t - 1 / 2)) 1 = 3 := by norm_num
    rw [← h3]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  -- so it is eventually below `3 + ε`; eventually also `1/2 < t < 1`
  have hev : ∀ᶠ t in nhdsWithin (1 : ℝ) (Iio 1), (t + 1 / 2) / (t - 1 / 2) < 3 + ε ∧ t ∈ Ioo (1 / 2 : ℝ) 1 :=
    (hlim.eventually (gt_mem_nhds (by linarith : (3 : ℝ) < 3 + ε))).and (Ioo_mem_nhdsLT (by norm_num))
  obtain ⟨t, ht, ht1, ht2⟩ := hev.exists
  exact ⟨t, (t + 1) / 2, ((t + 1) / 2 + 1) / 2, ht1, by linarith, by linarith, by linarith, ht⟩

/-! ### The balls `A_R`, `B_R` for large `R` (solution lines 2501-2505) -/

/-- Solution lines 2503-2505: if `s - 1/R ≥ t`, every `q ∈ A_R = 𝔹^∙(0, sR)` with a neighbour `w ∉ A_R` has
`tR ≤ sR - 1 ≤ |w| - 1 ≤ |q|` (with `|q| < sR` from `q ∈ A_R`, this is `t ≤ |q|/R < s`). -/
theorem shell_norm_bounds_gen {t s R : ℝ} (hR : 0 < R) (hts : t ≤ s - 1 / R) {q : Fin d → ℤ}
    (hnb : ∃ w, (zd d).Adj q w ∧ w ∉ zdBall d (s * R)) : t * R ≤ zdNorm q := by
  obtain ⟨w, hqw, hw⟩ := hnb
  have h1 : s * R ≤ zdNorm w := not_lt.1 hw
  have h2 := zdNorm_le_of_adj hqw
  have h3 : t * R ≤ (s - 1 / R) * R := mul_le_mul_of_nonneg_right hts hR.le
  rw [sub_mul, one_div, inv_mul_cancel₀ hR.ne'] at h3
  linarith

/-- Solution lines 2503-2504, `Ā_R ⊂ B_R` and `B̄_R ⊂ 𝔹^∙(0, R)`: for `0 < a` and `a + 1 ≤ b`, the closure
`𝔹^∙(0, a) ∪ ∂𝔹^∙(0, a)` lies in `𝔹^∙(0, b)` (a neighbour of a site of norm `< a` has norm `< a + 1`). -/
theorem closure_subset_gen {a b : ℝ} (ha : 0 < a) (hab : a + 1 ≤ b) :
    zdBall d a ∪ (zd d).outerBoundary (zdBall d a) ⊆ zdBall d b := by
  intro y hy
  have h := nsq_lt_of_mem a ha y hy
  have h2 := zdNorm_lt_of_nsq_lt (by linarith) h
  show zdNorm y < b
  linarith

/-- `𝔹^∙(0, R/2) ⊂ A_R = 𝔹^∙(0, sR)` for `s > 1/2` (used for `x, y ∈ A_R`, as at book lines 1548-1550). -/
theorem half_subset_gen {s R : ℝ} (hs : 1 / 2 < s) (hR : 0 < R) : zdBall d (R / 2) ⊆ zdBall d (s * R) := by
  intro y hy
  have h : zdNorm y < R / 2 := hy
  show zdNorm y < s * R
  nlinarith

/-! ### The comparison of killed Green functions near the inner sphere (solution lines 2507-2520) -/

/-- The set `𝔹̄(0, 1/2) × {v ∈ ℝ^d : t ≤ |v| ≤ s}` of solution lines 2509-2510 is compact (FILL, as at book line 1582). -/
theorem isCompact_halfBall_prod_shell_gen (t s : ℝ) :
    IsCompact (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | t ≤ ‖v‖ ∧ ‖v‖ ≤ s}) := by
  refine (isCompact_closedBall _ _).prod ?_
  have h1 : IsClosed {v : EucSpace d | t ≤ ‖v‖} := isClosed_le continuous_const continuous_norm
  have h2 : IsClosed {v : EucSpace d | ‖v‖ ≤ s} := isClosed_le continuous_norm continuous_const
  exact (isCompact_closedBall (0 : EucSpace d) s).of_isClosed_subset (h1.inter h2) fun v hv =>
    mem_closedBall_zero_iff.2 hv.2

/-- The set of solution lines 2509-2510 lies in `U × U`, `U = 𝔹(0, ρ)` (FILL): `1/2 < ρ` and `s < ρ`. -/
theorem halfBall_prod_shell_subset_gen {t s ρ : ℝ} (hρ : 1 / 2 < ρ) (hsρ : s < ρ) :
    closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | t ≤ ‖v‖ ∧ ‖v‖ ≤ s} ⊆
      ball (0 : EucSpace d) ρ ×ˢ ball (0 : EucSpace d) ρ := by
  rintro ⟨ξ, v⟩ ⟨hξ, hv⟩
  have h1 : ‖ξ‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hξ
  have h2 : ‖v‖ ≤ s := hv.2
  exact ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩

/-- The set of solution lines 2509-2510 avoids the diagonal (FILL, as at book line 1588): `|ξ| ≤ 1/2 < t ≤ |v|`. -/
theorem halfBall_prod_shell_ne_gen {t s : ℝ} (ht : 1 / 2 < t) :
    ∀ p ∈ closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | t ≤ ‖v‖ ∧ ‖v‖ ≤ s}, p.1 ≠ p.2 := by
  rintro ⟨ξ, v⟩ ⟨hξ, hv⟩ hξv
  have h1 : ‖ξ‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 hξ
  have h2 : t ≤ ‖v‖ := hv.1
  have h3 : ξ = v := hξv
  rw [h3] at h1
  linarith

/-- Solution lines 2507-2512: "The Green function of `𝔹(0, ρ)` is continuous and has a positive minimum on
`𝔹̄(0, 1/2) × {v ∈ ℝ^d : t ≤ |v| ≤ s}`": `𝒢_U = ballGreen d ρ` is continuous off the diagonal of `U × U`
(`continuousOn_ballGreen`) and positive there (`ballGreen_pos`), `l.continuous-killed-green`(a); the set is compact,
nonempty (FILL: it contains `(0, t 𝐞₁)`) and avoids the diagonal. -/
theorem exists_pos_min_ballGreen_gen (hd : 2 ≤ d) {t s ρ : ℝ} (ht : 1 / 2 < t) (hts : t < s) (hsρ : s < ρ) :
    ∃ m : ℝ, 0 < m ∧ ∀ ξ ∈ closedBall (0 : EucSpace d) (1 / 2), ∀ v : EucSpace d, t ≤ ‖v‖ → ‖v‖ ≤ s →
      m ≤ ballGreen d ρ ξ v := by
  have hρ : 1 / 2 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hne : (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | t ≤ ‖v‖ ∧ ‖v‖ ≤ s}).Nonempty := by
    have hn : ‖t • eucBasis d ⟨0, by omega⟩‖ = t := by
      rw [norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
    refine ⟨(0, t • eucBasis d ⟨0, by omega⟩), mem_closedBall_self (by norm_num), ?_, ?_⟩
    · exact hn.ge
    · change ‖t • eucBasis d ⟨0, by omega⟩‖ ≤ s
      rw [hn]
      exact hts.le
  have hcont : ContinuousOn (fun q : EucSpace d × EucSpace d => ballGreen d ρ q.1 q.2)
      (closedBall (0 : EucSpace d) (1 / 2) ×ˢ {v : EucSpace d | t ≤ ‖v‖ ∧ ‖v‖ ≤ s}) :=
    (continuousOn_ballGreen hρ0).mono fun q hq =>
      ⟨(halfBall_prod_shell_subset_gen hρ hsρ hq).1, (halfBall_prod_shell_subset_gen hρ hsρ hq).2,
        halfBall_prod_shell_ne_gen ht q hq⟩
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_halfBall_prod_shell_gen t s).exists_isMinOn hne hcont
  have hp₀B := halfBall_prod_shell_subset_gen hρ hsρ hp₀
  refine ⟨ballGreen d ρ p₀.1 p₀.2,
    ballGreen_pos hd hρ0 (mem_ball_zero_iff.1 hp₀B.2) hp₀B.1 (halfBall_prod_shell_ne_gen ht p₀ hp₀),
    fun ξ hξ v hv1 hv2 => isMinOn_iff.1 hmin (ξ, v) ⟨hξ, hv1, hv2⟩⟩

/-- Solution lines 2512-2520: there is `R₁ > 0` such that for `R ≥ R₁`, `x, y ∈ 𝔹^∙(0, R/2)` and every `q` with
`tR ≤ |q| < sR`, `𝒢_{B_R}(x, q) ≤ (3 + ε)^d 𝒢_{B_R}(y, q)`, `B_R = 𝔹^∙(0, ρR)`.
* lines 2512-2514: `t.harnack` applied in `𝔹(0, t)` (`DiscreteHarnack.ballGreen_harnack_bound`, that is
  `l.continuous-killed-green`(b), with `1/2` and `t`): `𝒢_U(ξ, p) ≤ ((t + 1/2)/(t - 1/2))^d 𝒢_U(η, p)` for
  `t ≤ |p| ≤ s`, `|ξ|, |η| ≤ 1/2`, a ratio bound strictly smaller than `(3 + ε)^d`;
* lines 2507-2512: the positive minimum `m` (`exists_pos_min_ballGreen_gen`);
* lines 2514-2520: the uniform convergence of `l.killed-green-convergence`
  (`KilledGreenConvergence.killed_green_convergence` with `r = ρ` and the compact set above) and
  `DiscreteHarnack.bulk_comparison_arith` (as in the proof of `l.discrete-harnack`, book lines 1588-1595). FILL: the
  explicit threshold `R₁ = max 1 (max R₀' (|C| (L + 1)/((L - κ) m)))`, `L = (3 + ε)^d`, `κ` the ratio bound, and the scaling
  bookkeeping, as in `DiscreteHarnack.bulk_green_comparison`. -/
theorem bulk_green_comparison_gen (hd : 2 ≤ d) {ε t s ρ : ℝ} (ht : 1 / 2 < t) (hts : t < s) (hsρ : s < ρ)
    (hratio : (t + 1 / 2) / (t - 1 / 2) < 3 + ε) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ R : ℝ, R₁ ≤ R → ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2),
      ∀ q : Fin d → ℤ, t * R ≤ zdNorm q → zdNorm q < s * R →
        (zdKilledGreen d (zdBall d (ρ * R)) x q).toReal ≤
          (3 + ε) ^ d * (zdKilledGreen d (zdBall d (ρ * R)) y q).toReal := by
  have hρ : 1 / 2 < ρ := by linarith
  have hρ0 : 0 < ρ := by linarith
  set κ : ℝ := ((t + 1 / 2) / (t - 1 / 2)) ^ d with hκdef
  set L : ℝ := (3 + ε) ^ d with hLdef
  -- `t.harnack` in `𝔹(0, t)`: the ratio bound (lines 2512-2514)
  have hb : ∀ {p : EucSpace d}, p ∈ ball (0 : EucSpace d) ρ → t ≤ ‖p‖ →
      ∀ {ξ η : EucSpace d}, ξ ∈ closedBall (0 : EucSpace d) (1 / 2) → η ∈ closedBall (0 : EucSpace d) (1 / 2) →
        ballGreen d ρ ξ p ≤ κ * ballGreen d ρ η p := by
    intro p hp htp ξ η hξ hη
    exact ballGreen_harnack_bound hd (s := 1 / 2) (t := t) (r := ρ) (by norm_num) ht (by linarith) hp htp hξ hη
  -- the positive minimum (lines 2507-2512)
  obtain ⟨m, hm, hmin⟩ := exists_pos_min_ballGreen_gen hd ht hts hsρ
  -- the uniform convergence (lines 2514-2516)
  obtain ⟨C, R₀', hconv⟩ := KilledGreenConvergence.killed_green_convergence d hd ρ hρ0 _
    (isCompact_halfBall_prod_shell_gen t s) (halfBall_prod_shell_subset_gen hρ hsρ) (halfBall_prod_shell_ne_gen ht)
  have hfam : ∀ y ∈ ball (0 : EucSpace d) ρ,
      ContinuousOn (ImageGreen.imageGreen d ρ y) (closedBall 0 ρ) ∧
        IsHarmonicR d (ball 0 ρ) (ImageGreen.imageGreen d ρ y) ∧
          ∀ x ∈ sphere (0 : EucSpace d) ρ, ImageGreen.imageGreen d ρ y x = contGreen d (x - y) :=
    fun y hy => ⟨ImageGreen.imageGreen_continuousOn_closedBall hρ0 (mem_ball_zero_iff.1 hy),
      ImageGreen.imageGreen_isHarmonicR_ball hρ0 (mem_ball_zero_iff.1 hy),
      fun x hx => ImageGreen.imageGreen_sphere hρ0 y (mem_sphere_zero_iff_norm.1 hx)⟩
  -- the ratio bound is strictly smaller than `(3 + ε)^d` (line 2514)
  have hκL : κ < L := pow_lt_pow_left₀ hratio (div_nonneg (by linarith) (by linarith)) (by omega)
  have hr0 : 0 ≤ (t + 1 / 2) / (t - 1 / 2) := div_nonneg (by linarith) (by linarith)
  have hL0 : 0 ≤ L := pow_nonneg (by linarith) _
  have hgap : 0 < (L - κ) * m := mul_pos (sub_pos.2 hκL) hm
  -- the threshold (FILL)
  refine ⟨max 1 (max R₀' (|C| * (L + 1) / ((L - κ) * m))), lt_of_lt_of_le one_pos (le_max_left _ _), ?_⟩
  intro R hR x hx y hy q hq1 hq2
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
  have hR₀ : R₀' ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRC : |C| * (L + 1) / ((L - κ) * m) ≤ R := (le_max_right _ _).trans ((le_max_right _ _).trans hR)
  have hR0 : 0 < R := by linarith
  -- the scaling bookkeeping (FILL)
  have hxR : zdNorm x < R / 2 := hx
  have hyR : zdNorm y < R / 2 := hy
  have hρR : R / 2 < ρ * R := by nlinarith
  have hsR : s * R < ρ * R := mul_lt_mul_of_pos_right hsρ hR0
  have hxB : x ∈ zdBall d (ρ * R) := show zdNorm x < ρ * R by linarith
  have hyB : y ∈ zdBall d (ρ * R) := show zdNorm y < ρ * R by linarith
  have hqB : q ∈ zdBall d (ρ * R) := show zdNorm q < ρ * R by linarith
  have hhalf : ∀ u : Fin d → ℤ, zdNorm u < R / 2 → R⁻¹ • zdToEuc d u ∈ closedBall (0 : EucSpace d) (1 / 2) := by
    intro u hu
    rw [mem_closedBall_zero_iff, KilledGreenScaling.norm_inv_smul_zdToEuc hR0, inv_mul_le_iff₀ hR0]
    linarith
  have hxs := hhalf x hxR
  have hys := hhalf y hyR
  have hq1' : t ≤ ‖R⁻¹ • zdToEuc d q‖ := by
    rw [KilledGreenScaling.norm_inv_smul_zdToEuc hR0, le_inv_mul_iff₀ hR0]
    linarith
  have hq2' : ‖R⁻¹ • zdToEuc d q‖ ≤ s := by
    rw [KilledGreenScaling.norm_inv_smul_zdToEuc hR0, inv_mul_le_iff₀ hR0]
    linarith
  have hpU : R⁻¹ • zdToEuc d q ∈ ball (0 : EucSpace d) ρ := mem_ball_zero_iff.2 (by linarith)
  have ex : |R ^ (d - 2) * (zdKilledGreen d (zdBall d (ρ * R)) x q).toReal -
      ballGreen d ρ (R⁻¹ • zdToEuc d x) (R⁻¹ • zdToEuc d q)| ≤ C / R :=
    hconv (ImageGreen.imageGreen d ρ) hfam R hR0 hR₀ x q hxB hqB ⟨hxs, hq1', hq2'⟩
  have ey : |R ^ (d - 2) * (zdKilledGreen d (zdBall d (ρ * R)) y q).toReal -
      ballGreen d ρ (R⁻¹ • zdToEuc d y) (R⁻¹ • zdToEuc d q)| ≤ C / R :=
    hconv (ImageGreen.imageGreen d ρ) hfam R hR0 hR₀ y q hyB hqB ⟨hys, hq1', hq2'⟩
  have he : (L + 1) * (C / R) ≤ (L - κ) * m := by
    have h1 : (L + 1) * (C / R) ≤ (L + 1) * (|C| / R) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_abs_self C) hR0.le) (by linarith)
    have h2 : |C| * (L + 1) ≤ R * ((L - κ) * m) := (div_le_iff₀ hgap).1 hRC
    have h3 : (L + 1) * (|C| / R) ≤ (L - κ) * m := by
      rw [mul_div_assoc', div_le_iff₀ hR0]
      linarith
    exact h1.trans h3
  have key := bulk_comparison_arith hκL hL0 ex ey (hb hpU hq1' hxs hys) (hmin _ hys _ hq1' hq2') he
  -- divide by `R^{d-2} > 0`
  have hRpow : 0 < R ^ (d - 2) := pow_pos hR0 _
  rw [mul_left_comm] at key
  exact le_of_mul_le_mul_left key hRpow

/-! ### The rest of the proof of `l.discrete-harnack` (solution lines 2520-2523) -/

/-- Book lines 1597-1606 (proof of `l.discrete-harnack`), with `A_R`, `B_R` and `L = (3 + ε)^d` in place of `A`, `B` and
`4^d` (solution lines 2520-2523): for `x, y ∈ A`, `φ = L 𝒢_B(y, ·) - 𝒢_B(x, ·)` is discrete harmonic in `B ∖ A`
(`killedGreen_poisson`, `eq:discrete-killed-green-laplacian`), nonnegative on the part of `∂(B ∖ A)` in `A` (the
hypothesis `hbulk`, `eq:harnack-bulk-green-comparison`) and zero on the rest, which lies outside `B` (`𝒢_B(·, p) = 0` for
`p ∉ B`, book line 837, `KilledGreenFacts.killedGreen_of_not_mem_right`); by the discrete minimum principle `φ ≥ 0` on
`B ∖ A`. -/
theorem green_comparison_shell_gen (hd : 1 ≤ d) {A B : Set (Fin d → ℤ)} (hBfin : B.Finite) {L : ℝ}
    {x y : Fin d → ℤ} (hx : x ∈ A) (hy : y ∈ A)
    (hbulk : ∀ q ∈ A, (∃ w, (zd d).Adj q w ∧ w ∉ A) →
      (zdKilledGreen d B x q).toReal ≤ L * (zdKilledGreen d B y q).toReal) :
    ∀ q ∈ B \ A, (zdKilledGreen d B x q).toReal ≤ L * (zdKilledGreen d B y q).toReal := by
  set S : Set (Fin d → ℤ) := B \ A with hSdef
  have hSfin : S.Finite := hBfin.subset Set.sdiff_subset
  set φ : (Fin d → ℤ) → ℝ := fun z => L * (zdKilledGreen d B y z).toReal - (zdKilledGreen d B x z).toReal with hφ
  intro q hq
  have hSne : S.Nonempty := ⟨q, hq⟩
  -- `φ` is harmonic in `S`
  have hΔ : ∀ z ∈ S, (zd d).laplacian φ z ≤ 0 := by
    intro z hz
    have hzB : z ∈ B := hz.1
    have hzA : z ∉ A := hz.2
    have hzx : z ≠ x := fun h => hzA (h ▸ hx)
    have hzy : z ≠ y := fun h => hzA (h ▸ hy)
    have e1 := killedGreen_poisson hd B hBfin y z hzB
    have e2 := killedGreen_poisson hd B hBfin x z hzB
    have e3 : (zd d).laplacian φ z =
        (zd d).laplacian (fun w => L * (zdKilledGreen d B y w).toReal) z -
          (zd d).laplacian (fun w => (zdKilledGreen d B x w).toReal) z :=
      laplacian_sub_apply (fun w => L * (zdKilledGreen d B y w).toReal)
        (fun w => (zdKilledGreen d B x w).toReal) z
    rw [e3, laplacian_const_mul, e1, e2]
    simp [hzx, hzy]
  obtain ⟨-, hmin⟩ := zd_discreteMP d hd S hSfin hSne φ hΔ
  obtain ⟨p, hp, hpq⟩ := hmin q (Or.inl hq)
  have hp0 : 0 ≤ φ p := by
    obtain ⟨hpS, w, hwS, hwp⟩ := hp
    by_cases hpB : p ∈ B
    · -- `p ∈ A` with the neighbour `w ∈ B ∖ A` outside `A`
      have hpA : p ∈ A := by
        by_contra hpA
        exact hpS ⟨hpB, hpA⟩
      have hpw : (zd d).Adj p w := Digraph.adj_comm_of (zd d) (zd_adj_iff d) hwp
      have := hbulk p hpA ⟨w, hpw, hwS.2⟩
      simp only [hφ]
      linarith
    · -- outside `B` both killed Green functions vanish (book line 837)
      simp [hφ, KilledGreenFacts.killedGreen_of_not_mem_right B y p hpB,
        KilledGreenFacts.killedGreen_of_not_mem_right B x p hpB]
  have : 0 ≤ φ q := le_trans hp0 hpq
  simp only [hφ] at this
  linarith

open scoped Classical in
/-- `x.discrete-harnack-improved-constant` at `z = 0` (solution lines 2501-2523), for radii `1/2 < t < s < ρ < 1` with
`(t + 1/2)/(t - 1/2) < 3 + ε`. `R₀ = max R₁ (max (1/(s - t)) (max (1/(ρ - s)) (1/(1 - ρ))))`, with `R₁` the threshold of
`bulk_green_comparison_gen`; for `R ≥ R₀` (FILL: the explicit form of "for sufficiently large `R`", lines 2502-2503):
* lines 2502-2505: `s - 1/R ≥ t`, `Ā_R ⊂ B_R`, `B̄_R ⊂ 𝔹^∙(0, R)`, so `h` is discrete harmonic on `B_R` and `h ≥ 0` on
  `∂B_R` (FILLs, as in the proof of `l.discrete-harnack`), and `t ≤ |q|/R < s` for `q ∈ A_R` with a neighbour outside;
* lines 2514-2520: `𝒢_{B_R}(x, q) ≤ (3 + ε)^d 𝒢_{B_R}(y, q)` for such `q` (`bulk_green_comparison_gen`);
* lines 2520-2523, the rest of the proof of `l.discrete-harnack` (book lines 1597-1625): the comparison on the shell
  (`green_comparison_shell_gen`); `μ_u(w) = ∑_{q ∈ B, q ∼ w} 𝒢_B(u, q)` and `h(u) = ∑_{w ∈ ∂B} μ_u(w) h(w)`
  (`ExitDistribution.exitExp_eq_sum_killedGreen`, `DiscreteHarnack.eq_exitExp_of_harmonic`); every such `q` lies in
  `B ∖ A` since `Ā ⊂ B`, so `μ_x(w) ≤ (3 + ε)^d μ_y(w)`; summed against `h ≥ 0` on `∂B`. -/
theorem discrete_harnack_improved_zero (hd : 2 ≤ d) {ε t s ρ : ℝ} (ht : 1 / 2 < t) (hts : t < s) (hsρ : s < ρ)
    (hρ1 : ρ < 1) (hratio : (t + 1 / 2) / (t - 1 / 2) < 3 + ε) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ, (∀ y ∈ zdBall d R, 0 ≤ h y) →
      (∀ y ∈ zdBall d R, (∀ w, (zd d).Adj y w → w ∈ zdBall d R) → (zd d).laplacian h y = 0) →
        ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2), h x ≤ (3 + ε) ^ d * h y := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨R₁, hR₁0, hR₁⟩ := bulk_green_comparison_gen hd ht hts hsρ hratio
  refine ⟨max R₁ (max (1 / (s - t)) (max (1 / (ρ - s)) (1 / (1 - ρ)))),
    fun R hR h hpos hharm x hx y hy => ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le hR₁0 ((le_max_left _ _).trans hR)
  have hRst : 1 / (s - t) ≤ R := (le_max_left _ _).trans ((le_max_right _ _).trans hR)
  have hRsρ : 1 / (ρ - s) ≤ R :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  have hRρ1 : 1 / (1 - ρ) ≤ R :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hR))
  -- `s - 1/R ≥ t`, `sR + 1 ≤ ρR`, `ρR + 1 ≤ R` (lines 2502-2503)
  have hst' : t ≤ s - 1 / R := by
    have := (one_div_le hR0 (by linarith : (0 : ℝ) < s - t)).2 hRst
    linarith
  have hsρ' : s * R + 1 ≤ ρ * R := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < ρ - s)).1 hRsρ
    nlinarith
  have hρ1' : ρ * R + 1 ≤ R := by
    have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - ρ)).1 hRρ1
    nlinarith
  have hsR0 : 0 < s * R := mul_pos (by linarith) hR0
  have hρR0 : 0 < ρ * R := mul_pos (by linarith) hR0
  -- the balls `A_R`, `B_R` and the closures (lines 2501-2504)
  set A : Set (Fin d → ℤ) := zdBall d (s * R) with hAdef
  set B : Set (Fin d → ℤ) := zdBall d (ρ * R) with hBdef
  have hAB : A ∪ (zd d).outerBoundary A ⊆ B := closure_subset_gen hsR0 hsρ'
  have hBR : B ∪ (zd d).outerBoundary B ⊆ zdBall d R := closure_subset_gen hρR0 hρ1'
  have hxA : x ∈ A := half_subset_gen (by linarith) hR0 hx
  have hyA : y ∈ A := half_subset_gen (by linarith) hR0 hy
  have hxB : x ∈ B := hAB (Or.inl hxA)
  have hyB : y ∈ B := hAB (Or.inl hyA)
  have hBfin : B.Finite := PolynomialGrowth.finite_zdBall _
  -- `h` is discrete harmonic on `B` (FILL)
  have hhB : ∀ u ∈ B, (zd d).laplacian h u = 0 := by
    intro u hu
    refine hharm u (hBR (Or.inl hu)) fun w hw => hBR ?_
    by_cases hwB : w ∈ B
    · exact Or.inl hwB
    · exact Or.inr ⟨hwB, u, hu, hw⟩
  -- `h ≥ 0` on `∂B` (FILL)
  have hposB : ∀ w ∈ (zd d).outerBoundary B, 0 ≤ h w := fun w hw => hpos w (hBR (Or.inr hw))
  -- the comparison at the sites of `A_R` with a neighbour outside `A_R` (lines 2503-2520)
  have hbulk : ∀ q ∈ A, (∃ w, (zd d).Adj q w ∧ w ∉ A) →
      (zdKilledGreen d B x q).toReal ≤ (3 + ε) ^ d * (zdKilledGreen d B y q).toReal :=
    fun q hq hnb => hR₁ R ((le_max_left _ _).trans hR) x hx y hy q (shell_norm_bounds_gen hR0 hst' hnb) hq
  -- the rest of the proof of `l.discrete-harnack` (lines 2520-2523)
  have hshell := green_comparison_shell_gen hd1 hBfin hxA hyA hbulk
  have hrep : ∀ u ∈ B, h u = ∑ w ∈ (BallExit.outerBoundary_finite B hBfin).toFinset,
      (∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B u q).toReal) * h w := fun u hu =>
    (eq_exitExp_of_harmonic hd1 B hBfin ⟨x, hxB⟩ h hhB u (Or.inl hu)).trans
      (ExitDistribution.exitExp_eq_sum_killedGreen hd1 B hBfin hu h)
  rw [hrep x hxB, hrep y hyB, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  have hw' : w ∈ (zd d).outerBoundary B := (Set.Finite.mem_toFinset _).1 hw
  have hμ : ∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B x q).toReal ≤
      (3 + ε) ^ d * ∑ q ∈ hBfin.toFinset.filter (fun q => (zd d).Adj q w), (zdKilledGreen d B y q).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    obtain ⟨hqB, hqw⟩ := Finset.mem_filter.1 hq
    refine hshell q ⟨(Set.Finite.mem_toFinset _).1 hqB, fun hqA => hw'.1 (hAB ?_)⟩
    by_cases hwA : w ∈ A
    · exact Or.inl hwA
    · exact Or.inr ⟨hwA, q, hqA, hqw⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hμ (hposB w hw')

/-- "By translation we may take `z = 0`" (solution line 2501), with the constant `L` in place of `4^d`: the copy of
`DiscreteHarnack.harnack_translate` for an arbitrary constant `L` (FILL, as there). -/
theorem harnack_translate_gen {L : ℝ}
    (core : ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ, (∀ y ∈ zdBall d R, 0 ≤ h y) →
      (∀ y ∈ zdBall d R, (∀ w, (zd d).Adj y w → w ∈ zdBall d R) → (zd d).laplacian h y = 0) →
        ∀ x ∈ zdBall d (R / 2), ∀ y ∈ zdBall d (R / 2), h x ≤ L * h y) :
    ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ L * h y := by
  obtain ⟨R₀, hcore⟩ := core
  refine ⟨R₀, fun z R hR h hpos hharm x hx y hy => ?_⟩
  have hsub : ∀ u : Fin d → ℤ, u ∈ zdBallAt d z (R / 2) → u - z ∈ zdBall d (R / 2) := fun u hu => hu
  have key := hcore R hR (fun w => h (w + z))
    (fun u hu => hpos (u + z) ((add_mem_zdBallAt_iff u z R).2 hu))
    (fun u hu hnb => by
      have hlap := KilledGreen.laplacian_shift_zd h (-z) u
      have e : (fun w : Fin d → ℤ => h (w - -z)) = fun w => h (w + z) := by
        funext w; rw [sub_neg_eq_add]
      rw [e, sub_neg_eq_add] at hlap
      rw [hlap]
      refine hharm (u + z) ((add_mem_zdBallAt_iff u z R).2 hu) fun w hw => ?_
      have hw' : (zd d).Adj (u + z) (w - z + z) := by rwa [sub_add_cancel]
      have := hnb (w - z) ((adj_add_right_iff u (w - z) z).1 hw')
      simpa [zdBallAt, zdBall] using this)
    (x - z) (hsub x hx) (y - z) (hsub y hy)
  simpa using key

/-- Exercise `x.discrete-harnack-improved-constant` (solution lines 2495-2525): for `d ≥ 2` and `ε > 0` there is `R₀`
such that for every `z`, every `R ≥ R₀` and every `h ≥ 0` on `𝔹^∙(z, R)`, discrete harmonic at every point of
`𝔹^∙(z, R)` whose neighbours all lie in `𝔹^∙(z, R)`, `h(x) ≤ (3 + ε)^d h(y)` for `x, y ∈ 𝔹^∙(z, R/2)`. The radii
(`exists_radii`, lines 2496-2500), the translation to `z = 0` (`harnack_translate_gen`, line 2501) and the proof at
`z = 0` (`discrete_harnack_improved_zero`, lines 2501-2523). -/
theorem discrete_harnack_improved (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ (3 + ε) ^ d * h y := by
  obtain ⟨t, s, ρ, ht, hts, hsρ, hρ1, hratio⟩ := exists_radii hε
  exact harnack_translate_gen (discrete_harnack_improved_zero hd ht hts hsρ hρ1 hratio)

end LaplacianGrowth.ExercisesCompactnessHarnack
