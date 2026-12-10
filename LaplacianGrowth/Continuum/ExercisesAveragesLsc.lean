import LaplacianGrowth.Continuum.ExercisesAveragesSequence

/-!
# The function of Example `E.discontinuous` is lower semicontinuous

For Exercise `x.uniform-local-averages` (b) of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter
line 2553; solution in `chapter-solutions.tex`, lines 893-900): "the function `u` of Example `E.discontinuous` is
superharmonic by Exercise `x.discontinuous-superharmonic`, and it is lower semicontinuous as the minimum of `1` and the
lower semicontinuous series in the solution of that exercise" (solution of `x.discontinuous-superharmonic`, lines
1239-1246: the partial sums of the nonnegative functions `m_n (𝒢(· - y_n) + C_D)` increase to `v + C_D ∑ m_n`). The
library's function is `DiscontinuousExample.exampleU` (value `1` at the points `y_n`, where the book's sum is `+∞`).
This file also chooses points `y_n` and weights `m_n` satisfying the hypotheses of the example.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesAverages

open DiscontinuousExample

variable {d : ℕ}

/-! ### Points and weights for Example `E.discontinuous` -/

/-- FILL (the example asks for points `y_n ≠ 0` with `y_n → 0`): `y_n = e/(n + 1)` for a vector `e ≠ 0`. -/
theorem exists_points (hd : 1 ≤ d) : ∃ y : ℕ → EucSpace d, (∀ n, y n ≠ 0) ∧ Tendsto y atTop (𝓝 0) := by
  haveI := nontrivial_eucSpace hd
  obtain ⟨e, he⟩ := exists_ne (0 : EucSpace d)
  refine ⟨fun n => (1 / ((n : ℝ) + 1)) • e, fun n => smul_ne_zero (by positivity) he, ?_⟩
  have ht : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • e) atTop (𝓝 ((0 : ℝ) • e)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.smul_const e
  rwa [zero_smul] at ht

/-- FILL (the example asks for weights `m_n > 0` with `∑ m_n 𝒢(y_n) < 1`): `m_n = 2^{-n-2}/(1 + |𝒢(y_n)|)`. -/
theorem exists_weights (y : ℕ → EucSpace d) : ∃ m : ℕ → ℝ, (∀ n, 0 < m n) ∧
    Summable (fun n => m n * contGreen d (y n)) ∧ ∑' n, m n * contGreen d (y n) < 1 := by
  have gen : ∀ c g : ℝ, 0 ≤ c → |c / (1 + |g|) * g| ≤ c := fun c g hc => by
    have h1 : (0 : ℝ) < 1 + |g| := by positivity
    rw [abs_mul, abs_div, abs_of_nonneg hc, abs_of_pos h1, div_mul_eq_mul_div, div_le_iff₀ h1]
    nlinarith [abs_nonneg g]
  have hgeo : Summable fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n := summable_geometric_two.mul_left _
  have hsum : Summable fun n : ℕ => (1 / 4 : ℝ) * (1 / 2) ^ n / (1 + |contGreen d (y n)|) * contGreen d (y n) :=
    Summable.of_norm_bounded hgeo fun n => by
      rw [Real.norm_eq_abs]
      exact gen _ _ (by positivity)
  refine ⟨fun n => (1 / 4 : ℝ) * (1 / 2) ^ n / (1 + |contGreen d (y n)|), fun n => by positivity, hsum, ?_⟩
  calc ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ n / (1 + |contGreen d (y n)|) * contGreen d (y n)
      ≤ ∑' n : ℕ, (1 / 4 : ℝ) * (1 / 2) ^ n :=
        Summable.tsum_le_tsum (fun n => (le_abs_self _).trans (gen _ _ (by positivity))) hsum hgeo
    _ = 1 / 2 := by
        rw [tsum_mul_left, tsum_geometric_two]
        norm_num
    _ < 1 := by norm_num

/-! ### Lower semicontinuity -/

section Lsc

variable {y : ℕ → EucSpace d} {m : ℕ → ℝ}

/-- Solution of `x.discontinuous-superharmonic`, lines 1241-1246, in the form used below: on the ball
`D = 𝔹̄(0, ρ)`, with `C_D = C`, the partial sums of the nonnegative functions `m_n (𝒢(· - y_n) + C_D)` are below
their limit `v + C_D ∑ m_n`; so if a partial sum exceeds `a + C_D ∑ m_n` at the points `z` near `x` that are not
among the `y_n`, then `u > a` near `x` (`u = 1` at the points `y_n`). -/
theorem eventually_lt_exampleU_of_partial_sum (hm : ∀ n, 0 < m n) (hsm : Summable m)
    (hsum : ∀ x, Summable fun n => m n * contGreen d (x - y n)) {x : EucSpace d} {ρ C a : ℝ} (ha : a < 1)
    (hD : ∀ᶠ z in 𝓝 x, ‖z‖ ≤ ρ) (hC : ∀ z : EucSpace d, ‖z‖ ≤ ρ → ∀ n, -C ≤ contGreen d (z - y n)) (N : ℕ)
    (hN : ∀ᶠ z in 𝓝 x, (¬ ∃ n, z = y n) →
      a + (∑' n, m n) * C < ∑ n ∈ Finset.range N, m n * (contGreen d (z - y n) + C)) :
    ∀ᶠ z in 𝓝 x, a < exampleU d y m z := by
  filter_upwards [hN, hD] with z hz hzD
  by_cases hp : ∃ n, z = y n
  · rw [exampleU_of_pole hp]
    exact ha
  · rw [exampleU_of_not_pole hp]
    refine lt_min ha ?_
    have hsumC : Summable fun n => m n * (contGreen d (z - y n) + C) := by
      simpa only [mul_add] using (hsum z).add (hsm.mul_right C)
    have h1 := hsumC.sum_le_tsum (Finset.range N)
      fun n _ => mul_nonneg (hm n).le (by linarith [hC z hzD n])
    rw [tsum_shift_eq hsm hsum C z] at h1
    linarith [hz hp]

/-- Solution lines 895-897 ("it is lower semicontinuous as the minimum of `1` and the lower semicontinuous series in
the solution of that exercise"): the function `u` of Example `E.discontinuous` is lower semicontinuous. At a point
`x = y_k` the term `m_k 𝒢(· - y_k)` tends to `+∞`; at any other point the terms of a partial sum are continuous, and
the partial sums increase to `v(x) + C_D ∑ m_n` (`eventually_lt_exampleU_of_partial_sum`). -/
theorem lowerSemicontinuous_exampleU (hd : 2 ≤ d) (hy0 : ∀ n, y n ≠ 0) (hyt : Tendsto y atTop (𝓝 0))
    (hm : ∀ n, 0 < m n) (hs : Summable fun n => m n * contGreen d (y n)) :
    LowerSemicontinuous (exampleU d y m) := by
  have hsm := summable_m hd hy0 hyt hm hs
  have hsum := summable_mul_contGreen_sub hyt hsm hm hs
  intro x a hax
  have ha : a < 1 := lt_of_lt_of_le hax (exampleU_le_one x)
  obtain ⟨C, -, hC⟩ := exists_lower_bound hd hyt (‖x‖ + 1)
  have hD : ∀ᶠ z in 𝓝 x, ‖z‖ ≤ ‖x‖ + 1 := by
    filter_upwards [ball_mem_nhds x one_pos] with z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 1 := by linarith
  by_cases hp : ∃ n, x = y n
  · obtain ⟨k, hk⟩ := hp
    refine eventually_lt_exampleU_of_partial_sum hm hsm hsum ha hD hC (k + 1) ?_
    have h0 : Tendsto (fun z : EucSpace d => z - y k) (𝓝 x) (𝓝 0) := by
      have e0 : x - y k = 0 := by rw [hk, sub_self]
      have h : Tendsto (fun z : EucSpace d => z - y k) (𝓝 x) (𝓝 (x - y k)) :=
        (by fun_prop : Continuous fun z : EucSpace d => z - y k).tendsto x
      rwa [e0] at h
    have ht : Tendsto (fun z : EucSpace d => contGreen d (z - y k)) (𝓝[≠] x) atTop := by
      refine (BallGreenContinuous.tendsto_contGreen_nhdsNE_zero hd).comp
        (tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hzx : z ≠ x := hz
      exact sub_ne_zero.2 (hk ▸ hzx)
    have hev := ht.eventually_gt_atTop ((a + (∑' n, m n) * C) / m k - C)
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev, hD] with z hz hzD hpz
    have hzx : z ≠ x := fun h => hpz ⟨k, h.trans hk⟩
    have h1 := hz hzx
    have h2 : (a + (∑' n, m n) * C) / m k < contGreen d (z - y k) + C := by linarith
    have h3 := (div_lt_iff₀ (hm k)).1 h2
    have h4 : m k * (contGreen d (z - y k) + C) ≤
        ∑ n ∈ Finset.range (k + 1), m n * (contGreen d (z - y n) + C) :=
      Finset.single_le_sum (f := fun n => m n * (contGreen d (z - y n) + C))
        (fun n _ => mul_nonneg (hm n).le (by linarith [hC z hzD n])) (Finset.self_mem_range_succ k)
    linarith [mul_comm (m k) (contGreen d (z - y k) + C)]
  · have hax' := hax
    rw [exampleU_of_not_pole hp] at hax'
    have hsumC : Summable fun n => m n * (contGreen d (x - y n) + C) := by
      simpa only [mul_add] using (hsum x).add (hsm.mul_right C)
    have hv : a + (∑' n, m n) * C < ∑' n, m n * (contGreen d (x - y n) + C) := by
      rw [tsum_shift_eq hsm hsum C x]
      linarith [lt_of_lt_of_le hax' (min_le_right _ _)]
    obtain ⟨N, hN⟩ := (hsumC.hasSum.tendsto_sum_nat.eventually (lt_mem_nhds hv)).exists
    refine eventually_lt_exampleU_of_partial_sum hm hsm hsum ha hD hC N ?_
    have hterm : ∀ n : ℕ, Tendsto (fun z : EucSpace d => m n * (contGreen d (z - y n) + C)) (𝓝 x)
        (𝓝 (m n * (contGreen d (x - y n) + C))) := fun n => by
      have hxn : x - y n ≠ 0 := sub_ne_zero.2 fun h => hp ⟨n, h⟩
      have hc : Tendsto (contGreen d) (𝓝 (x - y n)) (𝓝 (contGreen d (x - y n))) :=
        (BallGreenContinuous.continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hxn)).tendsto
      have hsub : Tendsto (fun z : EucSpace d => z - y n) (𝓝 x) (𝓝 (x - y n)) :=
        (by fun_prop : Continuous fun z : EucSpace d => z - y n).tendsto x
      have hcomp : Tendsto (fun z : EucSpace d => contGreen d (z - y n)) (𝓝 x) (𝓝 (contGreen d (x - y n))) :=
        hc.comp hsub
      exact tendsto_const_nhds.mul (hcomp.add tendsto_const_nhds)
    have hcont : Tendsto (fun z : EucSpace d => ∑ n ∈ Finset.range N, m n * (contGreen d (z - y n) + C)) (𝓝 x)
        (𝓝 (∑ n ∈ Finset.range N, m n * (contGreen d (x - y n) + C))) :=
      tendsto_finsetSum _ fun n _ => hterm n
    have hev : ∀ᶠ z in 𝓝 x,
        a + (∑' n, m n) * C < ∑ n ∈ Finset.range N, m n * (contGreen d (z - y n) + C) :=
      hcont.eventually (lt_mem_nhds hN)
    filter_upwards [hev] with z hz _
    exact hz

end Lsc

end LaplacianGrowth.Continuum.ExercisesAverages
