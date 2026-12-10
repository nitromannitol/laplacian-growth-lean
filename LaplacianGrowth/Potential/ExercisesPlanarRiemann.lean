import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Data.Int.Interval

/-!
# Riemann sums over the lattice points of an interval, and the Poisson kernel of the half-plane

Analysis used in part (d) of `x.harmonic.halfplane` (book pin `65beea4`, `chapter-solutions.tex` lines 2423-2440):

* `riemann_sum_bound`: for `g` Lipschitz and bounded near `[t₁, t₂]`, the Riemann sum `∑_{t ∈ [t₁, t₂] ∩ n^{-1}ℤ} g(t)/n`
  is within `O(1/n)` of `∫_{t₁}^{t₂} g` (the step "summing over these lattice points gives a Riemann sum that converges",
  lines 2431-2432; FILL: the rate, which gives the convergence uniformly for the family of kernels of part (d));
* `integral_poissonKernel`: `(1/π) ∫_{t₁}^{t₂} v/((t - u)² + v²) dt = (1/π)(arctan((t₂ - u)/v) - arctan((t₁ - u)/v))`
  ("the derivative of arctan", line 2440).
-/

open MeasureTheory intervalIntegral

namespace LaplacianGrowth.ExercisesPlanarRiemann

/-- The lattice points `j ∈ ℤ` with `t₁ ≤ j/n ≤ t₂`. -/
noncomputable def latticePts (t₁ t₂ : ℝ) (n : ℕ) : Finset ℤ := Finset.Icc ⌈t₁ * n⌉ ⌊t₂ * n⌋

theorem mem_latticePts {t₁ t₂ : ℝ} {n : ℕ} (hn : 0 < n) {j : ℤ} :
    j ∈ latticePts t₁ t₂ n ↔ t₁ ≤ (j : ℝ) / n ∧ (j : ℝ) / n ≤ t₂ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [latticePts, Finset.mem_Icc, Int.ceil_le, Int.le_floor, le_div_iff₀ hn', div_le_iff₀ hn']

theorem card_latticePts_le {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (n : ℕ) :
    ((latticePts t₁ t₂ n).card : ℝ) ≤ (t₂ - t₁) * n + 1 := by
  rw [latticePts, Int.card_Icc]
  have h1 := Int.floor_le (t₂ * n)
  have h2 := Int.le_ceil (t₁ * n)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt (⌊t₂ * n⌋ + 1 - ⌈t₁ * n⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h, Nat.cast_zero]
    nlinarith
  · have : ((⌊t₂ * n⌋ + 1 - ⌈t₁ * n⌉).toNat : ℝ) = ((⌊t₂ * n⌋ + 1 - ⌈t₁ * n⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]
    rw [this]
    push_cast
    nlinarith

/-- The lattice points of `[t₁, t₂]` are `J₁ + i`, `i < N`, with `J₁ = ⌈t₁ n⌉`, `N = (⌊t₂ n⌋ + 1 - J₁)⁺`. -/
theorem latticePts_eq_image (t₁ t₂ : ℝ) (n : ℕ) :
    latticePts t₁ t₂ n = (Finset.range (⌊t₂ * n⌋ + 1 - ⌈t₁ * n⌉).toNat).image fun i : ℕ => ⌈t₁ * n⌉ + i := by
  ext j
  simp only [latticePts, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(j - ⌈t₁ * n⌉).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

theorem sum_latticePts (t₁ t₂ : ℝ) (n : ℕ) (f : ℤ → ℝ) :
    ∑ j ∈ latticePts t₁ t₂ n, f j = ∑ i ∈ Finset.range (⌊t₂ * n⌋ + 1 - ⌈t₁ * n⌉).toNat, f (⌈t₁ * n⌉ + i) := by
  rw [latticePts_eq_image, Finset.sum_image]
  intro i _ i' _ h
  simpa using h

/-- The error over the pieces between consecutive lattice points: for points `x_i` with `x_{i+1} = x_i + 1/n` in
`[p, q]` (`i ≤ N`) and `g` `L`-Lipschitz on `[p, q]`, `|∑_{i<N} g(x_i)/n - ∫_{x_0}^{x_N} g| ≤ N L/n²`, each piece
contributing at most `(L/n)(1/n)`. -/
theorem abs_sum_grid_sub_integral_le {g : ℝ → ℝ} {p q L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ s ∈ Set.Icc p q, ∀ t ∈ Set.Icc p q, |g s - g t| ≤ L * |s - t|)
    (hint : ∀ a b, a ∈ Set.Icc p q → b ∈ Set.Icc p q → IntervalIntegrable g volume a b)
    {n : ℕ} (hn0 : (0 : ℝ) < n) (x : ℕ → ℝ) (hxs : ∀ i, x (i + 1) = x i + 1 / n) (N : ℕ)
    (hxin : ∀ i, i ≤ N → x i ∈ Set.Icc p q) :
    |∑ i ∈ Finset.range N, g (x i) / n - ∫ t in x 0..x N, g t| ≤ N * (L / n * (1 / n)) := by
  have hxmono' : ∀ i, x i ≤ x (i + 1) := fun i => by
    rw [hxs]
    have := one_div_pos.2 hn0
    linarith
  have hadj : ∑ i ∈ Finset.range N, ∫ t in x i..x (i + 1), g t = ∫ t in x 0..x N, g t := by
    refine intervalIntegral.sum_integral_adjacent_intervals fun i hi => hint _ _ (hxin i hi.le) (hxin (i + 1) hi)
  have hpiece : ∀ i, i < N → |g (x i) / n - ∫ t in x i..x (i + 1), g t| ≤ L / n * (1 / n) := by
    intro i hi
    have hxi := hxin i hi.le
    have hxi1 := hxin (i + 1) hi
    have hconst : g (x i) / n = ∫ _t in x i..x (i + 1), g (x i) := by
      rw [intervalIntegral.integral_const, hxs, smul_eq_mul]
      ring
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint _ _ hxi hxi1)]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := x i) (b := x (i + 1)) (C := L / n)
      (f := fun t => g (x i) - g t) (fun t ht => by
        rw [Set.uIoc_of_le (hxmono' i)] at ht
        have htI : t ∈ Set.Icc p q := ⟨hxi.1.trans ht.1.le, ht.2.trans hxi1.2⟩
        rw [Real.norm_eq_abs]
        refine (hlip _ hxi _ htI).trans ?_
        rw [div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ hL
        rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
        linarith [ht.2, hxs i])
    rw [Real.norm_eq_abs] at hb
    refine hb.trans (le_of_eq ?_)
    rw [hxs, add_sub_cancel_left, abs_of_pos (by positivity)]
  rw [← hadj, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i hi => hpiece i (Finset.mem_range.1 hi)).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- An end piece: if `|g| ≤ M` on `[p, q]` and `a, b ∈ [p, q]` with `|b - a| ≤ 1/n`, then `|∫_a^b g| ≤ M/n`. -/
theorem abs_intervalIntegral_le_of_abs_le {g : ℝ → ℝ} {p q M : ℝ} (hM : 0 ≤ M) (hbd : ∀ t ∈ Set.Icc p q, |g t| ≤ M) {n : ℕ}
    {a b : ℝ} (ha : a ∈ Set.Icc p q) (hb : b ∈ Set.Icc p q) (hab : |b - a| ≤ 1 / n) :
    |∫ t in a..b, g t| ≤ M / n := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M) (f := g) (fun t ht => by
    rw [Real.norm_eq_abs]
    refine hbd t ?_
    have ht' := Set.uIoc_subset_uIcc ht
    rw [Set.mem_uIcc] at ht'
    rcases ht' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩)
  rw [Real.norm_eq_abs] at h
  refine h.trans ?_
  calc M * |b - a| ≤ M * (1 / n) := mul_le_mul_of_nonneg_left hab hM
    _ = M / n := by ring

/-- Riemann sums over the lattice points of `[t₁, t₂]` (solution lines 2431-2432): if `g` is continuous, `L`-Lipschitz
and bounded by `M` on `[t₁ - 1, t₂ + 1]`, then for `n ≥ 1`,
`|∑_{t₁ ≤ j/n ≤ t₂} g(j/n)/n - ∫_{t₁}^{t₂} g| ≤ (L (t₂ - t₁ + 1) + 2M)/n`: the pieces between consecutive lattice points
(`abs_sum_grid_sub_integral_le`) and the two end pieces (`abs_intervalIntegral_le_of_abs_le`). -/
theorem riemann_sum_bound {g : ℝ → ℝ} {t₁ t₂ L M : ℝ} (ht : t₁ ≤ t₂) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hcont : ContinuousOn g (Set.Icc (t₁ - 1) (t₂ + 1)))
    (hlip : ∀ s ∈ Set.Icc (t₁ - 1) (t₂ + 1), ∀ t ∈ Set.Icc (t₁ - 1) (t₂ + 1), |g s - g t| ≤ L * |s - t|)
    (hbd : ∀ t ∈ Set.Icc (t₁ - 1) (t₂ + 1), |g t| ≤ M) (n : ℕ) (hn : 1 ≤ n) :
    |∑ j ∈ latticePts t₁ t₂ n, g (j / n) / n - ∫ t in t₁..t₂, g t| ≤ (L * (t₂ - t₁ + 1) + 2 * M) / n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set J₁ := ⌈t₁ * n⌉ with hJ₁
  set J₂ := ⌊t₂ * n⌋ with hJ₂
  set N := (J₂ + 1 - J₁).toNat with hN
  have hc1 := Int.le_ceil (t₁ * n)
  have hc2 := Int.ceil_lt_add_one (t₁ * n)
  have hf1 := Int.floor_le (t₂ * n)
  have hf2 := Int.lt_floor_add_one (t₂ * n)
  have hJ : J₁ ≤ J₂ + 1 :=
    (Int.ceil_mono (mul_le_mul_of_nonneg_right ht hn0.le)).trans (Int.ceil_le_floor_add_one _)
  have hNJ : ((N : ℤ)) = J₂ + 1 - J₁ := Int.toNat_of_nonneg (by omega)
  have hNr : (N : ℝ) = (J₂ : ℝ) + 1 - J₁ := by
    rw [← Int.cast_natCast, hNJ]
    push_cast
    ring
  set x : ℕ → ℝ := fun i => ((J₁ : ℝ) + i) / n with hx
  have hx0 : t₁ ≤ x 0 := by
    simp only [hx, Nat.cast_zero, add_zero]
    rw [le_div_iff₀ hn0]
    exact hc1
  have hx0' : x 0 ≤ t₁ + 1 / n := by
    simp only [hx, Nat.cast_zero, add_zero]
    rw [div_le_iff₀ hn0, add_mul, one_div_mul_cancel hn0.ne']
    linarith
  have hxN : t₂ ≤ x N := by
    simp only [hx, hNr]
    rw [le_div_iff₀ hn0]
    linarith
  have hxN' : x N ≤ t₂ + 1 / n := by
    simp only [hx, hNr]
    rw [div_le_iff₀ hn0, add_mul, one_div_mul_cancel hn0.ne']
    linarith
  have h1n : 1 / (n : ℝ) ≤ 1 := by rw [div_le_one hn0]; exact hn1
  have hxs : ∀ i, x (i + 1) = x i + 1 / n := by
    intro i
    simp only [hx]
    push_cast
    ring
  have hxmono : ∀ i j, i ≤ j → x i ≤ x j := by
    intro i j hij
    simp only [hx]
    gcongr
  have hxin : ∀ i, i ≤ N → x i ∈ Set.Icc (t₁ - 1) (t₂ + 1) := by
    intro i hi
    constructor
    · linarith [hxmono 0 i (Nat.zero_le i)]
    · linarith [hxmono i N hi]
  have hint : ∀ a b, a ∈ Set.Icc (t₁ - 1) (t₂ + 1) → b ∈ Set.Icc (t₁ - 1) (t₂ + 1) → IntervalIntegrable g volume a b := by
    intro a b ha hb
    refine (hcont.mono ?_).intervalIntegrable
    intro t ht
    rw [Set.mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans h1, h2.trans hb.2⟩
    · exact ⟨hb.1.trans h1, h2.trans ha.2⟩
  -- the sum over the pieces
  have hsum : ∑ j ∈ latticePts t₁ t₂ n, g (j / n) / n = ∑ i ∈ Finset.range N, g (x i) / n := by
    rw [sum_latticePts]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hx]
    push_cast
    rfl
  -- the pieces between consecutive lattice points (`abs_sum_grid_sub_integral_le`)
  have herr : |∑ i ∈ Finset.range N, g (x i) / n - ∫ t in x 0..x N, g t| ≤ L * (t₂ - t₁ + 1) / n := by
    refine (abs_sum_grid_sub_integral_le hL hlip hint hn0 x hxs N hxin).trans ?_
    have hNb : (N : ℝ) ≤ (t₂ - t₁) * n + 1 := by rw [hNr]; nlinarith
    calc (N : ℝ) * (L / n * (1 / n)) ≤ ((t₂ - t₁) * n + 1) * (L / n * (1 / n)) :=
          mul_le_mul_of_nonneg_right hNb (by positivity)
      _ = L * (t₂ - t₁ + 1 / n) / n := by field_simp
      _ ≤ L * (t₂ - t₁ + 1) / n := by gcongr
  have ht₁ : t₁ ∈ Set.Icc (t₁ - 1) (t₂ + 1) := ⟨by linarith, by linarith⟩
  have ht₂ : t₂ ∈ Set.Icc (t₁ - 1) (t₂ + 1) := ⟨by linarith, by linarith⟩
  have hsplit : ∫ t in t₁..t₂, g t = (∫ t in t₁..x 0, g t) + (∫ t in x 0..x N, g t) + ∫ t in x N..t₂, g t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _ ht₁ (hxin 0 (Nat.zero_le _)))
        (hint _ _ (hxin 0 (Nat.zero_le _)) (hxin N le_rfl)),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _ ht₁ (hxin N le_rfl)) (hint _ _ (hxin N le_rfl) ht₂)]
  -- the two end pieces (`abs_intervalIntegral_le_of_abs_le`)
  have e1 := abs_intervalIntegral_le_of_abs_le hM hbd ht₁ (hxin 0 (Nat.zero_le _))
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have e2 := abs_intervalIntegral_le_of_abs_le hM hbd (hxin N le_rfl) ht₂
    (by rw [abs_of_nonpos (by linarith)]; linarith)
  rw [hsum, hsplit]
  have hfin : |∑ i ∈ Finset.range N, g (x i) / n - ((∫ t in t₁..x 0, g t) + (∫ t in x 0..x N, g t) + ∫ t in x N..t₂, g t)| ≤
      |∑ i ∈ Finset.range N, g (x i) / n - ∫ t in x 0..x N, g t| + |∫ t in t₁..x 0, g t| + |∫ t in x N..t₂, g t| := by
    have e : ∑ i ∈ Finset.range N, g (x i) / n - ((∫ t in t₁..x 0, g t) + (∫ t in x 0..x N, g t) + ∫ t in x N..t₂, g t) =
        (∑ i ∈ Finset.range N, g (x i) / n - ∫ t in x 0..x N, g t) + -(∫ t in t₁..x 0, g t) + -∫ t in x N..t₂, g t := by
      ring
    rw [e]
    simpa only [abs_neg] using abs_add_three (∑ i ∈ Finset.range N, g (x i) / n - ∫ t in x 0..x N, g t)
      (-(∫ t in t₁..x 0, g t)) (-∫ t in x N..t₂, g t)
  refine hfin.trans ?_
  calc _ ≤ L * (t₂ - t₁ + 1) / n + M / n + M / n := by linarith
    _ = (L * (t₂ - t₁ + 1) + 2 * M) / n := by ring

/-- The Poisson kernel of the upper half-plane at `w = u + iv`, `t ↦ v/(π((t - u)² + v²))`. -/
noncomputable def poissonKernel (u v t : ℝ) : ℝ := v / (Real.pi * ((t - u) ^ 2 + v ^ 2))

/-- "The derivative of arctan" (solution line 2440): `∫_{t₁}^{t₂} v/(π((t - u)² + v²)) dt = (arctan((t₂ - u)/v) - arctan((t₁ - u)/v))/π`
for `v > 0`. -/
theorem integral_poissonKernel (u v t₁ t₂ : ℝ) (hv : 0 < v) :
    ∫ t in t₁..t₂, poissonKernel u v t = (Real.arctan ((t₂ - u) / v) - Real.arctan ((t₁ - u) / v)) / Real.pi := by
  have hπ := Real.pi_pos
  have hderiv : ∀ t, HasDerivAt (fun s => Real.arctan ((s - u) / v) / Real.pi) (poissonKernel u v t) t := by
    intro t
    have h1 : HasDerivAt (fun s => (s - u) / v) (1 / v) t := by
      simpa using ((hasDerivAt_id t).sub_const u).div_const v
    have h2 := (Real.hasDerivAt_arctan ((t - u) / v)).comp t h1
    have h3 := h2.div_const Real.pi
    have h4 : poissonKernel u v t = 1 / (1 + ((t - u) / v) ^ 2) * (1 / v) / Real.pi := by
      unfold poissonKernel
      field_simp
      ring
    rw [h4]
    exact h3
  have hcont : Continuous (poissonKernel u v) := by
    unfold poissonKernel
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < (t - u) ^ 2 + v ^ 2 := by positivity
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) (hcont.intervalIntegrable _ _)]
  ring

/-- The Poisson kernel with `v ≥ v₀ > 0` is bounded by `1/(π v₀)`. -/
theorem abs_poissonKernel_le {u v v₀ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (t : ℝ) :
    |poissonKernel u v t| ≤ 1 / (Real.pi * v₀) := by
  have hπ := Real.pi_pos
  have hvpos : 0 < v := hv₀.trans_le hv
  unfold poissonKernel
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (t - u), mul_pos hπ hvpos]

/-- The Poisson kernel with `v ≥ v₀ > 0` is `1/(π v₀²)`-Lipschitz in `t`: FILL (algebra:
`|P(s) - P(t)| = v |t - s| |s + t - 2u|/(π D_s D_t)` and `2 v |s - u| ≤ D_s`). -/
theorem abs_poissonKernel_sub_le {u v v₀ : ℝ} (hv₀ : 0 < v₀) (hv : v₀ ≤ v) (s t : ℝ) :
    |poissonKernel u v s - poissonKernel u v t| ≤ 1 / (Real.pi * v₀ ^ 2) * |s - t| := by
  have hπ := Real.pi_pos
  have hvpos : 0 < v := hv₀.trans_le hv
  set Ds := (s - u) ^ 2 + v ^ 2 with hDs
  set Dt := (t - u) ^ 2 + v ^ 2 with hDt
  have hDs0 : v ^ 2 ≤ Ds := by nlinarith [sq_nonneg (s - u)]
  have hDt0 : v ^ 2 ≤ Dt := by nlinarith [sq_nonneg (t - u)]
  have hv2 : 0 < v ^ 2 := by positivity
  have hDsp : 0 < Ds := by linarith
  have hDtp : 0 < Dt := by linarith
  have hP : 0 < Real.pi * (Ds * Dt) := mul_pos hπ (mul_pos hDsp hDtp)
  have hDD : Dt - Ds = (t - s) * ((t - u) + (s - u)) := by rw [hDs, hDt]; ring
  have hdiff : poissonKernel u v s - poissonKernel u v t = v * ((t - s) * ((t - u) + (s - u))) / (Real.pi * (Ds * Dt)) := by
    unfold poissonKernel
    rw [← hDs, ← hDt, div_sub_div _ _ (mul_pos hπ hDsp).ne' (mul_pos hπ hDtp).ne',
      div_eq_div_iff (mul_pos (mul_pos hπ hDsp) (mul_pos hπ hDtp)).ne' hP.ne', ← hDD]
    ring
  rw [hdiff, abs_div, abs_of_pos hP, abs_mul, abs_of_pos hvpos, abs_mul, abs_sub_comm t s,
    div_le_iff₀ hP]
  have hA : 2 * v * |t - u| ≤ Dt := by nlinarith [sq_abs (t - u), sq_nonneg (|t - u| - v)]
  have hB : 2 * v * |s - u| ≤ Ds := by nlinarith [sq_abs (s - u), sq_nonneg (|s - u| - v)]
  have hC : v * |(t - u) + (s - u)| ≤ (Dt + Ds) / 2 := by nlinarith [abs_add_le (t - u) (s - u)]
  have hst := abs_nonneg (s - t)
  -- `v |s - t| |…| ≤ |s - t| (Ds + Dt)/2 ≤ |s - t| Ds Dt/v₀²`
  have hkey : (Dt + Ds) / 2 ≤ Ds * Dt / v₀ ^ 2 := by
    have h1 : v₀ ^ 2 ≤ Ds := le_trans (pow_le_pow_left₀ hv₀.le hv 2) hDs0
    have h2 : v₀ ^ 2 ≤ Dt := le_trans (pow_le_pow_left₀ hv₀.le hv 2) hDt0
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul h1 h2 (by positivity) (by linarith)]
  calc v * (|s - t| * |t - u + (s - u)|) = |s - t| * (v * |t - u + (s - u)|) := by ring
    _ ≤ |s - t| * ((Dt + Ds) / 2) := mul_le_mul_of_nonneg_left hC hst
    _ ≤ |s - t| * (Ds * Dt / v₀ ^ 2) := mul_le_mul_of_nonneg_left hkey hst
    _ = 1 / (Real.pi * v₀ ^ 2) * |s - t| * (Real.pi * (Ds * Dt)) := by field_simp

end LaplacianGrowth.ExercisesPlanarRiemann
