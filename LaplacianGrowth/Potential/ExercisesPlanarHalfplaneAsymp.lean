import LaplacianGrowth.Potential.ExercisesPlanarHalfplane
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# The half-plane exit kernel (`x.harmonic.halfplane`, part (c))

The solution of `x.harmonic.halfplane`, part (c) (book pin `65beea4`, `chapter-solutions.tex` lines 2406-2421):

1. by translation invariance and part (a), `P_{(0, ny)}{X_τ = (nx, 0)} = a(-nx, ny + 1) - a(-nx, ny - 1)`
   (`hitProb_eq`);
2. on a compact subset of `ℝ × (0, ∞)` both arguments have norm comparable to `n` (here: at least `n y₀ / 2`, `y₀` the
   least second coordinate on the compact set);
3. the difference of the asymptotic formulas of `t.greenasymp` (`pk_asymp`) and the mean value theorem (`log_diff_mvt`)
   give `y/(π n (x² + y²)) + O(n^{-2})` (`hitProb_asymp`).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.ExercisesPlanarHalfplane

local notation "pk" => potentialKernel 2

/-- Translation invariance and part (a) (solution lines 2407-2411): `P_{(a, m)}{X_τ = (k, 0)} = p(a - k, m)
`= a(a - k, m + 1) - a(a - k, m - 1)` for `m ≥ 1`. -/
theorem hitProb_eq_gen (a k m : ℤ) (hm : 0 < m) :
    zdHitProb 2 axis ![a, m] ![k, 0] = pk ![a - k, m + 1] - pk ![a - k, m - 1] := by
  have hz : (![a - k, m] : Fin 2 → ℤ) 1 = m := rfl
  have ha := exitProb_eq ![a - k, m] (by rw [hz]; exact hm)
  have hp : (![a - k, m] : Fin 2 → ℤ) + ExercisesFLattice.north = ![a - k, m + 1] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  have hq : (![a - k, m] : Fin 2 → ℤ) - ExercisesFLattice.north = ![a - k, m - 1] := by ext l; fin_cases l <;> simp [ExercisesFLattice.north]
  rw [hp, hq] at ha
  rw [← ha, exitEvent_eq, ExternalHarmonicMeasure.zdHitProb_eq]
  refine congrArg (fun S => (driverLaw S).toReal) ?_
  have hw : ∀ ω, (zd 2).walkPath ![a, m] ω = fun n => (zd 2).walkPath ![a - k, m] ω n + ![k, 0] := by
    intro ω
    rw [← KilledGreenFacts.walkPath_add_fun]
    congr 1
    ext l
    fin_cases l <;> simp
  have hax : {w : Fin 2 → ℤ | w - ![k, 0] ∈ axis} = axis := by
    ext w
    simp [axis]
    exact Iff.rfl
  ext ω
  have hT : Digraph.hitTime axis ((zd 2).walkPath ![a, m] ω) =
      Digraph.hitTime axis ((zd 2).walkPath ![a - k, m] ω) := by
    have := KilledGreenFacts.hitTime_translate axis ![k, 0] ((zd 2).walkPath ![a - k, m] ω)
    rw [hax] at this
    rw [hw ω]
    exact this
  simp only [ExternalHarmonicMeasure.hitEvent, Set.mem_setOf_eq, hT]
  rw [hw ω]
  simp only [add_eq_right]

/-- Step 1 (solution lines 2407-2411): `P_{(0, m)}{X_τ = (k, 0)} = a(-k, m + 1) - a(-k, m - 1)` for `m ≥ 1`. -/
theorem hitProb_eq (k m : ℤ) (hm : 0 < m) :
    zdHitProb 2 axis ![0, m] ![k, 0] = pk ![-k, m + 1] - pk ![-k, m - 1] := by
  simpa using hitProb_eq_gen 0 k m hm

/-- `t.greenasymp` for `d = 2` (`GreenAsymptotics.greenasymp_two`): `a(z) = (1/2π) log |z| + κ + O(|z|^{-2})`. -/
theorem pk_asymp : ∃ C R : ℝ, 0 ≤ C ∧ ∀ z : Fin 2 → ℤ, R ≤ zdNorm z →
    |pk z - ((1 / (2 * Real.pi)) * Real.log (zdNorm z) + potentialKappa)| ≤ C * zdNorm z ^ (-(2 : ℝ)) := by
  obtain ⟨C, R, h⟩ := GreenAsymptotics.greenasymp_two
  refine ⟨|C|, R, abs_nonneg C, fun z hz => ?_⟩
  have h1 := h z hz
  have h2 : (-pk z) - (-(1 / (2 * Real.pi)) * Real.log (zdNorm z) - potentialKappa) =
      -(pk z - ((1 / (2 * Real.pi)) * Real.log (zdNorm z) + potentialKappa)) := by ring
  rw [h2, abs_neg] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Real.sqrt_nonneg _) _))

/-- The mean value theorem step (solution lines 2412-2419): for `v ≥ 2`, with `B = u² + v²`,
`|(log(u² + (v + 1)²) - log(u² + (v - 1)²))/2 - 2v/B| ≤ 5/B`. The mean value theorem gives a `ξ ∈ (v - 1, v + 1)` with
`(log(u² + (v + 1)²) - log(u² + (v - 1)²))/2 = 2ξ/(u² + ξ²)`; FILL: `|ξ/(u² + ξ²) - v/B| ≤ (1/(u² + ξ²) + 1/B)/2` and
`u² + ξ² ≥ u² + (v - 1)² ≥ B/4`. -/
theorem log_diff_mvt (u v : ℝ) (hv : 2 ≤ v) :
    |(Real.log (u ^ 2 + (v + 1) ^ 2) - Real.log (u ^ 2 + (v - 1) ^ 2)) / 2 - 2 * v / (u ^ 2 + v ^ 2)| ≤
      5 / (u ^ 2 + v ^ 2) := by
  have hpos : ∀ t : ℝ, 1 ≤ t → 0 < u ^ 2 + t ^ 2 := fun t ht => by positivity
  have hderiv : ∀ t ∈ Set.Ioo (v - 1) (v + 1),
      HasDerivAt (fun s => Real.log (u ^ 2 + s ^ 2)) (2 * t / (u ^ 2 + t ^ 2)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s => u ^ 2 + s ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_pow 2 t).const_add (u ^ 2))
    exact h1.log (hpos t (by linarith [ht.1])).ne'
  have hcont : ContinuousOn (fun s => Real.log (u ^ 2 + s ^ 2)) (Set.Icc (v - 1) (v + 1)) := by
    refine ContinuousOn.log (by fun_prop) fun t ht => (hpos t (by linarith [ht.1])).ne'
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (fun s => Real.log (u ^ 2 + s ^ 2))
    (fun t => 2 * t / (u ^ 2 + t ^ 2)) (by linarith) hcont hderiv
  have hslope : (Real.log (u ^ 2 + (v + 1) ^ 2) - Real.log (u ^ 2 + (v - 1) ^ 2)) / 2 = 2 * ξ / (u ^ 2 + ξ ^ 2) := by
    rw [hξeq]
    congr 1
    ring
  rw [hslope]
  set A := u ^ 2 + ξ ^ 2 with hA
  set B := u ^ 2 + v ^ 2 with hB
  have hA0 : 0 < A := hpos ξ (by linarith [hξ.1])
  have hB0 : 0 < B := hpos v (by linarith)
  have hAB : B ≤ 4 * A := by
    have : v ≤ 2 * ξ := by linarith [hξ.1]
    nlinarith
  have hξv : |ξ - v| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hξ.1, hξ.2]
  have hnum : |u ^ 2 - ξ * v| ≤ (A + B) / 2 := by
    rw [abs_le]
    have hξ0 : 0 ≤ ξ := by linarith [hξ.1]
    constructor <;> nlinarith [sq_nonneg (ξ - v)]
  have hdiff : 2 * ξ / A - 2 * v / B = 2 * ((ξ - v) * (u ^ 2 - ξ * v)) / (A * B) := by
    field_simp
    ring
  rw [hdiff, abs_div, abs_mul, abs_of_pos (mul_pos hA0 hB0), abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
  rw [div_le_div_iff₀ (mul_pos hA0 hB0) hB0]
  have h1 : |ξ - v| * |u ^ 2 - ξ * v| ≤ (A + B) / 2 :=
    (mul_le_mul hξv hnum (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  nlinarith [abs_nonneg (ξ - v), abs_nonneg (u ^ 2 - ξ * v)]

theorem zdNorm_pair (a b : ℤ) : zdNorm (![a, b] : Fin 2 → ℤ) = Real.sqrt ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  simp [zdNorm, Fin.sum_univ_two]

theorem log_zdNorm_pair (a b : ℤ) :
    Real.log (zdNorm (![a, b] : Fin 2 → ℤ)) = Real.log ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) / 2 := by
  rw [zdNorm_pair, Real.log_sqrt (by positivity)]

theorem rpow_neg_two_pair (a b : ℤ) (h : 0 < (a : ℝ) ^ 2 + (b : ℝ) ^ 2) :
    zdNorm (![a, b] : Fin 2 → ℤ) ^ (-(2 : ℝ)) = 1 / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  rw [zdNorm_pair, Real.rpow_neg (Real.sqrt_nonneg _), Real.rpow_two, Real.sq_sqrt h.le, one_div]

theorem le_zdNorm_pair (a b : ℤ) : |(b : ℝ)| ≤ zdNorm (![a, b] : Fin 2 → ℤ) := by
  rw [zdNorm_pair, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a : ℝ)])

/-- Step 3 (solution lines 2412-2421): the difference of the asymptotic formulas of `t.greenasymp` at `(-k, m ± 1)` and
the mean value theorem: for `m ≥ 2` with `m - 1 ≥ R₀` (`R₀` the radius of `pk_asymp`),
`|a(-k, m + 1) - a(-k, m - 1) - m/(π (k² + m²))| ≤ (5/(2π) + 5 C₀)/(k² + m²)`. -/
theorem pk_diff_asymp {C₀ R₀ : ℝ} (hC₀ : 0 ≤ C₀) (hasymp : ∀ z : Fin 2 → ℤ, R₀ ≤ zdNorm z →
      |pk z - ((1 / (2 * Real.pi)) * Real.log (zdNorm z) + potentialKappa)| ≤ C₀ * zdNorm z ^ (-(2 : ℝ)))
    (k m : ℤ) (hm : (2 : ℝ) ≤ m) (hR : R₀ ≤ (m : ℝ) - 1) :
    |pk ![-k, m + 1] - pk ![-k, m - 1] - (m : ℝ) / (Real.pi * ((k : ℝ) ^ 2 + (m : ℝ) ^ 2))| ≤
      (5 / (2 * Real.pi) + 5 * C₀) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) := by
  have hπ := Real.pi_pos
  set B := (k : ℝ) ^ 2 + (m : ℝ) ^ 2 with hBdef
  have hB : 0 < B := by nlinarith [sq_nonneg (k : ℝ)]
  have hNp : ((-k : ℤ) : ℝ) ^ 2 + ((m + 1 : ℤ) : ℝ) ^ 2 = (-(k : ℝ)) ^ 2 + ((m : ℝ) + 1) ^ 2 := by push_cast; ring
  have hNq : ((-k : ℤ) : ℝ) ^ 2 + ((m - 1 : ℤ) : ℝ) ^ 2 = (-(k : ℝ)) ^ 2 + ((m : ℝ) - 1) ^ 2 := by push_cast; ring
  set Np := (-(k : ℝ)) ^ 2 + ((m : ℝ) + 1) ^ 2 with hNpdef
  set Nq := (-(k : ℝ)) ^ 2 + ((m : ℝ) - 1) ^ 2 with hNqdef
  have hBp : B ≤ Np := by nlinarith
  have hBq : B ≤ 4 * Nq := by nlinarith
  have hNq0 : 0 < Nq := by nlinarith
  have hNp0 : 0 < Np := by linarith
  have hpR : R₀ ≤ zdNorm (![-k, m + 1] : Fin 2 → ℤ) := by
    have h1 := le_zdNorm_pair (-k) (m + 1)
    have h2 : (m : ℝ) - 1 ≤ |((m + 1 : ℤ) : ℝ)| := by
      push_cast
      rw [abs_of_pos (by linarith)]
      linarith
    linarith
  have hqR : R₀ ≤ zdNorm (![-k, m - 1] : Fin 2 → ℤ) := by
    have h1 := le_zdNorm_pair (-k) (m - 1)
    have h2 : (m : ℝ) - 1 ≤ |((m - 1 : ℤ) : ℝ)| := by
      push_cast
      rw [abs_of_pos (by linarith)]
    linarith
  have e1 := hasymp _ hpR
  have ExercisesFLattice.north := hasymp _ hqR
  rw [log_zdNorm_pair, rpow_neg_two_pair _ _ (by rw [hNp]; exact hNp0), hNp] at e1
  rw [log_zdNorm_pair, rpow_neg_two_pair _ _ (by rw [hNq]; exact hNq0), hNq] at ExercisesFLattice.north
  have hmvt := log_diff_mvt (-(k : ℝ)) m hm
  rw [show (-(k : ℝ)) ^ 2 + (m : ℝ) ^ 2 = B by ring] at hmvt
  set c := 1 / (2 * Real.pi) with hc
  have hc0 : 0 < c := by positivity
  set a := pk ![-k, m + 1] - (c * (Real.log Np / 2) + potentialKappa) with ha
  set b := pk ![-k, m - 1] - (c * (Real.log Nq / 2) + potentialKappa) with hb
  set e := (Real.log Np - Real.log Nq) / 2 - 2 * m / B with he
  have hkey : pk ![-k, m + 1] - pk ![-k, m - 1] - (m : ℝ) / (Real.pi * B) = a - b + c * e := by
    have : (m : ℝ) / (Real.pi * B) = c * (2 * m / B) := by
      rw [hc]
      field_simp
    rw [this, ha, hb, he]
    ring
  rw [hkey]
  have h1 : |a| ≤ C₀ / B := by
    refine e1.trans ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left hC₀ hB hBp
  have h2 : |b| ≤ 4 * C₀ / B := by
    refine ExercisesFLattice.north.trans ?_
    rw [mul_one_div, le_div_iff₀ hB, div_mul_eq_mul_div, div_le_iff₀ hNq0]
    nlinarith
  have h3 : |c * e| ≤ c * (5 / B) := by
    rw [abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left hmvt hc0.le
  calc |a - b + c * e| ≤ |a| + |b| + |c * e| := by
        rw [abs_le]
        constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
          le_abs_self (c * e), neg_abs_le (c * e)]
    _ ≤ C₀ / B + 4 * C₀ / B + c * (5 / B) := by linarith
    _ = (5 / (2 * Real.pi) + 5 * C₀) / B := by
        rw [hc]
        field_simp
        ring

/-- (c) (solution lines 2406-2421): for a compact `K ⊂ ℝ × (0, ∞)` there are `C` and `N` with
`|P_{(0, ny)}{X_τ = (nx, 0)} - y/(π n (x² + y²))| ≤ C n^{-2}` for `n ≥ N` and `(x, y) = (k/n, m/n) ∈ K`. Step 2: with
`y₀ > 0` the least second coordinate on `K`, `m ≥ n y₀`, so both arguments `(-k, m ± 1)` have norm at least `m - 1`,
which is large, and `k² + m² ≥ (n y₀)²`. -/
theorem hitProb_asymp (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hK0 : ∀ p ∈ K, 0 < p.2) :
    ∃ C N : ℝ, ∀ n : ℕ, N ≤ n → ∀ k m : ℤ, ((k : ℝ) / n, (m : ℝ) / n) ∈ K →
      |zdHitProb 2 axis ![0, m] ![k, 0] - ((m : ℝ) / n) / (Real.pi * n * (((k : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2))| ≤
        C * (n : ℝ) ^ (-(2 : ℝ)) := by
  obtain ⟨y₀, hy₀, hy₀K⟩ : ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ p ∈ K, y₀ ≤ p.2 := by
    rcases K.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn h continuous_snd.continuousOn
      exact ⟨q.2, hK0 q hq, fun p hp => hmin hp⟩
  obtain ⟨C₀, R₀, hC₀, hasymp⟩ := pk_asymp
  refine ⟨(5 / (2 * Real.pi) + 5 * C₀) / y₀ ^ 2, (2 + 2 * |R₀|) / y₀, fun n hn k m hkm => ?_⟩
  have hπ := Real.pi_pos
  have hn' : 2 + 2 * |R₀| ≤ n * y₀ := by rwa [div_le_iff₀ hy₀] at hn
  have hR0 := abs_nonneg R₀
  have hnpos : (0 : ℝ) < n := by
    have : 0 < (n : ℝ) * y₀ := by linarith
    exact (mul_pos_iff_of_pos_right hy₀).1 this
  have hmn : y₀ ≤ (m : ℝ) / n := hy₀K _ hkm
  have hm : n * y₀ ≤ (m : ℝ) := by
    rw [le_div_iff₀ hnpos] at hmn
    linarith
  have hm2 : (2 : ℝ) ≤ m := by linarith
  have hR : R₀ ≤ (m : ℝ) - 1 := by linarith [le_abs_self R₀]
  have hmpos : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  rw [hitProb_eq k m hmpos]
  have hB : (n * y₀) ^ 2 ≤ (k : ℝ) ^ 2 + (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
  have hB0 : 0 < (k : ℝ) ^ 2 + (m : ℝ) ^ 2 := lt_of_lt_of_le (by positivity) hB
  have htarget : ((m : ℝ) / n) / (Real.pi * n * (((k : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2)) =
      (m : ℝ) / (Real.pi * ((k : ℝ) ^ 2 + (m : ℝ) ^ 2)) := by
    field_simp
  rw [htarget]
  refine (pk_diff_asymp hC₀ hasymp k m hm2 hR).trans ?_
  have hA : 0 ≤ 5 / (2 * Real.pi) + 5 * C₀ := by positivity
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
  calc (5 / (2 * Real.pi) + 5 * C₀) / ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) ≤ (5 / (2 * Real.pi) + 5 * C₀) / (n * y₀) ^ 2 :=
        div_le_div_of_nonneg_left hA (by positivity) hB
    _ = (5 / (2 * Real.pi) + 5 * C₀) / y₀ ^ 2 * ((n : ℝ) ^ 2)⁻¹ := by
        field_simp

end LaplacianGrowth.ExercisesPlanarHalfplane
