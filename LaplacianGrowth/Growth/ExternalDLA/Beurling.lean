import LaplacianGrowth.Growth.ExternalDLA.LogError
import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Potential.DiscreteHarnackBalls

/-!
# `t.beurling` and `c.beurling-connected` (book pin `65beea4`, `chapter-external-dla.tex`)

The discrete Beurling estimate (Theorem `t.beurling`, statement lines 370-382, proof lines 388-439) and its corollary for
connected sets (Corollary `c.beurling-connected`, statement lines 458-468, proof lines 470-482). Unless said otherwise,
line numbers are lines of `chapter-external-dla.tex`; `DP` is `chapter-discrete-potential-theory.tex`.

Readings: `ℤ²` is `Fin 2 → ℤ`, `|x|` is `zdNorm x`, `ℋ_K` is `extHarmonicMeasure K`, the potential kernel `a` and the
constant `κ` are `potentialKernel 2` and `potentialKappa`, and `μ_{0,n}` (the book's arcsine law on `[0, n]`) is
`arcsineLaw 0 n`. The function `U_K` of `l.external-harmonic-measure-exists`(b) (DP lines 2476-2479), the potential of
`ℋ_K` minus its value on `K`, is a function `U` given with the defining identity of the library form
`ExternalHarmonicMeasure.external_harmonic_measure_exists` (the value on `K` taken at a point `z₀ ∈ K`).

Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* DP lines 2543-2553, `eq:external-potential-comparison` (`min_K F ≤ F - U_K ≤ max_K F` for `F` as in part (c)), used
  at lines 403 and 430: `external_potential_comparison`, from part (c) of the library form of
  `l.external-harmonic-measure-exists` and FILL "`X_{τ_K} ∈ K`" (`ExternalHarmonicMeasure.hitExp_eq_sum`,
  `ExternalHarmonicMeasure.sum_hitProb`: `E_x[F(X_{τ_K})]` is an average of the values of `F` on `K`).
* Lines 392-393, "By translation we may take `x = 0`": FILL `zdHitProb_translate`, `extHarmonicMeasure_translate`
  (the walk from `y + x` is the walk from `y` shifted by `x`, `KilledGreenFacts.walkPath_add`; then the limit of
  part (a)).
* Lines 393-394, the points `y_j` with `j - 1 ≤ |y_j| < j` and `y_1 = 0`: chosen in `beurling_zero`;
  `eq_zero_of_zdNorm_lt_one` (FILL: a site of norm less than one is the origin). The remark that the `y_j` are distinct is
  not used: `F` is a sum over `j`, and `A` is the image of `j ↦ y_j`.
* Lines 395-401, the function `F`: `beurlingF`.
* Lines 402-403, "Since the masses add up to one, `F` is harmonic off `A` and `F - a` is bounded": `sum_masses`,
  `laplacian_beurlingF` (from `Δa = δ_0`), `beurlingF_sub_bounded` (from `eq:potential-translates-vanish`,
  `ExternalHarmonicMeasure.translates_vanish`). That the masses add up to one is the case `g = 1` of
  `integral_floor_step`.
* Lines 403-406, `y(t) = y_j` for `j - 1 < t < j`, "Since `μ_{0,n}` has no atoms, `F(w) = ∫ a(w - y(t)) μ_{0,n}(dt)`,
  and `||y(t)| - t| < 1` for almost every `t`": in Lean `y(t)` is `y (⌊t⌋₊ + 1)` (it is `y_j` for `j - 1 ≤ t < j`);
  `ae_mem_Ioo_ne_nat` (almost every `t` is in `(0, n)` and is not an integer, `ArcsinePotential.ae_mem_Ioo`,
  `ArcsinePotential.ae_ne`), `mem_Icc_iff_eq_floor`, `integral_floor_step`, `beurlingF_eq_integral`; the bound
  `||y(t)| - t| < 1` is used inside `beurlingF_lower` and `beurlingF_upper` through `floor_bounds`.
* Lines 408-418, the lower bound `F(v) ≥ (1/2π) log(n/4) + κ - 4C₁/√n` for `v ∈ A`: `beurlingF_lower`, from the first
  assertion of `l.kernel-log-error` with `r = ||v| - t|`, `l.arcsine-potential`(a) (library
  `ArcsinePotential.arcsine_potential_a`, with the circle identity `circle_identity` of `LogError.lean`) and
  `l.arcsine-log-error` (library `arcsine_log_error`).
* Lines 420-429, the upper bound `F(u) ≤ (1/2π) log(n/4) + κ + 4C₁/√n` for `u ∼ 0`: `beurlingF_upper`, from the second
  assertion of `l.kernel-log-error` with `r = t`, `l.arcsine-potential`(a) at `s = 0` and `l.arcsine-log-error` at `s = 0`.
* Lines 430-434, `U_A(u) ≤ F(u) - min_A F ≤ 8C₁/√n`, and `ℋ_A(0)`, the sum of `U_A` over the four neighbours of the
  origin by part (b) (`Δ U_A(0) = ℋ_A(0)`, `U_A(0) = 0`), is at most `32C₁/√n`: in `beurling_zero`.
* Lines 436-438, "a walk that first hits `K` at `0` also first hits `A` at `0`. Letting its starting point tend to
  infinity, we get `ℋ_K(0) ≤ ℋ_A(0)`": `zdHitProb_le_of_subset`, `extHarmonicMeasure_le_of_subset` (with the limits of
  part (a)).
* The constant: `C₁ = 2C₀ + 2/π` of the proof of `l.kernel-log-error` (line 361; `exists_kernel_log_two_add`,
  `kernel_log_error_of_two_add`), which is nonnegative, as lines 416 and 427 use (they bound `C₁` times an integral by
  `C₁` times `4/√n`). The theorem holds with `C = 32C₁`: `beurling`, the body of the statement `t_beurling`.
* Lines 471-473, the point `w` with `|w - x| ≥ diam(K)/2`: in `beurling_connected`.
* Lines 474-478, the first point of a nearest-neighbour path from `x` to `w` at distance at least `j - 1` from `x` is at
  distance less than `j`, "because one step changes the distance from `x` by at most one": `exists_mem_of_walk`,
  `zdNorm_sub_le_of_adj`.
* Lines 479-481, `ℋ_K(x) ≤ C n^{-1/2}` and `n ≥ max{1, diam(K)/2} ≥ (1 + diam(K))/4`, "after increasing `C`":
  `beurling_connected` (the constant `2 max(C, 0)`), the body of the statement `c_beurling_connected`.
-/

open MeasureTheory Set Filter Topology
open scoped Real

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth LaplacianGrowth.Continuum

/-! ### `eq:external-potential-comparison` (DP lines 2543-2553) -/

/-- `eq:external-potential-comparison` (DP lines 2543-2553): let `K ⊂ ℤ²` be finite and nonempty, `U_K` the potential
of `ℋ_K` minus its value on `K` (DP lines 2476-2477; here `U`, with the value on `K` taken at `z₀ ∈ K`), and
`F : ℤ² → ℝ` harmonic off `K` with `F - a` bounded. Then `min_K F ≤ F - U_K ≤ max_K F` on `ℤ²`. Part (c) of the library
form of `l.external-harmonic-measure-exists` gives `F(x) - U_K(x) = E_x[F(X_{τ_K})]`, and FILL "`X_{τ_K} ∈ K`"
(DP line 2543): this expectation is `∑_{z ∈ K} F(z) P_x{X_{τ_K} = z}`, an average of the values of `F` on `K`. -/
theorem external_potential_comparison (K : Finset (Fin 2 → ℤ)) (hK : K.Nonempty) {z₀ : Fin 2 → ℤ} (hz₀ : z₀ ∈ K)
    {U : (Fin 2 → ℤ) → ℝ}
    (hU : ∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v))
    (F : (Fin 2 → ℤ) → ℝ) (hF : ∀ x ∉ K, (zd 2).laplacian F x = 0)
    (hFa : ∃ C : ℝ, ∀ x, |F x - potentialKernel 2 x| ≤ C) (x : Fin 2 → ℤ) :
    K.inf' hK F ≤ F x - U x ∧ F x - U x ≤ K.sup' hK F := by
  rw [(ExternalHarmonicMeasure.external_harmonic_measure_exists K hK).2.2 z₀ hz₀ U hU F hF hFa x,
    ExternalHarmonicMeasure.hitExp_eq_sum K hK F x]
  have hp := ExternalHarmonicMeasure.sum_hitProb K hK x
  constructor
  · calc K.inf' hK F = ∑ z ∈ K, K.inf' hK F * zdHitProb 2 (K : Set (Fin 2 → ℤ)) x z := by
          rw [← Finset.mul_sum, hp, mul_one]
      _ ≤ ∑ z ∈ K, F z * zdHitProb 2 (K : Set (Fin 2 → ℤ)) x z :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (Finset.inf'_le F hz)
            (ExternalHarmonicMeasure.hitProb_nonneg _ x z)
  · calc ∑ z ∈ K, F z * zdHitProb 2 (K : Set (Fin 2 → ℤ)) x z
        ≤ ∑ z ∈ K, K.sup' hK F * zdHitProb 2 (K : Set (Fin 2 → ℤ)) x z :=
          Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (Finset.le_sup' F hz)
            (ExternalHarmonicMeasure.hitProb_nonneg _ x z)
      _ = K.sup' hK F := by rw [← Finset.mul_sum, hp, mul_one]

/-! ### Harmonic measure of a subset, and translation (lines 392-393 and 436-438) -/

/-- FILL (lines 436-437): for `z ∈ A ⊆ K`, "a walk that first hits `K` at `z` also first hits `A` at `z`", so
`P_y{X_{τ_K} = z} ≤ P_y{X_{τ_A} = z}`. Along such a walk `τ_A ≤ τ_K` (the walk is in `A` at time `τ_K`) and
`τ_K ≤ τ_A` (`A ⊆ K`). -/
theorem zdHitProb_le_of_subset {A K : Set (Fin 2 → ℤ)} (hAK : A ⊆ K) {z : Fin 2 → ℤ} (hz : z ∈ A)
    (y : Fin 2 → ℤ) : zdHitProb 2 K y z ≤ zdHitProb 2 A y z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold zdHitProb
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  obtain ⟨hτ, hX⟩ := hω
  have h1 : Digraph.hitTime A ((zd 2).walkPath y ω) ≤ Digraph.hitTime K ((zd 2).walkPath y ω) := by
    have h := Digraph.hitT_le_of_mem A ((zd 2).walkPath y ω) (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat
      (by rw [hX]; exact hz)
    rwa [ENat.coe_toNat hτ] at h
  have heq := le_antisymm h1 (FiniteVolume.hitTime_mono hAK _)
  exact ⟨by rw [heq]; exact hτ, by rw [heq]; exact hX⟩

/-- Lines 437-438, "Letting its starting point tend to infinity, we get `ℋ_K(0) ≤ ℋ_A(0)`": for `z ∈ A ⊆ K`,
`ℋ_K(z) ≤ ℋ_A(z)`, from `zdHitProb_le_of_subset` and the limits of part (a) of `l.external-harmonic-measure-exists`. -/
theorem extHarmonicMeasure_le_of_subset {A K : Finset (Fin 2 → ℤ)} (hAK : A ⊆ K) {z : Fin 2 → ℤ} (hz : z ∈ A) :
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z ≤ extHarmonicMeasure (A : Set (Fin 2 → ℤ)) z :=
  le_of_tendsto_of_tendsto'
    ((ExternalHarmonicMeasure.external_harmonic_measure_exists K ⟨z, hAK hz⟩).1.1 z (hAK hz))
    ((ExternalHarmonicMeasure.external_harmonic_measure_exists A ⟨z, hz⟩).1.1 z hz)
    fun y => zdHitProb_le_of_subset (Finset.coe_subset.2 hAK) (Finset.mem_coe.2 hz) y

/-- FILL (lines 392-393, "By translation"): `P_{y + x}{X_{τ_{K + x}} = z + x} = P_y{X_{τ_K} = z}`, where
`K + x = {w | w - x ∈ K}`; the walk from `y + x` is the walk from `y` shifted by `x` (`KilledGreenFacts.walkPath_add`). -/
theorem zdHitProb_translate (K : Set (Fin 2 → ℤ)) (x y z : Fin 2 → ℤ) :
    zdHitProb 2 {w | w - x ∈ K} (y + x) (z + x) = zdHitProb 2 K y z := by
  unfold zdHitProb
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq, KilledGreenFacts.walkPath_add_fun, KilledGreenFacts.hitTime_translate,
    add_left_inj]

/-- FILL (lines 392-393, "By translation we may take `x = 0`"): for `x ∈ K`, `ℋ_{K - x}(0) = ℋ_K(x)`, from
`zdHitProb_translate` and the limit of part (a) of `l.external-harmonic-measure-exists` for `K`. -/
theorem extHarmonicMeasure_translate (K : Finset (Fin 2 → ℤ)) {x : Fin 2 → ℤ} (hx : x ∈ K) :
    extHarmonicMeasure ((K.image fun w => w - x : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 =
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x := by
  have hset : {w : Fin 2 → ℤ | w - x ∈ ((K.image fun w => w - x : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))} =
      (K : Set (Fin 2 → ℤ)) := by
    ext w
    simp
  have h1 : ∀ y, zdHitProb 2 (K : Set (Fin 2 → ℤ)) (y + x) x =
      zdHitProb 2 ((K.image fun w => w - x : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) y 0 := fun y => by
    rw [← zdHitProb_translate _ x y 0, hset, zero_add]
  have hlim := ((ExternalHarmonicMeasure.external_harmonic_measure_exists K ⟨x, hx⟩).1.1 x hx).comp
    (add_left_injective x).tendsto_cofinite
  unfold extHarmonicMeasure
  exact (hlim.congr fun y => h1 y).limUnder_eq

/-- FILL (line 394, `y_1 = 0`): a site of `ℤ²` with `|z| < 1` is the origin. -/
theorem eq_zero_of_zdNorm_lt_one {z : Fin 2 → ℤ} (h : zdNorm z < 1) : z = 0 := by
  have hsq := PotentialKernel.zdNorm_sq z
  have h0 := PotentialKernel.zdNorm_nonneg' z
  have h1 : ((z 0 : ℤ) : ℝ) ^ 2 + ((z 1 : ℤ) : ℝ) ^ 2 < 1 := by nlinarith
  have h2 : z 0 ^ 2 + z 1 ^ 2 < 1 := by exact_mod_cast h1
  have h3 : z 0 ^ 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  have h4 : z 1 ^ 2 = 0 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
  funext i
  fin_cases i
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
  · exact pow_eq_zero_iff (two_ne_zero) |>.1 h4

/-! ### The arcsine masses and the integral form of `F` (lines 395-406) -/

/-- Line 404, "Since `μ_{0,n}` has no atoms": almost every `t` under `μ_{0,n}` lies in `(0, n)` and is not an integer
(`ArcsinePotential.ae_mem_Ioo`, and `ArcsinePotential.ae_ne` at the countably many integers). -/
theorem ae_mem_Ioo_ne_nat (n : ℝ) : ∀ᵐ t ∂arcsineLaw 0 n, t ∈ Ioo 0 n ∧ ∀ k : ℕ, t ≠ k := by
  filter_upwards [ArcsinePotential.ae_mem_Ioo 0 n, ae_all_iff.2 fun k : ℕ => ArcsinePotential.ae_ne 0 n k]
    with t h1 h2
  exact ⟨h1, h2⟩

/-- For `0 < t < n`, the index `j = ⌊t⌋ + 1` of `y(t) = y_j` (line 404) is in `{1, …, n}`. -/
theorem floor_add_one_mem {n : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) n) : ⌊t⌋₊ + 1 ∈ Finset.Icc 1 n := by
  have h : ⌊t⌋₊ < n := (Nat.floor_lt ht.1.le).2 ht.2
  rw [Finset.mem_Icc]
  omega

/-- For `t ≥ 0` and `j = ⌊t⌋ + 1`: `j - 1 ≤ t < j` (line 404). -/
theorem floor_bounds {t : ℝ} (ht : 0 ≤ t) : (((⌊t⌋₊ + 1 : ℕ) : ℝ) - 1 ≤ t ∧ t < ((⌊t⌋₊ + 1 : ℕ) : ℝ)) := by
  push_cast
  exact ⟨by linarith [Nat.floor_le ht], Nat.lt_floor_add_one t⟩

/-- Line 404: a real `t ≥ 0` that is not an integer lies in `[j - 1, j]` (`j ≥ 1`) exactly for `j = ⌊t⌋ + 1`; so
`y(t) = y_j` for `j - 1 < t < j`. -/
theorem mem_Icc_iff_eq_floor {t : ℝ} (ht : 0 ≤ t) (hnat : ∀ k : ℕ, t ≠ k) {j : ℕ} (hj : 1 ≤ j) :
    t ∈ Icc ((j : ℝ) - 1) j ↔ j = ⌊t⌋₊ + 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    have hj' : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj, Nat.cast_one]
    have h1' : ((j - 1 : ℕ) : ℝ) ≤ t := by rw [hj']; exact h1
    have h2' : t < ((j - 1 : ℕ) : ℝ) + 1 := by
      rw [hj']
      have := lt_of_le_of_ne h2 (hnat j)
      linarith
    have := (Nat.floor_eq_iff ht).2 ⟨h1', h2'⟩
    omega
  · rintro rfl
    obtain ⟨h1, h2⟩ := floor_bounds ht
    exact ⟨h1, h2.le⟩

/-- Lines 402-405: for `g : ℕ → ℝ`, `t ↦ g(⌊t⌋ + 1)` is integrable under `μ_{0,n}` and
`∫ g(⌊t⌋ + 1) μ_{0,n}(dt) = ∑_{j=1}^n μ_{0,n}([j - 1, j]) g(j)`: almost every `t` is in `(0, n)` and is not an integer
(`μ_{0,n}` has no atoms), and then it lies in `[j - 1, j]` for exactly one `j`, `j = ⌊t⌋ + 1`. With `g = 1` the masses
add up to one (`sum_masses`), and with `g(j) = a(w - y_j)` this is `F(w) = ∫ a(w - y(t)) μ_{0,n}(dt)`
(`beurlingF_eq_integral`). -/
theorem integral_floor_step {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    Integrable (fun t : ℝ => g (⌊t⌋₊ + 1)) (arcsineLaw 0 n) ∧
      ∫ t, g (⌊t⌋₊ + 1) ∂arcsineLaw 0 n =
        ∑ j ∈ Finset.Icc 1 n, (arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j) * g j := by
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) (Nat.cast_pos.2 hn)
  have hae : (fun t : ℝ => g (⌊t⌋₊ + 1)) =ᵐ[arcsineLaw 0 n]
      fun t => ∑ j ∈ Finset.Icc 1 n, (Icc ((j : ℝ) - 1) j).indicator (fun _ => g j) t := by
    filter_upwards [ae_mem_Ioo_ne_nat (n : ℝ)] with t ⟨ht, hnat⟩
    rw [Finset.sum_eq_single (⌊t⌋₊ + 1)]
    · rw [indicator_of_mem ((mem_Icc_iff_eq_floor ht.1.le hnat (by omega)).2 rfl)]
    · intro j hj hne
      exact indicator_of_notMem
        (fun h => hne ((mem_Icc_iff_eq_floor ht.1.le hnat (Finset.mem_Icc.1 hj).1).1 h)) _
    · intro h
      exact absurd (floor_add_one_mem ht) h
  have hint : ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun t => (Icc ((j : ℝ) - 1) j).indicator (fun _ => g j) t) (arcsineLaw 0 n) :=
    fun j _ => (integrable_const (g j)).indicator measurableSet_Icc
  refine ⟨(integrable_finsetSum _ hint).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]

/-- Line 402, "the masses add up to one": `∑_{j=1}^n μ_{0,n}([j - 1, j]) = 1` (the case `g = 1` of
`integral_floor_step`). -/
theorem sum_masses {n : ℕ} (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, (arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j) = 1 := by
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) (Nat.cast_pos.2 hn)
  have h := (integral_floor_step hn fun _ => (1 : ℝ)).2
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h.symm

/-- The function `F(w) = ∑_{j=1}^n μ_{0,n}([j - 1, j]) a(w - y_j)` of the proof of `t.beurling` (lines 395-401), for
points `y_1, …, y_n` (`y : ℕ → ℤ²`, used at `1 ≤ j ≤ n`). -/
noncomputable def beurlingF (n : ℕ) (y : ℕ → Fin 2 → ℤ) (w : Fin 2 → ℤ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 n, (arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j) * potentialKernel 2 (w - y j)

/-- Lines 403-405: `F(w) = ∫ a(w - y(t)) μ_{0,n}(dt)` with `y(t) = y_{⌊t⌋ + 1}`, and the integrand is integrable. -/
theorem beurlingF_eq_integral {n : ℕ} (hn : 1 ≤ n) (y : ℕ → Fin 2 → ℤ) (w : Fin 2 → ℤ) :
    Integrable (fun t : ℝ => potentialKernel 2 (w - y (⌊t⌋₊ + 1))) (arcsineLaw 0 n) ∧
      beurlingF n y w = ∫ t, potentialKernel 2 (w - y (⌊t⌋₊ + 1)) ∂arcsineLaw 0 n := by
  obtain ⟨hI, hE⟩ := integral_floor_step hn fun j => potentialKernel 2 (w - y j)
  exact ⟨hI, hE.symm⟩

/-- Line 402, "`F` is harmonic off `A`", `A = {y_1, …, y_n}`: from `Δa = δ_0`
(`PotentialKernel.laplacian_potentialKernel`), `ΔF(w) = ∑_j μ_{0,n}([j - 1, j]) δ_0(w - y_j) = 0` for `w ∉ A`. -/
theorem laplacian_beurlingF (n : ℕ) (y : ℕ → Fin 2 → ℤ) {w : Fin 2 → ℤ}
    (hw : w ∉ (Finset.Icc 1 n).image y) : (zd 2).laplacian (beurlingF n y) w = 0 := by
  rw [zd_laplacian_apply]
  have h : ∀ i : Fin 2, beurlingF n y (w + Pi.single i 1) + beurlingF n y (w - Pi.single i 1) -
      2 * beurlingF n y w = ∑ j ∈ Finset.Icc 1 n, (arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j) *
        (potentialKernel 2 (w - y j + Pi.single i 1) + potentialKernel 2 (w - y j - Pi.single i 1) -
          2 * potentialKernel 2 (w - y j)) := by
    intro i
    simp only [beurlingF, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show w + Pi.single i 1 - y j = w - y j + Pi.single i 1 by abel,
      show w - Pi.single i 1 - y j = w - y j - Pi.single i 1 by abel]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← Finset.mul_sum, ← zd_laplacian_apply 2 (potentialKernel 2) (w - y j),
    PotentialKernel.laplacian_potentialKernel,
    if_neg (sub_ne_zero.2 fun h => hw (by rw [h]; exact Finset.mem_image_of_mem y hj)), mul_zero]

/-- Lines 402-403, "`F - a` is bounded": since the masses add up to one,
`F(w) - a(w) = ∑_j μ_{0,n}([j - 1, j]) [a(w - y_j) - a(w)]`, which tends to `0` as `|w| → ∞` by
`eq:potential-translates-vanish` (`ExternalHarmonicMeasure.translates_vanish`). -/
theorem beurlingF_sub_bounded {n : ℕ} (hn : 1 ≤ n) (y : ℕ → Fin 2 → ℤ) :
    ∃ C : ℝ, ∀ w, |beurlingF n y w - potentialKernel 2 w| ≤ C := by
  have hsum := sum_masses hn
  have h : Tendsto (fun w => ∑ j ∈ Finset.Icc 1 n, (arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j) *
      (potentialKernel 2 (w - y j) - potentialKernel 2 w)) cofinite (𝓝 0) := by
    have := tendsto_finsetSum (Finset.Icc 1 n) fun j _ =>
      (ExternalHarmonicMeasure.translates_vanish (y j)).const_mul
        ((arcsineLaw 0 n).real (Icc ((j : ℝ) - 1) j))
    simp only [mul_zero, Finset.sum_const_zero] at this
    exact this
  refine ExternalHarmonicMeasure.bounded_of_tendsto_zero (h.congr fun w => ?_)
  simp only [beurlingF, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]

/-! ### The bounds on `F` (lines 408-429) -/

/-- Lines 408-418, the lower bound on `A`: for `v ∈ A = {y_1, …, y_n}`,
`F(v) ≥ (1/2π) log(n/4) + κ - 4C₁/√n`. For almost every `t` (in `(0, n)`, not an integer, `t ≠ |v|`), with
`j = ⌊t⌋ + 1` and `r = ||v| - t| > 0`, `||y_j| - t| < 1` gives `r ≤ |v - y_j| + 1`, and the first assertion of
`l.kernel-log-error` (`hker`, constant `C₁ ≥ 0`) bounds `a(v - y(t))` below. Since `0 ≤ |v| < n`, integrating with
`l.arcsine-potential`(a) (`∫ log||v| - t| μ_{0,n}(dt) = log(n/4)`) and `l.arcsine-log-error`
(`∫ log(1 + 1/||v| - t|) μ_{0,n}(dt) ≤ 4/√n`) gives the bound. -/
theorem beurlingF_lower {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hker : ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ, r ≤ zdNorm z + 2 →
      (1 / (2 * π)) * Real.log r + potentialKappa - C₁ * Real.log (1 + 1 / r) ≤ potentialKernel 2 z)
    {n : ℕ} (hn : 1 ≤ n) {y : ℕ → Fin 2 → ℤ}
    (hy : ∀ j, 1 ≤ j → j ≤ n → (j : ℝ) - 1 ≤ zdNorm (y j) ∧ zdNorm (y j) < j)
    {v : Fin 2 → ℤ} (hv : v ∈ (Finset.Icc 1 n).image y) :
    (1 / (2 * π)) * Real.log (n / 4) + potentialKappa - 4 * C₁ / Real.sqrt n ≤ beurlingF n y v := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) hn0
  obtain ⟨j₀, hj₀, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨hj₀1, hj₀n⟩ := Finset.mem_Icc.1 hj₀
  set s := zdNorm (y j₀) with hs_def
  have hs : s ∈ Icc (0 : ℝ) n :=
    ⟨BallExit.zdNorm_nonneg _, ((hy j₀ hj₀1 hj₀n).2.trans_le (by exact_mod_cast hj₀n)).le⟩
  obtain ⟨hIF, hF⟩ := beurlingF_eq_integral hn y (y j₀)
  obtain ⟨hIlog, -, hElog⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 s
  obtain ⟨hIerr, hEerr⟩ := arcsine_log_error hn0 s
  have hlog : ∫ t, Real.log |s - t| ∂arcsineLaw 0 n = Real.log (n / 4) := by
    rw [hElog hs, sub_zero]
  have hpt : ∀ᵐ t ∂arcsineLaw 0 n, (1 / (2 * π)) * Real.log |s - t| + potentialKappa -
      C₁ * Real.log (1 + 1 / |s - t|) ≤ potentialKernel 2 (y j₀ - y (⌊t⌋₊ + 1)) := by
    filter_upwards [ae_mem_Ioo_ne_nat (n : ℝ), ArcsinePotential.ae_ne 0 n s] with t htn hts
    have ht := htn.1
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 (floor_add_one_mem ht)
    obtain ⟨ht1, ht2⟩ := floor_bounds ht.1.le
    obtain ⟨hy1, hy2⟩ := hy _ hj1 hjn
    have hr : 0 < |s - t| := abs_pos.2 (sub_ne_zero.2 hts.symm)
    have e1 : s ≤ zdNorm (y j₀ - y (⌊t⌋₊ + 1)) + zdNorm (y (⌊t⌋₊ + 1)) := by
      have := PolynomialGrowth.zdNorm_add_le' (y j₀ - y (⌊t⌋₊ + 1)) (y (⌊t⌋₊ + 1))
      rwa [sub_add_cancel] at this
    have e2 : zdNorm (y (⌊t⌋₊ + 1)) ≤ zdNorm (y j₀ - y (⌊t⌋₊ + 1)) + s := by
      have := PolynomialGrowth.zdNorm_add_le' (y (⌊t⌋₊ + 1) - y j₀) (y j₀)
      rwa [sub_add_cancel, ← neg_sub, KilledGreen.zdNorm_neg] at this
    have hrle : |s - t| ≤ zdNorm (y j₀ - y (⌊t⌋₊ + 1)) + 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact hker _ hr _ (by linarith)
  have hIlow : Integrable (fun t => (1 / (2 * π)) * Real.log |s - t| + potentialKappa -
      C₁ * Real.log (1 + 1 / |s - t|)) (arcsineLaw 0 n) :=
    ((hIlog.const_mul _).add (integrable_const _)).sub (hIerr.const_mul _)
  have hint : ∫ t, ((1 / (2 * π)) * Real.log |s - t| + potentialKappa -
      C₁ * Real.log (1 + 1 / |s - t|)) ∂arcsineLaw 0 n =
      (1 / (2 * π)) * Real.log (n / 4) + potentialKappa -
        C₁ * ∫ t, Real.log (1 + 1 / |s - t|) ∂arcsineLaw 0 n := by
    have hI1 : Integrable (fun t => (1 / (2 * π)) * Real.log |s - t| + potentialKappa) (arcsineLaw 0 n) :=
      (hIlog.const_mul _).add (integrable_const _)
    have hI2 : Integrable (fun t => C₁ * Real.log (1 + 1 / |s - t|)) (arcsineLaw 0 n) := hIerr.const_mul _
    have hI3 : Integrable (fun t => (1 / (2 * π)) * Real.log |s - t|) (arcsineLaw 0 n) := hIlog.const_mul _
    rw [integral_sub hI1 hI2, integral_add hI3 (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const, hlog]
    simp
  have hmono := integral_mono_ae hIlow hIF hpt
  have hC : C₁ * ∫ t, Real.log (1 + 1 / |s - t|) ∂arcsineLaw 0 n ≤ C₁ * (4 / Real.sqrt n) :=
    mul_le_mul_of_nonneg_left hEerr hC₁
  have e : 4 * C₁ / Real.sqrt n = C₁ * (4 / Real.sqrt n) := by ring
  rw [hF]
  linarith

/-- Lines 420-429, the upper bound at the neighbours of the origin: for `|u| = 1`,
`F(u) ≤ (1/2π) log(n/4) + κ + 4C₁/√n`. For almost every `t ∈ (0, n)`, with `j = ⌊t⌋ + 1`, `||u - y_j| - t| < 2`
because `|u| = 1` and `||y_j| - t| < 1`, and the second assertion of `l.kernel-log-error` (`hker`) with `r = t` bounds
`a(u - y(t))` above. Integrating with `l.arcsine-potential`(a) at `s = 0` and `l.arcsine-log-error` at `s = 0` gives the
bound. -/
theorem beurlingF_upper {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hker : ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ, |zdNorm z - r| ≤ 2 →
      |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤ C₁ * Real.log (1 + 1 / r))
    {n : ℕ} (hn : 1 ≤ n) {y : ℕ → Fin 2 → ℤ}
    (hy : ∀ j, 1 ≤ j → j ≤ n → (j : ℝ) - 1 ≤ zdNorm (y j) ∧ zdNorm (y j) < j)
    {u : Fin 2 → ℤ} (hu : zdNorm u = 1) :
    beurlingF n y u ≤ (1 / (2 * π)) * Real.log (n / 4) + potentialKappa + 4 * C₁ / Real.sqrt n := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  haveI := ArcsinePotential.isProbabilityMeasure_arcsineLaw (α := 0) (β := (n : ℝ)) hn0
  obtain ⟨hIF, hF⟩ := beurlingF_eq_integral hn y u
  obtain ⟨hIlog, -, hElog⟩ := ArcsinePotential.arcsine_potential_a circle_identity hn0 0
  obtain ⟨hIerr, hEerr⟩ := arcsine_log_error hn0 0
  have hlog : ∫ t, Real.log |0 - t| ∂arcsineLaw 0 n = Real.log (n / 4) := by
    rw [hElog ⟨le_rfl, hn0.le⟩, sub_zero]
  have hpt : ∀ᵐ t ∂arcsineLaw 0 n, potentialKernel 2 (u - y (⌊t⌋₊ + 1)) ≤
      (1 / (2 * π)) * Real.log |0 - t| + potentialKappa + C₁ * Real.log (1 + 1 / |0 - t|) := by
    filter_upwards [ae_mem_Ioo_ne_nat (n : ℝ)] with t htn
    have ht := htn.1
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 (floor_add_one_mem ht)
    obtain ⟨ht1, ht2⟩ := floor_bounds ht.1.le
    obtain ⟨hy1, hy2⟩ := hy _ hj1 hjn
    have e1 : zdNorm (u - y (⌊t⌋₊ + 1)) ≤ zdNorm u + zdNorm (y (⌊t⌋₊ + 1)) :=
      PolynomialGrowth.zdNorm_sub_le' _ _
    have e2 : zdNorm (y (⌊t⌋₊ + 1)) ≤ zdNorm u + zdNorm (u - y (⌊t⌋₊ + 1)) := by
      have := PolynomialGrowth.zdNorm_sub_le' u (u - y (⌊t⌋₊ + 1))
      rwa [sub_sub_cancel] at this
    have h := hker t ht.1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [zero_sub, abs_neg, abs_of_pos ht.1]
    linarith [(abs_le.1 h).2]
  have hIup : Integrable (fun t => (1 / (2 * π)) * Real.log |0 - t| + potentialKappa +
      C₁ * Real.log (1 + 1 / |0 - t|)) (arcsineLaw 0 n) :=
    ((hIlog.const_mul _).add (integrable_const _)).add (hIerr.const_mul _)
  have hint : ∫ t, ((1 / (2 * π)) * Real.log |0 - t| + potentialKappa +
      C₁ * Real.log (1 + 1 / |0 - t|)) ∂arcsineLaw 0 n =
      (1 / (2 * π)) * Real.log (n / 4) + potentialKappa +
        C₁ * ∫ t, Real.log (1 + 1 / |0 - t|) ∂arcsineLaw 0 n := by
    have hI1 : Integrable (fun t => (1 / (2 * π)) * Real.log |0 - t| + potentialKappa) (arcsineLaw 0 n) :=
      (hIlog.const_mul _).add (integrable_const _)
    have hI2 : Integrable (fun t => C₁ * Real.log (1 + 1 / |0 - t|)) (arcsineLaw 0 n) := hIerr.const_mul _
    have hI3 : Integrable (fun t => (1 / (2 * π)) * Real.log |0 - t|) (arcsineLaw 0 n) := hIlog.const_mul _
    rw [integral_add hI1 hI2, integral_add hI3 (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const, hlog]
    simp
  have hmono := integral_mono_ae hIF hIup hpt
  have hC : C₁ * ∫ t, Real.log (1 + 1 / |0 - t|) ∂arcsineLaw 0 n ≤ C₁ * (4 / Real.sqrt n) :=
    mul_le_mul_of_nonneg_left hEerr hC₁
  have e : 4 * C₁ / Real.sqrt n = C₁ * (4 / Real.sqrt n) := by ring
  rw [hF]
  linarith

/-! ### `t.beurling` (lines 370-439) -/

/-- The proof of `t.beurling` with `x = 0` (lines 393-438), for a constant `C₁ ≥ 0` with the two assertions of
`l.kernel-log-error` (`hker`): if for every `1 ≤ j ≤ n` the set `K` has a point `y_j` with `j - 1 ≤ |y_j| < j`, then
`ℋ_K(0) ≤ 32C₁/√n`. With `A = {y_1, …, y_n} ∋ y_1 = 0` and `F` as in lines 397-401 (`beurlingF`), `F` is harmonic off
`A` and `F - a` is bounded (`laplacian_beurlingF`, `beurlingF_sub_bounded`), so `eq:external-potential-comparison`
gives `U_A(u) ≤ F(u) - min_A F ≤ 8C₁/√n` for `u ∼ 0` (lines 430-431, with `beurlingF_lower` and `beurlingF_upper`).
By part (b) of `l.external-harmonic-measure-exists`, `ℋ_A(0) = Δ U_A(0)` is the sum of `U_A` over the four neighbours
of the origin (lines 431-434), so `ℋ_A(0) ≤ 32C₁/√n`, and `ℋ_K(0) ≤ ℋ_A(0)` (lines 436-438,
`extHarmonicMeasure_le_of_subset`). -/
theorem beurling_zero {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hker : ∀ r : ℝ, 0 < r → ∀ z : Fin 2 → ℤ,
      (r ≤ zdNorm z + 2 →
        (1 / (2 * π)) * Real.log r + potentialKappa - C₁ * Real.log (1 + 1 / r) ≤ potentialKernel 2 z) ∧
      (|zdNorm z - r| ≤ 2 →
        |potentialKernel 2 z - (1 / (2 * π)) * Real.log r - potentialKappa| ≤ C₁ * Real.log (1 + 1 / r)))
    {n : ℕ} (hn : 1 ≤ n) (K : Finset (Fin 2 → ℤ))
    (hK : ∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ y ∈ K, (j : ℝ) - 1 ≤ zdNorm y ∧ zdNorm y < j) :
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) 0 ≤ 32 * C₁ / Real.sqrt n := by
  choose! y hyK hy using hK
  set A := (Finset.Icc 1 n).image y with hA_def
  have hy10 : y 1 = 0 := eq_zero_of_zdNorm_lt_one (by simpa using (hy 1 le_rfl hn).2)
  have hA0 : (0 : Fin 2 → ℤ) ∈ A := hy10 ▸ Finset.mem_image_of_mem y (Finset.mem_Icc.2 ⟨le_rfl, hn⟩)
  have hAK : A ⊆ K := Finset.image_subset_iff.2 fun j hj =>
    hyK j (Finset.mem_Icc.1 hj).1 (Finset.mem_Icc.1 hj).2
  have hAne : A.Nonempty := ⟨0, hA0⟩
  set U : (Fin 2 → ℤ) → ℝ := fun x =>
    ∑ v ∈ A, extHarmonicMeasure (A : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ A, extHarmonicMeasure (A : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v) with hU_def
  have hU : ∀ x, U x = ∑ v ∈ A, extHarmonicMeasure (A : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ A, extHarmonicMeasure (A : Set (Fin 2 → ℤ)) v * potentialKernel 2 (0 - v) := fun _ => rfl
  have hmin : (1 / (2 * π)) * Real.log (n / 4) + potentialKappa - 4 * C₁ / Real.sqrt n ≤
      A.inf' hAne (beurlingF n y) :=
    Finset.le_inf' _ _ fun v hv => beurlingF_lower hC₁ (fun r hr z => (hker r hr z).1) hn hy hv
  have hcomp : ∀ u : Fin 2 → ℤ, zdNorm u = 1 → U u ≤ 8 * C₁ / Real.sqrt n := by
    intro u hu
    have h1 := (external_potential_comparison A hAne hA0 hU (beurlingF n y)
      (fun x hx => laplacian_beurlingF n y hx) (beurlingF_sub_bounded hn y) u).1
    have h3 := beurlingF_upper hC₁ (fun r hr z => (hker r hr z).2) hn hy hu
    have e : 8 * C₁ / Real.sqrt n = 4 * C₁ / Real.sqrt n + 4 * C₁ / Real.sqrt n := by ring
    linarith
  obtain ⟨-, hzero, -, hlap, -⟩ :=
    (ExternalHarmonicMeasure.external_harmonic_measure_exists A hAne).2.1 0 hA0 U hU
  have hHA : extHarmonicMeasure (A : Set (Fin 2 → ℤ)) 0 ≤ 32 * C₁ / Real.sqrt n := by
    rw [← hlap 0 hA0, zd_laplacian_apply, Fin.sum_univ_two, hzero 0 hA0, zero_add, zero_add, zero_sub, zero_sub]
    have e : ∀ i : Fin 2, zdNorm (Pi.single i (1 : ℤ) : Fin 2 → ℤ) = 1 := PolynomialGrowth.zdNorm_single
    have e' : ∀ i : Fin 2, zdNorm (-(Pi.single i (1 : ℤ)) : Fin 2 → ℤ) = 1 := fun i => by
      rw [KilledGreen.zdNorm_neg, e]
    have h1 := hcomp _ (e 0)
    have h2 := hcomp _ (e' 0)
    have h3 := hcomp _ (e 1)
    have h4 := hcomp _ (e' 1)
    have e32 : 32 * C₁ / Real.sqrt n = 4 * (8 * C₁ / Real.sqrt n) := by ring
    linarith
  exact (extHarmonicMeasure_le_of_subset hAK hA0).trans hHA

/-- `t.beurling` (lines 370-382, proof lines 388-439), the discrete Beurling estimate: there is an absolute constant
`C` such that, for every integer `n ≥ 1`, every finite `K ⊂ ℤ²` and every `x ∈ K`, if for every integer `1 ≤ j ≤ n` the
set `K` contains a point whose distance from `x` is at least `j - 1` and less than `j`, then `ℋ_K(x) ≤ C/√n`. The body
of the statement `t_beurling`. By translation (`extHarmonicMeasure_translate`, lines 392-393) this is
`beurling_zero` for `K - x`, with `C = 32C₁` and `C₁ = 2C₀ + 2/π` the constant of `l.kernel-log-error` (line 361). -/
theorem beurling : ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ K : Finset (Fin 2 → ℤ), ∀ x ∈ K,
    (∀ j : ℕ, 1 ≤ j → j ≤ n → ∃ y ∈ K, (j : ℝ) - 1 ≤ zdNorm (y - x) ∧ zdNorm (y - x) < j) →
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C / Real.sqrt n := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_kernel_log_two_add
  have hC₁ : 0 ≤ 2 * C₀ + 2 / π := by positivity
  refine ⟨32 * (2 * C₀ + 2 / π), fun n hn K x hx hK => ?_⟩
  rw [← extHarmonicMeasure_translate K hx]
  refine beurling_zero hC₁ (fun r hr z => kernel_log_error_of_two_add hC₀ h₀ hr z) hn _ fun j hj1 hjn => ?_
  obtain ⟨y, hyK, h1, h2⟩ := hK j hj1 hjn
  exact ⟨y - x, Finset.mem_image_of_mem _ hyK, h1, h2⟩

/-! ### `c.beurling-connected` (lines 458-482) -/

/-- Line 478, "one step changes the distance from `x` by at most one": if `b` is a neighbour of `a`, then
`|b - x| ≤ |a - x| + 1` (`DiscreteHarnack.zdNorm_le_of_adj` for the neighbours `a - x`, `b - x`). -/
theorem zdNorm_sub_le_of_adj {a b : Fin 2 → ℤ} (h : (zd 2).Adj a b) (x : Fin 2 → ℤ) :
    zdNorm (b - x) ≤ zdNorm (a - x) + 1 := by
  apply DiscreteHarnack.zdNorm_le_of_adj
  rw [zd_adj_iff] at h ⊢
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h

/-- Lines 474-478: let `p` be a nearest-neighbour path in `K` from `x` to `w`, and `j ≥ 1` with `|w - x| ≥ j - 1`. The
path has a first point at distance at least `j - 1` from `x`, and this point lies at distance less than `j` from `x`,
because one step changes the distance from `x` by at most one (`zdNorm_sub_le_of_adj`). -/
theorem exists_mem_of_walk {K : Set (Fin 2 → ℤ)} {x w : Fin 2 → ℤ} {hx : x ∈ K} {hw : w ∈ K}
    (p : ((zdGraph 2).induce K).Walk ⟨x, hx⟩ ⟨w, hw⟩) {j : ℕ} (hj : 1 ≤ j)
    (hjw : (j : ℝ) - 1 ≤ zdNorm (w - x)) :
    ∃ y ∈ K, (j : ℝ) - 1 ≤ zdNorm (y - x) ∧ zdNorm (y - x) < j := by
  classical
  have hex : ∃ i, (j : ℝ) - 1 ≤ zdNorm ((p.getVert i).1 - x) :=
    ⟨p.length, by rw [p.getVert_length]; exact hjw⟩
  refine ⟨(p.getVert (Nat.find hex)).1, (p.getVert (Nat.find hex)).2, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0, p.getVert_zero, sub_self]
    have hz : zdNorm (0 : Fin 2 → ℤ) = 0 := by simp [zdNorm]
    rw [hz]
    exact_mod_cast hj
  · have hprev := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    have hle : Nat.find hex ≤ p.length := Nat.find_min' hex (by rw [p.getVert_length]; exact hjw)
    have hadj := p.adj_getVert_succ (i := Nat.find hex - 1) (by omega)
    rw [Nat.sub_add_cancel hpos] at hadj
    have hstep := zdNorm_sub_le_of_adj (a := (p.getVert (Nat.find hex - 1)).1)
      (b := (p.getVert (Nat.find hex)).1) hadj x
    push Not at hprev
    linarith

/-- `c.beurling-connected` (lines 458-468, proof lines 470-482): there is an absolute constant `C` such that, for every
finite connected `K ⊂ ℤ²` and every `x ∈ K`, `ℋ_K(x) ≤ C (1 + diam(K))^{-1/2}`. The body of the statement
`c_beurling_connected`. Choose `w ∈ K` with `|w - x| ≥ diam(K)/2` (lines 471-473), let `n = ⌊|w - x|⌋ + 1`, take the
points required by `t.beurling` on a nearest-neighbour path from `x` to `w` (`exists_mem_of_walk`, lines 474-478); then
`ℋ_K(x) ≤ C/√n` (line 479), and `n ≥ max{1, diam(K)/2} ≥ (1 + diam(K))/4` (line 480) gives the bound with the
constant `2 max(C, 0)` ("after increasing `C`", line 481). -/
theorem beurling_connected : ∃ C : ℝ, ∀ K : Finset (Fin 2 → ℤ), IsZdConnected (K : Set (Fin 2 → ℤ)) → ∀ x ∈ K,
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, hC⟩ := beurling
  refine ⟨2 * max C 0, fun K hK x hx => ?_⟩
  obtain ⟨w, hw, hwx⟩ : ∃ w ∈ K, zdDiam K / 2 ≤ zdNorm (w - x) := by
    obtain ⟨y, hy, z, hz, hyz⟩ := exists_zdNorm_sub_eq_zdDiam ⟨x, hx⟩
    by_contra hcon
    push Not at hcon
    have h1 := hcon y hy
    have h2 := hcon z hz
    have h3 : zdNorm (y - z) ≤ zdNorm (y - x) + zdNorm (z - x) := by
      have := PolynomialGrowth.zdNorm_sub_le' (y - x) (z - x)
      rwa [sub_sub_sub_cancel_right] at this
    linarith
  obtain ⟨p⟩ := hK.preconnected ⟨x, hx⟩ ⟨w, hw⟩
  set n := ⌊zdNorm (w - x)⌋₊ + 1 with hn_def
  have hn : 1 ≤ n := by omega
  have hfl : (⌊zdNorm (w - x)⌋₊ : ℝ) ≤ zdNorm (w - x) := Nat.floor_le (BallExit.zdNorm_nonneg _)
  have hlt : zdNorm (w - x) < n := by
    rw [hn_def]
    push_cast
    exact Nat.lt_floor_add_one _
  have hH := hC n hn K x hx fun j hj1 hjn => exists_mem_of_walk p hj1 (by
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    rw [hn_def] at this
    push_cast at this
    linarith)
  have hD : 0 ≤ zdDiam K := NNReal.coe_nonneg _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 1 + zdDiam K ≤ 4 * n := by linarith
  have hsq : Real.sqrt (1 + zdDiam K) ≤ 2 * Real.sqrt n :=
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith⟩
  have hpos : 0 < Real.sqrt (1 + zdDiam K) := Real.sqrt_pos.2 (by linarith)
  have hpow : (1 + zdDiam K) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + zdDiam K))⁻¹ := by
    rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
  rw [hpow]
  calc extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C / Real.sqrt n := hH
    _ ≤ max C 0 / Real.sqrt n := div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    _ = 2 * max C 0 / (2 * Real.sqrt n) := by rw [mul_div_mul_left _ _ two_ne_zero]
    _ ≤ 2 * max C 0 / Real.sqrt (1 + zdDiam K) :=
        div_le_div_of_nonneg_left (by positivity) hpos hsq
    _ = 2 * max C 0 * (Real.sqrt (1 + zdDiam K))⁻¹ := div_eq_mul_inv _ _

end LaplacianGrowth.ExternalDLA
