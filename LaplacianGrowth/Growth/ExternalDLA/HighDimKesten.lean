import LaplacianGrowth.Growth.ExternalDLA.HighDimCapacity
import LaplacianGrowth.Growth.ExternalDLA.HighDimAncestral
import Mathlib.Analysis.PSeries

/-!
# The skeleton lemma and Kesten's bound in dimension `d ≥ 4` (`chapter-external-dla.tex`, book pin `65beea4`)

`l.hd-skeleton` (statement lines 1025-1035, proof lines 1037-1063) and `t.hd-kesten` (statement lines 1080-1084, proof
lines 1086-1096). Line numbers are lines of `chapter-external-dla.tex` at `65beea4`; `𝒢` is `zdGreen d`, `|x|` is
`zdNorm x` and `|x|_∞` is `Digraph.supNormZ x`.

Inputs taken as hypotheses (results of other tasks):

* `eq:hd-green-bounds` (lines 709-714), for every `d ≥ 3`, in the book's form and exactly as the hypothesis `hgreen`
  of `hd_capacity_diameter`: constants `c > 0` and `C` with `c (1 + |x|)^{2-d} ≤ 𝒢(x) ≤ C (1 + |x|)^{2-d}` for every
  `x`, and `𝒢(y - v)/𝒢(y) → 1` as `|y| → ∞`. The upper bound is used, and the lower bound for the positivity of `𝒢`
  (lines 706-707: "`𝒢` is even and positive").
* `p.hd-skeleton-potential` (lines 946-957), for `t.hd-kesten` only: the hypothesis `hpot` of `hd_kesten`, the body of
  the frozen statement `Book.Statement.p_hd_skeleton_potential`, verbatim (the library does not import the book
  layer). Only its last assertion (lines 955-956) is used.

Book-line map for `l.hd-skeleton` (the main results `hd_skeleton` and `hd_kesten` are in `LaplacianGrowth.ExternalDLA`,
the steps in `LaplacianGrowth.ExternalDLA.HighDimKesten`):

* `ballFinset`, `mem_ballFinset`: the sites `z` with `|z| < L` (line 1038), a finite set inside the cube
  `{|z|_∞ ≤ ⌊L⌋}` (`supNormZ_le_zdNorm`: `|z|_∞ ≤ |z|`).
* `sum_zdCube_rpow_le`, `two_mul_sum_ballFinset_le`: "summing `eq:hd-green-bounds` over `|z| < L`, we get
  `2d ∑_{|z|<L} 𝒢(z) ≤ C_2 L²` for `L ≥ 1`" (lines 1038-1039). FILL (the book gives no count): the sites of maximum norm
  `k` are at most `2d (2k + 1)^{d-1}` (`HighDimAncestral.card_sdiff_zdCube_le`), so
  `∑_{|z|_∞ ≤ n} (1 + |z|_∞)^{2-d} ≤ ∑_{k ≤ n} d 2^d (1 + k) ≤ d 2^d (n + 1)²`.
* `sum_filter_lt_le_sum_ballFinset`: "even if `F` contains every site within distance `L` of `x_i`, these sites
  contribute at most" the sum over the ball (lines 1041-1043; `𝒢 ≥ 0`).
* `hd_skeleton`, first part: `L = (c_0 r/(2C_2))^{1/2}`, `r_0` with `L ≥ 1` (lines 1039-1040), the bound `c_0 r/2`
  (lines 1041-1043), and `eq:hd-far-pairs` (lines 1044-1049).
* `card_filter_natAbs_lt_le`: "at most `2L + 1` indices `i` have `|i - y_1| < L`" (lines 1051-1052).
* `sum_le_two_mul_sum_image_natAbs`: each `k` is `|i - y_1|` for at most two indices `i` (the factor `2` of line 1055).
* `sum_rpow_le_of_le`: "the last sum is at most a constant times `L^{3-d}` because `d ≥ 4`" (line 1059). FILL (the
  book gives no argument): `k^{2-d} ≤ L^{4-d} k^{-2}` for `k ≥ L`, and `∑_{k ≥ ⌈L⌉} k^{-2} ≤ 2/⌈L⌉` (Mathlib's
  `sum_Ioo_inv_sq_le`), so `∑_{k ≥ L} k^{2-d} ≤ 2 L^{3-d}`.
* `two_mul_sum_far_le`: the display of lines 1053-1058, `2d ∑_{i : |x_i - y| ≥ L} 𝒢(x_i - y) ≤ C_3 L^{3-d}`, from
  `|x_i - y| ≥ max {L, |i - y_1|}` (lines 1050-1051; `HighDimCapacity.abs_coord_le_zdNorm`) and
  `eq:hd-green-bounds` (line 1052), with `C_3 = 14 d C`.
* `hd_skeleton`, last part: summing over `y ∈ F` and comparing with `eq:hd-far-pairs` (lines 1060-1062),
  `c_0 r (r + 1)/2 ≤ C_3 |F| L^{3-d}`, so `|F| ≥ c r² L^{d-3} = c' r^{(d+1)/2}`.

Book-line map for `t.hd-kesten`:

* `exists_isZdSkeleton`: `𝒳_{T_r}` contains sites `x_0, …, x_r` with `(x_i)_k = ± i` for one coordinate `k` and one sign
  (lines 921-924), so the fixed rule `zdSkeleton` picks such sites (`zdSkeleton_spec`).
* `exists_symm_first_coord`, `card_le_of_isZdSkeleton`: FILL for "to simplify notation we take `k = 1` and the sign
  positive" (lines 926-927). `l.hd-skeleton` is stated for sites with first coordinates `(x_i)_1 = i`; a symmetry of
  the lattice, which leaves `𝒢` invariant, takes the sites of the rule to such sites.
* `maxNormTime_mono`, `le_maxNormTime_toNat`: FILL, `T_r ≤ T_s` for `r ≤ s` and `T_s ≥ s` (implicit at lines 1087-1088
  and 1091-1092).
* `card_sdiff_maxNormTime`: "the set `F = 𝒳_{T_{2r}} ∖ 𝒳_{T_r}` has `T_{2r} - T_r` sites" (lines 1087-1088).
* `supNormZ_lt_of_lt_maxNormTime`: "every site of `𝒳_n` has maximum norm at most `2r + 1`" for `n < T_{2r+2}`
  (lines 1092-1093).
* `zdNorm_le_sqrt_mul_supNormZ`: FILL, `|z| ≤ √d |z|_∞` (behind `rad(𝒳_n) ≤ 3√d r`, line 1095).
* `hd_kesten`: the proof, lines 1086-1096, in the book's order (see its docstring).
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory NNReal

universe u

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth

variable {d : ℕ}

namespace HighDimKesten

/-! ### Norms -/

/-- FILL (behind lines 1038-1039): `|z|_∞ ≤ |z|`, since each coordinate is at most the norm
(`HighDimCapacity.abs_coord_le_zdNorm`). -/
theorem supNormZ_le_zdNorm (z : Fin d → ℤ) : (Digraph.supNormZ z : ℝ) ≤ zdNorm z := by
  have h : Digraph.supNormZ z ≤ ⌊zdNorm z⌋₊ := by
    rw [Digraph.supNormZ_le_iff]
    intro i
    have h1 : (z i).natAbs ≤ ⌊zdNorm z⌋₊ := Nat.le_floor (by
      rw [Nat.cast_natAbs, Int.cast_abs]
      exact HighDimCapacity.abs_coord_le_zdNorm z i)
    rw [← Int.natCast_natAbs]
    exact_mod_cast h1
  calc (Digraph.supNormZ z : ℝ) ≤ (⌊zdNorm z⌋₊ : ℝ) := by exact_mod_cast h
    _ ≤ zdNorm z := Nat.floor_le (Real.sqrt_nonneg _)

/-! ### The sum of `𝒢` over a ball (lines 1038-1039) -/

/-- The sites `z` with `|z| < L` (line 1038), as a finite set: those of the cube `{|z|_∞ ≤ ⌊L⌋}` with `|z| < L`. -/
noncomputable def ballFinset (d : ℕ) (L : ℝ) : Finset (Fin d → ℤ) :=
  (zdCube d 0 ⌊L⌋₊).filter fun z => zdNorm z < L

theorem mem_ballFinset {L : ℝ} {z : Fin d → ℤ} : z ∈ ballFinset d L ↔ zdNorm z < L := by
  rw [ballFinset, Finset.mem_filter, HighDimAncestral.mem_zdCube_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.le_floor ((supNormZ_le_zdNorm z).trans h.le), h⟩⟩

/-- FILL (the count behind lines 1038-1039): `∑_{|z|_∞ ≤ n} (1 + |z|_∞)^{2-d} ≤ d 2^d (n + 1)²`. The sites of maximum
norm `k` are at most `2d (2k + 1)^{d-1} ≤ 2d 2^{d-1} (1 + k)^{d-1}` (`HighDimAncestral.card_sdiff_zdCube_le`; one site
for `k = 0`), so those of maximum norm `k` contribute at most `d 2^d (1 + k)`. -/
theorem sum_zdCube_rpow_le (hd : 1 ≤ d) (n : ℕ) :
    ∑ z ∈ zdCube d 0 n, (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) ≤ d * 2 ^ d * ((n : ℝ) + 1) ^ 2 := by
  have hmaps : ∀ z ∈ zdCube d 0 n, Digraph.supNormZ z ∈ Finset.range (n + 1) := fun z hz =>
    Finset.mem_range.2 (Nat.lt_succ_of_le (HighDimAncestral.mem_zdCube_zero_iff.1 hz))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h2d : (2 : ℝ) * d * 2 ^ (d - 1) = d * 2 ^ d := by
    have : (2 : ℝ) ^ d = 2 * 2 ^ (d - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this]
    ring
  have hfib : ∀ k ∈ Finset.range (n + 1),
      ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) ≤
        d * 2 ^ d * ((n : ℝ) + 1) := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hcongr : ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) =
        ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k, (1 + (k : ℝ)) ^ (2 - (d : ℝ)) :=
      Finset.sum_congr rfl fun z hz => by rw [(Finset.mem_filter.1 hz).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) ≤
        2 * d * (2 * k + 1) ^ (d - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hsub : (zdCube d 0 n).filter (fun z => Digraph.supNormZ z = 0) ⊆ zdCube d 0 0 := fun z hz =>
          HighDimAncestral.mem_zdCube_zero_iff.2 (Finset.mem_filter.1 hz).2.le
        have h1 := Finset.card_le_card hsub
        rw [card_zdCube, mul_zero, zero_add, one_pow] at h1
        have h1' : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = 0).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
        simp only [Nat.cast_zero, mul_zero, zero_add, one_pow, mul_one]
        linarith
      · have hsub : (zdCube d 0 n).filter (fun z => Digraph.supNormZ z = k) ⊆
            zdCube d 0 k \ zdCube d 0 (k - 1) := fun z hz =>
          (HighDimAncestral.mem_zdCube_sdiff_iff hk1).2 (Finset.mem_filter.1 hz).2
        have hle : (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) ≤
            ((zdCube d 0 k \ zdCube d 0 (k - 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
        exact hle.trans (HighDimAncestral.card_sdiff_zdCube_le hk1)
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpow1 : (2 * (k : ℝ) + 1) ^ (d - 1) ≤ 2 ^ (d - 1) * (1 + k) ^ (d - 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hpow2 : ((1 : ℝ) + k) ^ (d - 1) * (1 + k) ^ (2 - (d : ℝ)) = 1 + k := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
      have : (((d - 1 : ℕ) : ℝ) + (2 - (d : ℝ))) = 1 := by
        rw [Nat.cast_sub hd]
        push_cast
        ring
      rw [this, Real.rpow_one]
    calc (((zdCube d 0 n).filter fun z => Digraph.supNormZ z = k).card : ℝ) * (1 + (k : ℝ)) ^ (2 - (d : ℝ))
        ≤ (2 * d * (2 * k + 1) ^ (d - 1)) * (1 + (k : ℝ)) ^ (2 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ (2 * d * (2 ^ (d - 1) * (1 + k) ^ (d - 1))) * (1 + (k : ℝ)) ^ (2 - (d : ℝ)) := by gcongr
      _ = 2 * d * 2 ^ (d - 1) * (((1 : ℝ) + k) ^ (d - 1) * (1 + k) ^ (2 - (d : ℝ))) := by ring
      _ = d * 2 ^ d * (1 + k) := by rw [hpow2, h2d]
      _ ≤ d * 2 ^ d * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  calc ∑ k ∈ Finset.range (n + 1), ∑ z ∈ zdCube d 0 n with Digraph.supNormZ z = k,
        (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ))
      ≤ ∑ _k ∈ Finset.range (n + 1), (d : ℝ) * 2 ^ d * ((n : ℝ) + 1) := Finset.sum_le_sum hfib
    _ = d * 2 ^ d * ((n : ℝ) + 1) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Lines 1038-1039: "summing `eq:hd-green-bounds` over `|z| < L`, we get `2d ∑_{|z|<L} 𝒢(z) ≤ C_2 L²` for `L ≥ 1`",
with `C_2 = 8 d² 2^d C` (`C` the constant of the upper bound). The sites `|z| < L` lie in the cube
`{|z|_∞ ≤ ⌊L⌋}`, `(1 + |z|)^{2-d} ≤ (1 + |z|_∞)^{2-d}`, and `sum_zdCube_rpow_le` with `⌊L⌋ + 1 ≤ 2L`. -/
theorem two_mul_sum_ballFinset_le (hd : 2 ≤ d) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hG : ∀ x : Fin d → ℤ, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ))) {L : ℝ} (hL : 1 ≤ L) :
    2 * d * ∑ z ∈ ballFinset d L, zdGreen d z ≤ 8 * d ^ 2 * 2 ^ d * C₀ * L ^ 2 := by
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : ∀ z : Fin d → ℤ, zdGreen d z ≤ C₀ * (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) := fun z =>
    (hG z).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [supNormZ_le_zdNorm z]) hexp) hC₀)
  have hsub : ballFinset d L ⊆ zdCube d 0 ⌊L⌋₊ := Finset.filter_subset _ _
  have h2 : ∑ z ∈ ballFinset d L, zdGreen d z ≤ C₀ * (d * 2 ^ d * ((⌊L⌋₊ : ℝ) + 1) ^ 2) := by
    calc ∑ z ∈ ballFinset d L, zdGreen d z
        ≤ ∑ z ∈ ballFinset d L, C₀ * (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) :=
          Finset.sum_le_sum fun z _ => h1 z
      _ ≤ ∑ z ∈ zdCube d 0 ⌊L⌋₊, C₀ * (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ =>
            mul_nonneg hC₀ (Real.rpow_nonneg (by positivity) _)
      _ = C₀ * ∑ z ∈ zdCube d 0 ⌊L⌋₊, (1 + (Digraph.supNormZ z : ℝ)) ^ (2 - (d : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ C₀ * (d * 2 ^ d * ((⌊L⌋₊ : ℝ) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_zdCube_rpow_le (by omega) _) hC₀
  have h3 : ((⌊L⌋₊ : ℝ) + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have h4 := Nat.floor_le (show 0 ≤ L by linarith)
    have h5 : (0 : ℝ) ≤ ⌊L⌋₊ := Nat.cast_nonneg _
    nlinarith
  have hd0 : (0 : ℝ) ≤ 2 * d := by positivity
  calc 2 * d * ∑ z ∈ ballFinset d L, zdGreen d z ≤ 2 * d * (C₀ * (d * 2 ^ d * ((⌊L⌋₊ : ℝ) + 1) ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 hd0
    _ ≤ 2 * d * (C₀ * (d * 2 ^ d * (4 * L ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC₀) hd0
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 8 * d ^ 2 * 2 ^ d * C₀ * L ^ 2 := by ring

/-- Lines 1041-1043: the sites `y ∈ F` within distance `L` of `v = x_i` contribute at most the sum of `𝒢` over the
ball, "even if `F` contains every site within distance `L` of `x_i`" (`𝒢 ≥ 0`; `z = v - y`). -/
theorem sum_filter_lt_le_sum_ballFinset (hG0 : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) (v : Fin d → ℤ)
    (F : Finset (Fin d → ℤ)) (L : ℝ) :
    ∑ y ∈ F with zdNorm (v - y) < L, zdGreen d (v - y) ≤ ∑ z ∈ ballFinset d L, zdGreen d z := by
  classical
  have hinj : Set.InjOn (fun y => v - y) (F.filter fun y => zdNorm (v - y) < L : Set (Fin d → ℤ)) :=
    fun a _ b _ h => by simpa using h
  calc ∑ y ∈ F with zdNorm (v - y) < L, zdGreen d (v - y)
      = ∑ z ∈ (F.filter fun y => zdNorm (v - y) < L).image (fun y => v - y), zdGreen d z :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ z ∈ ballFinset d L, zdGreen d z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun z _ _ => hG0 z
        intro z hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
        exact mem_ballFinset.2 (Finset.mem_filter.1 hy).2

/-! ### The contribution of one site `y` (lines 1050-1059) -/

/-- Lines 1051-1052: "at most `2L + 1` indices `i` have `|i - y_1| < L`" (`a = y_1`): the integers `i` with
`|i - a| < L` lie in `[a - ⌊L⌋, a + ⌊L⌋]`. -/
theorem card_filter_natAbs_lt_le (r : ℕ) (a : ℤ) {L : ℝ} (hL : 0 ≤ L) :
    (((Finset.range (r + 1)).filter fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L).card : ℝ) ≤ 2 * L + 1 := by
  set n := ⌊L⌋₊ with hn
  have hmaps : ∀ i ∈ (Finset.range (r + 1)).filter (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L),
      (i : ℤ) ∈ Finset.Icc (a - n) (a + n) := by
    intro i hi
    have h1 : (((i : ℕ) : ℤ) - a).natAbs ≤ n := Nat.le_floor (Finset.mem_filter.1 hi).2.le
    rw [Finset.mem_Icc]
    omega
  have hcard := Finset.card_le_card_of_injOn (fun i : ℕ => (i : ℤ)) (fun i hi => hmaps i hi)
    (fun i _ j _ h => Nat.cast_injective h)
  rw [Int.card_Icc, show (a + n + 1 - (a - n)).toNat = 2 * n + 1 by omega] at hcard
  have hnL : (n : ℝ) ≤ L := Nat.floor_le hL
  calc (((Finset.range (r + 1)).filter fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L).card : ℝ)
      ≤ ((2 * n + 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ 2 * L + 1 := by push_cast; linarith

/-- The factor `2` of line 1055: for `f ≥ 0`, `∑_{i ∈ S} f(|i - a|) ≤ 2 ∑_k f(k)`, the sum over the values
`k = |i - a|`, each of which is taken by at most two indices `i`. -/
theorem sum_le_two_mul_sum_image_natAbs {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (S : Finset ℕ) (a : ℤ) :
    ∑ i ∈ S, f (((i : ℕ) : ℤ) - a).natAbs ≤ 2 * ∑ k ∈ S.image (fun i : ℕ => (((i : ℕ) : ℤ) - a).natAbs), f k := by
  have hmaps : ∀ i ∈ S, (((i : ℕ) : ℤ) - a).natAbs ∈ S.image (fun i : ℕ => (((i : ℕ) : ℤ) - a).natAbs) :=
    fun i hi => Finset.mem_image_of_mem _ hi
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hcongr : ∑ i ∈ S with (((i : ℕ) : ℤ) - a).natAbs = k, f (((i : ℕ) : ℤ) - a).natAbs =
      ∑ i ∈ S with (((i : ℕ) : ℤ) - a).natAbs = k, f k :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.filter fun i : ℕ => (((i : ℕ) : ℤ) - a).natAbs = k).card ≤ 2 := by
    refine (Finset.card_le_card (t := {(a + k).toNat, (a - k).toNat}) ?_).trans Finset.card_le_two
    intro i hi
    rw [Finset.mem_filter] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard' : ((S.filter fun i : ℕ => (((i : ℕ) : ℤ) - a).natAbs = k).card : ℝ) ≤ 2 := by exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcard' (hf k)

/-- FILL (line 1059, "the last sum is at most a constant times `L^{3-d}` because `d ≥ 4`"): for `L ≥ 1` and a finite
set `T` of integers `k ≥ L`, `∑_{k ∈ T} k^{2-d} ≤ 2 L^{3-d}`. Indeed `k^{2-d} = k^{4-d} k^{-2} ≤ L^{4-d} k^{-2}`, and
`∑_{k ≥ ⌈L⌉} k^{-2} ≤ 2/⌈L⌉ ≤ 2/L` (Mathlib's `sum_Ioo_inv_sq_le`). -/
theorem sum_rpow_le_of_le (hd : 4 ≤ d) {L : ℝ} (hL : 1 ≤ L) (T : Finset ℕ) (hT : ∀ k ∈ T, L ≤ k) :
    ∑ k ∈ T, (k : ℝ) ^ (2 - (d : ℝ)) ≤ 2 * L ^ (3 - (d : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hd4 : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hterm : ∀ k ∈ T, (k : ℝ) ^ (2 - (d : ℝ)) ≤ L ^ (4 - (d : ℝ)) * ((k : ℝ) ^ 2)⁻¹ := by
    intro k hk
    have hk0 : 0 < (k : ℝ) := hL0.trans_le (hT k hk)
    rw [show (2 - (d : ℝ)) = (4 - d) + (-2) by ring, Real.rpow_add hk0, Real.rpow_neg hk0.le, Real.rpow_two]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hL0 (hT k hk) (by linarith)) (by positivity)
  have hinv : ∑ k ∈ T, ((k : ℝ) ^ 2)⁻¹ ≤ 2 / L := by
    set K := ⌈L⌉₊ with hK
    have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (Nat.pos_iff_ne_zero.1 (Nat.ceil_pos.2 hL0))
    have hsub : T ⊆ Finset.Ioo (K - 1) (T.sup id + 1) := by
      intro k hk
      rw [Finset.mem_Ioo]
      have h1 : K ≤ k := Nat.ceil_le.2 (hT k hk)
      have h2 : k ≤ T.sup id := Finset.le_sup (f := id) hk
      omega
    calc ∑ k ∈ T, ((k : ℝ) ^ 2)⁻¹ ≤ ∑ k ∈ Finset.Ioo (K - 1) (T.sup id + 1), ((k : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 / (((K - 1 : ℕ) : ℝ) + 1) := sum_Ioo_inv_sq_le _ _
      _ = 2 / K := by rw [Nat.cast_sub hK1, Nat.cast_one, sub_add_cancel]
      _ ≤ 2 / L := div_le_div_of_nonneg_left (by norm_num) hL0 (Nat.le_ceil L)
  calc ∑ k ∈ T, (k : ℝ) ^ (2 - (d : ℝ)) ≤ ∑ k ∈ T, L ^ (4 - (d : ℝ)) * ((k : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum hterm
    _ = L ^ (4 - (d : ℝ)) * ∑ k ∈ T, ((k : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ L ^ (4 - (d : ℝ)) * (2 / L) := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hL0.le _)
    _ = 2 * L ^ (3 - (d : ℝ)) := by
        rw [show (3 - (d : ℝ)) = (4 - d) - 1 by ring, Real.rpow_sub_one hL0.ne']
        ring

/-- The display of lines 1053-1058: for `L ≥ 1`, sites `x_0, …, x_r` with `(x_i)_1 = i` and a site `y`,
`2d ∑_{i : |x_i - y| ≥ L} 𝒢(x_i - y) ≤ C(2L + 1)L^{2-d} + 2C ∑_{k ≥ L} k^{2-d} ≤ C_3 L^{3-d}`, with `C_3 = 14 d C`
(`C` the constant of the upper bound of `eq:hd-green-bounds`, which absorbs the factor `2d` in the book). If
`|x_i - y| ≥ L`, then `|x_i - y| ≥ max {L, |i - y_1|}` (lines 1050-1051): the indices with `|i - y_1| < L` are at most
`2L + 1` (`card_filter_natAbs_lt_le`) and contribute at most `C L^{2-d}` each; the others contribute
`C |i - y_1|^{2-d}`, each value `k = |i - y_1| ≥ L` for at most two indices (`sum_le_two_mul_sum_image_natAbs`), and
`sum_rpow_le_of_le` bounds the last sum (line 1059). -/
theorem two_mul_sum_far_le (hd : 4 ≤ d) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hG : ∀ x : Fin d → ℤ, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ))) {r : ℕ} {x : ℕ → Fin d → ℤ}
    (hx : ∀ i ≤ r, x i ⟨0, by omega⟩ = i) {L : ℝ} (hL : 1 ≤ L) (y : Fin d → ℤ) :
    2 * d * ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) ≤
      14 * d * C₀ * L ^ (3 - (d : ℝ)) := by
  have hL0 : 0 < L := by linarith
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set a : ℤ := y ⟨0, by omega⟩ with ha
  set S := (Finset.range (r + 1)).filter fun i => L ≤ zdNorm (x i - y) with hS
  -- `|x_i - y| ≥ |i - y_1|` (line 1051)
  have hδ : ∀ i ∈ S, ((((i : ℕ) : ℤ) - a).natAbs : ℝ) ≤ zdNorm (x i - y) := by
    intro i hi
    have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    have h := HighDimCapacity.abs_coord_le_zdNorm (x i - y) ⟨0, by omega⟩
    rw [Pi.sub_apply, hx i hir] at h
    rw [Nat.cast_natAbs, Int.cast_abs]
    exact h
  rw [← Finset.sum_filter_add_sum_filter_not S (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L)]
  -- the indices with `|i - y_1| < L`
  have hb1 : ∑ i ∈ S with ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L, zdGreen d (x i - y) ≤
      (2 * L + 1) * (C₀ * L ^ (2 - (d : ℝ))) := by
    have hterm : ∀ i ∈ S.filter (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L),
        zdGreen d (x i - y) ≤ C₀ * L ^ (2 - (d : ℝ)) := by
      intro i hi
      have hLi := (Finset.mem_filter.1 (Finset.mem_filter.1 hi).1).2
      exact (hG _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hL0 (by linarith) hexp) hC₀)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul]
    have hsub : S.filter (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L) ⊆
        (Finset.range (r + 1)).filter fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨(Finset.mem_filter.1 hi.1).1, hi.2⟩
    have hle : ((S.filter (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L)).card : ℝ) ≤
        (((Finset.range (r + 1)).filter fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hcard : ((S.filter (fun i => ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L)).card : ℝ) ≤ 2 * L + 1 :=
      hle.trans (card_filter_natAbs_lt_le r a hL0.le)
    exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hC₀ (Real.rpow_nonneg hL0.le _))
  -- the indices with `|i - y_1| ≥ L`
  have hb2 : ∑ i ∈ S with ¬((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L, zdGreen d (x i - y) ≤
      C₀ * (2 * (2 * L ^ (3 - (d : ℝ)))) := by
    have hterm : ∀ i ∈ S.filter (fun i => ¬((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L),
        zdGreen d (x i - y) ≤ C₀ * ((((i : ℕ) : ℤ) - a).natAbs : ℝ) ^ (2 - (d : ℝ)) := by
      intro i hi
      have hLδ : L ≤ ((((i : ℕ) : ℤ) - a).natAbs : ℝ) := not_lt.1 (Finset.mem_filter.1 hi).2
      have hδz := hδ i (Finset.mem_filter.1 hi).1
      exact (hG _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) hexp) hC₀)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC₀
    refine (sum_le_two_mul_sum_image_natAbs (f := fun k : ℕ => (k : ℝ) ^ (2 - (d : ℝ)))
      (fun k => Real.rpow_nonneg (Nat.cast_nonneg k) _) _ a).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_rpow_le_of_le hd hL _ ?_) (by norm_num)
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
    exact not_lt.1 (Finset.mem_filter.1 hi).2
  have hLL : L * L ^ (2 - (d : ℝ)) = L ^ (3 - (d : ℝ)) := by
    rw [show (3 - (d : ℝ)) = (2 - d) + 1 by ring, Real.rpow_add_one hL0.ne']
    ring
  have hL2 : 0 ≤ L ^ (2 - (d : ℝ)) := Real.rpow_nonneg hL0.le _
  have h1L : L ^ (2 - (d : ℝ)) ≤ L ^ (3 - (d : ℝ)) := by
    rw [← hLL]
    nlinarith
  have hdC : 0 ≤ 2 * (d : ℝ) * C₀ := mul_nonneg (by positivity) hC₀
  calc 2 * d * (∑ i ∈ S with ((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L, zdGreen d (x i - y) +
        ∑ i ∈ S with ¬((((i : ℕ) : ℤ) - a).natAbs : ℝ) < L, zdGreen d (x i - y))
      ≤ 2 * d * ((2 * L + 1) * (C₀ * L ^ (2 - (d : ℝ))) + C₀ * (2 * (2 * L ^ (3 - (d : ℝ))))) :=
        mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) (by positivity)
    _ = 2 * d * C₀ * (2 * (L * L ^ (2 - (d : ℝ))) + L ^ (2 - (d : ℝ)) + 4 * L ^ (3 - (d : ℝ))) := by ring
    _ ≤ 2 * d * C₀ * (2 * L ^ (3 - (d : ℝ)) + L ^ (3 - (d : ℝ)) + 4 * L ^ (3 - (d : ℝ))) := by
        rw [hLL]
        exact mul_le_mul_of_nonneg_left (by linarith) hdC
    _ = 14 * d * C₀ * L ^ (3 - (d : ℝ)) := by ring

/-- `eq:hd-far-pairs` (lines 1044-1049): if the sites within distance `L` of each `x_i` contribute at most `c_0 r/2`
(lines 1041-1043) and the total is at least `c_0 r(r + 1)`, then the far pairs contribute at least `c_0 r(r + 1)/2`. -/
theorem far_pairs_ge {x : ℕ → Fin d → ℤ} {F : Finset (Fin d → ℤ)} {r : ℕ} {c₀ L : ℝ}
    (hnear : ∀ i ∈ Finset.range (r + 1),
      2 * d * ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y) ≤ c₀ * r / 2)
    (hP : c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y)) :
    c₀ / 2 * r * (r + 1) ≤
      2 * d * ∑ y ∈ F, ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) := by
  have hsplit : ∀ i, ∑ y ∈ F, zdGreen d (x i - y) = ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y) +
      ∑ y ∈ F with L ≤ zdNorm (x i - y), zdGreen d (x i - y) := by
    intro i
    rw [← Finset.sum_filter_add_sum_filter_not F (fun y => zdNorm (x i - y) < L)]
    simp only [not_lt]
  have hswap : ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F with L ≤ zdNorm (x i - y), zdGreen d (x i - y) =
      ∑ y ∈ F, ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) := by
    simp only [Finset.sum_filter]
    exact Finset.sum_comm
  have hP' : 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y) =
      ∑ i ∈ Finset.range (r + 1), 2 * d * ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y) +
        2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F with L ≤ zdNorm (x i - y), zdGreen d (x i - y) := by
    rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have hnear_sum : ∑ i ∈ Finset.range (r + 1), 2 * d * ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y) ≤
      (r + 1) * (c₀ * r / 2) := by
    refine (Finset.sum_le_sum hnear).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    exact le_rfl
  rw [← hswap]
  nlinarith [hP, hP', hnear_sum]

/-- Line 1062: from `c_0 r(r + 1)/2 ≤ C_3 |F| L^{3-d}` with `L = (c_0 r/(2C_2))^{1/2}`,
`|F| ≥ c r² L^{d-3} ≥ c r^{(d+1)/2}` with `c = c_0/(2C_3) · (c_0/(2C_2))^{(d-3)/2}`. -/
theorem card_ge_of_far_bound {c₀ C₂ C₃ L N : ℝ} {r : ℕ} (hc₀ : 0 < c₀) (hC₂0 : 0 < C₂) (hC₃0 : 0 < C₃)
    (hrpos : (0 : ℝ) < r) (hLdef : L = (c₀ * r / (2 * C₂)) ^ (1 / 2 : ℝ)) (hL0 : 0 < L)
    (hmain : c₀ / 2 * r * (r + 1) ≤ N * (C₃ * L ^ (3 - (d : ℝ)))) :
    c₀ / (2 * C₃) * (c₀ / (2 * C₂)) ^ (((d : ℝ) - 3) / 2) * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ N := by
  set M : ℝ := L ^ ((d : ℝ) - 3) with hM
  have hM0 : 0 < M := Real.rpow_pos_of_pos hL0 _
  have hLM : L ^ (3 - (d : ℝ)) * M = 1 := by
    rw [hM, ← Real.rpow_add hL0]
    simp
  have hM' : M = (c₀ / (2 * C₂)) ^ (((d : ℝ) - 3) / 2) * (r : ℝ) ^ (((d : ℝ) - 3) / 2) := by
    rw [hM, hLdef, ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * ((d : ℝ) - 3) = ((d : ℝ) - 3) / 2 by ring,
      show c₀ * r / (2 * C₂) = c₀ / (2 * C₂) * r by ring, Real.mul_rpow (by positivity) (by positivity)]
  have hr2 : (r : ℝ) ^ (((d : ℝ) + 1) / 2) = (r : ℝ) ^ 2 * (r : ℝ) ^ (((d : ℝ) - 3) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hrpos]
    congr 1
    push_cast
    ring
  have hmain' : c₀ / 2 * r * (r + 1) * M ≤ N * C₃ := by
    have := mul_le_mul_of_nonneg_right hmain hM0.le
    calc c₀ / 2 * r * (r + 1) * M ≤ N * (C₃ * L ^ (3 - (d : ℝ))) * M := this
      _ = N * C₃ * (L ^ (3 - (d : ℝ)) * M) := by ring
      _ = N * C₃ := by rw [hLM, mul_one]
  have key : c₀ / (2 * C₃) * (c₀ / (2 * C₂)) ^ (((d : ℝ) - 3) / 2) * (r : ℝ) ^ (((d : ℝ) + 1) / 2) =
      c₀ / 2 * r * r * M / C₃ := by
    rw [hr2, hM']
    field_simp
  rw [key, div_le_iff₀ hC₃0]
  calc c₀ / 2 * r * r * M ≤ c₀ / 2 * r * (r + 1) * M := by
        have : 0 ≤ c₀ / 2 * r * M := by positivity
        nlinarith
    _ ≤ N * C₃ := hmain'

end HighDimKesten

open HighDimKesten

/-- `l.hd-skeleton` (statement lines 1025-1035, proof lines 1037-1063): let `d ≥ 4` and `c_0 > 0`. There are constants
`c > 0` and `r_0`, depending only on `d` and `c_0`, such that for every integer `r ≥ r_0`, sites `x_0, …, x_r` with
first coordinates `(x_i)_1 = i`, and finite `F` with `2d ∑_{i=0}^r ∑_{y ∈ F} 𝒢(x_i - y) ≥ c_0 r (r + 1)`, we have
`|F| ≥ c r^{(d+1)/2}`. The conclusion is the body of `Book.Statement.l_hd_skeleton`.

Hypothesis (proved elsewhere in the library): `hgreen` is `eq:hd-green-bounds` (lines 709-714) for every `d ≥ 3`, in the
book's form, as in `hd_capacity_diameter`.

Proof (book order): `C_2 = 8 d² 2^d C` (`two_mul_sum_ballFinset_le`, lines 1038-1039); `L = (c_0 r/(2C_2))^{1/2}` and
`r_0 = ⌈2C_2/c_0⌉`, so that `L ≥ 1` (lines 1039-1040); the sites within distance `L` of `x_i` contribute at most
`C_2 L² = c_0 r/2` (`sum_filter_lt_le_sum_ballFinset`, lines 1041-1043), which gives `eq:hd-far-pairs`
(`far_pairs_ge`, lines 1044-1049); each `y` contributes at most `C_3 L^{3-d}` (`two_mul_sum_far_le`, lines 1050-1059); summing over
`y ∈ F`, `c_0 r (r + 1)/2 ≤ C_3 |F| L^{3-d}` (lines 1060-1062), so `|F| ≥ c r² L^{d-3} = c r^{(d+1)/2}` with
`c = c_0/(2C_3) · (c_0/(2C_2))^{(d-3)/2}` (`card_ge_of_far_bound`, line 1062). -/
theorem hd_skeleton
    (hgreen : ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧
      (∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧
        zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ))) ∧
      ∀ v : Fin d → ℤ, Tendsto (fun y => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1)) :
    ∀ d : ℕ, ∀ hd : 4 ≤ d, ∀ c₀ : ℝ, 0 < c₀ → ∃ c : ℝ, 0 < c ∧ ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ x : ℕ → Fin d → ℤ, (∀ i ≤ r, x i ⟨0, by omega⟩ = i) → ∀ F : Finset (Fin d → ℤ),
        c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y) →
          c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ F.card := by
  intro d hd c₀ hc₀
  obtain ⟨cg, C₀, hcg, hbounds, -⟩ := hgreen d (by omega)
  have hC₀ : 0 < C₀ := by
    have h := hbounds 0
    have hn : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    rw [hn, add_zero, Real.one_rpow, mul_one, mul_one] at h
    linarith [h.1, h.2]
  have hG : ∀ x : Fin d → ℤ, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ)) := fun x => (hbounds x).2
  have hG0 : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x := fun x =>
    (mul_nonneg hcg.le (Real.rpow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)).trans (hbounds x).1
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  set C₂ : ℝ := 8 * d ^ 2 * 2 ^ d * C₀ with hC₂
  set C₃ : ℝ := 14 * d * C₀ with hC₃
  have hC₂0 : 0 < C₂ := by positivity
  have hC₃0 : 0 < C₃ := by positivity
  refine ⟨c₀ / (2 * C₃) * (c₀ / (2 * C₂)) ^ (((d : ℝ) - 3) / 2), by positivity, ⌈2 * C₂ / c₀⌉₊,
    fun r hr x hx F hP => ?_⟩
  -- `L = (c_0 r/(2C_2))^{1/2} ≥ 1` (lines 1039-1040)
  have hr1 : (2 * C₂ / c₀ : ℝ) ≤ r := Nat.ceil_le.1 hr
  have hrpos : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) hr1
  have hq1 : 1 ≤ c₀ * r / (2 * C₂) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    rw [div_le_iff₀ hc₀] at hr1
    linarith
  set L : ℝ := (c₀ * r / (2 * C₂)) ^ (1 / 2 : ℝ) with hLdef
  have hL1 : 1 ≤ L := Real.one_le_rpow hq1 (by norm_num)
  have hL0 : 0 < L := by linarith
  have hLsq : L ^ 2 = c₀ * r / (2 * C₂) := by
    rw [hLdef, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  -- the sites within distance `L` of `x_i` contribute at most `c_0 r/2` (lines 1041-1043)
  have hnear : ∀ i ∈ Finset.range (r + 1),
      2 * d * ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y) ≤ c₀ * r / 2 := by
    intro i _
    calc 2 * d * ∑ y ∈ F with zdNorm (x i - y) < L, zdGreen d (x i - y)
        ≤ 2 * d * ∑ z ∈ ballFinset d L, zdGreen d z :=
          mul_le_mul_of_nonneg_left (sum_filter_lt_le_sum_ballFinset hG0 (x i) F L) (by positivity)
      _ ≤ C₂ * L ^ 2 := two_mul_sum_ballFinset_le (by omega) hC₀.le hG hL1
      _ = c₀ * r / 2 := by
          rw [hLsq]
          field_simp
  -- `eq:hd-far-pairs` (lines 1044-1049)
  have hfar : c₀ / 2 * r * (r + 1) ≤
      2 * d * ∑ y ∈ F, ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) :=
    far_pairs_ge hnear hP
  -- each `y` contributes at most `C_3 L^{3-d}` (lines 1050-1059); summing over `y ∈ F` (lines 1060-1062)
  have hmain : c₀ / 2 * r * (r + 1) ≤ F.card * (C₃ * L ^ (3 - (d : ℝ))) := by
    calc c₀ / 2 * r * (r + 1)
        ≤ 2 * d * ∑ y ∈ F, ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) := hfar
      _ = ∑ y ∈ F, 2 * d * ∑ i ∈ Finset.range (r + 1) with L ≤ zdNorm (x i - y), zdGreen d (x i - y) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ _y ∈ F, C₃ * L ^ (3 - (d : ℝ)) :=
          Finset.sum_le_sum fun y _ => two_mul_sum_far_le hd hC₀.le hG hx hL1 y
      _ = F.card * (C₃ * L ^ (3 - (d : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- `|F| ≥ c r² L^{d-3} = c r^{(d+1)/2}` (line 1062)
  exact card_ge_of_far_bound hc₀ hC₂0 hC₃0 hrpos hLdef hL0 hmain

/-! ### `t.hd-kesten` (statement lines 1080-1084, proof lines 1086-1096) -/

namespace HighDimKesten

/-- FILL (line 1095, "`rad(𝒳_n) ≤ 3√d r`" from maximum norms at most `3r`): `|z| ≤ √d |z|_∞`. -/
theorem zdNorm_le_sqrt_mul_supNormZ (z : Fin d → ℤ) : zdNorm z ≤ Real.sqrt d * Digraph.supNormZ z := by
  unfold zdNorm
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin d)), ((z j : ℤ) : ℝ) ^ 2 ≤ (Digraph.supNormZ z : ℝ) ^ 2 := by
    intro j _
    have h1 : |z j| ≤ (Digraph.supNormZ z : ℤ) := Digraph.supNormZ_le_iff.1 le_rfl j
    have h2 : |((z j : ℤ) : ℝ)| ≤ (Digraph.supNormZ z : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast h1
    exact sq_le_sq' (by linarith [(abs_le.1 h2).1]) (abs_le.1 h2).2
  calc Real.sqrt (∑ j, ((z j : ℤ) : ℝ) ^ 2) ≤ Real.sqrt (∑ _j : Fin d, (Digraph.supNormZ z : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum hterm)
    _ = Real.sqrt d * Digraph.supNormZ z := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
          Real.sqrt_sq (Nat.cast_nonneg _)]

/-- FILL (the lattice symmetry behind "to simplify notation we take `k = 1` and the sign positive", lines 926-927): for
a coordinate `k` and a sign `s = ±1`, the symmetry `σ` of the lattice that exchanges the first coordinate with the
coordinate `k` and multiplies the first coordinate by `s` is injective and additive, leaves `𝒢` invariant
(`GreenAsymptotics.zdGreen_symm`), and has `(σ u)_1 = s u_k`. -/
theorem exists_symm_first_coord (hd : 1 ≤ d) (k : Fin d) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    ∃ σ : (Fin d → ℤ) → Fin d → ℤ, Function.Injective σ ∧ (∀ u v, σ u - σ v = σ (u - v)) ∧
      (∀ u, zdGreen d (σ u) = zdGreen d u) ∧ ∀ u, σ u ⟨0, hd⟩ = s * u k := by
  classical
  have hε : ∀ l : Fin d, (if l = (⟨0, hd⟩ : Fin d) then s else 1) = 1 ∨
      (if l = (⟨0, hd⟩ : Fin d) then s else 1) = -1 := by
    intro l
    split_ifs
    · exact hs
    · exact Or.inl rfl
  have hsym := GreenAsymptotics.isLatticeSymm_symmFun (Equiv.swap (⟨0, hd⟩ : Fin d) k) _ hε
  refine ⟨_, hsym.injective, fun u v => ?_, fun u => GreenAsymptotics.zdGreen_symm d (by omega) hsym u, fun u => ?_⟩
  · funext l
    simp only [GreenAsymptotics.symmFun, Pi.sub_apply]
    ring
  · show (if (⟨0, hd⟩ : Fin d) = ⟨0, hd⟩ then s else 1) * u (Equiv.swap (⟨0, hd⟩ : Fin d) k ⟨0, hd⟩) = s * u k
    rw [if_pos rfl, Equiv.swap_apply_left]

/-- `l.hd-skeleton` for sites `x_0, …, x_r` with `(x_i)_k = ± i` for one coordinate `k` and one sign (lines 923-924),
as the fixed rule chooses them: the conclusion of `l.hd-skeleton` at `r` (the hypothesis `H`, for sites with first
coordinates `(x_i)_1 = i`) holds for them too. FILL (lines 926-927, "to simplify notation we take `k = 1` and the sign
positive"): the symmetry `σ` of `exists_symm_first_coord` takes the sites to sites `σ x_i` with first coordinates `i`
and `F` to a set `σ(F)` with as many sites, and `𝒢(σ x_i - σ y) = 𝒢(x_i - y)`. -/
theorem card_le_of_isZdSkeleton (hd : 4 ≤ d) {c₀ c : ℝ} {r : ℕ}
    (H : ∀ x : ℕ → Fin d → ℤ, (∀ i ≤ r, x i ⟨0, by omega⟩ = i) → ∀ F : Finset (Fin d → ℤ),
      c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y) →
        c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ F.card)
    {A : Set (Fin d → ℤ)} {x : ℕ → Fin d → ℤ} (hx : IsZdSkeleton A r x) (F : Finset (Fin d → ℤ))
    (hF : c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y)) :
    c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ F.card := by
  classical
  obtain ⟨-, k, s, hs, hxk⟩ := hx
  obtain ⟨σ, hinj, hsub, hG, hfirst⟩ := exists_symm_first_coord (show 1 ≤ d by omega) k hs
  have hx' : ∀ i ≤ r, σ (x i) ⟨0, by omega⟩ = i := by
    intro i hi
    rw [hfirst, hxk i hi, ← mul_assoc]
    rcases hs with h1 | h1 <;> rw [h1] <;> simp
  have hsum : ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F.image σ, zdGreen d (σ (x i) - y) =
      ∑ i ∈ Finset.range (r + 1), ∑ y ∈ F, zdGreen d (x i - y) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_image fun a _ b _ hab => hinj hab]
    exact Finset.sum_congr rfl fun y _ => by rw [hsub, hG]
  have h := H (fun i => σ (x i)) hx' (F.image σ) (by rw [hsum]; exact hF)
  rwa [Finset.card_image_of_injective F hinj] at h

section Growth

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- Lines 921-924: "at time `T_r` the connected set `𝒳_{T_r}` contains `0` and a site of maximum norm `r`. As in the
proof of `p.hd-capacity-diameter`, it therefore contains sites `x_0, …, x_r` with `(x_i)_k = ± i` for one coordinate
`k` and one sign" (`HighDimCapacity.exists_coord_eq_of_isZdConnected`, the step of that proof), for `r ≥ 1`, every
growth process and every outcome. The site `w` of maximum norm `r` has `|w_k| = r` for a coordinate `k`; the sign is
that of `w_k`. -/
theorem exists_isZdSkeleton (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) :
    ∃ x, IsZdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r x := by
  obtain ⟨⟨w, hw, hwr⟩, -⟩ := exists_supNormZ_eq_maxNormTime (maxNormTime_ne_top h ω r)
  have hk : ∃ k, |w k| = r := by
    by_contra hne
    simp only [not_exists] at hne
    have hle : Digraph.supNormZ w ≤ r - 1 := Digraph.supNormZ_le_iff.2 fun i => by
      have h1 : |w i| ≤ (r : ℤ) := Digraph.supNormZ_le_iff.1 hwr.le i
      have h2 := hne i
      omega
    omega
  obtain ⟨k, hk⟩ := hk
  have hconn := h.isZdConnected (maxNormTime (fun n => X n ω) r).toNat ω
  have h0 := h.zero_mem (maxNormTime (fun n => X n ω) r).toNat ω
  rcases le_or_gt 0 (w k) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hk
    have hex : ∀ i : ℕ, i ≤ r →
        ∃ y ∈ (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)), y k = (i : ℤ) := fun i hi =>
      HighDimCapacity.exists_coord_eq_of_isZdConnected hconn k h0 hw (by simp) (by omega)
    choose! x hxmem hxk using hex
    exact ⟨x, hxmem, k, 1, Or.inl rfl, fun i hi => by rw [hxk i hi, one_mul]⟩
  · rw [abs_of_neg hneg] at hk
    have hex : ∀ i : ℕ, i ≤ r →
        ∃ y ∈ (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)), y k = -(i : ℤ) := fun i hi =>
      HighDimCapacity.exists_coord_eq_of_isZdConnected hconn k hw h0 (by omega) (by simp)
    choose! x hxmem hxk using hex
    exact ⟨x, hxmem, k, -1, Or.inr rfl, fun i hi => by rw [hxk i hi]; ring⟩

/-- FILL (the times `T_r` increase with `r`, used at lines 1087-1088 and 1091-1092): `T_r ≤ T_s` for `r ≤ s`. The
connected set `𝒳_{T_s}` contains `0` and a site of maximum norm `s`, so it contains a site of maximum norm `r`
(`HighDimAncestral.exists_eq_of_isZdConnected`; each step changes the maximum norm by at most one, line 902). -/
theorem maxNormTime_mono (h : IsGrowthProcess μ X Z) (ω : Ω) {r s : ℕ} (hrs : r ≤ s) :
    maxNormTime (fun n => X n ω) r ≤ maxNormTime (fun n => X n ω) s := by
  have hs := maxNormTime_ne_top h ω s
  obtain ⟨⟨w, hw, hws⟩, -⟩ := exists_supNormZ_eq_maxNormTime hs
  obtain ⟨y, hy, hyr⟩ := HighDimAncestral.exists_eq_of_isZdConnected
    (h.isZdConnected (maxNormTime (fun n => X n ω) s).toNat ω) (fun x => (Digraph.supNormZ x : ℤ))
    (fun x y hxy => by exact_mod_cast HighDimAncestral.supNormZ_le_add_one_of_adj hxy)
    (h.zero_mem (maxNormTime (fun n => X n ω) s).toNat ω) hw (m := r)
    (by rw [HighDimAncestral.supNormZ_zero]; exact_mod_cast Nat.zero_le r) (by exact_mod_cast hrs.trans hws.ge)
  have hle := maxNormTime_le (X := fun n => X n ω) (n := (maxNormTime (fun n => X n ω) s).toNat)
    ⟨y, hy, by exact_mod_cast hyr⟩
  rwa [ENat.coe_toNat hs] at hle

/-- FILL (`T_s ≥ s`, so that the integer `r` of lines 1091-1092 exists): the site of maximum norm `s` of `𝒳_{T_s}`
has maximum norm at most `T_s` (`HighDimAncestral.supNormZ_le_of_mem`). -/
theorem le_maxNormTime_toNat (h : IsGrowthProcess μ X Z) (ω : Ω) (s : ℕ) :
    s ≤ (maxNormTime (fun n => X n ω) s).toNat := by
  obtain ⟨⟨w, hw, hws⟩, -⟩ := exists_supNormZ_eq_maxNormTime (maxNormTime_ne_top h ω s)
  have h1 := HighDimAncestral.supNormZ_le_of_mem h hw
  omega

/-- Lines 1092-1093 ("every site of `𝒳_n` has maximum norm at most `2r + 1`", for `n < T_{2r+2}`): if `n < T_s`, the
connected set `𝒳_n` has no site of maximum norm `s`, so all its sites have maximum norm less than `s`
(`HighDimAncestral.supNormZ_lt_of_isZdConnected`). -/
theorem supNormZ_lt_of_lt_maxNormTime (h : IsGrowthProcess μ X Z) (ω : Ω) {n s : ℕ}
    (hn : n < (maxNormTime (fun n => X n ω) s).toNat) {x : Fin d → ℤ} (hx : x ∈ X n ω) :
    Digraph.supNormZ x < s := by
  refine HighDimAncestral.supNormZ_lt_of_isZdConnected (h.isZdConnected n ω) (h.zero_mem n ω) (fun y hy hys => ?_) hx
  have h1 := ENat.toNat_le_of_le_coe (maxNormTime_le (X := fun n => X n ω) (n := n) ⟨y, hy, hys⟩)
  omega

/-- Lines 1087-1088: "the set `F = 𝒳_{T_{2r}} ∖ 𝒳_{T_r}` has `T_{2r} - T_r` sites" (`𝒳_n` has `n + 1` sites and
`T_r ≤ T_{2r}`, `maxNormTime_mono`). -/
theorem card_sdiff_maxNormTime (h : IsGrowthProcess μ X Z) (ω : Ω) (r : ℕ) :
    (X (maxNormTime (fun n => X n ω) (2 * r)).toNat ω \ X (maxNormTime (fun n => X n ω) r).toNat ω).card =
      (maxNormTime (fun n => X n ω) (2 * r)).toNat - (maxNormTime (fun n => X n ω) r).toNat := by
  have hle : (maxNormTime (fun n => X n ω) r).toNat ≤ (maxNormTime (fun n => X n ω) (2 * r)).toNat :=
    ENat.toNat_le_toNat (maxNormTime_mono h ω (by omega)) (maxNormTime_ne_top h ω (2 * r))
  have hsub : X (maxNormTime (fun n => X n ω) r).toNat ω ⊆ X (maxNormTime (fun n => X n ω) (2 * r)).toNat ω :=
    h.monotone_X ω hle
  rw [Finset.card_sdiff_of_subset hsub, h.card, h.card]
  omega

end Growth

end HighDimKesten

/-- `t.hd-kesten` (statement lines 1080-1084, proof lines 1086-1096): let `(𝒳_n)` be external DLA on `ℤ^d` with
`d ≥ 4`. Then there is a constant `C`, depending only on `d`, such that, almost surely, `rad(𝒳_n) ≤ C n^{2/(d+1)}`
for all sufficiently large `n`. The conclusion is the body of `Book.Statement.t_hd_kesten`.

Hypotheses (results of other tasks): `hgreen` is `eq:hd-green-bounds` (lines 709-714) for every `d ≥ 3`, in the book's
form, as in `hd_skeleton` and `hd_capacity_diameter`; `hpot` is the body of `Book.Statement.p_hd_skeleton_potential`
(`p.hd-skeleton-potential`, lines 946-957), verbatim; only its last assertion (lines 955-956) is used.

Proof (book order): `c_0` from `p.hd-skeleton-potential`, then `c` and `r_0` from `l.hd-skeleton` (`hd_skeleton`). The
set `F = 𝒳_{T_{2r}} ∖ 𝒳_{T_r}` has `T_{2r} - T_r` sites (`card_sdiff_maxNormTime`) and its potential at
`x_0, …, x_r` is `Ψ_{T_{2r}}` (lines 1087-1089; the definition of `skeletonPotential`), so almost surely
`T_{2r} ≥ |F| ≥ c r^{(d+1)/2}` for all sufficiently large `r` (lines 1089-1091; `exists_isZdSkeleton`, and
`card_le_of_isZdSkeleton` for the coordinate and the sign of the sites, a FILL). For `n` large, `r` is the integer with
`T_{2r} ≤ n < T_{2r+2}`, which tends to infinity with `n` (lines 1091-1092; here `r + 1` is the least `m` with
`n < T_{2m}`, `le_maxNormTime_toNat`, and `r ≥ R` once `n ≥ T_{2R}`, `maxNormTime_mono`); every site of `𝒳_n` has
maximum norm at most `2r + 1 ≤ 3r` (lines 1092-1093, `supNormZ_lt_of_lt_maxNormTime`), and
`n ≥ T_{2r} ≥ c r^{(d+1)/2}` (line 1094), so `rad(𝒳_n) ≤ 3√d r ≤ C n^{2/(d+1)}` (line 1095,
`zdNorm_le_sqrt_mul_supNormZ`), with `C = 3√d c^{-2/(d+1)}`. -/
theorem hd_kesten
    (hgreen : ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧
      (∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧
        zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ))) ∧
      ∀ v : Fin d → ℤ, Tendsto (fun y => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1))
    (hpot : ∀ d : ℕ, 4 ≤ d → ∃ c₀ C : ℝ, 0 < c₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ)
        (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z),
        (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂μ,
          (μ⟦{ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
                c₀ * r * (r + 1)} | (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤
            C * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ))) ∧
        ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop,
          c₀ * r * (r + 1) ≤ skeletonPotential (fun n => X n ω) r (maxNormTime (fun n => X n ω) (2 * r)).toNat) :
    ∀ d : ℕ, 4 ≤ d → ∃ C : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
        IsExternalDLA (zdHarmonicMeasureInf d) μ X Z →
          ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (2 / ((d : ℝ) + 1)) := by
  intro d hd
  obtain ⟨c₀, _, hc₀, hΨ⟩ := hpot d hd
  obtain ⟨c, hc, r₀, hsk⟩ := hd_skeleton hgreen d hd c₀ hc₀
  refine ⟨3 * Real.sqrt d * (1 / c) ^ (2 / ((d : ℝ) + 1)), fun Ω _ μ X Z h => ?_⟩
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  filter_upwards [(hΨ Ω μ X Z h).2] with ω hω
  obtain ⟨R, hR⟩ := eventually_atTop.1 hω
  -- lines 1087-1091: `T_{2r} ≥ |F| ≥ c r^{(d+1)/2}` for all sufficiently large `r`
  have hT : ∀ r : ℕ, R ≤ r → r₀ ≤ r → 1 ≤ r →
      c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ ((maxNormTime (fun n => X n ω) (2 * r)).toNat : ℝ) := by
    intro r hrR hrr₀ hr1
    have hΨr : c₀ * r * (r + 1) ≤ 2 * d * ∑ i ∈ Finset.range (r + 1),
        ∑ y ∈ X (maxNormTime (fun n => X n ω) (2 * r)).toNat ω \ X (maxNormTime (fun n => X n ω) r).toNat ω,
          zdGreen d (zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r i - y) :=
      hR r hrR
    have hF := card_le_of_isZdSkeleton hd (hsk r hrr₀) (zdSkeleton_spec (exists_isZdSkeleton hg ω hr1)) _ hΨr
    rw [card_sdiff_maxNormTime hg ω r] at hF
    exact hF.trans (by exact_mod_cast Nat.sub_le _ _)
  -- lines 1091-1092: `n` large, and the integer `r` with `T_{2r} ≤ n < T_{2r+2}`
  rw [eventually_atTop]
  refine ⟨(maxNormTime (fun n => X n ω) (2 * (R + r₀ + 1))).toNat, fun n hn => ?_⟩
  have hex : ∃ m : ℕ, n < (maxNormTime (fun n => X n ω) (2 * m)).toNat :=
    ⟨n + 1, lt_of_lt_of_le (by omega) (le_maxNormTime_toNat hg ω (2 * (n + 1)))⟩
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, n < (maxNormTime (fun n => X n ω) (2 * m)).toNat ∧
      ∀ k < m, (maxNormTime (fun n => X n ω) (2 * k)).toNat ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_lt.1 (Nat.find_min hex hk)⟩
  -- "it tends to infinity with `n`"
  have hmR : R + r₀ + 1 < m := by
    by_contra hle
    have h1 : (maxNormTime (fun n => X n ω) (2 * m)).toNat ≤
        (maxNormTime (fun n => X n ω) (2 * (R + r₀ + 1))).toNat :=
      ENat.toNat_le_toNat (maxNormTime_mono hg ω (by omega)) (maxNormTime_ne_top hg ω _)
    omega
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hTn : (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤ n := hmin r (Nat.lt_succ_self r)
  -- lines 1092-1093: every site of `𝒳_n` has maximum norm at most `2r + 1 ≤ 3r`
  have hrad : zdRad (X n ω) ≤ Real.sqrt d * (3 * r) := by
    obtain ⟨u, hu, hurad⟩ := exists_zdNorm_eq_zdRad (A := X n ω) ⟨0, hg.zero_mem n ω⟩
    have h1 := supNormZ_lt_of_lt_maxNormTime hg ω hm hu
    have h2 : (Digraph.supNormZ u : ℝ) ≤ 3 * r := by exact_mod_cast (show Digraph.supNormZ u ≤ 3 * r by omega)
    rw [← hurad]
    exact (zdNorm_le_sqrt_mul_supNormZ u).trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  -- line 1094: `n ≥ T_{2r} ≥ c r^{(d+1)/2}`
  have hrn : c * (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ n :=
    (hT r (by omega) (by omega) (by omega)).trans (by exact_mod_cast hTn)
  have hq : (0 : ℝ) < 2 / ((d : ℝ) + 1) := by positivity
  have h1 : (r : ℝ) ^ (((d : ℝ) + 1) / 2) ≤ 1 / c * n := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]
    linarith
  have h2 : (r : ℝ) = ((r : ℝ) ^ (((d : ℝ) + 1) / 2)) ^ (2 / ((d : ℝ) + 1)) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg r), show ((d : ℝ) + 1) / 2 * (2 / ((d : ℝ) + 1)) = 1 by field_simp,
      Real.rpow_one]
  have h3 : (r : ℝ) ≤ (1 / c) ^ (2 / ((d : ℝ) + 1)) * (n : ℝ) ^ (2 / ((d : ℝ) + 1)) := by
    rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg n)]
    calc (r : ℝ) = ((r : ℝ) ^ (((d : ℝ) + 1) / 2)) ^ (2 / ((d : ℝ) + 1)) := h2
      _ ≤ (1 / c * n) ^ (2 / ((d : ℝ) + 1)) := Real.rpow_le_rpow (by positivity) h1 hq.le
  -- line 1095: `rad(𝒳_n) ≤ 3√d r ≤ C n^{2/(d+1)}`
  calc zdRad (X n ω) ≤ Real.sqrt d * (3 * r) := hrad
    _ = 3 * Real.sqrt d * r := by ring
    _ ≤ 3 * Real.sqrt d * ((1 / c) ^ (2 / ((d : ℝ) + 1)) * (n : ℝ) ^ (2 / ((d : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 3 * Real.sqrt d * (1 / c) ^ (2 / ((d : ℝ) + 1)) * (n : ℝ) ^ (2 / ((d : ℝ) + 1)) := by ring

end LaplacianGrowth.ExternalDLA
