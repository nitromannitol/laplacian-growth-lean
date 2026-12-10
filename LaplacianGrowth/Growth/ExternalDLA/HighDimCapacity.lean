import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs
import LaplacianGrowth.Potential.GreenAsymptoticsSymmetry
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# The capacity of a connected set in dimension `d ≥ 3` (`chapter-external-dla.tex`, book pin `65beea4`)

`eq:hd-skeleton-sum` (lines 800-813) and `p.hd-capacity-diameter` (lines 817-848). Line numbers are lines of
`chapter-external-dla.tex` at `65beea4`; the objects are those of `HighDimDefs.lean` (`zdEsc`, `zdCap`,
`zdHitFiniteProb`) and of `Defs.lean` (`zdDiam`, `IsZdConnected`), and `𝒢` is `zdGreen d`.

Inputs taken as hypotheses (proved elsewhere in the library):

* `eq:hd-last-exit` of `p.hd-harmonic`(a) (lines 729-733): the main theorem `hd_capacity_diameter` takes the body of
  `Book.Statement.p_hd_harmonic` verbatim; the lemmas use its part (a) at one set `K`.
* `eq:hd-green-bounds` (lines 709-714), in the book's form, for each `d ≥ 3`: constants `c > 0` and `C` with
  `c (1 + |x|)^{2-d} ≤ 𝒢(x) ≤ C (1 + |x|)^{2-d}` for every `x`, and `𝒢(y - v)/𝒢(y) → 1` as `|y| → ∞` for every `v`
  (`(1 + |x|)^{2-d}` is `Real.rpow`, `|y| → ∞` the cofinite filter). Only the upper bound is used here.

The evenness of `𝒢` (line 706) is the library's `GreenAsymptotics.zdGreen_symm` at the reflection `y ↦ -y`.

Book-line map (the two results `hd_skeleton_sum` and `hd_capacity_diameter` are in `LaplacianGrowth.ExternalDLA`,
the steps in `LaplacianGrowth.ExternalDLA.HighDimCapacity`):

* `ExternalDLA.HighDimHarmonic.zdGreen_sub_comm`: `𝒢` is even (line 706), used at line 840.
* `abs_coord_le_zdNorm`: `|y_k| ≤ |y|`, used at line 803.
* `abs_sub_le_zdNorm_of_skeleton`: `|x_i - z| ≥ |i - z_1|` (line 803).
* `skeletonSum_le_sum`: the first inequality of `eq:hd-skeleton-sum` (lines 803-807).
* `sum_one_add_abs_sub_rpow_le`: the second inequality of `eq:hd-skeleton-sum` (lines 807-812); FILL (the book
  states it without proof): the sites `i` with `|i - z_1| = j` are at most two, then
  `∑_{j ≤ r} (1 + j)^{-1} ≤ 1 + log(r + 1)` (`d = 3`) and `∑_{j ≤ r} (1 + j)^{-2} ≤ 2` (`d ≥ 4`).
* `hd_skeleton_sum`: `eq:hd-skeleton-sum` (lines 800-813), with `C` depending only on `d`.
* `exists_coord_range`: the coordinate of largest range, its length `r`, `r ≥ diam(K)/√d` and `r ≥ 1` (lines
  830-832).
* `exists_coord_eq_of_walk`, `exists_coord_eq_of_isZdConnected`: the coordinate changes by at most one along a path in
  `K`, so the connected set `K` contains a site at each value of the range (lines 834-836).
* `add_one_le_zdCap_mul`: summing `eq:hd-last-exit` over `y = x_0, …, x_r` (lines 837-843).
* `div_log_add_two_mono`: `t ↦ t/log(t + 2)` increases on `[0, ∞)` (lines 845-846); FILL (stated without proof in
  the book): concavity of `log`.
* `hd_capacity_diameter`: `p.hd-capacity-diameter` (lines 817-848); its conclusion is the body of
  `Book.Statement.p_hd_capacity_diameter`.

The book's normalization "after a symmetry of the lattice, the first coordinates of the sites of `K` range over
`{0, 1, …, r}`" (lines 832-833) is read as notation: the argument is run in the coordinate `k` of largest range, whose
values over `K` are `m, m + 1, …, m + r`, so that the sites are `x_i` with `(x_i)_k = m + i`. This is how the book
itself recalls this proof at lines 921-924 ("sites `x_0, …, x_r` with `(x_i)_k = ±i` for one coordinate `k` and one
sign"). Accordingly `eq:hd-skeleton-sum` is stated for sites with `(x_i)_k = a + s i`, any coordinate `k`, offset `a`
and sign `s = ±1`; the book's `(x_i)_1 = i` is `k = ⟨0, _⟩`, `a = 0`, `s = 1`.
-/

open Filter Topology

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth

variable {d : ℕ}

/-! ### `eq:hd-skeleton-sum` -/

namespace HighDimCapacity

/-- `|x_i - z| ≥ |i - z_1|` (line 803), for sites with `(x_i)_k = a + s i`, `s = ±1`: the distance is at least
`|i - t|` with `t = s (z_k - a)` (for the book's sites, `k` the first coordinate, `a = 0`, `s = 1`, `t = z_1`). -/
theorem abs_sub_le_zdNorm_of_skeleton {x : Fin d → ℤ} {k : Fin d} {a s : ℤ} {i : ℕ} (hs : s = 1 ∨ s = -1)
    (hx : x k = a + s * i) (z : Fin d → ℤ) : |(i : ℝ) - ((s * (z k - a) : ℤ) : ℝ)| ≤ zdNorm (x - z) := by
  refine le_trans (le_of_eq ?_) (abs_coord_le_zdNorm (x - z) k)
  rw [Pi.sub_apply, hx]
  rcases hs with rfl | rfl
  · congr 1
    push_cast
    ring
  · rw [← abs_neg]
    congr 1
    push_cast
    ring

/-- The first inequality of `eq:hd-skeleton-sum` (lines 803-807): by the upper bound of `eq:hd-green-bounds` with
the constant `C_0 ≥ 0` and `|x_i - z| ≥ |i - t|`, `2d ∑_{i=0}^r 𝒢(x_i - z) ≤ 2d C_0 ∑_{i=0}^r (1 + |i - t|)^{2-d}`, for
sites with `(x_i)_k = a + s i` and `t = s (z_k - a)` (`t = z_1` for the book's sites). -/
theorem skeletonSum_le_sum (hd : 2 ≤ d) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hG : ∀ x : Fin d → ℤ, zdGreen d x ≤ C₀ * (1 + zdNorm x) ^ (2 - (d : ℝ))) {r : ℕ} {x : ℕ → Fin d → ℤ}
    {k : Fin d} {a s : ℤ} (hs : s = 1 ∨ s = -1) (hx : ∀ i ≤ r, x i k = a + s * i) (z : Fin d → ℤ) :
    2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤
      2 * d * C₀ * ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - ((s * (z k - a) : ℤ) : ℝ)|) ^ (2 - (d : ℝ)) := by
  rw [mul_assoc (2 * (d : ℝ)) C₀, Finset.mul_sum (s := Finset.range (r + 1)) (a := C₀)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) (by positivity)
  have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hdist := abs_sub_le_zdNorm_of_skeleton hs (hx i hir) z
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine (hG _).trans (mul_le_mul_of_nonneg_left ?_ hC₀)
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp

/-- FILL (the second inequality of `eq:hd-skeleton-sum`, lines 807-812, is stated without proof): for a
nonincreasing nonnegative `f` and an integer `t`, `∑_{i=0}^r f(|i - t|) ≤ 2 ∑_{j=0}^r f(j)`. Moving `t` to the nearest
point `t'` of `{0, …, r}` only decreases the distances, and then each `j ≤ r` is `|i - t'|` for at most two `i`. -/
theorem sum_antitone_natAbs_sub_le {f : ℕ → ℝ} (hf : Antitone f) (hf0 : ∀ j, 0 ≤ f j) (r : ℕ) (t : ℤ) :
    ∑ i ∈ Finset.range (r + 1), f ((i : ℤ) - t).natAbs ≤ 2 * ∑ j ∈ Finset.range (r + 1), f j := by
  set t' : ℤ := max 0 (min t r) with ht'
  have h1 : ∀ i ∈ Finset.range (r + 1), f ((i : ℤ) - t).natAbs ≤ f ((i : ℤ) - t').natAbs := by
    intro i hi
    rw [Finset.mem_range] at hi
    exact hf (by omega)
  refine (Finset.sum_le_sum h1).trans ?_
  have hmaps : ∀ i ∈ Finset.range (r + 1), ((i : ℤ) - t').natAbs ∈ Finset.range (r + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hcongr : ∑ i ∈ Finset.range (r + 1) with (((i : ℕ) : ℤ) - t').natAbs = j, f (((i : ℕ) : ℤ) - t').natAbs =
      ∑ i ∈ Finset.range (r + 1) with (((i : ℕ) : ℤ) - t').natAbs = j, f j :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.range (r + 1) |>.filter fun i : ℕ => ((i : ℤ) - t').natAbs = j).card ≤ 2 := by
    refine (Finset.card_le_card (t := {(t' + j).toNat, (t' - j).toNat}) ?_).trans Finset.card_le_two
    intro i hi
    rw [Finset.mem_filter] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard' : ((Finset.range (r + 1) |>.filter fun i : ℕ => ((i : ℤ) - t').natAbs = j).card : ℝ) ≤ 2 := by
    exact_mod_cast hcard
  exact mul_le_mul_of_nonneg_right hcard' (hf0 j)

/-- FILL (part of the second inequality of `eq:hd-skeleton-sum`, case `d = 3`, line 810):
`∑_{j=0}^r (1 + j)^{-1} ≤ 3 log(r + 2)`, from the harmonic-number bound `H_{r+1} ≤ 1 + log(r + 1)` and
`1 ≤ 2 log 2`. -/
theorem sum_inv_one_add_le_log (r : ℕ) :
    ∑ j ∈ Finset.range (r + 1), ((1 : ℝ) + j)⁻¹ ≤ 3 * Real.log (r + 2) := by
  have h := harmonic_le_one_add_log (r + 1)
  have heq : ((harmonic (r + 1) : ℚ) : ℝ) = ∑ j ∈ Finset.range (r + 1), ((1 : ℝ) + j)⁻¹ := by
    simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [heq] at h
  have hlog : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log (r + 2) := by
    push_cast
    exact Real.log_le_log (by positivity) (by linarith)
  have hlog2 : Real.log 2 ≤ Real.log (r + 2) := Real.log_le_log (by norm_num) (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
  have h2 := Real.log_two_gt_d9
  linarith

/-- FILL (part of the second inequality of `eq:hd-skeleton-sum`, case `d ≥ 4`, line 811):
`∑_{j < n} (1 + j)^{-2} ≤ 2 - 2/(n + 1)`, by induction on `n`. -/
theorem sum_inv_one_add_sq_le (n : ℕ) : ∑ j ∈ Finset.range n, (((1 : ℝ) + j) ^ 2)⁻¹ ≤ 2 - 2 / (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h : (((1 : ℝ) + n) ^ 2)⁻¹ ≤ 2 / (n + 1) - 2 / ((n + 1 : ℕ) + 1) := by
      push_cast
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- The second inequality of `eq:hd-skeleton-sum` (lines 807-812): for an integer `t`,
`∑_{i=0}^r (1 + |i - t|)^{2-d} ≤ 6 log(r + 2)` if `d = 3` and `≤ 4` if `d ≥ 4`. FILL (stated without proof in the
book): `sum_antitone_natAbs_sub_le` with `f(j) = (1 + j)^{2-d}`, then `sum_inv_one_add_le_log` (`d = 3`) and
`(1 + j)^{2-d} ≤ (1 + j)^{-2}`, `sum_inv_one_add_sq_le` (`d ≥ 4`). -/
theorem sum_one_add_abs_sub_rpow_le (hd : 3 ≤ d) (r : ℕ) (t : ℤ) :
    (d = 3 → ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - (t : ℝ)|) ^ (2 - (d : ℝ)) ≤ 6 * Real.log (r + 2)) ∧
      (4 ≤ d → ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - (t : ℝ)|) ^ (2 - (d : ℝ)) ≤ 4) := by
  set f : ℕ → ℝ := fun j => (1 + (j : ℝ)) ^ (2 - (d : ℝ)) with hf
  have hexp : 2 - (d : ℝ) ≤ 0 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hanti : Antitone f := fun j j' hjj' => by
    have : (j : ℝ) ≤ j' := by exact_mod_cast hjj'
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp
  have hf0 : ∀ j, 0 ≤ f j := fun j => by simp only [hf]; positivity
  have hterm : ∀ i : ℕ, (1 + |(i : ℝ) - (t : ℝ)|) ^ (2 - (d : ℝ)) = f ((i : ℤ) - t).natAbs := by
    intro i
    simp only [hf, Nat.cast_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast]
  have hsum : ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - (t : ℝ)|) ^ (2 - (d : ℝ)) ≤
      2 * ∑ j ∈ Finset.range (r + 1), f j := by
    simp only [hterm]
    exact sum_antitone_natAbs_sub_le hanti hf0 r t
  refine ⟨fun h3 => hsum.trans ?_, fun h4 => hsum.trans ?_⟩
  · have hf3 : ∀ j : ℕ, f j = ((1 : ℝ) + j)⁻¹ := by
      intro j
      simp only [hf, h3]
      rw [show (2 : ℝ) - ((3 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    simp only [hf3]
    linarith [sum_inv_one_add_le_log r]
  · have hf4 : ∀ j : ℕ, f j ≤ (((1 : ℝ) + j) ^ 2)⁻¹ := by
      intro j
      simp only [hf]
      have hd4 : (2 : ℝ) - d ≤ -2 := by
        have : (4 : ℝ) ≤ d := by exact_mod_cast h4
        linarith
      calc (1 + (j : ℝ)) ^ (2 - (d : ℝ)) ≤ (1 + (j : ℝ)) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) hd4
        _ = (((1 : ℝ) + j) ^ 2)⁻¹ := by
            rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h2 := sum_inv_one_add_sq_le (r + 1)
    have h3 : ∑ j ∈ Finset.range (r + 1), f j ≤ 2 := by
      refine (Finset.sum_le_sum fun j _ => hf4 j).trans (h2.trans ?_)
      have : (0 : ℝ) ≤ 2 / ((r + 1 : ℕ) + 1) := by positivity
      linarith
    linarith

end HighDimCapacity

open HighDimCapacity

/-- `eq:hd-skeleton-sum` (lines 800-813): let `d ≥ 3`. There is a constant `C > 0`, depending only on `d`, such that
for every integer `r` and sites `x_0, …, x_r` with `(x_i)_k = a + s i` (`s = ±1`; the book's sites have first
coordinates `(x_i)_1 = i`), and every `z ∈ ℤ^d`, `2d ∑_{i=0}^r 𝒢(x_i - z) ≤ C log(r + 2)` if `d = 3` and `≤ C` if
`d ≥ 4`. The hypothesis is `eq:hd-green-bounds` at `d`, in the book's form (lines 709-714); only its upper bound is
used (`skeletonSum_le_sum`, `sum_one_add_abs_sub_rpow_le`). The bound holds for every `r ≥ 0`, the book's `r ≥ 1`
included. -/
theorem hd_skeleton_sum (hd : 3 ≤ d)
    (hgreen : ∃ c C : ℝ, 0 < c ∧
      (∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧
        zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ))) ∧
      ∀ v : Fin d → ℤ, Tendsto (fun y => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        (d = 3 → 2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C * Real.log (r + 2)) ∧
        (4 ≤ d → 2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C) := by
  obtain ⟨c, C₀, hc, hbounds, -⟩ := hgreen
  have hC₀ : 0 < C₀ := by
    have h := hbounds 0
    have hn : zdNorm (0 : Fin d → ℤ) = 0 := by simp [zdNorm]
    rw [hn, add_zero, Real.one_rpow, mul_one, mul_one] at h
    linarith [h.1, h.2]
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨12 * d * C₀, by positivity, fun r x k a s hs hx z => ?_⟩
  have h1 := skeletonSum_le_sum (by omega) hC₀.le (fun x => (hbounds x).2) hs hx z
  obtain ⟨h3, h4⟩ := sum_one_add_abs_sub_rpow_le hd r (s * (z k - a))
  have hlog : 0 ≤ Real.log (r + 2) := Real.log_nonneg (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
  have h2dC : 0 ≤ 2 * (d : ℝ) * C₀ := by positivity
  refine ⟨fun hd3 => h1.trans ?_, fun hd4 => h1.trans ?_⟩
  · calc 2 * (d : ℝ) * C₀ * ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - ((s * (z k - a) : ℤ) : ℝ)|) ^ (2 - (d : ℝ))
        ≤ 2 * d * C₀ * (6 * Real.log (r + 2)) := mul_le_mul_of_nonneg_left (h3 hd3) h2dC
      _ = 12 * d * C₀ * Real.log (r + 2) := by ring
  · calc 2 * (d : ℝ) * C₀ * ∑ i ∈ Finset.range (r + 1), (1 + |(i : ℝ) - ((s * (z k - a) : ℤ) : ℝ)|) ^ (2 - (d : ℝ))
        ≤ 2 * d * C₀ * 4 := mul_le_mul_of_nonneg_left (h4 hd4) h2dC
      _ ≤ 12 * d * C₀ := by nlinarith

/-! ### `p.hd-capacity-diameter` -/

namespace HighDimCapacity

/-- Lines 834-836: along a path in `K` from `u` to `w` the coordinate `k` changes by at most one at each step, so the
path visits a site with `k`-th coordinate `v` for every integer `v` between `u_k` and `w_k`. -/
theorem exists_coord_eq_of_walk {K : Set (Fin d → ℤ)} (k : Fin d) {u w : K}
    (p : ((zdGraph d).induce K).Walk u w) :
    ∀ v : ℤ, (u : Fin d → ℤ) k ≤ v → v ≤ (w : Fin d → ℤ) k → ∃ y ∈ K, y k = v := by
  induction p with
  | nil =>
    rename_i u
    intro v h1 h2
    exact ⟨u, u.2, le_antisymm h1 h2⟩
  | @cons a b c hadj p ih =>
    intro v h1 h2
    by_cases hb : (b : Fin d → ℤ) k ≤ v
    · exact ih v hb h2
    · have hab := abs_coord_sub_le_one_of_adj (SimpleGraph.induce_adj.1 hadj) k
      rw [abs_le] at hab
      exact ⟨a, a.2, by omega⟩

/-- Lines 834-836: a connected set `K` that contains sites `u` and `w` contains a site with `k`-th coordinate `v` for
every integer `v` with `u_k ≤ v ≤ w_k`. -/
theorem exists_coord_eq_of_isZdConnected {K : Set (Fin d → ℤ)} (hK : IsZdConnected K) (k : Fin d)
    {u w : Fin d → ℤ} (hu : u ∈ K) (hw : w ∈ K) {v : ℤ} (h1 : u k ≤ v) (h2 : v ≤ w k) : ∃ y ∈ K, y k = v := by
  have hK' : ((zdGraph d).induce K).Connected := hK
  obtain ⟨p⟩ := hK'.preconnected ⟨u, hu⟩ ⟨w, hw⟩
  exact exists_coord_eq_of_walk k p v h1 h2

/-- Lines 830-832: for a finite set `K` with at least two sites, choose a coordinate `k` in which the sites of `K`
take the largest range of values, `m, …, m + r` (attained at sites `u` and `w`); then `r ≥ diam(K)/√d` and `r ≥ 1`. -/
theorem exists_coord_range (K : Finset (Fin d → ℤ)) (hK : 2 ≤ K.card) :
    ∃ k : Fin d, ∃ m : ℤ, ∃ r : ℕ, 1 ≤ r ∧ zdDiam K / Real.sqrt d ≤ r ∧ (∃ u ∈ K, u k = m) ∧
      ∃ w ∈ K, w k = m + r := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
  have hne : K.Nonempty := ⟨y, hy⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j, y j ≠ z j := Function.ne_iff.1 hyz
  set lo : Fin d → ℤ := fun j => K.inf' hne (fun x => x j) with hlo
  set hi : Fin d → ℤ := fun j => K.sup' hne (fun x => x j) with hhi
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j => hi j - lo j) ⟨j₀, Finset.mem_univ _⟩
  have hspread : ∀ j, ∀ x ∈ K, ∀ x' ∈ K, |x j - x' j| ≤ hi k - lo k := by
    intro j x hx x' hx'
    have hkj := hk j (Finset.mem_univ _)
    have h1 : x j ≤ hi j := Finset.le_sup' (fun x => x j) hx
    have h2 : lo j ≤ x' j := Finset.inf'_le (fun x => x j) hx'
    have h3 : x' j ≤ hi j := Finset.le_sup' (fun x => x j) hx'
    have h4 : lo j ≤ x j := Finset.inf'_le (fun x => x j) hx
    rw [abs_le]
    constructor <;> linarith
  have hr0 : 0 ≤ hi k - lo k := (abs_nonneg _).trans (hspread k y hy y hy)
  refine ⟨k, lo k, (hi k - lo k).toNat, ?_, ?_, ?_, ?_⟩
  · have h := hspread j₀ y hy z hz
    have : 1 ≤ |y j₀ - z j₀| := Int.one_le_abs (sub_ne_zero.2 hj₀)
    omega
  · obtain ⟨y', hy', z', hz', hD⟩ := exists_zdNorm_sub_eq_zdDiam hne
    rw [← hD]
    have hd0 : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast j₀.pos)
    rw [div_le_iff₀ hd0]
    have hrR : (((hi k - lo k).toNat : ℕ) : ℝ) = ((hi k - lo k : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hr0
    have hr0R : (0 : ℝ) ≤ ((hi k - lo k : ℤ) : ℝ) := by exact_mod_cast hr0
    rw [hrR]
    unfold zdNorm
    calc Real.sqrt (∑ j, (((y' - z') j : ℤ) : ℝ) ^ 2)
        ≤ Real.sqrt (∑ _j : Fin d, ((hi k - lo k : ℤ) : ℝ) ^ 2) := by
          refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
          have hj : |(((y' - z') j : ℤ) : ℝ)| ≤ ((hi k - lo k : ℤ) : ℝ) := by
            rw [← Int.cast_abs]
            exact_mod_cast hspread j y' hy' z' hz'
          exact sq_le_sq' (by linarith [(abs_le.1 hj).1]) (abs_le.1 hj).2
      _ = ((hi k - lo k : ℤ) : ℝ) * Real.sqrt d := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hr0R]
          ring
  · obtain ⟨u, hu, hueq⟩ := Finset.exists_mem_eq_inf' hne (fun x => x k)
    exact ⟨u, hu, hueq.symm⟩
  · obtain ⟨w, hw, hweq⟩ := Finset.exists_mem_eq_sup' hne (fun x => x k)
    refine ⟨w, hw, ?_⟩
    rw [Int.toNat_of_nonneg hr0]
    have : hi k = w k := hweq
    omega

/-- Lines 837-843: summing `eq:hd-last-exit` over `y = x_0, …, x_r ∈ K`, where its left side equals one, gives
`r + 1 = 2d ∑_{z ∈ K} esc_K(z) ∑_{i=0}^r 𝒢(x_i - z) ≤ cap(K) B` for every bound `B` of `2d ∑_{i=0}^r 𝒢(x_i - z)` over
`z ∈ ℤ^d` (the book takes `B` the maximum). `𝒢(z - x_i) = 𝒢(x_i - z)` since `𝒢` is even (line 706). The hypothesis
`hlast` is `eq:hd-last-exit` at `K` (`p.hd-harmonic`(a), lines 729-733). -/
theorem add_one_le_zdCap_mul (hd : 1 ≤ d) {K : Finset (Fin d → ℤ)}
    (hlast : ∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x)
    {r : ℕ} {x : ℕ → Fin d → ℤ} (hx : ∀ i ≤ r, x i ∈ K) {B : ℝ}
    (hB : ∀ z : Fin d → ℤ, 2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ B) :
    (r : ℝ) + 1 ≤ zdCap d K * B := by
  have hone : ∀ i ∈ Finset.range (r + 1), (1 : ℝ) = 2 * d * ∑ z ∈ K, zdGreen d (z - x i) * zdEsc d K z := by
    intro i hi
    rw [← hlast, zdHitFiniteProb_of_mem (Finset.mem_coe.2 (hx i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))]
  calc (r : ℝ) + 1 = ∑ i ∈ Finset.range (r + 1), (1 : ℝ) := by simp
    _ = ∑ i ∈ Finset.range (r + 1), 2 * d * ∑ z ∈ K, zdGreen d (z - x i) * zdEsc d K z := Finset.sum_congr rfl hone
    _ = ∑ z ∈ K, zdEsc d K z * (2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z)) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
        rw [ExternalDLA.HighDimHarmonic.zdGreen_sub_comm hd z (x i)]
        ring
    _ ≤ ∑ z ∈ K, zdEsc d K z * B :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hB z) (zdEsc_nonneg _ z)
    _ = zdCap d K * B := by rw [zdCap_coe_finset, Finset.sum_mul]

/-- FILL (lines 845-846, "`t ↦ t/log(t + 2)` increases on `[0, ∞)`", stated without proof): for `0 ≤ s ≤ t`,
`s/log(s + 2) ≤ t/log(t + 2)`. By concavity of `log`, `log(s + 2) ≥ (s/t) log(t + 2) + (1 - s/t) log 2 ≥
(s/t) log(t + 2)`. -/
theorem div_log_add_two_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    s / Real.log (s + 2) ≤ t / Real.log (t + 2) := by
  have hlogs : 0 < Real.log (s + 2) := Real.log_pos (by linarith)
  have hlogt : 0 < Real.log (t + 2) := Real.log_pos (by linarith)
  rcases hs.eq_or_lt with rfl | hs0
  · rw [zero_div]
    exact div_nonneg (by linarith) hlogt.le
  have ht0 : 0 < t := hs0.trans_le hst
  rw [div_le_div_iff₀ hlogs hlogt]
  have hb : 0 ≤ 1 - s / t := by rw [sub_nonneg, div_le_one ht0]; exact hst
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 (by linarith : (0 : ℝ) < t + 2))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 2)) (div_nonneg hs ht0.le) hb (by ring : s / t + (1 - s / t) = 1)
  have harg : (s / t) • (t + 2) + (1 - s / t) • (2 : ℝ) = s + 2 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [harg] at hconc
  simp only [smul_eq_mul] at hconc
  have hlog2 : 0 ≤ (1 - s / t) * Real.log 2 := mul_nonneg hb (Real.log_nonneg (by norm_num))
  have h : s / t * Real.log (t + 2) ≤ Real.log (s + 2) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ ht0] at h
  linarith

end HighDimCapacity

/-- `p.hd-capacity-diameter` (lines 817-848): let `d ≥ 3`. There is a constant `c > 0`, depending only on `d`, such
that every finite connected set `K ⊂ ℤ^d` with at least two sites has `cap(K) ≥ c diam(K)/log(diam(K) + 2)` if
`d = 3` and `cap(K) ≥ c diam(K)` if `d ≥ 4`. The conclusion is the body of `Book.Statement.p_hd_capacity_diameter`.

Hypotheses (proved elsewhere in the library): `hharm` is the body of `Book.Statement.p_hd_harmonic` (`p.hd-harmonic`, lines
726-742), verbatim; only `eq:hd-last-exit` of part (a) is used. `hgreen` is `eq:hd-green-bounds` (lines 709-714) for
every `d ≥ 3`, in the book's form, as in `hd_skeleton_sum`.

Proof (book order): the coordinate `k` of largest range `m, …, m + r`, with `r ≥ diam(K)/√d` and `r ≥ 1`
(`exists_coord_range`, lines 830-832); sites `x_i ∈ K` with `(x_i)_k = m + i` (`exists_coord_eq_of_isZdConnected`,
lines 833-836); `r + 1 ≤ cap(K) B` with `B` the bound of `eq:hd-skeleton-sum` (`add_one_le_zdCap_mul`,
`hd_skeleton_sum`, lines 837-845); then `t ↦ t/log(t + 2)` increases and `r ≥ diam(K)/√d` (`div_log_add_two_mono`,
lines 845-847). The constant is `c = 1/(C √d)`, `C` that of `eq:hd-skeleton-sum`. -/
theorem hd_capacity_diameter
    (hharm : ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
      ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
          1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
        ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
          (𝓝 (zdEsc d K x / zdCap d K)))
    (hgreen : ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧
      (∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧
        zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ))) ∧
      ∀ v : Fin d → ℤ, Tendsto (fun y => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1)) :
    ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ K : Finset (Fin d → ℤ), IsZdConnected (K : Set (Fin d → ℤ)) →
      2 ≤ K.card →
      (d = 3 → c * zdDiam K / Real.log (zdDiam K + 2) ≤ zdCap d K) ∧ (4 ≤ d → c * zdDiam K ≤ zdCap d K) := by
  intro d hd
  obtain ⟨C, hC, hsum⟩ := hd_skeleton_sum hd (hgreen d hd)
  have hsqrt : 0 < Real.sqrt d := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < d by omega))
  have hsqrt1 : 1 ≤ Real.sqrt d := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ d by omega))
  refine ⟨1 / (C * Real.sqrt d), by positivity, fun K hK hcard => ?_⟩
  have hne : K.Nonempty := Finset.card_pos.1 (by omega)
  have hlast := (hharm d hd K hne).1.1
  -- lines 830-832: the coordinate `k` of largest range `m, …, m + r`, `r ≥ diam(K)/√d`, `r ≥ 1`
  obtain ⟨k, m, r, hr1, hdiam, ⟨u, hu, huk⟩, ⟨w, hw, hwk⟩⟩ := exists_coord_range K hcard
  -- lines 833-836: sites `x_i ∈ K` with `(x_i)_k = m + i`
  have hsites : ∀ i : ℕ, i ≤ r → ∃ y ∈ K, y k = m + 1 * i := fun i hi =>
    exists_coord_eq_of_isZdConnected hK k (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hw) (v := m + 1 * i)
      (by rw [huk]; omega) (by rw [hwk]; omega)
  choose! x hxK hxk using hsites
  -- lines 837-845: `r + 1 ≤ cap(K) B` with the bound `B` of `eq:hd-skeleton-sum`
  have hB := fun z => hsum r x k m 1 (Or.inl rfl) hxk z
  set D := zdDiam K with hDdef
  have hD0 : 0 ≤ D := NNReal.coe_nonneg _
  have hcap0 := zdCap_nonneg (d := d) (K : Set (Fin d → ℤ))
  have hrD : D / Real.sqrt d ≤ r := hdiam
  refine ⟨fun hd3 => ?_, fun hd4 => ?_⟩
  · -- `d = 3`: `r/log(r + 2) ≤ C cap(K)`, then monotonicity of `t ↦ t/log(t + 2)` at `diam(K)/√d ≤ r`
    have hlogr : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith [(r.cast_nonneg : (0 : ℝ) ≤ r)])
    have hrc := add_one_le_zdCap_mul (by omega) hlast hxK (B := C * Real.log (r + 2)) fun z => (hB z).1 hd3
    have h1 : (r : ℝ) / Real.log (r + 2) ≤ zdCap d K * C := by
      rw [div_le_iff₀ hlogr]
      nlinarith
    have h2 : D / Real.sqrt d / Real.log (D / Real.sqrt d + 2) ≤ (r : ℝ) / Real.log (r + 2) :=
      div_log_add_two_mono (by positivity) hrD
    have hDs : D / Real.sqrt d ≤ D := div_le_self hD0 hsqrt1
    have h3 : D / Real.sqrt d / Real.log (D + 2) ≤ D / Real.sqrt d / Real.log (D / Real.sqrt d + 2) :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith [div_nonneg hD0 hsqrt.le]))
        (Real.log_le_log (by linarith [div_nonneg hD0 hsqrt.le]) (by linarith))
    have heq : 1 / (C * Real.sqrt d) * D / Real.log (D + 2) = D / Real.sqrt d / Real.log (D + 2) / C := by
      field_simp
    rw [heq, div_le_iff₀ hC]
    linarith
  · -- `d ≥ 4`: `r ≤ C cap(K)` and `diam(K)/√d ≤ r`
    have hrc := add_one_le_zdCap_mul (by omega) hlast hxK (B := C) fun z => (hB z).2 hd4
    have heq : 1 / (C * Real.sqrt d) * D = D / Real.sqrt d / C := by
      field_simp
    rw [heq, div_le_iff₀ hC]
    linarith

end LaplacianGrowth.ExternalDLA
