import LaplacianGrowth.Potential.BallGreens
import LaplacianGrowth.Potential.GreenContinuumIntegral
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Log

/-!
# Summability of powers of the Green function (`x.alpha-green-summability`)

The solution of `x.alpha-green-summability` (book pin `65beea4`, `chapter-solutions.tex` lines 2460-2472), step by step:

1. by `t.greenasymp`, `𝒢(x) ≍ |x|^{2-d}` for all sufficiently large `|x|` (`green_comparable`);
2. the annulus `{x : 2^k ≤ |x|_∞ < 2^{k+1}}` contains `≍ 2^{kd}` sites (`card_ann_ge`, `card_ann_le`);
3. its contribution to the sum is `≍ 2^{k(d - α(d-2))}` (`ann_sum_ge`, `ann_sum_le`);
4. the resulting geometric series diverges if and only if `d - α(d-2) ≥ 0`, that is `α ≤ d/(d-2)`
   (`tsum_green_rpow_eq_top_iff`).
-/

namespace LaplacianGrowth.ExercisesPlanarSummability

open Finset
open scoped ENNReal

variable {d : ℕ}

/-! ### The sup norm and the boxes `{|x|_∞ < M}` -/

/-- The sup norm `|x|_∞ = max_i |x_i|` of `x ∈ ℤ^d` (solution line 2463), as a natural number. -/
def supNorm (x : Fin d → ℤ) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem natAbs_le_supNorm (x : Fin d → ℤ) (i : Fin d) : (x i).natAbs ≤ supNorm x :=
  Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

theorem abs_le_supNorm (x : Fin d → ℤ) (i : Fin d) : |((x i : ℤ) : ℝ)| ≤ supNorm x := by
  have h : ((x i).natAbs : ℝ) ≤ supNorm x := by exact_mod_cast natAbs_le_supNorm x i
  rwa [Nat.cast_natAbs, Int.cast_abs] at h

theorem supNorm_lt_iff {x : Fin d → ℤ} {M : ℕ} (hM : 0 < M) : supNorm x < M ↔ ∀ i, (x i).natAbs < M := by
  unfold supNorm
  rw [Finset.sup_lt_iff (by simpa [Nat.bot_eq_zero] using hM)]
  simp

/-- `|x|_∞ ≤ |x|`. -/
theorem supNorm_le_zdNorm (x : Fin d → ℤ) : (supNorm x : ℝ) ≤ zdNorm x := by
  rcases (Finset.univ : Finset (Fin d)).eq_empty_or_nonempty with h | h
  · have : supNorm x = 0 := by simp [supNorm, h]
    rw [this, Nat.cast_zero]
    exact Real.sqrt_nonneg _
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ h (fun i => (x i).natAbs)
    have : (supNorm x : ℝ) = |((x i : ℤ) : ℝ)| := by
      rw [supNorm, hi, Nat.cast_natAbs, Int.cast_abs]
    rw [this]
    exact ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm x i

/-- `|x| ≤ √d |x|_∞`. -/
theorem zdNorm_le_supNorm (x : Fin d → ℤ) : zdNorm x ≤ Real.sqrt d * supNorm x := by
  unfold zdNorm
  have h : ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ (d : ℝ) * (supNorm x : ℝ) ^ 2 := by
    calc ∑ i, ((x i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin d, (supNorm x : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNorm x i) 2
      _ = _ := by simp
  calc Real.sqrt _ ≤ Real.sqrt ((d : ℝ) * (supNorm x : ℝ) ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt d * supNorm x := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]

/-- The box `{x ∈ ℤ^d : |x|_∞ < M}`. -/
noncomputable def box (d M : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ioo (-(M : ℤ)) M

theorem mem_box {M : ℕ} (hM : 0 < M) {x : Fin d → ℤ} : x ∈ box d M ↔ supNorm x < M := by
  rw [supNorm_lt_iff hM]
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ioo]
  refine forall_congr' fun i => ?_
  rw [← Int.ofNat_lt, Int.natCast_natAbs, abs_lt]

theorem card_box (d M : ℕ) (hM : 0 < M) : (box d M).card = (2 * M - 1) ^ d := by
  simp only [box, Fintype.card_piFinset, Int.card_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

/-! ### Step 2: the annuli `{2^k ≤ |x|_∞ < 2^{k+1}}` contain `≍ 2^{kd}` sites -/

/-- The annulus `{x ∈ ℤ^d : 2^k ≤ |x|_∞ < 2^{k+1}}` of the solution (line 2463). -/
noncomputable def ann (d k : ℕ) : Finset (Fin d → ℤ) := (box d (2 ^ (k + 1))).filter fun x => 2 ^ k ≤ supNorm x

theorem mem_ann {k : ℕ} {x : Fin d → ℤ} : x ∈ ann d k ↔ 2 ^ k ≤ supNorm x ∧ supNorm x < 2 ^ (k + 1) := by
  rw [ann, Finset.mem_filter, mem_box (by positivity)]
  exact and_comm

theorem card_ann_add (d k : ℕ) : (ann d k).card + (2 * 2 ^ k - 1) ^ d = (2 * 2 ^ (k + 1) - 1) ^ d := by
  rw [← card_box d _ (by positivity), ← card_box d _ (by positivity), ann]
  have h : (box d (2 ^ (k + 1))).filter (fun x => ¬ 2 ^ k ≤ supNorm x) = box d (2 ^ k) := by
    ext x
    rw [Finset.mem_filter, mem_box (by positivity), mem_box (by positivity), not_le]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨h.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self k)), h⟩
  rw [← h]
  exact Finset.card_filter_add_card_filter_not _

theorem two_mul_pow_succ_sub (k : ℕ) : 2 * 2 ^ (k + 1) - 1 = 2 ^ (k + 1) + (2 * 2 ^ k - 1) := by
  have := Nat.one_le_two_pow (n := k)
  rw [pow_succ]
  omega

/-- The annulus contains at least `2^{(k+1)d}` sites (step 2, lower bound). -/
theorem card_ann_ge (hd : d ≠ 0) (k : ℕ) : (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d ≤ (ann d k).card := by
  have h1 := card_ann_add d k
  rw [two_mul_pow_succ_sub] at h1
  have h2 : (2 ^ (k + 1)) ^ d + (2 * 2 ^ k - 1) ^ d ≤ (2 ^ (k + 1) + (2 * 2 ^ k - 1)) ^ d :=
    pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hd
  have h3 : (2 ^ (k + 1)) ^ d ≤ (ann d k).card := by omega
  have h4 : ((2 ^ (k + 1)) ^ d : ℕ) = ((2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) := by
    push_cast
    rw [← mul_pow, pow_succ, mul_comm]
  rw [← h4]
  exact_mod_cast h3

/-- The annulus contains at most `4^d 2^{kd}` sites (step 2, upper bound). -/
theorem card_ann_le (d k : ℕ) : ((ann d k).card : ℝ) ≤ (4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
  have h1 := card_ann_add d k
  have h2 : 2 * 2 ^ (k + 1) - 1 ≤ 4 * 2 ^ k := by rw [pow_succ]; omega
  have h3 : (ann d k).card ≤ (4 * 2 ^ k) ^ d :=
    (Nat.le.intro h1).trans (Nat.pow_le_pow_left h2 d)
  have h4 : (((4 * 2 ^ k) ^ d : ℕ) : ℝ) = (4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
    push_cast
    rw [mul_pow]
  rw [← h4]
  exact_mod_cast h3

/-! ### Step 1: `𝒢(x) ≍ |x|^{2-d}` for large `|x|` -/

/-- Step 1 (solution lines 2461-2462): by `t.greenasymp`, `𝒢(x) ≍ |x|^{2-d}` for all sufficiently large `|x|`: there are
`c₁, c₂ > 0` and `R > 0` with `c₁ |x|^{2-d} ≤ 𝒢(x) ≤ c₂ |x|^{2-d}` for `|x| ≥ R`. -/
theorem green_comparable (hd : 3 ≤ d) : ∃ c₁ c₂ R : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < R ∧ ∀ x : Fin d → ℤ, R ≤ zdNorm x →
    c₁ * zdNorm x ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧ zdGreen d x ≤ c₂ * zdNorm x ^ (2 - (d : ℝ)) := by
  obtain ⟨C, R₀, h⟩ := BallGreens.greenasymp_of_three hd
  have ha := ExternalDLA.HighDimHarmonic.greenConstAd_pos_of_three_le hd
  set a := greenConstAd d with ha_def
  refine ⟨a / 2, 3 * a / 2, max R₀ (2 * |C| / a + 1), by positivity, by positivity,
    lt_of_lt_of_le (by positivity) (le_max_right _ _), fun x hx => ?_⟩
  have hx0 : R₀ ≤ zdNorm x := le_trans (le_max_left _ _) hx
  have hx1 : 2 * |C| / a + 1 ≤ zdNorm x := le_trans (le_max_right _ _) hx
  set r := zdNorm x with hr_def
  have hCa : 0 ≤ 2 * |C| / a := by positivity
  have hr1 : 1 ≤ r := by linarith
  have hrpos : 0 < r := by linarith
  have hp : 0 < r ^ (-(d : ℝ)) := Real.rpow_pos_of_pos hrpos _
  have hsplit : r ^ (2 - (d : ℝ)) = r ^ 2 * r ^ (-(d : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hrpos]
    ring_nf
  have hr2 : 2 * |C| / a ≤ r ^ 2 := by nlinarith
  have hCr : |C| ≤ a / 2 * r ^ 2 := by
    rw [div_le_iff₀ ha] at hr2
    linarith
  have key : |C| * r ^ (-(d : ℝ)) ≤ a / 2 * r ^ (2 - (d : ℝ)) := by
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hCr hp.le
  have h1 := h x hx0
  rw [abs_le] at h1
  have hC1 : C * r ^ (-(d : ℝ)) ≤ |C| * r ^ (-(d : ℝ)) := mul_le_mul_of_nonneg_right (le_abs_self C) hp.le
  have hC2 : -(|C| * r ^ (-(d : ℝ))) ≤ C * r ^ (-(d : ℝ)) := by
    rw [← neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_abs_le C) hp.le
  constructor <;> nlinarith

/-! ### Step 3: the contribution of an annulus is `≍ 2^{k(d - α(d-2))}` -/

/-- `(2^k)^d ((2^k)^{2-d})^α = ρ^k` with `ρ = 2^{d + (2-d)α} = 2^{d - α(d-2)}`. -/
theorem pow_identity (k : ℕ) (α : ℝ) :
    ((2 : ℝ) ^ k) ^ d * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ))) ^ α = ((2 : ℝ) ^ ((d : ℝ) + (2 - (d : ℝ)) * α)) ^ k := by
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  rw [← Real.rpow_mul ht.le, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add ht, ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf

/-- For `x` in the `k`-th annulus with `2^k ≥ R`: `|x| ≥ R`, `2^k ≤ |x| ≤ 2√d 2^k`. -/
theorem zdNorm_bounds_of_mem_ann {k : ℕ} {x : Fin d → ℤ} (hx : x ∈ ann d k) :
    (2 : ℝ) ^ k ≤ zdNorm x ∧ zdNorm x ≤ 2 * Real.sqrt d * (2 : ℝ) ^ k := by
  rw [mem_ann] at hx
  have h1 : ((2 ^ k : ℕ) : ℝ) ≤ supNorm x := by exact_mod_cast hx.1
  have h2 : (supNorm x : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hx.2.le
  push_cast at h1 h2
  refine ⟨h1.trans (supNorm_le_zdNorm x), (zdNorm_le_supNorm x).trans ?_⟩
  rw [pow_succ] at h2
  have := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (d : ℝ))
  linarith

/-- Step 3, lower bound: for `2^k ≥ R`, the `k`-th annulus contributes at least `L ρ^k`. -/
theorem ann_sum_ge (hd : 3 ≤ d) {c₁ R α : ℝ} (hc₁ : 0 < c₁) (hα : 0 < α)
    (hG : ∀ x : Fin d → ℤ, R ≤ zdNorm x → c₁ * zdNorm x ^ (2 - (d : ℝ)) ≤ zdGreen d x) {k : ℕ} (hk : R ≤ (2 : ℝ) ^ k) :
    (2 : ℝ) ^ d * (c₁ * (2 * Real.sqrt d) ^ (2 - (d : ℝ))) ^ α * ((2 : ℝ) ^ ((d : ℝ) + (2 - (d : ℝ)) * α)) ^ k ≤
      ∑ x ∈ ann d k, zdGreen d x ^ α := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 2 - (d : ℝ) ≤ 0 := by linarith
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
  set m := (c₁ * (2 * Real.sqrt d) ^ (2 - (d : ℝ))) ^ α * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ))) ^ α with hm
  have hmin : ∀ x ∈ ann d k, m ≤ zdGreen d x ^ α := by
    intro x hx
    obtain ⟨h1, h2⟩ := zdNorm_bounds_of_mem_ann hx
    have hr : 0 < zdNorm x := ht.trans_le h1
    have hle : c₁ * (2 * Real.sqrt d * (2 : ℝ) ^ k) ^ (2 - (d : ℝ)) ≤ zdGreen d x :=
      le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr h2 hexp) hc₁.le) (hG x (hk.trans h1))
    have hpos : 0 ≤ c₁ * (2 * Real.sqrt d * (2 : ℝ) ^ k) ^ (2 - (d : ℝ)) := by positivity
    calc m = (c₁ * (2 * Real.sqrt d * (2 : ℝ) ^ k) ^ (2 - (d : ℝ))) ^ α := by
          rw [hm, ← Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) ht.le, mul_assoc]
      _ ≤ zdGreen d x ^ α := Real.rpow_le_rpow hpos hle hα.le
  have hcard := Finset.card_nsmul_le_sum (ann d k) (fun x => zdGreen d x ^ α) m hmin
  rw [nsmul_eq_mul] at hcard
  have hm0 : 0 ≤ m := by positivity
  have hc := mul_le_mul_of_nonneg_right (card_ann_ge (d := d) (by omega) k) hm0
  calc _ = (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d * m := by
        rw [← pow_identity k α, hm]
        ring
    _ ≤ _ := hc.trans hcard

/-- Step 3, upper bound: for `2^k ≥ R`, the `k`-th annulus contributes at most `U ρ^k`. -/
theorem ann_sum_le (hd : 3 ≤ d) {c₂ R α : ℝ} (hc₂ : 0 < c₂) (hα : 0 < α)
    (hG : ∀ x : Fin d → ℤ, R ≤ zdNorm x → zdGreen d x ≤ c₂ * zdNorm x ^ (2 - (d : ℝ)))
    (hGpos : ∀ x : Fin d → ℤ, 0 < zdGreen d x) {k : ℕ} (hk : R ≤ (2 : ℝ) ^ k) :
    ∑ x ∈ ann d k, zdGreen d x ^ α ≤
      (4 : ℝ) ^ d * c₂ ^ α * ((2 : ℝ) ^ ((d : ℝ) + (2 - (d : ℝ)) * α)) ^ k := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hexp : 2 - (d : ℝ) ≤ 0 := by linarith
  have ht : (0 : ℝ) < 2 ^ k := by positivity
  set M := c₂ ^ α * (((2 : ℝ) ^ k) ^ (2 - (d : ℝ))) ^ α with hM
  have hmax : ∀ x ∈ ann d k, zdGreen d x ^ α ≤ M := by
    intro x hx
    obtain ⟨h1, -⟩ := zdNorm_bounds_of_mem_ann hx
    have hle : zdGreen d x ≤ c₂ * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) :=
      (hG x (hk.trans h1)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ht h1 hexp) hc₂.le)
    calc zdGreen d x ^ α ≤ (c₂ * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ))) ^ α := Real.rpow_le_rpow (hGpos x).le hle hα.le
      _ = M := by rw [hM, Real.mul_rpow hc₂.le (by positivity)]
  have hsum := Finset.sum_le_card_nsmul (ann d k) (fun x => zdGreen d x ^ α) M hmax
  rw [nsmul_eq_mul] at hsum
  have hM0 : 0 ≤ M := by positivity
  have hc := mul_le_mul_of_nonneg_right (card_ann_le d k) hM0
  calc _ ≤ _ := hsum.trans hc
    _ = _ := by
        rw [← pow_identity k α, hM]
        ring

/-! ### Step 4: the geometric series -/

/-- The fibres of `x ↦ log₂ |x|_∞`: for `k ≥ 1` the fibre over `k` is the annulus `ann d k`. -/
theorem fiber_eq_ann {k : ℕ} (hk : k ≠ 0) :
    (fun x : Fin d → ℤ => Nat.log 2 (supNorm x)) ⁻¹' {k} = ↑(ann d k) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_ann]
  exact Nat.log_eq_iff (Or.inl hk)

theorem fiber_subset_box (k : ℕ) :
    (fun x : Fin d → ℤ => Nat.log 2 (supNorm x)) ⁻¹' {k} ⊆ ↑(box d (2 ^ (k + 1))) := by
  intro x hx
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
  rw [Finset.mem_coe, mem_box (by positivity), ← hx]
  exact Nat.lt_pow_succ_log_self (by norm_num) _

/-- `α ≤ d/(d - 2)` if and only if `d - α(d - 2) ≥ 0`. -/
theorem le_div_iff_exponent (hd : 3 ≤ d) (α : ℝ) :
    α ≤ (d : ℝ) / ((d : ℝ) - 2) ↔ 0 ≤ (d : ℝ) + (2 - (d : ℝ)) * α := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [le_div_iff₀ (by linarith)]
  constructor <;> intro h <;> nlinarith

/-- Step 4 (solution lines 2464-2470): `∑_{x ∈ ℤ^d} 𝒢(x)^α = ∞` if and only if `α ≤ d/(d-2)`: the sum is the sum over
the annuli, whose contributions are `≍ ρ^k` with `ρ = 2^{d - α(d-2)}`, and the geometric series diverges iff `ρ ≥ 1`. -/
theorem tsum_green_rpow_eq_top_iff (hd : 3 ≤ d) {α : ℝ} (hα : 0 < α) :
    (∑' x : Fin d → ℤ, ENNReal.ofReal (zdGreen d x ^ α)) = ⊤ ↔ α ≤ (d : ℝ) / ((d : ℝ) - 2) := by
  obtain ⟨c₁, c₂, R, hc₁, hc₂, hR, hG⟩ := green_comparable hd
  have hGpos : ∀ x : Fin d → ℤ, 0 < zdGreen d x := fun x => (KilledGreen.crude_potential d hd).1 x
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1 : ℝ) < 2)
  set k₀ := n + 1 with hk₀
  have hk₀R : ∀ k, k₀ ≤ k → R ≤ (2 : ℝ) ^ k := fun k hk =>
    hn.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  set φ : (Fin d → ℤ) → ℕ := fun x => Nat.log 2 (supNorm x) with hφ
  set f : (Fin d → ℤ) → ℝ≥0∞ := fun x => ENNReal.ofReal (zdGreen d x ^ α) with hf
  set G : ℕ → ℝ≥0∞ := fun k => ∑' x : φ ⁻¹' {k}, f x with hGdef
  have hsum : (∑' x, f x) = ∑' k, G k := (ENNReal.tsum_fiberwise f φ).symm
  have hGann : ∀ k, k ≠ 0 → G k = ENNReal.ofReal (∑ x ∈ ann d k, zdGreen d x ^ α) := by
    intro k hk
    simp only [hGdef]
    rw [fiber_eq_ann hk, Finset.tsum_subtype' (ann d k) f,
      ENNReal.ofReal_sum_of_nonneg fun x _ => Real.rpow_nonneg (hGpos x).le _]
  set ρ := (2 : ℝ) ^ ((d : ℝ) + (2 - (d : ℝ)) * α) with hρ
  rw [le_div_iff_exponent hd]
  constructor
  · -- the sum is finite when `d - α(d-2) < 0`
    intro htop
    by_contra hneg
    push Not at hneg
    have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hneg
    have hρ0 : 0 ≤ ρ := by positivity
    set U := (4 : ℝ) ^ d * c₂ ^ α with hU
    have hGle : ∀ k, G k ≤ (if k < k₀ then G k else 0) + ENNReal.ofReal (U * ρ ^ k) := by
      intro k
      by_cases hk : k < k₀
      · rw [if_pos hk]
        exact le_self_add
      · rw [if_neg hk, zero_add, hGann k (by omega)]
        exact ENNReal.ofReal_le_ofReal (ann_sum_le hd hc₂ hα (fun x hx => (hG x hx).2) hGpos (hk₀R k (by omega)))
    have hfin1 : (∑' k, if k < k₀ then G k else 0) ≠ ⊤ := by
      rw [tsum_eq_sum (s := Finset.range k₀) (fun k hk => by rw [if_neg (by simpa using hk)])]
      refine ENNReal.sum_ne_top.2 fun k _ => ?_
      split_ifs
      · refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_mono_subtype f (fiber_subset_box k))
        rw [Finset.tsum_subtype' (box d (2 ^ (k + 1))) f]
        exact ENNReal.sum_ne_top.2 fun x _ => ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
    have hfin2 : (∑' k, ENNReal.ofReal (U * ρ ^ k)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        ((summable_geometric_of_lt_one hρ0 hρ1).mul_left U)]
      exact ENNReal.ofReal_ne_top
    have hle : (∑' k, G k) ≤ (∑' k, if k < k₀ then G k else 0) + ∑' k, ENNReal.ofReal (U * ρ ^ k) := by
      rw [← ENNReal.tsum_add]
      exact ENNReal.tsum_le_tsum hGle
    rw [hsum] at htop
    rw [htop, top_le_iff] at hle
    exact ENNReal.add_ne_top.2 ⟨hfin1, hfin2⟩ hle
  · -- the sum is infinite when `d - α(d-2) ≥ 0`
    intro hnonneg
    have hρ1 : 1 ≤ ρ := Real.one_le_rpow (by norm_num) hnonneg
    set L := (2 : ℝ) ^ d * (c₁ * (2 * Real.sqrt d) ^ (2 - (d : ℝ))) ^ α with hL
    have hL0 : 0 < L := by
      have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
      have : 0 < Real.sqrt d := Real.sqrt_pos.2 (by linarith)
      positivity
    have hGge : ∀ j, ENNReal.ofReal L ≤ G (j + k₀) := by
      intro j
      rw [hGann _ (by omega)]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_ (ann_sum_ge hd hc₁ hα (fun x hx => (hG x hx).1) (hk₀R _ (by omega))))
      exact le_mul_of_one_le_right hL0.le (one_le_pow₀ hρ1)
    have h1 : (∑' j : ℕ, ENNReal.ofReal L) ≤ ∑' k, G k :=
      (ENNReal.tsum_le_tsum hGge).trans (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective k₀) G)
    rw [ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using hL0), top_le_iff] at h1
    rw [hsum]
    exact h1

end LaplacianGrowth.ExercisesPlanarSummability
