import LaplacianGrowth.Potential.ExercisesPlanarAvoidanceDefs
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Potential.PotentialKernel
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The walk avoiding the origin in `ℤ²` (`x.planar-avoidance`, first three parts)

The solution of `x.planar-avoidance` (book pin `65beea4`, `chapter-solutions.tex` lines 2443-2458), first part
(lines 2444-2450):

1. by `l.potential-killed-green`, `2a(x) = 𝒢_{ℤ²∖{0}}(x, x) > 0` for `x ≠ 0` (`pk_pos_of_ne`), and `Δa = δ_0`, so the
   probabilities `p^a(x, ·)` sum to one (`sum_prob`); since `a(0) = 0` the walk never visits `0` (`prob_zero`);
2. by `eq:h-telescoping`, each path from `x` to `x` avoiding `0` has the same probability as for simple random walk:
   `p_n(x, y)` and `P_x{X_n = y, n < τ_0}` are sums over the paths (`pow_eq_pathSum`, paths through `0` contributing `0`
   by `prod_eq_zero_of_hits`; `kP_eq_pathSum`; both FILL), `prod_prob` on each path, and summing gives
   `p_n(x, y) = (a(y)/a(x)) P_x{X_n = y, n < τ_0}` (`pow_eq_kP`); for `y = x` the ratio is `1`, so the expected number
   of visits to `x` is `4 𝒢_{ℤ²∖{0}}(x, x) = 8 a(x)` (`hasSum_visits`);
3. `8 a(x) < ∞`, hence the walk is transient (`return_lt_one`; FILL: the first-visit decomposition
   `p_{n+1}(x, x) = ∑_{k ≤ n} r_k p_{n-k}(x, x)` and the renewal inequality `(∑_{k<K} r_k) ∑_m p_m(x, x) ≤ ∑_m p_m(x, x) - 1`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesPlanarAvoidance

local notation "pk" => potentialKernel 2

/-! ### Step 1: a walk on `ℤ² ∖ {0}` (solution lines 2444-2446) -/

/-- `2 a(x) = 𝒢_{ℤ²∖{0}}(x, x) > 0` for `x ≠ 0`, by `l.potential-killed-green` (solution lines 2444-2445); the killed Green
function is at least its term `n = 0`, `1/4`. -/
theorem pk_pos_of_ne (x : Fin 2 → ℤ) (hx : x ≠ 0) : 0 < pk x := by
  obtain ⟨hlt, heq⟩ := KilledGreen.potential_killed_green x x hx hx
  rw [sub_self, PotentialKernel.potentialKernel_zero, sub_zero] at heq
  have hx' : x ∈ ({0}ᶜ : Set (Fin 2 → ℤ)) := hx
  have h1 : (1 : ℝ≥0∞) ≤ ∑' n : ℕ, KilledGreen.kP 2 {0}ᶜ n x x := by
    have := ENNReal.le_tsum (f := fun n => KilledGreen.kP 2 {0}ᶜ n x x) 0
    rwa [KilledGreen.kP_zero _ x x hx', if_pos rfl] at this
  have h2 : (2 * 2 : ℝ≥0∞)⁻¹ ≤ zdKilledGreen 2 {0}ᶜ x x := by
    rw [KilledGreen.zdKilledGreen_eq_tsum]
    calc (2 * 2 : ℝ≥0∞)⁻¹ = (2 * 2 : ℝ≥0∞)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by gcongr; simp
  have h3 : (0 : ℝ) < (zdKilledGreen 2 {0}ᶜ x x).toReal := by
    refine ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le ?_ h2)) hlt.ne
    norm_num
  linarith

theorem pk_nonneg (x : Fin 2 → ℤ) : 0 ≤ pk x := by
  by_cases hx : x = 0
  · rw [hx, PotentialKernel.potentialKernel_zero]
  · exact (pk_pos_of_ne x hx).le

theorem prob_nonneg (x y : Fin 2 → ℤ) : 0 ≤ potentialTransformProb x y :=
  div_nonneg (pk_nonneg y) (mul_nonneg (by norm_num) (pk_nonneg x))

/-- The sum over the four neighbours: `∑_{y ∼ x} f(y) = Δf(x) + 4 f(x)`. -/
theorem sum_head (f : (Fin 2 → ℤ) → ℝ) (x : Fin 2 → ℤ) :
    ∑ i : Fin ((zd 2).deg x), f ((zd 2).head x i) = (zd 2).laplacian f x + 4 * f x := by
  unfold Digraph.laplacian
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [zd]
  push_cast
  ring

/-- The probabilities `p^a(x, y)`, `y ∼ x`, sum to one for `x ≠ 0`, since `Δa(x) = 0` (solution line 2445). -/
theorem sum_prob (x : Fin 2 → ℤ) (hx : x ≠ 0) :
    ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) = 1 := by
  unfold potentialTransformProb
  rw [← Finset.sum_div, sum_head, PotentialKernel.laplacian_potentialKernel, if_neg hx, zero_add]
  have := pk_pos_of_ne x hx
  field_simp
  ring

/-- `p^a(x, 0) = 0`, since `a(0) = 0`: the walk never visits `0` (solution line 2446). -/
theorem prob_zero (x : Fin 2 → ℤ) : potentialTransformProb x 0 = 0 := by
  simp [potentialTransformProb, PotentialKernel.potentialKernel_zero]

/-! ### Step 2: `eq:h-telescoping` and the expected number of visits (solution lines 2446-2449) -/

theorem kP_toReal_le_one (n : ℕ) (x y : Fin 2 → ℤ) : KilledGreen.kP 2 {0}ᶜ n x y ≠ ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  exact measure_ne_top _ _

/-- `∏_{j < n} p^a(γ_j, γ_{j+1}) = 4^{-n} a(γ_n)/a(γ_0)` along a path avoiding `0` (`eq:h-telescoping` for `h = a`). -/
theorem prod_prob (n : ℕ) : ∀ γ : Fin (n + 1) → Fin 2 → ℤ, (∀ j, γ j ≠ 0) →
    ∏ j : Fin n, potentialTransformProb (γ j.castSucc) (γ j.succ) =
      (1 / 4 : ℝ) ^ n * (pk (γ (Fin.last n)) / pk (γ 0)) := by
  induction n with
  | zero =>
    intro γ h0
    have := pk_pos_of_ne _ (h0 0)
    rw [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, one_mul, show Fin.last 0 = 0 from rfl,
      div_self this.ne']
  | succ n ih =>
    intro γ h0
    rw [Fin.prod_univ_succ]
    have h' : ∏ j : Fin n, potentialTransformProb (γ j.succ.castSucc) (γ j.succ.succ) =
        (1 / 4 : ℝ) ^ n * (pk (γ (Fin.last (n + 1))) / pk (γ 1)) := ih (fun j => γ j.succ) (fun j => h0 _)
    rw [h']
    have a0 := pk_pos_of_ne _ (h0 0)
    have a1 := pk_pos_of_ne _ (h0 1)
    simp only [potentialTransformProb, Fin.castSucc_zero, Fin.succ_zero_eq_one]
    field_simp
    ring

/-! The paths from `x` of length `n` are given by their steps: `stepPath n x k` is the path whose `j`-th step is the
out-edge `k j` of `zd 2`. -/

/-- The path of `n` steps from `x` with steps `k`: `γ_0 = x`, `γ_{j+1}` the head of the out-edge `k j` at `γ_j`. -/
def stepPath : (n : ℕ) → (Fin 2 → ℤ) → (Fin n → Fin (2 * 2)) → Fin (n + 1) → Fin 2 → ℤ
  | 0, x, _ => fun _ => x
  | n + 1, x, k => Fin.cons x (stepPath n ((zd 2).head x (k 0)) (Fin.tail k))

theorem stepPath_zero (n : ℕ) (x : Fin 2 → ℤ) (k : Fin n → Fin (2 * 2)) : stepPath n x k 0 = x := by
  cases n <;> rfl

theorem stepPath_succ (n : ℕ) (x : Fin 2 → ℤ) (i : Fin (2 * 2)) (k : Fin n → Fin (2 * 2)) :
    stepPath (n + 1) x (Fin.cons i k) = Fin.cons x (stepPath n ((zd 2).head x i) k) := by
  simp only [stepPath, Fin.cons_zero, Fin.tail_cons]

/-- A sum over the step sequences of length `n + 1`, by the first step. -/
theorem sum_steps_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : (Fin (n + 1) → Fin (2 * 2)) → M) :
    ∑ k, f k = ∑ i : Fin (2 * 2), ∑ k : Fin n → Fin (2 * 2), f (Fin.cons i k) := by
  rw [← (Fin.consEquiv fun _ => Fin (2 * 2)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- (i) FILL (solution lines 2446-2448): `p_n(x, y)` is the sum over the nearest-neighbour paths `γ` from `x` to `y` of
length `n` of `∏_{j < n} p^a(γ_j, γ_{j+1})` (by induction on `n`, from the definition of `p_{n+1}` by the first step). -/
theorem pow_eq_pathSum (n : ℕ) : ∀ x y : Fin 2 → ℤ, potentialTransformPow n x y =
    ∑ k : Fin n → Fin (2 * 2), if stepPath n x k (Fin.last n) = y then
      ∏ j : Fin n, potentialTransformProb (stepPath n x k j.castSucc) (stepPath n x k j.succ) else 0 := by
  induction n with
  | zero =>
    intro x y
    simp [potentialTransformPow, stepPath]
  | succ n ih =>
    intro x y
    rw [sum_steps_succ]
    simp only [potentialTransformPow, ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [stepPath_succ, show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ, Fin.prod_univ_succ]
    simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_castSucc, stepPath_zero]
    split_ifs <;> simp

/-- Paths through `0` contribute `0` to `pow_eq_pathSum`, by `prob_zero` (solution line 2446): for `x ≠ 0`, the step
into the first visit to `0` has probability `p^a(·, 0) = 0`. -/
theorem prod_eq_zero_of_hits (n : ℕ) (x : Fin 2 → ℤ) (hx : x ≠ 0) (k : Fin n → Fin (2 * 2)) (j : Fin (n + 1))
    (hj : stepPath n x k j = 0) :
    ∏ i : Fin n, potentialTransformProb (stepPath n x k i.castSucc) (stepPath n x k i.succ) = 0 := by
  obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 fun h : j = 0 => hx (by subst h; rwa [stepPath_zero] at hj)
  exact Finset.prod_eq_zero (Finset.mem_univ j') (by rw [hj, prob_zero])

/-- (iii) FILL (solution lines 2447-2448): `P_x{X_n = y, n < τ_0}` is the sum over the nearest-neighbour paths from `x` to
`y` of length `n` avoiding `0` of `4^{-n}` (by induction on `n`, from the first-step decomposition `KilledGreen.kP_succ`). -/
theorem kP_eq_pathSum (n : ℕ) : ∀ x y : Fin 2 → ℤ, KilledGreen.kP 2 {0}ᶜ n x y =
    ∑ k : Fin n → Fin (2 * 2), if stepPath n x k (Fin.last n) = y ∧ ∀ j, stepPath n x k j ≠ 0 then
      (4 : ℝ≥0∞)⁻¹ ^ n else 0 := by
  induction n with
  | zero =>
    intro x y
    by_cases hx : x = 0
    · rw [KilledGreen.kP_of_not_mem _ _ _ _ (by simp [hx])]
      simp [stepPath, hx]
    · rw [KilledGreen.kP_zero _ x y hx]
      simp [stepPath, hx]
  | succ n ih =>
    intro x y
    by_cases hx : x = 0
    · rw [KilledGreen.kP_of_not_mem _ _ _ _ (by simp [hx])]
      refine (Finset.sum_eq_zero fun k _ => if_neg fun h => h.2 0 (by rw [stepPath_zero, hx])).symm
    have hx' : x ∈ ({0}ᶜ : Set (Fin 2 → ℤ)) := hx
    have h4 : (2 * ((2 : ℕ) : ℝ≥0∞))⁻¹ = 4⁻¹ := by norm_num
    rw [KilledGreen.kP_succ (d := 2) (by norm_num) _ n x y hx', sum_steps_succ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih, Finset.mul_sum, h4]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [stepPath_succ, show Fin.last (n + 1) = (Fin.last n).succ from rfl, Fin.cons_succ]
    simp only [Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, ne_eq, hx, not_false_eq_true, true_and]
    split_ifs
    · rw [pow_succ, mul_comm]
    · rw [mul_zero]

/-- (ii) and (iv): `eq:h-telescoping` on each path (`prod_prob`, solution lines 2446-2448), summed over the paths: for
`x ≠ 0`, `p_n(x, y) = (a(y)/a(x)) P_x{X_n = y, n < τ_0}`. By `pow_eq_pathSum` and `kP_eq_pathSum`, termwise: a path
from `x` to `y` avoiding `0` has `∏ p^a = 4^{-n} a(y)/a(x)`, a path through `0` has `∏ p^a = 0`. -/
theorem pow_eq_kP (n : ℕ) : ∀ x y : Fin 2 → ℤ, x ≠ 0 →
    potentialTransformPow n x y = pk y / pk x * (KilledGreen.kP 2 {0}ᶜ n x y).toReal := by
  intro x y hx
  rw [pow_eq_pathSum, kP_eq_pathSum, ENNReal.toReal_sum fun k _ => by split_ifs <;> simp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hy : stepPath n x k (Fin.last n) = y
  · by_cases h0 : ∀ j, stepPath n x k j ≠ 0
    · have h4 : ((4 : ℝ≥0∞)⁻¹ ^ n).toReal = (1 / 4 : ℝ) ^ n := by
        rw [ENNReal.toReal_pow, ENNReal.toReal_inv]
        norm_num
      rw [if_pos hy, if_pos ⟨hy, h0⟩, prod_prob n _ h0, hy, stepPath_zero, h4]
      ring
    · obtain ⟨j, hj⟩ := not_forall.1 h0
      have hj : stepPath n x k j = 0 := not_not.1 hj
      rw [if_pos hy, if_neg fun h => h.2 j hj, prod_eq_zero_of_hits n x hx k j hj, ENNReal.toReal_zero, mul_zero]
  · rw [if_neg hy, if_neg fun h => hy h.1, ENNReal.toReal_zero, mul_zero]

/-- The expected number of visits of the walk to its starting point `x ≠ 0` is
`∑_n p_n(x, x) = ∑_n P_x{X_n = x, n < τ_0} = 4 𝒢_{ℤ²∖{0}}(x, x) = 8 a(x)` (solution lines 2448-2449). -/
theorem hasSum_visits (x : Fin 2 → ℤ) (hx : x ≠ 0) :
    HasSum (fun n : ℕ => potentialTransformPow n x x) (8 * pk x) := by
  have hax := pk_pos_of_ne x hx
  obtain ⟨hlt, heq⟩ := KilledGreen.potential_killed_green x x hx hx
  rw [sub_self, PotentialKernel.potentialKernel_zero, sub_zero] at heq
  have hp : ∀ n, potentialTransformPow n x x = (KilledGreen.kP 2 {0}ᶜ n x x).toReal := by
    intro n
    rw [pow_eq_kP n x x hx, div_self hax.ne', one_mul]
  simp only [hp]
  have htsum : ∑' n : ℕ, KilledGreen.kP 2 {0}ᶜ n x x = 4 * zdKilledGreen 2 {0}ᶜ x x := by
    rw [KilledGreen.zdKilledGreen_eq_tsum, ← mul_assoc]
    norm_num
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hne : ∑' n : ℕ, KilledGreen.kP 2 {0}ᶜ n x x ≠ ⊤ := by
    rw [htsum]
    exact ENNReal.mul_ne_top (by norm_num) hlt.ne
  have hs := (ENNReal.summable_toReal hne).hasSum
  rw [← ENNReal.tsum_toReal_eq (fun n => kP_toReal_le_one n x x), htsum, ENNReal.toReal_mul, heq] at hs
  convert hs using 1
  norm_num
  ring

/-! ### Step 3: transience (solution lines 2449-2450) -/

theorem pow_nonneg' (n : ℕ) : ∀ x y : Fin 2 → ℤ, 0 ≤ potentialTransformPow n x y := by
  induction n with
  | zero => intro x y; simp only [potentialTransformPow]; split_ifs <;> norm_num
  | succ n ih =>
    intro x y
    exact Finset.sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _) (ih _ _)

theorem firstVisit_nonneg (x : Fin 2 → ℤ) (n : ℕ) : ∀ z : Fin 2 → ℤ, 0 ≤ potentialTransformFirstVisit x n z := by
  induction n with
  | zero => intro z; simp only [potentialTransformFirstVisit]; split_ifs <;> norm_num
  | succ n ih =>
    intro z
    simp only [potentialTransformFirstVisit]
    split_ifs
    · exact le_rfl
    · exact Finset.sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _) (ih _)

/-- FILL: the first-visit decomposition `p_n(z, x) = ∑_{k ≤ n} f_k(z) p_{n-k}(x, x)`. -/
theorem pow_firstVisit (x : Fin 2 → ℤ) (n : ℕ) : ∀ z : Fin 2 → ℤ,
    potentialTransformPow n z x = ∑ k ∈ Finset.range (n + 1),
      potentialTransformFirstVisit x k z * potentialTransformPow (n - k) x x := by
  induction n with
  | zero =>
    intro z
    simp only [zero_add, Finset.sum_range_one, potentialTransformPow, potentialTransformFirstVisit, Nat.sub_zero]
    split_ifs <;> simp_all
  | succ n ih =>
    intro z
    rw [Finset.sum_range_succ']
    simp only [potentialTransformFirstVisit, Nat.sub_zero]
    by_cases hz : z = x
    · subst hz
      simp
    · simp only [if_neg hz, zero_mul, add_zero, potentialTransformPow, Nat.add_sub_add_right]
      simp_rw [ih, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring

/-- The return decomposition `p_{n+1}(x, x) = ∑_{k ≤ n} r_k p_{n-k}(x, x)`, `r_k = ∑_{y ∼ x} p^a(x, y) f_k(y)`. -/
theorem pow_succ_return (x : Fin 2 → ℤ) (n : ℕ) :
    potentialTransformPow (n + 1) x x = ∑ k ∈ Finset.range (n + 1),
      (∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
        potentialTransformFirstVisit x k ((zd 2).head x i)) * potentialTransformPow (n - k) x x := by
  simp only [potentialTransformPow]
  simp_rw [pow_firstVisit x n, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Transience (solution line 2450): from every `x ≠ 0` the return probability `∑_k r_k` is a convergent series with sum
`< 1`. The proof bounds every partial sum by `1 - 1/(8 a(x))`, by the renewal inequality `(∑_{k<K} r_k) S ≤ S - 1`,
`S = ∑_n p_n(x, x) = 8 a(x) < ∞`. -/
theorem return_lt_one (x : Fin 2 → ℤ) (hx : x ≠ 0) :
    Summable (fun k : ℕ => ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
      potentialTransformFirstVisit x k ((zd 2).head x i)) ∧ potentialTransformReturn x < 1 := by
  set r : ℕ → ℝ := fun k => ∑ i : Fin ((zd 2).deg x), potentialTransformProb x ((zd 2).head x i) *
      potentialTransformFirstVisit x k ((zd 2).head x i) with hr
  set q : ℕ → ℝ := fun m => potentialTransformPow m x x with hq
  set S := 8 * pk x with hS
  have hsum : HasSum q S := hasSum_visits x hx
  have hr0 : ∀ k, 0 ≤ r k := fun k => Finset.sum_nonneg fun i _ => mul_nonneg (prob_nonneg _ _) (firstVisit_nonneg _ _ _)
  have hq0 : ∀ m, 0 ≤ q m := fun m => pow_nonneg' m x x
  have hq1 : q 0 = 1 := by simp [hq, potentialTransformPow]
  have hS1 : 1 ≤ S := by
    have := sum_le_hasSum (Finset.range 1) (fun i _ => hq0 i) hsum
    simpa [hq1] using this
  -- the renewal inequality
  have hren : ∀ K M : ℕ, (∑ k ∈ Finset.range K, r k) * ∑ m ∈ Finset.range M, q m ≤ S - 1 := by
    intro K M
    set N := K + M
    have h1 : ∑ n ∈ Finset.range N, q (n + 1) = ∑ k ∈ Finset.range N, r k * ∑ m ∈ Finset.range (N - k), q m := by
      simp only [hq, pow_succ_return]
      rw [Finset.sum_range_diag_flip N (fun k m => r k * potentialTransformPow m x x)]
      simp only [Finset.mul_sum, hr]
    have h2 : ∑ n ∈ Finset.range N, q (n + 1) ≤ S - 1 := by
      have := sum_le_hasSum (Finset.range (N + 1)) (fun i _ => hq0 i) hsum
      rw [Finset.sum_range_succ', hq1] at this
      linarith
    have h3 : (∑ k ∈ Finset.range K, r k) * ∑ m ∈ Finset.range M, q m ≤
        ∑ k ∈ Finset.range N, r k * ∑ m ∈ Finset.range (N - k), q m := by
      rw [Finset.sum_mul]
      calc ∑ k ∈ Finset.range K, r k * ∑ m ∈ Finset.range M, q m
          ≤ ∑ k ∈ Finset.range K, r k * ∑ m ∈ Finset.range (N - k), q m := by
            refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left ?_ (hr0 k)
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 ?_) fun m _ _ => hq0 m
            have := Finset.mem_range.1 hk
            omega
        _ ≤ ∑ k ∈ Finset.range N, r k * ∑ m ∈ Finset.range (N - k), q m :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega)) fun k _ _ =>
              mul_nonneg (hr0 k) (Finset.sum_nonneg fun m _ => hq0 m)
    linarith
  have hRK : ∀ K : ℕ, ∑ k ∈ Finset.range K, r k ≤ 1 - 1 / S := by
    intro K
    have hlim : Tendsto (fun M => (∑ k ∈ Finset.range K, r k) * ∑ m ∈ Finset.range M, q m) atTop
        (𝓝 ((∑ k ∈ Finset.range K, r k) * S)) := hsum.tendsto_sum_nat.const_mul _
    have h := le_of_tendsto' hlim fun M => hren K M
    have hSpos : 0 < S := by linarith
    rw [le_sub_iff_add_le]
    have hmul : (∑ k ∈ Finset.range K, r k + 1 / S) * S ≤ 1 * S := by
      rw [add_mul, one_div, inv_mul_cancel₀ hSpos.ne']
      linarith
    exact le_of_mul_le_mul_right hmul hSpos
  have hsumm : Summable r := summable_of_sum_range_le hr0 hRK
  refine ⟨hsumm, ?_⟩
  have h := Real.tsum_le_of_sum_range_le hr0 hRK
  have hSpos : 0 < S := by linarith
  have : 0 < 1 / S := by positivity
  show ∑' k, r k < 1
  linarith

end LaplacianGrowth.ExercisesPlanarAvoidance
