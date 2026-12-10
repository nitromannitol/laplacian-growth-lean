import LaplacianGrowth.Growth.IDLA.BoxShells
import LaplacianGrowth.Potential.ExercisesDiagonalReturn
import LaplacianGrowth.Potential.ExercisesStoppingGeneratingRoots

/-!
# Exercise `x.diagonal-reflection`

`chapter-discrete-potential-theory.tex` line 2740; solution `chapter-solutions.tex`, lines 1924-1974. Let `n ≥ 1`,
`b = 2n - 1`, let `U = X·(𝐞₁ + 𝐞₂)` and `V = X·(𝐞₁ - 𝐞₂)` for simple random walk `X` on `ℤ²` from the origin
(`eq:rotated-walks`), and let `τ_b` be the first time `U` reaches `b`. The proof follows the solution step by step:

* FILL (`eq:rotated-walks`, the statement that `U` is a one-dimensional simple random walk): driven by the same
  instructions, `U` is the path of the walk on `ℤ¹` (`walk_uu`), so `τ_b` is the hitting time of `b` by that walk
  (`hitTime_line`); the laws of `U_k` and `V_k` are those of the one-dimensional walk (`prob_U`, `prob_V`);
* (a), lines 1925-1928: reflecting the path of `U` across `b` after `τ_b` (`reflAfter`) is a bijection between the
  paths of length `2m` that reach `b` and end at `b - 1` and those that end at `b + 1` (`card_reflect`);
* (a), lines 1928-1931: hence `P{U_{2m} = b - 1} - P{U_{2m} = b + 1} = P{U_{2m} = b - 1, τ_b > 2m}`, and such a path
  hits `b` at time `2m + 1` with probability `1/2` (`hitTime_eq_succ_iff`): `reflection_walk`, `reflection_U`;
* (b), lines 1933-1946: `P{V_{2m} = 0} = 4^{-m} binom(2m, m) = (2/π) ∫_0^{π/2} cos^{2m}`, by integration by parts
  (the library lemma `ExercisesDiagonalReturn.bb_eq_II` of `x.2dreturn`, the same argument);
* (b), lines 1947-1953: `τ_b` is odd (`hit_even`), and Exercise `x.hitting-generating-function` with `s = cos t`
  (the library lemma `ExercisesStopping.generating_function`; `E[s^{τ_b}] = ∑_k P{τ_b = k} s^k` is
  `hasSum_prob_mul_pow`, FILL) gives `∑_m P{τ_b = 2m+1} (cos t)^{2m} = E[(cos t)^{τ_b}] / cos t`:
  `hasSum_hit`, `hasSum_hit_odd`, `hasSum_cos_hit`;
* (b), lines 1947-1962, Tonelli's theorem: `hasSum_II_mul_hit`, `hasSum_V_hit`. The exchange of `∑_m` and `∫ dt` of
  lines 1947-1953 is Tonelli's theorem for the nonnegative terms (`lintegral_tsum`), as printed; the value of the sum
  under the integral enters after the exchange;
* (b), lines 1955-1964, the substitution `w = (1 - sin t)/cos t`, `dw/w = -dt/cos t`: `ww`, `hasDerivAt_ww`,
  `integral_ww`;
* (b), lines 1965-1972: by `eq:rotated-truncation` the increment `4[a(n,n) - a(n-1,n-1)]` is the limit of
  `∑_{m ≤ M} P{V_{2m} = 0}[P{U_{2m} = b-1} - P{U_{2m} = b+1}]` (`inc_eq_trunc`, with `DiagonalPotential.Dg_eq_Dm`), and
  part (a) gives `a(n,n) - a(n-1,n-1) = 1/(πb)`: `tendsto_Dm_inc`, `kernel_inc`;
* (b), lines 1972-1973, "summing over `n`": from `D_M(0) = 0` and the converging increments, the truncations
  `𝒢_J(0) - 𝒢_J(n,n) = D_{⌊J/2⌋}(n)` converge (`Dm_converges`, FILL), so the limit `eq:potentialkerneldef` defining
  `a(n, n)` exists and is the `limUnder` value `potentialKernel 2 ![n, n]` (`tendsto_green_diag`); this existence is
  what `kernel_inc` uses at `(n, n)` and `(n-1, n-1)`.

The result in the form of the statement is `diagonal_reflection`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.ExercisesDiagonalReflection

open LaplacianGrowth BallExit IDLA DiagonalPotential ExercisesDiagonalReturn

/-! ### `U` as a one-dimensional walk (FILL, `eq:rotated-walks`) -/

theorem idx_val {d : ℕ} (hd : 1 ≤ d) (u : ℝ) :
    (idx hd u : ℕ) = min ⌊((2 * d : ℕ) : ℝ) * u⌋₊ (2 * d - 1) := rfl

/-- The instruction `u` moves `U` up (one of the steps `+𝐞₁`, `+𝐞₂`) exactly when it moves the walk on `ℤ¹` up. -/
theorem step_eq (u : ℝ) :
    (if (idx (d := 2) (by norm_num) u : ℕ) < 2 then (1 : ℤ) else -1) =
      if (idx (d := 1) le_rfl u : ℕ) = 0 then 1 else -1 := by
  have h : (idx (d := 2) (by norm_num) u : ℕ) < 2 ↔ (idx (d := 1) le_rfl u : ℕ) = 0 := by
    rw [idx_val, idx_val]
    have e4 : ((2 * 2 : ℕ) : ℝ) = 4 := by norm_num
    have e2 : ((2 * 1 : ℕ) : ℝ) = 2 := by norm_num
    rw [e4, e2]
    have h1 : ⌊4 * u⌋₊ < 2 ↔ 4 * u < 2 := by
      rw [Nat.floor_lt' (by norm_num)]
      norm_num
    have h2 : ⌊2 * u⌋₊ = 0 ↔ 2 * u < 1 := Nat.floor_eq_zero
    constructor
    · intro h
      have h3 : ⌊4 * u⌋₊ < 2 := by omega
      have h4 := h2.2 (by linarith [h1.1 h3])
      omega
    · intro h
      have h3 : ⌊2 * u⌋₊ = 0 := by omega
      have h4 := h1.2 (by linarith [h2.1 h3])
      omega
  by_cases h1 : (idx (d := 2) (by norm_num) u : ℕ) < 2
  · rw [if_pos h1, if_pos (h.1 h1)]
  · rw [if_neg h1, if_neg fun h2 => h1 (h.2 h2)]

theorem head_one (x : Fin 1 → ℤ) (i : Fin (2 * 1)) :
    (zd 1).head x i 0 = x 0 + if (i : ℕ) = 0 then 1 else -1 := by
  rw [head_apply]
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> simp; omega

theorem head_two_sum (x : Fin 2 → ℤ) (k : Fin (2 * 2)) :
    (zd 2).head x k 0 + (zd 2).head x k 1 = x 0 + x 1 + if (k : ℕ) < 2 then 1 else -1 := by
  rw [head_apply, head_apply]
  obtain ⟨k, hk⟩ := k
  interval_cases k <;> simp <;> omega

/-- FILL (`eq:rotated-walks`): driven by the same instructions, `U = X·(𝐞₁ + 𝐞₂)` is the path of simple random walk on
`ℤ¹`. -/
theorem walk_uu (ω : ℕ → ℝ) (k : ℕ) (y : Fin 2 → ℤ) :
    (zd 2).walkPath y ω k 0 + (zd 2).walkPath y ω k 1 = (zd 1).walkPath (fun _ => y 0 + y 1) ω k 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walkPath_succ_zd (d := 2) (by norm_num), walkPath_succ_zd (d := 1) le_rfl, head_two_sum, head_one, ih,
      step_eq]

theorem walk_uu0 (ω : ℕ → ℝ) (k : ℕ) :
    (zd 2).walkPath 0 ω k 0 + (zd 2).walkPath 0 ω k 1 = (zd 1).walkPath 0 ω k 0 := by
  have e : (fun _ : Fin 1 => (0 : Fin 2 → ℤ) 0 + (0 : Fin 2 → ℤ) 1) = 0 := by
    funext i
    simp
  rw [walk_uu, e]

/-- The point `b` of `ℤ`, as a set of sites of `ℤ¹`. -/
abbrev pt (b : ℤ) : Set (Fin 1 → ℤ) := {fun _ => b}

theorem mem_pt (b : ℤ) (x : Fin 1 → ℤ) : x ∈ pt b ↔ x 0 = b := by
  rw [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    rfl
  · intro h
    funext i
    rw [Subsingleton.elim i 0]
    exact h

theorem hitTime_congr {V W : Type*} (A : Set V) (B : Set W) (p : ℕ → V) (q : ℕ → W)
    (h : ∀ k, p k ∈ A ↔ q k ∈ B) : Digraph.hitTime A p = Digraph.hitTime B q := by
  unfold Digraph.hitTime
  exact iInf_congr fun k => iInf_congr_Prop (h k) fun _ => rfl

/-- `τ_b`, the first time `U` reaches `b`, is the hitting time of `b` by the walk on `ℤ¹`. -/
theorem hitTime_line (B : ℤ) (ω : ℕ → ℝ) :
    Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = B} ((zd 2).walkPath 0 ω) =
      Digraph.hitTime (pt B) ((zd 1).walkPath 0 ω) := by
  refine hitTime_congr _ _ _ _ fun k => ?_
  rw [mem_pt, ← walk_uu0]
  rfl

/-- `P_y{X_k·(𝐞₁ + σ𝐞₂) = c} = P{S_k = c - y·(𝐞₁ + σ𝐞₂)}` for `σ = ±1`, with `S` the walk on `ℤ` (first-step
conditioning, as in `DiagonalPotential.walk_prob`). -/
theorem prob_lin (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (k : ℕ) : ∀ (y : Fin 2 → ℤ) (c : ℤ),
    (driverLaw {ω | (zd 2).walkPath y ω k 0 + σ * (zd 2).walkPath y ω k 1 = c}).toReal =
      srw k (c - (y 0 + σ * y 1)) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero =>
    intro y c
    by_cases h : y 0 + σ * y 1 = c
    · have : {ω : ℕ → ℝ | (zd 2).walkPath y ω 0 0 + σ * (zd 2).walkPath y ω 0 1 = c} = Set.univ := by
        ext ω
        simpa [Digraph.walkPath] using h
      rw [this, measure_univ, ENNReal.toReal_one, h, sub_self]
      simp [srw]
    · have : {ω : ℕ → ℝ | (zd 2).walkPath y ω 0 0 + σ * (zd 2).walkPath y ω 0 1 = c} = ∅ := by
        ext ω
        simpa [Digraph.walkPath] using h
      rw [this, measure_empty, ENNReal.toReal_zero]
      have h' : c - (y 0 + σ * y 1) ≠ 0 := fun h' => h (by linarith)
      simp [srw, h']
  | succ k ih =>
    intro y c
    have hdeg : 0 < (zd 2).deg y := by simp [zd]
    have h1 := Digraph.driverLaw_walkPath_firstStep (zd 2) y hdeg
      (fun p => p (k + 1) 0 + σ * p (k + 1) 1 = c)
      (fun y' => by
        exact (Digraph.measurable_walkPath_apply (zd 2) y' k)
          (Set.to_countable {x : Fin 2 → ℤ | x 0 + σ * x 1 = c}).measurableSet)
    have h2 : (driverLaw {ω | (zd 2).walkPath y ω (k + 1) 0 + σ * (zd 2).walkPath y ω (k + 1) 1 = c}).toReal =
        ((zd 2).deg y : ℝ)⁻¹ * ∑ i : Fin ((zd 2).deg y),
          (driverLaw {ω | (zd 2).walkPath ((zd 2).head y i) ω k 0 +
            σ * (zd 2).walkPath ((zd 2).head y i) ω k 1 = c}).toReal := by
      have hd0 : ((zd 2).deg y : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')
      rw [h1, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hd0 (measure_ne_top _ _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      rfl
    rw [h2]
    simp only [ih]
    rw [sum_head_apply 2 (fun w => srw k (c - (w 0 + σ * w 1))) y]
    simp only [Fin.sum_univ_two]
    have e1 : ((zd 2).deg y : ℝ) = 4 := by simp [zd]
    rw [e1]
    rcases hσ with rfl | rfl <;> simp [srw] <;> ring_nf

/-- `P{U_k = c} = P{S_k = c}` (`eq:rotated-walks`). -/
theorem prob_U (k : ℕ) (c : ℤ) :
    (driverLaw {ω | (zd 2).walkPath 0 ω k 0 + (zd 2).walkPath 0 ω k 1 = c}).toReal = srw k c := by
  have e : {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k 0 + (zd 2).walkPath 0 ω k 1 = c} =
      {ω | (zd 2).walkPath 0 ω k 0 + 1 * (zd 2).walkPath 0 ω k 1 = c} := by
    ext ω
    simp only [Set.mem_setOf_eq, one_mul]
  rw [e, prob_lin 1 (Or.inl rfl) k 0 c]
  simp

/-- `P{V_k = c} = P{S_k = c}` (`eq:rotated-walks`). -/
theorem prob_V (k : ℕ) (c : ℤ) :
    (driverLaw {ω | (zd 2).walkPath 0 ω k 0 - (zd 2).walkPath 0 ω k 1 = c}).toReal = srw k c := by
  have e : {ω : ℕ → ℝ | (zd 2).walkPath 0 ω k 0 - (zd 2).walkPath 0 ω k 1 = c} =
      {ω | (zd 2).walkPath 0 ω k 0 + (-1) * (zd 2).walkPath 0 ω k 1 = c} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor <;> intro h <;> linarith
  rw [e, prob_lin (-1) (Or.inr rfl) k 0 c]
  simp

/-! ### (a): reflection of the path of `U` across `b` after `τ_b` (solution lines 1925-1931) -/

/-- The reflection `x ↦ 2b - x` of `ℤ` across `b`. -/
def refl (b : ℤ) (x : Fin 1 → ℤ) : Fin 1 → ℤ := fun _ => 2 * b - x 0

/-- Reflecting a step across `b` reflects its endpoint. -/
theorem head_refl (b : ℤ) (x : Fin 1 → ℤ) (k : Fin (2 * 1)) :
    (zd 1).head (refl b x) (swapStep 0 k) = refl b ((zd 1).head x k) := by
  funext j
  rw [Subsingleton.elim j 0, head_one]
  simp only [refl]
  rw [head_one, swapStep_val]
  have hk := k.isLt
  have h0 : ((0 : Fin 1) : ℕ) = 0 := rfl
  simp only [h0]
  split_ifs <;> omega

theorem refl_of_mem (b : ℤ) {x : Fin 1 → ℤ} (hx : x ∈ pt b) : refl b x = x := by
  rw [mem_pt] at hx
  funext j
  rw [Subsingleton.elim j 0]
  simp only [refl, hx]
  ring

/-- Reflect across `b` the part of the path after its first visit to `b` (solution lines 1925-1926). -/
noncomputable def reflAfter (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) : Fin n → Fin (2 * 1) :=
  fun j => if ((j : ℕ) : ℕ∞) < Digraph.hitTime (pt b) (pathOfSteps y t) then t j else swapStep 0 (t j)

theorem reflAfter_apply (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) (j : Fin n) :
    reflAfter b y t j =
      if ((j : ℕ) : ℕ∞) < Digraph.hitTime (pt b) (pathOfSteps y t) then t j else swapStep 0 (t j) := rfl

theorem pathOfSteps_reflAfter_of_le (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) (j : ℕ)
    (hj : (j : ℕ∞) ≤ Digraph.hitTime (pt b) (pathOfSteps y t)) :
    pathOfSteps y (reflAfter b y t) j = pathOfSteps y t j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hlt : (j : ℕ∞) < Digraph.hitTime (pt b) (pathOfSteps y t) :=
      lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
    rcases Nat.lt_or_ge j n with hjn | hjn
    · rw [pathOfSteps_succ _ _ hjn, pathOfSteps_succ _ _ hjn, ih hlt.le, reflAfter_apply, if_pos hlt]
    · rw [pathOfSteps_succ_of_le _ _ hjn, pathOfSteps_succ_of_le _ _ hjn, ih hlt.le]

theorem pathOfSteps_reflAfter_of_ge (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) (j : ℕ)
    (hj : Digraph.hitTime (pt b) (pathOfSteps y t) ≤ j) :
    pathOfSteps y (reflAfter b y t) j = refl b (pathOfSteps y t j) := by
  induction j with
  | zero =>
    have h0 : Digraph.hitTime (pt b) (pathOfSteps y t) = ((0 : ℕ) : ℕ∞) := le_antisymm hj zero_le
    rw [pathOfSteps_reflAfter_of_le b y t 0 (le_of_eq h0.symm),
      refl_of_mem b ((Digraph.hitT_eq_nat_iff _ _ 0).1 h0).1]
  | succ j ih =>
    by_cases hTj : Digraph.hitTime (pt b) (pathOfSteps y t) = ((j + 1 : ℕ) : ℕ∞)
    · rw [pathOfSteps_reflAfter_of_le b y t (j + 1) (le_of_eq hTj.symm),
        refl_of_mem b ((Digraph.hitT_eq_nat_iff _ _ _).1 hTj).1]
    · have hTj' : Digraph.hitTime (pt b) (pathOfSteps y t) ≤ j := by
        obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.coe_ne_top _) hj)
        rw [← hm] at hj hTj ⊢
        have h1 : m ≤ j + 1 := by exact_mod_cast hj
        have h2 : m ≠ j + 1 := fun h => hTj (by rw [h])
        exact_mod_cast (show m ≤ j by omega)
      have hnlt : ¬ ((j : ℕ) : ℕ∞) < Digraph.hitTime (pt b) (pathOfSteps y t) := not_lt.2 hTj'
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [pathOfSteps_succ _ _ hjn, pathOfSteps_succ _ _ hjn, ih hTj', reflAfter_apply, if_neg hnlt,
          head_refl]
      · rw [pathOfSteps_succ_of_le _ _ hjn, pathOfSteps_succ_of_le _ _ hjn, ih hTj']

/-- The reflected path first visits `b` at the same time as the path. -/
theorem hitTime_reflAfter (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) :
    Digraph.hitTime (pt b) (pathOfSteps y (reflAfter b y t)) = Digraph.hitTime (pt b) (pathOfSteps y t) := by
  by_cases hT : Digraph.hitTime (pt b) (pathOfSteps y t) = ⊤
  · have : reflAfter b y t = t := by
      funext j
      rw [reflAfter_apply, if_pos (by rw [hT]; exact ENat.coe_lt_top _)]
    rw [this]
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hT
    have hm' := (Digraph.hitT_eq_nat_iff _ _ m).1 hm.symm
    rw [← hm, Digraph.hitT_eq_nat_iff]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [pathOfSteps_reflAfter_of_le b y t m hm.le]
      exact hm'.1
    · rw [pathOfSteps_reflAfter_of_le b y t j (by rw [← hm]; exact_mod_cast hj.le)]
      exact hm'.2 j hj

/-- Reflecting twice gives back the path: `reflAfter` is a bijection. -/
theorem reflAfter_involutive (b : ℤ) (y : Fin 1 → ℤ) {n : ℕ} (t : Fin n → Fin (2 * 1)) :
    reflAfter b y (reflAfter b y t) = t := by
  funext j
  rw [reflAfter_apply, hitTime_reflAfter, reflAfter_apply]
  split_ifs
  · rfl
  · exact Equiv.swap_apply_self _ _ _

/-- A path of length `n` that visits `A` does so by time `n`. -/
theorem hitTime_pathOfSteps_le {d : ℕ} (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) {n : ℕ} (t : Fin n → Fin (2 * d))
    (h : Digraph.hitTime A (pathOfSteps y t) ≠ ⊤) : Digraph.hitTime A (pathOfSteps y t) ≤ n := by
  obtain ⟨m, hm, -⟩ := Digraph.hitT_attain _ _ h
  rcases le_total m n with hmn | hmn
  · exact (Digraph.hitT_le_of_mem _ _ m hm).trans (by exact_mod_cast hmn)
  · rw [pathOfSteps_of_le y t hmn] at hm
    exact Digraph.hitT_le_of_mem _ _ n hm

theorem hitTime_pathOfSteps_eq_top_iff {d : ℕ} (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) {n : ℕ}
    (t : Fin n → Fin (2 * d)) :
    Digraph.hitTime A (pathOfSteps y t) = ⊤ ↔ ∀ j ≤ n, pathOfSteps y t j ∉ A := by
  rw [IDLA.Trenches.hitTime_eq_top_iff]
  constructor
  · intro h j _
    exact h j
  · intro h j
    rcases le_total j n with hj | hj
    · exact h j hj
    · rw [pathOfSteps_of_le y t hj]
      exact h n le_rfl

/-- A path from below `b` that has not visited `b` stays below `b`: each step changes `U` by one. -/
theorem pathOfSteps_lt (b : ℤ) {y : Fin 1 → ℤ} (hy : y 0 < b) {n : ℕ} (t : Fin n → Fin (2 * 1)) :
    ∀ j, (∀ j' ≤ j, pathOfSteps y t j' ∉ pt b) → pathOfSteps y t j 0 < b := by
  intro j
  induction j with
  | zero => intro _; exact hy
  | succ j ih =>
    intro h
    have h1 := ih fun j' hj' => h j' (by omega)
    have h2 : pathOfSteps y t (j + 1) 0 ≤ pathOfSteps y t j 0 + 1 := by
      rcases Nat.lt_or_ge j n with hjn | hjn
      · rw [pathOfSteps_succ _ _ hjn, head_one]
        split_ifs <;> omega
      · rw [pathOfSteps_succ_of_le _ _ hjn]
        omega
    have h3 : pathOfSteps y t (j + 1) 0 ≠ b := fun he => h (j + 1) le_rfl ((mem_pt _ _).2 he)
    omega

/-- Solution lines 1925-1927: reflecting after `τ_b` is a bijection between the paths of length `n` from `0` that
reach `b` and end at `b - 1` and the paths that end at `b + 1` (all of which reach `b`). -/
theorem card_reflect (b : ℤ) (hb : 0 < b) (n : ℕ) :
    (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1 ∧
        Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤).card =
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b + 1).card := by
  refine Finset.card_nbij' (reflAfter b 0) (reflAfter b 0) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    rw [pathOfSteps_reflAfter_of_ge b 0 t n (hitTime_pathOfSteps_le _ 0 t ht.2)]
    simp only [refl, ht.1]
    ring
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht ⊢
    have hT : Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤ := by
      intro hT
      have := pathOfSteps_lt b (y := 0) hb t n fun j' _ => (IDLA.Trenches.hitTime_eq_top_iff _ _).1 hT j'
      omega
    refine ⟨?_, by rwa [hitTime_reflAfter]⟩
    rw [pathOfSteps_reflAfter_of_ge b 0 t n (hitTime_pathOfSteps_le _ 0 t hT)]
    simp only [refl, ht]
    ring
  · intro t _
    exact reflAfter_involutive b 0 t
  · intro t _
    exact reflAfter_involutive b 0 t

/-- Solution lines 1929-1930: a path of length `n + 1` from `0` first hits `b` at time `n + 1` exactly when its first
`n` steps end at `b - 1` without visiting `b` and its last step is the step up (one of the two steps). -/
theorem hitTime_eq_succ_iff (b : ℤ) (hb : 0 < b) {n : ℕ} (t : Fin (n + 1) → Fin (2 * 1)) :
    Digraph.hitTime (pt b) (pathOfSteps 0 t) = ((n + 1 : ℕ) : ℕ∞) ↔
      (pathOfSteps 0 (Fin.init t) n 0 = b - 1 ∧ Digraph.hitTime (pt b) (pathOfSteps 0 (Fin.init t)) = ⊤) ∧
        (t (Fin.last n) : ℕ) = 0 := by
  have hl : pathOfSteps 0 t (n + 1) 0 =
      pathOfSteps 0 (Fin.init t) n 0 + if (t (Fin.last n) : ℕ) = 0 then 1 else -1 := by
    rw [pathOfSteps_last, head_one]
  have hinit := pathOfSteps_init (0 : Fin 1 → ℤ) t
  rw [Digraph.hitT_eq_nat_iff, hitTime_pathOfSteps_eq_top_iff, mem_pt, hl]
  constructor
  · rintro ⟨hlast, hbefore⟩
    have hb' : ∀ j ≤ n, pathOfSteps 0 (Fin.init t) j ∉ pt b := fun j hj => by
      rw [hinit j hj]
      exact hbefore j (by omega)
    have hlt := pathOfSteps_lt b (y := 0) hb (Fin.init t) n hb'
    refine ⟨⟨?_, hb'⟩, ?_⟩ <;> split_ifs at hlast with h <;> omega
  · rintro ⟨⟨hval, hb'⟩, hstep⟩
    refine ⟨by rw [if_pos hstep, hval]; ring, fun j hj => ?_⟩
    rw [← hinit j (by omega)]
    exact hb' j (by omega)

/-- Part (a) for the walk `S` on `ℤ¹` (solution lines 1925-1931): `P{S_n = b - 1} - P{S_n = b + 1}` is the
probability that `S_n = b - 1` and `τ_b > n`, which is `2 P{τ_b = n + 1}`. -/
theorem reflection_walk (b : ℤ) (hb : 0 < b) (n : ℕ) :
    (driverLaw {ω | (zd 1).walkPath 0 ω n 0 = b - 1}).toReal -
        (driverLaw {ω | (zd 1).walkPath 0 ω n 0 = b + 1}).toReal =
      2 * (driverLaw {ω | Digraph.hitTime (pt b) ((zd 1).walkPath 0 ω) = ((n + 1 : ℕ) : ℕ∞)}).toReal := by
  have h1 : driverLaw {ω | (zd 1).walkPath 0 ω n 0 = b - 1} =
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1).card *
        (2 * ((1 : ℕ) : ℝ≥0∞))⁻¹ ^ n :=
    driverLaw_walk_event le_rfl 0 n (fun p => p n 0 = b - 1)
      (fun p p' h => by show p n 0 = b - 1 ↔ p' n 0 = b - 1; rw [h n le_rfl]) _ (fun t => by simp)
  have h2 : driverLaw {ω | (zd 1).walkPath 0 ω n 0 = b + 1} =
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b + 1).card *
        (2 * ((1 : ℕ) : ℝ≥0∞))⁻¹ ^ n :=
    driverLaw_walk_event le_rfl 0 n (fun p => p n 0 = b + 1)
      (fun p p' h => by show p n 0 = b + 1 ↔ p' n 0 = b + 1; rw [h n le_rfl]) _ (fun t => by simp)
  have h4 : driverLaw {ω | Digraph.hitTime (pt b) ((zd 1).walkPath 0 ω) = ((n + 1 : ℕ) : ℕ∞)} =
      (univ.filter fun t : Fin (n + 1) → Fin (2 * 1) =>
        Digraph.hitTime (pt b) (pathOfSteps 0 t) = ((n + 1 : ℕ) : ℕ∞)).card *
        (2 * ((1 : ℕ) : ℝ≥0∞))⁻¹ ^ (n + 1) :=
    driverLaw_walk_event le_rfl 0 (n + 1) (fun p => Digraph.hitTime (pt b) p = ((n + 1 : ℕ) : ℕ∞))
      (fun p p' h => by
        show Digraph.hitTime (pt b) p = ((n + 1 : ℕ) : ℕ∞) ↔ Digraph.hitTime (pt b) p' = ((n + 1 : ℕ) : ℕ∞)
        rw [Digraph.hitT_eq_nat_iff, Digraph.hitT_eq_nat_iff, h (n + 1) le_rfl]
        exact and_congr_right fun _ => forall₂_congr fun j hj => by rw [h j (by omega)])
      _ (fun t => by simp)
  have hsplit : (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1).card =
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1 ∧
        Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤).card +
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1 ∧
        ¬ Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1)
      (fun t => Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤), Finset.filter_filter, Finset.filter_filter]
  have h43 : (univ.filter fun t : Fin (n + 1) → Fin (2 * 1) =>
        Digraph.hitTime (pt b) (pathOfSteps 0 t) = ((n + 1 : ℕ) : ℕ∞)).card =
      (univ.filter fun t : Fin n → Fin (2 * 1) => pathOfSteps 0 t n 0 = b - 1 ∧
        ¬ Digraph.hitTime (pt b) (pathOfSteps 0 t) ≠ ⊤).card := by
    refine Finset.card_nbij' Fin.init
      (fun t => (Fin.snoc (α := fun _ => Fin (2 * 1)) t 0 : Fin (n + 1) → Fin (2 * 1))) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_not] at ht ⊢
      exact ((hitTime_eq_succ_iff b hb t).1 ht).1
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, not_not] at ht ⊢
      refine (hitTime_eq_succ_iff b hb _).2 ⟨?_, by simp⟩
      rw [Fin.init_snoc]
      exact ht
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at ht
      have h0 : t (Fin.last n) = 0 := Fin.ext ((hitTime_eq_succ_iff b hb t).1 ht).2
      show Fin.snoc (Fin.init t) 0 = t
      rw [← h0, Fin.snoc_init_self]
    · intro t _
      exact Fin.init_snoc _ _
  rw [h1, h2, h4, hsplit, card_reflect b hb n, h43]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_one,
    mul_one, ENNReal.toReal_ofNat]
  push_cast
  ring

/-- Part (a) (solution lines 1925-1931): `P{U_n = b - 1} - P{U_n = b + 1} = 2 P{τ_b = n + 1}`. -/
theorem reflection_U (b : ℤ) (hb : 0 < b) (n : ℕ) :
    (driverLaw {ω | (zd 2).walkPath 0 ω n 0 + (zd 2).walkPath 0 ω n 1 = b - 1}).toReal -
        (driverLaw {ω | (zd 2).walkPath 0 ω n 0 + (zd 2).walkPath 0 ω n 1 = b + 1}).toReal =
      2 * (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = b} ((zd 2).walkPath 0 ω) =
        ((n + 1 : ℕ) : ℕ∞)}).toReal := by
  simp only [walk_uu0, hitTime_line]
  exact reflection_walk b hb n

/-! ### (b): `τ_b` is odd, and the generating function (solution lines 1947-1953) -/

theorem walk_one_parity (ω : ℕ → ℝ) (k : ℕ) : ((zd 1).walkPath 0 ω k 0 + k) % 2 = 0 := by
  induction k with
  | zero => simp [Digraph.walkPath]
  | succ k ih =>
    rw [walkPath_succ_zd le_rfl, head_one]
    push_cast
    split_ifs <;> omega

/-- `τ_b` is odd (solution line 1947): `U` has the parity of the time and `b` is odd. -/
theorem hit_even (b : ℕ) (hb : b % 2 = 1) (m : ℕ) :
    driverLaw {ω | Digraph.hitTime (pt b) ((zd 1).walkPath 0 ω) = ((2 * m : ℕ) : ℕ∞)} = 0 := by
  have : {ω | Digraph.hitTime (pt b) ((zd 1).walkPath 0 ω) = ((2 * m : ℕ) : ℕ∞)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    have h1 := ((Digraph.hitT_eq_nat_iff _ _ _).1 h).1
    rw [mem_pt] at h1
    have h2 := walk_one_parity ω (2 * m)
    rw [h1] at h2
    push_cast at h2
    omega
  rw [this, measure_empty]

/-- FILL: `E[s^T] = ∑_k P{T = k} s^k` for a random time `T` with values in `ℕ ∪ {∞}` (`s^∞ = 0`), by dominated
convergence of the partial sums. -/
theorem hasSum_prob_mul_pow (T : (ℕ → ℝ) → ℕ∞) (hT : Measurable T) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    HasSum (fun k : ℕ => (driverLaw {ω | T ω = k}).toReal * s ^ k)
      (∫ ω, (if T ω = ⊤ then 0 else s ^ (T ω).toNat) ∂driverLaw) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hmeas : ∀ k : ℕ, MeasurableSet {ω | T ω = k} := fun k => hT (measurableSet_singleton _)
  have hF : ∀ N, ∫ ω, (∑ k ∈ range N, Set.indicator {ω | T ω = k} (fun _ => s ^ k) ω) ∂driverLaw =
      ∑ k ∈ range N, (driverLaw {ω | T ω = k}).toReal * s ^ k := by
    intro N
    rw [integral_finsetSum _ fun k _ => (integrable_const _).indicator (hmeas k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator_const _ (hmeas k), smul_eq_mul, measureReal_def]
  have htop : ∀ ω, T ω = ⊤ → ∀ N, ∑ k ∈ range N, Set.indicator {ω | T ω = k} (fun _ => s ^ k) ω = 0 := by
    intro ω h N
    simp [h]
  have hcoe : ∀ ω (j : ℕ), T ω = j → ∀ N,
      ∑ k ∈ range N, Set.indicator {ω | T ω = k} (fun _ => s ^ k) ω = if j < N then s ^ j else 0 := by
    intro ω j h N
    simp [Set.indicator_apply, h, Finset.sum_ite_eq, Finset.mem_range]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (pow_nonneg hs0 k))]
  simp_rw [← hF]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_) (integrable_const 1)
    (fun N => ?_) ?_
  · exact (Finset.measurable_sum _ fun k _ => measurable_const.indicator (hmeas k)).aestronglyMeasurable
  · refine Eventually.of_forall fun ω => ?_
    by_cases h : T ω = ⊤
    · rw [htop ω h N]
      simp
    · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 h
      rw [hcoe ω j hj.symm N]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs0 j)]
        exact pow_le_one₀ hs0 hs1
      · simp
  · refine Eventually.of_forall fun ω => ?_
    by_cases h : T ω = ⊤
    · simp only [htop ω h, if_pos h]
      exact tendsto_const_nhds
    · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 h
      rw [if_neg h, ← hj, ENat.toNat_coe]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop j] with N hN
      rw [hcoe ω j hj.symm N, if_pos hN]

/-- Exercise `x.hitting-generating-function` (the library lemma `ExercisesStopping.generating_function`):
`∑_k P{τ_b = k} s^k = E[s^{τ_b}] = ((1 - √(1 - s²))/s)^b`. -/
theorem hasSum_hit (b : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun k : ℕ => (driverLaw {ω | Digraph.hitTime (pt b) ((zd 1).walkPath 0 ω) = k}).toReal * s ^ k)
      (((1 - Real.sqrt (1 - s ^ 2)) / s) ^ b) := by
  rw [← ExercisesStopping.generating_function b s hs0 hs1]
  exact hasSum_prob_mul_pow _ ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd 1) 0))
    hs0.le hs1.le

/-- Since `τ_b` is odd (solution line 1947), only the odd times contribute. -/
theorem hasSum_hit_odd (k0 : ℕ) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasSum (fun m : ℕ => (driverLaw {ω | Digraph.hitTime (pt ((2 * k0 + 1 : ℕ) : ℤ)) ((zd 1).walkPath 0 ω) =
        ((2 * m + 1 : ℕ) : ℕ∞)}).toReal * s ^ (2 * m + 1))
      (((1 - Real.sqrt (1 - s ^ 2)) / s) ^ (2 * k0 + 1)) := by
  have h := hasSum_hit (2 * k0 + 1) hs0 hs1
  have hinj : Function.Injective fun m : ℕ => 2 * m + 1 := fun a b h => by simp only at h; omega
  refine (hinj.hasSum_iff fun k hk => ?_).2 h
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by
    by_contra h'
    exact hk ⟨k / 2, by simp only; omega⟩⟩
  rw [hit_even _ (by omega) m]
  simp

/-! ### (b): the substitution `w = (1 - sin t)/cos t` (solution lines 1955-1964) -/

/-- `w(t) = cos t / (1 + sin t)`, which is `(1 - sin t)/cos t` for `0 ≤ t < π/2` (`ww_eq`). -/
noncomputable def ww (t : ℝ) : ℝ := Real.cos t / (1 + Real.sin t)

theorem one_add_sin_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ Real.pi / 2) : 0 < 1 + Real.sin t := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  linarith

theorem ww_eq {t : ℝ} (h0 : 0 ≤ t) (h1 : t < Real.pi / 2) : (1 - Real.sin t) / Real.cos t = ww t := by
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hs := one_add_sin_pos h0 h1.le
  unfold ww
  rw [div_eq_div_iff hc.ne' hs.ne']
  linear_combination -(Real.sin_sq_add_cos_sq t)

/-- `dw/dt = -1/(1 + sin t) = -w/cos t`, that is `dw/w = -dt/cos t` (solution line 1964). -/
theorem hasDerivAt_ww {t : ℝ} (h : 0 < 1 + Real.sin t) : HasDerivAt ww (-(1 / (1 + Real.sin t))) t := by
  have hd := (Real.hasDerivAt_cos t).div ((Real.hasDerivAt_sin t).const_add 1) h.ne'
  refine hd.congr_deriv ?_
  have hnum : -Real.sin t * (1 + Real.sin t) - Real.cos t * Real.cos t = -(1 + Real.sin t) := by
    linear_combination -(Real.sin_sq_add_cos_sq t)
  have h' := h.ne'
  rw [hnum]
  field_simp

/-- Solution lines 1955-1964: `∫_0^{π/2} w^{b-1}/(1 + sin t) dt = ∫_0^1 w^{b-1} dw = 1/b`, with `b = 2k₀ + 1`. -/
theorem integral_ww (k0 : ℕ) :
    ∫ t in (0 : ℝ)..(Real.pi / 2), ww t ^ (2 * k0) / (1 + Real.sin t) = 1 / (2 * k0 + 1) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hmem : ∀ t ∈ Set.uIcc 0 (Real.pi / 2), 0 < 1 + Real.sin t := fun t ht => by
    rw [Set.uIcc_of_le hpi] at ht
    exact one_add_sin_pos ht.1 ht.2
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := ww) (f' := fun t => -(1 / (1 + Real.sin t)))
    (g := fun w => w ^ (2 * k0)) (fun t ht => hasDerivAt_ww (hmem t ht))
    (ContinuousOn.neg (continuousOn_const.div (continuous_const.add Real.continuous_sin).continuousOn
      fun t ht => (hmem t ht).ne')) (continuous_pow _)
  have h0 : ww 0 = 1 := by simp [ww]
  have h1 : ww (Real.pi / 2) = 0 := by simp [ww]
  rw [h0, h1, integral_pow] at hsub
  have e : (fun t => ww t ^ (2 * k0) / (1 + Real.sin t)) =
      fun t => -(((fun w => w ^ (2 * k0)) ∘ ww) t * -(1 / (1 + Real.sin t))) := by
    funext t
    simp only [Function.comp]
    ring
  rw [e, intervalIntegral.integral_neg, hsub]
  simp only [zero_pow (by omega : 2 * k0 + 1 ≠ 0), one_pow]
  push_cast
  ring

/-- For `0 < t < π/2`, with `s = cos t` (solution lines 1950-1958):
`∑_m P{τ_b = 2m+1} (cos t)^{2m} = E[(cos t)^{τ_b}]/cos t = (1/cos t)((1 - sin t)/cos t)^b = w^{b-1}/(1 + sin t)`. -/
theorem hasSum_cos_hit (k0 : ℕ) {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    HasSum (fun m : ℕ => Real.cos t ^ (2 * m) *
        (driverLaw {ω | Digraph.hitTime (pt ((2 * k0 + 1 : ℕ) : ℤ)) ((zd 1).walkPath 0 ω) =
          ((2 * m + 1 : ℕ) : ℕ∞)}).toReal)
      (ww t ^ (2 * k0) / (1 + Real.sin t)) := by
  obtain ⟨h0, h1⟩ := ht
  have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hsn : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hc1 : Real.cos t < 1 := by nlinarith [Real.sin_sq_add_cos_sq t]
  have h := (hasSum_hit_odd k0 hc hc1).div_const (Real.cos t)
  have hsq : Real.sqrt (1 - Real.cos t ^ 2) = Real.sin t := by
    rw [← Real.sin_sq, Real.sqrt_sq hsn.le]
  rw [hsq, ww_eq h0.le h1] at h
  have hval : ww t ^ (2 * k0) / (1 + Real.sin t) = ww t ^ (2 * k0 + 1) / Real.cos t := by
    have hs := one_add_sin_pos h0.le h1.le
    rw [pow_succ, mul_div_assoc, div_eq_mul_one_div (ww t ^ (2 * k0)) (1 + Real.sin t)]
    congr 1
    unfold ww
    have := hc.ne'
    have := hs.ne'
    field_simp
  rw [hval]
  exact h.congr_fun fun m => by
    rw [pow_succ, ← mul_assoc, mul_div_assoc, div_self hc.ne', mul_one]
    ring

theorem ae_of_Ioo {P : ℝ → Prop} {c : ℝ} (hc : 0 ≤ c) (h : ∀ t ∈ Set.Ioo 0 c, P t) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 c → P t := by
  filter_upwards [(Set.countable_singleton c).ae_notMem volume] with t ht hmem
  rw [Set.uIoc_of_le hc] at hmem
  exact h t ⟨hmem.1, lt_of_le_of_ne hmem.2 ht⟩

/-- Tonelli's theorem (solution lines 1947-1953): `∑_m I_{2m} P{τ_b = 2m+1} = ∫_0^{π/2} E[(cos t)^{τ_b}]/cos t dt
= 1/b`, with `I_{2m} = ∫_0^{π/2} cos^{2m}`. As printed: the exchange of `∑_m` and `∫ dt` for the nonnegative terms
`cos^{2m} t · P{τ_b = 2m+1}` is Tonelli's theorem on `[0, ∞]` (`lintegral_tsum`, no integrability needed); after the
exchange, Exercise `x.hitting-generating-function` with `s = cos t` (`hasSum_cos_hit`) evaluates the sum under the
integral, and the substitution `w = (1 - sin t)/cos t` (`integral_ww`) gives `1/b`. FILL: the passage from `[0, ∞]`
back to the real series, by finiteness of the sum (`ENNReal.hasSum_toReal`). -/
theorem hasSum_II_mul_hit (k0 : ℕ) :
    HasSum (fun m : ℕ => II (2 * m) *
        (driverLaw {ω | Digraph.hitTime (pt ((2 * k0 + 1 : ℕ) : ℤ)) ((zd 1).walkPath 0 ω) =
          ((2 * m + 1 : ℕ) : ℕ∞)}).toReal)
      (1 / (2 * k0 + 1)) := by
  have hpi : (0 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  set q : ℕ → ℝ := fun m => (driverLaw {ω | Digraph.hitTime (pt ((2 * k0 + 1 : ℕ) : ℤ)) ((zd 1).walkPath 0 ω) =
    ((2 * m + 1 : ℕ) : ℕ∞)}).toReal with hq
  have hq0 : ∀ m, 0 ≤ q m := fun m => ENNReal.toReal_nonneg
  have hg0 : ∀ m t, 0 ≤ Real.cos t ^ (2 * m) * q m := fun m t =>
    mul_nonneg (by rw [pow_mul]; positivity) (hq0 m)
  -- Tonelli's theorem: `∫ ∑_m = ∑_m ∫` for the nonnegative terms, on `[0, ∞]`.
  have hton : ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ∑' m, ENNReal.ofReal (Real.cos t ^ (2 * m) * q m) =
      ∑' m, ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (Real.cos t ^ (2 * m) * q m) :=
    lintegral_tsum fun m =>
      (by fun_prop : Continuous fun t => Real.cos t ^ (2 * m) * q m).measurable.ennreal_ofReal.aemeasurable
  -- each term: `∫_0^{π/2} cos^{2m} t · P{τ_b = 2m+1} dt = I_{2m} P{τ_b = 2m+1}`.
  have hterm : ∀ m, ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ENNReal.ofReal (Real.cos t ^ (2 * m) * q m) =
      ENNReal.ofReal (II (2 * m) * q m) := fun m => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      (by fun_prop : Continuous fun t => Real.cos t ^ (2 * m) * q m).integrableOn_Ioc
      (Eventually.of_forall fun t => hg0 m t), integral_mul_const, ← intervalIntegral.integral_of_le hpi, II]
  -- after the exchange: `x.hitting-generating-function` with `s = cos t` under the integral, then `w`.
  have hae : ∀ᵐ t ∂volume.restrict (Set.Ioc 0 (Real.pi / 2)),
      HasSum (fun m => Real.cos t ^ (2 * m) * q m) (ww t ^ (2 * k0) / (1 + Real.sin t)) := by
    have h := ae_of_Ioo hpi fun t ht => hasSum_cos_hit k0 ht
    rw [Set.uIoc_of_le hpi] at h
    exact (ae_restrict_iff' measurableSet_Ioc).2 h
  have hcont : ContinuousOn (fun t => ww t ^ (2 * k0) / (1 + Real.sin t)) (Set.uIcc 0 (Real.pi / 2)) := by
    have hmem : ∀ t ∈ Set.uIcc 0 (Real.pi / 2), 1 + Real.sin t ≠ 0 := fun t ht => by
      rw [Set.uIcc_of_le hpi] at ht
      exact (one_add_sin_pos ht.1 ht.2).ne'
    have hden : ContinuousOn (fun t => 1 + Real.sin t) (Set.uIcc 0 (Real.pi / 2)) :=
      (continuous_const.add Real.continuous_sin).continuousOn
    exact ((Real.continuous_cos.continuousOn.div hden hmem).pow (2 * k0)).div hden hmem
  have hval : ∫⁻ t in Set.Ioc 0 (Real.pi / 2), ∑' m, ENNReal.ofReal (Real.cos t ^ (2 * m) * q m) =
      ENNReal.ofReal (1 / (2 * k0 + 1)) := by
    rw [lintegral_congr_ae (hae.mono fun t ht => by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => hg0 m t) ht.summable, ht.tsum_eq]),
      ← ofReal_integral_eq_lintegral_ofReal hcont.intervalIntegrable.1
        (hae.mono fun t ht => ht.nonneg fun m => hg0 m t),
      ← intervalIntegral.integral_of_le hpi, integral_ww]
  have htot : ∑' m, ENNReal.ofReal (II (2 * m) * q m) = ENNReal.ofReal (1 / (2 * k0 + 1)) := by
    simp_rw [← hterm]
    rw [← hton, hval]
  have hb0 : (0 : ℝ) ≤ 1 / (2 * k0 + 1) := by positivity
  have h := ENNReal.hasSum_toReal (htot ▸ ENNReal.ofReal_ne_top)
  rw [← ENNReal.tsum_toReal_eq fun _ => ENNReal.ofReal_ne_top, htot, ENNReal.toReal_ofReal hb0] at h
  refine h.congr_fun fun m => ?_
  have hII : 0 ≤ II (2 * m) :=
    intervalIntegral.integral_nonneg hpi fun t _ => by rw [pow_mul]; positivity
  exact (ENNReal.toReal_ofReal (mul_nonneg hII (hq0 m))).symm

/-- Solution lines 1940-1962: `P{V_{2m} = 0} = (2/π) I_{2m}` (`bb_eq_II`), so
`∑_m P{V_{2m} = 0} P{τ_b = 2m+1} = 2/(πb)`. -/
theorem hasSum_V_hit (k0 : ℕ) :
    HasSum (fun m : ℕ => (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 - (zd 2).walkPath 0 ω (2 * m) 1 = 0}).toReal *
        (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = ((2 * k0 + 1 : ℕ) : ℤ)} ((zd 2).walkPath 0 ω) =
          ((2 * m + 1 : ℕ) : ℕ∞)}).toReal)
      (2 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ))) := by
  have h := (hasSum_II_mul_hit k0).mul_left (2 / Real.pi)
  simp only [prob_V, hitTime_line]
  have hv : (2 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ))) = 2 / Real.pi * (1 / (2 * k0 + 1)) := by
    rw [div_mul_div_comm]
    push_cast
    ring
  rw [hv]
  refine h.congr_fun fun m => ?_
  have hb : srw (2 * m) 0 = 2 / Real.pi * II (2 * m) := by
    have := bb_eq_II m
    unfold bb at this
    field_simp
    linarith
  rw [hb]
  ring

/-! ### (b): the increment of `a` along the diagonal (solution lines 1965-1972) -/

/-- `eq:rotated-truncation` (book lines 575-588) at `(n, n)` and `(n-1, n-1)`, with `b = 2n - 1`, `n = k₀ + 1`:
`4[D_M(n) - D_M(n-1)] = ∑_{m ≤ M} P{V_{2m} = 0}[P{U_{2m} = b-1} - P{U_{2m} = b+1}]`. -/
theorem inc_eq_trunc (M k0 : ℕ) :
    4 * (Dm M (k0 + 1) - Dm M k0) = ∑ m ∈ range (M + 1),
      (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 - (zd 2).walkPath 0 ω (2 * m) 1 = 0}).toReal *
        ((driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 =
            ((2 * k0 + 1 : ℕ) : ℤ) - 1}).toReal -
          (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 =
            ((2 * k0 + 1 : ℕ) : ℤ) + 1}).toReal) := by
  simp only [prob_U, prob_V, Dm]
  rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_assoc, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [bb, pp]
  push_cast
  ring_nf

/-- Solution lines 1965-1972: the truncated increments converge to `(1/4) · 2 · 2/(πb) = 1/(πb)`, by part (a) and
the sum of (b). -/
theorem tendsto_Dm_inc (k0 : ℕ) :
    Tendsto (fun M : ℕ => Dm M (k0 + 1) - Dm M k0) atTop (𝓝 (1 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ)))) := by
  have hb : (0 : ℤ) < ((2 * k0 + 1 : ℕ) : ℤ) := by positivity
  have h1 := (((hasSum_V_hit k0).mul_left 2).tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  rw [show (1 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ))) = 2 * (2 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ))) / 4 by ring]
  refine (h1.div_const 4).congr fun M => ?_
  have h := inc_eq_trunc M k0
  simp only [reflection_U _ hb] at h
  simp only [Function.comp_apply]
  rw [div_eq_iff (by norm_num : (4 : ℝ) ≠ 0), mul_comm _ (4 : ℝ), h]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- Solution lines 1972-1973, "summing over `n`" (FILL, minimal: the sum is a sum of limits): `D_M(0) = 0`, and the
truncated increments `D_M(j+1) - D_M(j)` converge (`tendsto_Dm_inc`, the limit of lines 1965-1972), so by induction on
`n` the truncated differences `D_M(n) = ∑_{j < n} [D_M(j+1) - D_M(j)]` converge. -/
theorem Dm_converges (n : ℕ) : ∃ L : ℝ, Tendsto (fun M : ℕ => Dm M n) atTop (𝓝 L) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    have h0 : ∀ M, Dm M 0 = 0 := fun M => by
      unfold Dm
      have : ∀ m, DiagonalPotential.bb m - DiagonalPotential.pp m 0 = 0 := fun m => by
        simp [DiagonalPotential.bb_eq_pp]
      simp [this]
    exact tendsto_const_nhds.congr fun M => (h0 M).symm
  | succ k ih =>
    obtain ⟨L, hL⟩ := ih
    refine ⟨L + 1 / (Real.pi * ((2 * k + 1 : ℕ) : ℝ)), ?_⟩
    exact (hL.add (tendsto_Dm_inc k)).congr fun M => by ring

/-- Solution lines 1965-1973: the truncations `𝒢_J(0) - 𝒢_J(n, n)` of `eq:potentialkerneldef` are `D_{⌊J/2⌋}(n)`
(`eq:rotated-truncation`, `Dg_eq_Dm`), which converge (`Dm_converges`); so the limit defining `a(n, n)` exists and
`a(n, n) = potentialKernel 2 ![n, n]` (the `limUnder` of the truncations) is that limit. -/
theorem tendsto_green_diag (n : ℕ) :
    Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J ![(n : ℤ), (n : ℤ)]) atTop
      (𝓝 (potentialKernel 2 ![(n : ℤ), (n : ℤ)])) := by
  obtain ⟨L, hL⟩ := Dm_converges n
  have hc : Tendsto (fun J : ℕ => J / 2) atTop atTop := Nat.tendsto_div_const_atTop (by norm_num)
  have h : Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J ![(n : ℤ), (n : ℤ)]) atTop (𝓝 L) := by
    refine (hL.comp hc).congr fun J => ?_
    show Dm (J / 2) n = _
    rw [← Dg_eq_Dm]
    rfl
  exact tendsto_nhds_limUnder ⟨L, h⟩

/-- Solution lines 1965-1972: `a(n, n) - a(n-1, n-1) = 1/(πb)` with `n = k₀ + 1`, `b = 2k₀ + 1`; `a` is the limit of the
truncations `𝒢_J(0) - 𝒢_J(x)`, which at `(n, n)` are `D_{⌊J/2⌋}(n)` (`eq:rotated-truncation`, `Dg_eq_Dm`); the
existence of these limits at `(n, n)` and `(n-1, n-1)` is `tendsto_green_diag` (from `D_M(0) = 0` and the converging
increments, "summing over `n`", line 1972), so the increment of `a` is the limit of the truncated increments. -/
theorem kernel_inc (k0 : ℕ) :
    potentialKernel 2 ![((k0 + 1 : ℕ) : ℤ), ((k0 + 1 : ℕ) : ℤ)] - potentialKernel 2 ![(k0 : ℤ), (k0 : ℤ)] =
      1 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ)) := by
  have hA := (tendsto_green_diag (k0 + 1)).sub (tendsto_green_diag k0)
  have hD : Tendsto (fun J : ℕ => Dm (J / 2) (k0 + 1) - Dm (J / 2) k0) atTop
      (𝓝 (1 / (Real.pi * ((2 * k0 + 1 : ℕ) : ℝ)))) :=
    (tendsto_Dm_inc k0).comp (Nat.tendsto_div_const_atTop (by norm_num))
  refine tendsto_nhds_unique (hA.congr fun J => ?_) hD
  rw [← Dg_eq_Dm, ← Dg_eq_Dm]
  simp only [Dg]

/-- `x.diagonal-reflection`, in the form of `Book.Statement.x_diagonal_reflection`. -/
theorem diagonal_reflection : ∀ n : ℕ, 1 ≤ n →
    (∀ m : ℕ,
      (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 = (2 * (n : ℤ) - 1) - 1}).toReal -
          (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 + (zd 2).walkPath 0 ω (2 * m) 1 = (2 * (n : ℤ) - 1) + 1}).toReal =
        2 * (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = 2 * (n : ℤ) - 1} ((zd 2).walkPath 0 ω) =
          ((2 * m + 1 : ℕ) : ℕ∞)}).toReal) ∧
    HasSum (fun m : ℕ =>
        (driverLaw {ω | (zd 2).walkPath 0 ω (2 * m) 0 - (zd 2).walkPath 0 ω (2 * m) 1 = 0}).toReal *
          (driverLaw {ω | Digraph.hitTime {x : Fin 2 → ℤ | x 0 + x 1 = 2 * (n : ℤ) - 1} ((zd 2).walkPath 0 ω) =
            ((2 * m + 1 : ℕ) : ℕ∞)}).toReal)
      (2 / (Real.pi * (2 * (n : ℝ) - 1))) ∧
    potentialKernel 2 ![(n : ℤ), (n : ℤ)] - potentialKernel 2 ![(n : ℤ) - 1, (n : ℤ) - 1] =
      1 / (Real.pi * (2 * (n : ℝ) - 1)) := by
  intro n hn
  obtain ⟨k0, rfl⟩ : ∃ k0, n = k0 + 1 := ⟨n - 1, by omega⟩
  have hB : 2 * ((k0 + 1 : ℕ) : ℤ) - 1 = ((2 * k0 + 1 : ℕ) : ℤ) := by push_cast; ring
  have hBr : 2 * ((k0 + 1 : ℕ) : ℝ) - 1 = ((2 * k0 + 1 : ℕ) : ℝ) := by push_cast; ring
  have hk : ((k0 + 1 : ℕ) : ℤ) - 1 = (k0 : ℤ) := by push_cast; ring
  rw [hB, hBr, hk]
  exact ⟨fun m => reflection_U _ (by positivity) (2 * m), hasSum_V_hit k0, kernel_inc k0⟩

end LaplacianGrowth.ExercisesDiagonalReflection
