import LaplacianGrowth.Potential.ExercisesKilledReturns

/-!
# The returns to the starting point before the exit of a finite set (exercise `x.returns-exit`), II

`chapter-solutions.tex` (pin `65beea4`), solution of `x.returns-exit`, lines 2001-2009. Let `A ⊂ ℤ^d` be finite,
`x ∈ A`, `τ = τ_{A^c}`, `N` the number of visits to `x` before `τ` (`ExercisesKilledSplit.visits A x`).

* Lines 2002-2004: `ϱ` (`retProb`) and `p_w` (`exitNoRet`), "so that `∑_w p_w = 1 - ϱ > 0`": `tsum_exitNoRet`,
  `retProb_ne_one` (the inequality is a FILL: the walk leaves `A` almost surely, so `N` is almost surely a positive
  integer, and the probabilities `ϱ^{k-1} (1 - ϱ)` of its values add up to `1`).
* Lines 2004-2007, "the probability of `k` visits and exit at `w` is `ϱ^{k-1} p_w`, which is a product of a function
  of `k` and a function of `w`": `ExercisesKilledReturns.prob_visitsExit`; summed over `w` it gives the law of `N`
  (`prob_visits_succ`), summed over `k` the law of the exit point (`prob_exit`), and the product formula is
  `prob_visits_exit`.
* Lines 2007-2008, "The mean is `2d 𝒢_A(x, x)` by `eq:thegreenkernel`": `lintegral_visits_self`.

`returns_exit_law`, `returns_exit_mean`, `returns_exit_indep` are the three parts with the exit time `τ_{∂A}` of the
book.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesKilledReturnsLaw

open KilledGreen ExitDistribution KilledGreenFacts ExercisesKilledSplit ExercisesKilledReturns

variable {d : ℕ}

/-! ### The number of visits is almost surely a positive integer (FILL) -/

theorem sum_ite_nat (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∃ k : ℕ, ∑ n ∈ s, (if P n then (1 : ℝ≥0∞) else 0) = (k : ℝ≥0∞) :=
  ⟨(s.filter P).card, by rw [Finset.sum_boole]⟩

/-- Along a path that leaves `A`, the number of visits to `y` before `τ_{A^c}` is an integer. -/
theorem visits_nat (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (h : Digraph.hitTime Aᶜ p ≠ ⊤) :
    ∃ k : ℕ, visits A y p = (k : ℝ≥0∞) := by
  obtain ⟨m, -, hm⟩ := Digraph.hitT_attain _ _ h
  have h0 : ∀ n ∉ Finset.range m,
      (if p n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    rintro ⟨-, h2⟩
    rw [hm] at h2
    exact hn (Finset.mem_range.2 (by exact_mod_cast h2))
  have e : visits A y p = ∑ n ∈ Finset.range m,
      (if p n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) := tsum_eq_sum h0
  obtain ⟨k, hk⟩ := sum_ite_nat (Finset.range m) (fun n => p n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p)
  exact ⟨k, e.trans hk⟩

/-- A path started at `x ∈ A` has at least one visit to `x` (the one at time `0`). -/
theorem visits_ne_zero (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (p : ℕ → Fin d → ℤ) (h0 : p 0 = x) :
    visits A x p ≠ 0 := by
  rw [visits_return A hx p h0]
  intro h
  exact one_ne_zero (add_eq_zero.1 h).1

/-- Almost surely the number of visits to `x` before `τ_{A^c}` by the walk from `x ∈ A` is an integer `k + 1`
(the walk leaves the finite set `A` almost surely, `BallExit.hitTime_bdry_ae_ne_top`). -/
theorem ae_visits (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) :
    ∀ᵐ ω ∂driverLaw, ∃ k : ℕ, visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞) := by
  filter_upwards [BallExit.hitTime_bdry_ae_ne_top hd A hA x (Or.inl hx)] with ω hω
  rw [hitTime_bdry_eq_compl hd A hx] at hω
  obtain ⟨k, hk⟩ := visits_nat A x _ hω
  cases k with
  | zero =>
    rw [Nat.cast_zero] at hk
    exact absurd hk (visits_ne_zero A hx _ rfl)
  | succ k => exact ⟨k, hk⟩

/-! ### Measurability -/

theorem measurableSet_event (x : Fin d → ℤ) {B : Set (ℕ → Fin d → ℤ)} (hB : MeasurableSet B) :
    MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath x ω ∈ B} := by
  have h := measurableSet_preimage (Digraph.measurable_walkPath (zd d) x) hB
  exact h

theorem measurableSet_visits_eq (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (c : ℝ≥0∞) :
    MeasurableSet {ω : ℕ → ℝ | visits A x ((zd d).walkPath x ω) = c} := by
  have h := measurableSet_preimage ((measurable_visits A x).comp (Digraph.measurable_walkPath (zd d) x))
    (measurableSet_singleton c)
  exact h

theorem measurableSet_exitNoRet (A : Set (Fin d → ℤ)) (x w : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
      (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
  have h1 : MeasurableSet {ω : ℕ → ℝ |
      ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
    (measurableSet_ret_lt (d := d) A x).compl
  have h2 : MeasurableSet {ω : ℕ → ℝ |
      (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
    have h := measurableSet_preimage ((measurable_exit A).comp (Digraph.measurable_walkPath (zd d) x))
      (measurableSet_singleton w)
    exact h
  exact h1.inter h2

/-! ### `ϱ` and `p_w` (solution lines 2002-2004) -/

/-- `ϱ`: the probability that the walk from `x` returns to `x` before `τ_{A^c}`. -/
noncomputable def retProb (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ℝ≥0∞ :=
  driverLaw {ω | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}

/-- `p_w`: the probability that the walk from `x` leaves `A` at `w` before returning to `x`. -/
noncomputable def exitNoRet (A : Set (Fin d → ℤ)) (x w : Fin d → ℤ) : ℝ≥0∞ :=
  driverLaw {ω | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
    (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w}

/-- Solution line 2004: `∑_w p_w = 1 - ϱ`. -/
theorem tsum_exitNoRet (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    ∑' w : Fin d → ℤ, exitNoRet A x w = 1 - retProb A x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hU : {ω : ℕ → ℝ | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      ⋃ w : Fin d → ℤ, {ω | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
  have h1 : driverLaw {ω : ℕ → ℝ |
      ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      ∑' w : Fin d → ℤ, exitNoRet A x w := by
    rw [hU, measure_iUnion]
    · rfl
    · intro w w' hww'
      refine Set.disjoint_left.2 fun ω h h' => hww' (h.2.symm.trans h'.2)
    · exact fun w => measurableSet_exitNoRet A x w
  have h2 : driverLaw {ω : ℕ → ℝ |
      ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} = 1 - retProb A x :=
    prob_compl_eq_one_sub (measurableSet_ret_lt (d := d) A x)
  rw [← h1, h2]

/-! ### The laws of the number of visits and of the exit point (solution lines 2004-2007) -/

/-- Solution lines 2004-2006 with the names `ϱ`, `p_w`: the probability of `k + 1` visits and exit at `w` is
`ϱ^k p_w`. -/
theorem prob_visitsExit' (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (w : Fin d → ℤ) (k : ℕ) :
    driverLaw {ω | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} = retProb A x ^ k * exitNoRet A x w :=
  prob_visitsExit A hx w k

/-- The sum over `w` of `ϱ^k p_w`: `P_x{N = k + 1} = ϱ^k (1 - ϱ)`. -/
theorem prob_visits_succ (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (k : ℕ) :
    driverLaw {ω | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)} =
      retProb A x ^ k * (1 - retProb A x) := by
  have hU : {ω : ℕ → ℝ | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)} =
      ⋃ w : Fin d → ℤ, {ω | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} := by
    ext ω
    rw [Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨_, And.intro h rfl⟩
    · rintro ⟨w, h, -⟩
      exact h
  rw [hU, measure_iUnion]
  · rw [tsum_congr fun w => prob_visitsExit' A hx w k, ENNReal.tsum_mul_left, tsum_exitNoRet]
  · intro w w' hww'
    refine Set.disjoint_left.2 fun ω h h' => hww' (h.2.symm.trans h'.2)
  · exact fun w => measurableSet_event x (measurableSet_visitsExit A x (k + 1) w)

/-- Solution line 2004, "`1 - ϱ > 0`". FILL: if `ϱ = 1` then `P_x{N = k + 1} = ϱ^k (1 - ϱ) = 0` for every `k`, while
`N` is almost surely a positive integer (`ae_visits`). -/
theorem retProb_ne_one (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) :
    retProb A x ≠ 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  intro h1
  have hz : ∀ k : ℕ, driverLaw {ω | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)} = 0 := by
    intro k
    rw [prob_visits_succ A hx k, h1, tsub_self, mul_zero]
  have hU : driverLaw (⋃ k : ℕ, {ω | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)}) = 0 :=
    measure_iUnion_null hz
  have hae : ∀ᵐ ω ∂driverLaw,
      ω ∈ ⋃ k : ℕ, {ω : ℕ → ℝ | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)} := by
    filter_upwards [ae_visits hd A hA hx] with ω hω
    exact Set.mem_iUnion.2 hω
  have h1' : driverLaw (⋃ k : ℕ, {ω | visits A x ((zd d).walkPath x ω) = ((k + 1 : ℕ) : ℝ≥0∞)}) = 1 :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion fun k => measurableSet_visits_eq A x _)).1 hae
  rw [hU] at h1'
  exact zero_ne_one h1'

theorem retProb_lt_one (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) :
    retProb A x < 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hle : retProb A x ≤ 1 := prob_le_one
  exact lt_of_le_of_ne hle (retProb_ne_one hd A hA hx)

/-- The sum over `k` of `ϱ^k p_w`: `P_x{X_τ = w} = (1 - ϱ)⁻¹ p_w`. -/
theorem prob_exit (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    (w : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} =
      (1 - retProb A x)⁻¹ * exitNoRet A x w := by
  have hae : {ω : ℕ → ℝ | (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w}
      =ᵐ[driverLaw] ⋃ k : ℕ, {ω | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} := by
    refine Filter.eventuallyEq_set.2 ?_
    filter_upwards [ae_visits hd A hA hx] with ω hω
    obtain ⟨k, hk⟩ := hω
    constructor
    · intro h
      exact Set.mem_iUnion.2 ⟨k, And.intro hk h⟩
    · intro h
      obtain ⟨k', -, hk'⟩ := Set.mem_iUnion.1 h
      exact hk'
  rw [measure_congr hae, measure_iUnion]
  · rw [tsum_congr fun k => prob_visitsExit' A hx w k, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  · intro k k' hkk'
    refine Set.disjoint_left.2 fun ω h h' => hkk' ?_
    have e : ((k + 1 : ℕ) : ℝ≥0∞) = ((k' + 1 : ℕ) : ℝ≥0∞) := h.1.symm.trans h'.1
    have e' : k + 1 = k' + 1 := by exact_mod_cast e
    omega
  · exact fun k => measurableSet_event x (measurableSet_visitsExit A x (k + 1) w)

/-- Solution lines 2006-2007, "which is a product of a function of `k` and a function of `w`": the number of visits
and the exit point are independent. For `k = 0` both sides vanish. -/
theorem prob_visits_exit (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    (k : ℕ) (w : Fin d → ℤ) :
    driverLaw {ω | visits A x ((zd d).walkPath x ω) = (k : ℝ≥0∞) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} =
      driverLaw {ω | visits A x ((zd d).walkPath x ω) = (k : ℝ≥0∞)} *
        driverLaw {ω | (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
  cases k with
  | zero =>
    have h0 : driverLaw {ω | visits A x ((zd d).walkPath x ω) = ((0 : ℕ) : ℝ≥0∞)} = 0 := by
      have hE : {ω : ℕ → ℝ | visits A x ((zd d).walkPath x ω) = ((0 : ℕ) : ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, Nat.cast_zero]
        exact visits_ne_zero A hx _ rfl
      rw [hE, measure_empty]
    have h1 : driverLaw {ω | visits A x ((zd d).walkPath x ω) = ((0 : ℕ) : ℝ≥0∞) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} = 0 :=
      measure_mono_null (fun ω h => h.1) h0
    rw [h1, h0, zero_mul]
  | succ j =>
    have hlt := retProb_lt_one hd A hA hx
    have hne0 : 1 - retProb A x ≠ 0 := (tsub_pos_of_lt hlt).ne'
    have hnet : 1 - retProb A x ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
    have hL : driverLaw {ω | visits A x ((zd d).walkPath x ω) = ((j + 1 : ℕ) : ℝ≥0∞) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} =
        retProb A x ^ j * exitNoRet A x w := prob_visitsExit' A hx w j
    rw [hL, prob_visits_succ A hx j, prob_exit hd A hA hx w]
    have e : retProb A x ^ j * (1 - retProb A x) * ((1 - retProb A x)⁻¹ * exitNoRet A x w) =
        retProb A x ^ j * ((1 - retProb A x) * (1 - retProb A x)⁻¹) * exitNoRet A x w := by ring
    rw [e, ENNReal.mul_inv_cancel hne0 hnet, mul_one]

/-- Solution lines 2002-2006, the law of the number of visits in real form: with `ϱ ∈ [0, 1)`,
`P_x{N = k} = ϱ^{k-1} (1 - ϱ)` for `k ≥ 1`. -/
theorem visits_law (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) :
    ∃ ϱ : ℝ, 0 ≤ ϱ ∧ ϱ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      (driverLaw {ω | visits A x ((zd d).walkPath x ω) = (k : ℝ≥0∞)}).toReal = ϱ ^ (k - 1) * (1 - ϱ) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hlt := retProb_lt_one hd A hA hx
  have hnt : retProb A x ≠ ⊤ := ne_top_of_lt hlt
  refine ⟨(retProb A x).toReal, ENNReal.toReal_nonneg, ?_, fun k hk => ?_⟩
  · have h := (ENNReal.toReal_lt_toReal hnt ENNReal.one_ne_top).2 hlt
    simpa using h
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [prob_visits_succ A hx j, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_sub_of_le hlt.le ENNReal.one_ne_top, Nat.add_sub_cancel]
    simp

/-- Solution lines 2007-2008: "The mean is `2d 𝒢_A(x, x)` by `eq:thegreenkernel`". -/
theorem lintegral_visits_self (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    ∫⁻ ω, visits A x ((zd d).walkPath x ω) ∂driverLaw = (2 * d : ℝ≥0∞) * zdKilledGreen d A x x := by
  have h0 : (2 * d : ℝ≥0∞) ≠ 0 := by
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by
      have : d ≠ 0 := by omega
      exact_mod_cast this
    exact mul_ne_zero (by norm_num) hd0
  have ht : (2 * d : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by simp)
  rw [lintegral_visits, zdKilledGreen_eq_tsum, ← mul_assoc, ENNReal.mul_inv_cancel h0 ht, one_mul]

/-! ### The three parts with the exit time `τ_{∂A}` of the book -/

/-- `x.returns-exit`, the law: the number of visits to `x` before `τ_{∂A}` by the walk from `x ∈ A` is geometric on
`{1, 2, …}` (`visits_law`, and `τ_{∂A} = τ_{A^c}` for the walk from `x ∈ A`). -/
theorem returns_exit_law (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A) :
    ∃ ϱ : ℝ, 0 ≤ ϱ ∧ ϱ < 1 ∧ ∀ k : ℕ, 1 ≤ k →
      (driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞)}).toReal = ϱ ^ (k - 1) * (1 - ϱ) := by
  simp only [hitTime_bdry_eq_compl hd A hx]
  exact visits_law hd A hA hx

/-- `x.returns-exit`, the mean: `E_x N = 2d 𝒢_A(x, x)` (`lintegral_visits_self`). -/
theorem returns_exit_mean (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) :
    ∫⁻ ω, (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
        (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0)
        ∂driverLaw = (2 * d : ℝ≥0∞) * zdKilledGreen d A x x := by
  simp only [hitTime_bdry_eq_compl hd A hx]
  exact lintegral_visits_self hd A x

/-- `x.returns-exit`, independence of the number of visits and the exit point (`prob_visits_exit`). -/
theorem returns_exit_indep (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {x : Fin d → ℤ} (hx : x ∈ A)
    (k : ℕ) (w : Fin d → ℤ) :
    driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞) ∧
          (zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = w} =
        driverLaw {ω | (∑' n : ℕ, if (zd d).walkPath x ω n = x ∧
          (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
            (k : ℝ≥0∞)} *
          driverLaw {ω | (zd d).walkPath x ω
            (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = w} := by
  simp only [hitTime_bdry_eq_compl hd A hx]
  exact prob_visits_exit hd A hA hx k w

end LaplacianGrowth.ExercisesKilledReturnsLaw
