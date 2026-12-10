import LaplacianGrowth.Percolation.Harris

/-!
# The Harris inequality for independent Bernoulli variables with their own parameters

`chapter-solutions.tex` (pin 65beea4), lines 5206-5211, part (a) of the solution of `x.percolation-annulus-cycle`: induction on
the number `N` of variables; one variable `β` is split off; if it is almost surely constant its value is fixed, otherwise
`p = P{β = 1} ∈ (0, 1)`, the conditional probabilities `s_i = P(A | β = i)`, `t_i = P(B | β = i)` satisfy the inductive
hypothesis, and the right side exceeds `P(A) P(B)` by `p(1-p)(s_1 - s_0)(t_1 - t_0) ≥ 0`. The product form follows by
induction on `k`, using the Harris inequality for `A_1 ∩ ⋯ ∩ A_{k-1}` and `A_k`.

The variables are the coordinates of `Fin N → Bool`, the `i`th one `true` with probability `p i`; the law is
`Measure.pi (fun i => bernoulliLaw (p i))`, and a probability is the sum of the weights `wtv p ω` of the configurations.
-/

open MeasureTheory Finset

namespace LaplacianGrowth.Percolation.ExHarris

/-- The weight of a configuration `ω` of independent coordinates, the `i`th one `true` with probability `p i`. -/
def wtv {N : ℕ} (p : Fin N → ℝ) (ω : Fin N → Bool) : ℝ := ∏ i, if ω i then p i else 1 - p i

theorem wtv_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin N → Bool) : 0 ≤ wtv p ω :=
  Finset.prod_nonneg fun i _ => by have := hp i; split_ifs <;> linarith

/-- Splitting off the first variable `β = ω 0`. -/
theorem wtv_cons {N : ℕ} (p : Fin (N + 1) → ℝ) (b : Bool) (ω : Fin N → Bool) :
    wtv p (Fin.cons b ω : Fin (N + 1) → Bool) = (if b then p 0 else 1 - p 0) * wtv (Fin.tail p) ω := by
  simp [wtv, Fin.prod_univ_succ, Fin.tail]

/-- Lines 5206-5211 (65beea4), the inductive step at the computation: with `s_i`, `t_i` the conditional expectations given
`β = i` and `u_i` the conditional expectation of the product, `u_i ≥ s_i t_i` (inductive hypothesis), `s_0 ≤ s_1`,
`t_0 ≤ t_1` (increasing), and `P(β = 1) = q`: if `β` is almost surely constant (`q = 0` or `q = 1`) the inequality is the
inductive hypothesis at the fixed value; otherwise `0 < q < 1` and the right side exceeds the product by
`q(1-q)(s_1 - s_0)(t_1 - t_0) ≥ 0`. -/
theorem step_ineq {q s0 s1 t0 t1 u0 u1 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h0 : s0 * t0 ≤ u0) (h1 : s1 * t1 ≤ u1)
    (hs : s0 ≤ s1) (ht : t0 ≤ t1) :
    ((1 - q) * s0 + q * s1) * ((1 - q) * t0 + q * t1) ≤ (1 - q) * u0 + q * u1 := by
  rcases hq0.eq_or_lt with rfl | hq0'
  · -- `β = 0` almost surely: fix its value
    simpa using h0
  rcases hq1.eq_or_lt with rfl | hq1'
  · -- `β = 1` almost surely: fix its value
    simpa using h1
  -- `0 < q < 1`: `P(A ∩ B) ≥ (1-q) s_0 t_0 + q s_1 t_1`, which exceeds `P(A) P(B)` by `q(1-q)(s_1-s_0)(t_1-t_0)`
  have hge : (1 - q) * (s0 * t0) + q * (s1 * t1) ≤ (1 - q) * u0 + q * u1 := by
    nlinarith [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hq1), mul_le_mul_of_nonneg_left h1 hq0]
  have hid : (1 - q) * (s0 * t0) + q * (s1 * t1) - ((1 - q) * s0 + q * s1) * ((1 - q) * t0 + q * t1) =
      q * (1 - q) * ((s1 - s0) * (t1 - t0)) := by ring
  have hpos : 0 ≤ q * (1 - q) * ((s1 - s0) * (t1 - t0)) :=
    mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hq1)) (mul_nonneg (sub_nonneg.2 hs) (sub_nonneg.2 ht))
  linarith

/-- Part (a), lines 5206-5211 (65beea4): the Harris inequality, by induction on the number `N` of variables, in the form of
expectations of increasing functions (the indicators of increasing events are increasing). For `N = 0` both sides are
equal. -/
theorem harris_wtv : ∀ (N : ℕ) (p : Fin N → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) → ∀ (f g : (Fin N → Bool) → ℝ),
    Monotone f → Monotone g → (∑ ω, wtv p ω * f ω) * (∑ ω, wtv p ω * g ω) ≤ ∑ ω, wtv p ω * (f ω * g ω) := by
  intro N
  induction N with
  | zero =>
    intro p _ f g _ _
    simp [wtv]
  | succ N ih =>
    intro p hp f g hf hg
    have hp' : ∀ i, 0 ≤ Fin.tail p i ∧ Fin.tail p i ≤ 1 := fun i => hp i.succ
    simp only [sum_succ, wtv_cons, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
    -- the conditional expectations given `β = b`
    set s : Bool → ℝ := fun b => ∑ ω' : Fin N → Bool, wtv (Fin.tail p) ω' * f (Fin.cons b ω') with hs
    set t : Bool → ℝ := fun b => ∑ ω' : Fin N → Bool, wtv (Fin.tail p) ω' * g (Fin.cons b ω') with ht
    set u : Bool → ℝ := fun b => ∑ ω' : Fin N → Bool, wtv (Fin.tail p) ω' * (f (Fin.cons b ω') * g (Fin.cons b ω'))
      with hu
    -- given `β = b`, the events are increasing in the other variables: the inductive hypothesis
    have hIH : ∀ b, s b * t b ≤ u b := fun b =>
      ih _ hp' _ _ (fun a a' h => hf (cons_le_cons le_rfl h)) (fun a a' h => hg (cons_le_cons le_rfl h))
    have hst : s false ≤ s true := Finset.sum_le_sum fun ω' _ =>
      mul_le_mul_of_nonneg_left (hf (cons_le_cons (Bool.false_le _) le_rfl)) (wtv_nonneg hp' ω')
    have htt : t false ≤ t true := Finset.sum_le_sum fun ω' _ =>
      mul_le_mul_of_nonneg_left (hg (cons_le_cons (Bool.false_le _) le_rfl)) (wtv_nonneg hp' ω')
    have key : ∀ (c : ℝ) (h : (Fin N → Bool) → ℝ), ∑ x, c * wtv (Fin.tail p) x * h x = c * ∑ x, wtv (Fin.tail p) x * h x := by
      intro c h
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [key]
    have := step_ineq (hp 0).1 (hp 0).2 (hIH false) (hIH true) hst htt
    simp only [hs, ht, hu] at this
    linarith

/-- The law of `N` independent Bernoulli variables, the `i`th one with parameter `p i`. -/
noncomputable abbrev bLaw {N : ℕ} (p : Fin N → ℝ) : Measure (Fin N → Bool) := Measure.pi fun i => bernoulliLaw (p i)

theorem bLaw_singleton {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (ω : Fin N → Bool) :
    (bLaw p {ω}).toReal = wtv p ω := by
  haveI : ∀ i, IsProbabilityMeasure (bernoulliLaw (p i)) := fun i => bernoulliLaw_isProb (hp i).1 (hp i).2
  show (Measure.pi (fun i => bernoulliLaw (p i)) {ω}).toReal = _
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  unfold wtv
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := (hp i).1
  have h2 : 0 ≤ 1 - p i := sub_nonneg.2 (hp i).2
  cases ω i <;> simp [bernoulliLaw, h1, h2]

/-- A probability is the sum of the weights of the configurations in the event. -/
theorem bLaw_real {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (A : Set (Fin N → Bool)) :
    (bLaw p A).toReal = ∑ ω, wtv p ω * A.indicator (fun _ => (1 : ℝ)) ω := by
  classical
  haveI : ∀ i, IsProbabilityMeasure (bernoulliLaw (p i)) := fun i => bernoulliLaw_isProb (hp i).1 (hp i).2
  have hA : A = ↑(Finset.univ.filter (· ∈ A)) := by ext; simp
  have hμ : bLaw p A = ∑ ω ∈ Finset.univ.filter (· ∈ A), bLaw p {ω} := by
    rw [sum_measure_singleton]
    exact congrArg _ hA
  rw [hμ, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hind : ∀ ω, wtv p ω * A.indicator (fun _ => (1 : ℝ)) ω = if ω ∈ A then wtv p ω else 0 := by
    intro ω; by_cases h : ω ∈ A <;> simp [h]
  simp only [hind]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => bLaw_singleton hp ω

/-- Part (a), lines 5206-5211 (65beea4): the Harris inequality `P(A ∩ B) ≥ P(A) P(B)` for increasing events `A` and `B` of
independent Bernoulli variables. -/
theorem harris_bLaw {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) {A B : Set (Fin N → Bool)}
    (hA : IsUpperSet A) (hB : IsUpperSet B) : bLaw p A * bLaw p B ≤ bLaw p (A ∩ B) := by
  haveI : ∀ i, IsProbabilityMeasure (bernoulliLaw (p i)) := fun i => bernoulliLaw_isProb (hp i).1 (hp i).2
  have h := harris_wtv N p hp _ _ (indicator_monotone hA) (indicator_monotone hB)
  have hAB : (A ∩ B).indicator (fun _ => (1 : ℝ)) =
      fun ω => A.indicator (fun _ => (1 : ℝ)) ω * B.indicator (fun _ => (1 : ℝ)) ω := by
    ext ω; by_cases ha : ω ∈ A <;> by_cases hb : ω ∈ B <;> simp [ha, hb]
  rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) (measure_ne_top _ _),
    ENNReal.toReal_mul, bLaw_real hp A, bLaw_real hp B, bLaw_real hp (A ∩ B), hAB]
  exact h

/-- Part (a), last sentence of line 5211 (65beea4): `P(A_1 ∩ ⋯ ∩ A_k) ≥ P(A_1) ⋯ P(A_k)` for every `k ≥ 2` and increasing
`A_1, …, A_k`, by induction on `k`, using the Harris inequality for `A_1 ∩ ⋯ ∩ A_{k-1}` and `A_k`. -/
theorem harris_bLaw_iInter {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) :
    ∀ k : ℕ, 2 ≤ k → ∀ A : Fin k → Set (Fin N → Bool), (∀ j, IsUpperSet (A j)) →
      ∏ j, bLaw p (A j) ≤ bLaw p (⋂ j, A j) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro A hA
    have h2 : (⋂ j, A j) = A 0 ∩ A 1 := by
      ext ω; simp [Fin.forall_fin_two]
    rw [Fin.prod_univ_two, h2]
    exact harris_bLaw hp (hA 0) (hA 1)
  | succ k hk ih =>
    intro A hA
    have hI : (⋂ j, A j) = (⋂ j : Fin k, A j.castSucc) ∩ A (Fin.last k) := by
      ext ω; simp [Fin.forall_fin_succ']
    rw [Fin.prod_univ_castSucc, hI]
    calc (∏ j : Fin k, bLaw p (A j.castSucc)) * bLaw p (A (Fin.last k))
        ≤ bLaw p (⋂ j : Fin k, A j.castSucc) * bLaw p (A (Fin.last k)) :=
          by gcongr; exact ih (fun j => A j.castSucc) fun j => hA _
      _ ≤ _ := harris_bLaw hp (isUpperSet_iInter fun j => hA _) (hA _)

end LaplacianGrowth.Percolation.ExHarris
