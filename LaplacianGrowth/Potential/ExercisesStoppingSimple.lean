import LaplacianGrowth.Potential.ExercisesStoppingBiased

/-!
# The exit of simple random walk on `ℤ` from an interval

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.optional.stopping.simple` (a), on the route of
its solution: let `p = 1/2`; `ℓ + r` consecutive positive increments force the walk to hit `r`, so the hitting time
`τ` of `{-ℓ, r}` is finite almost surely (`biasedTau_ae_ne_top` with `p = 1/2`); the stopped process `X_{t ∧ τ}` is
a bounded martingale; optional stopping gives `0 = r q - ℓ (1 - q)`, hence `q = ℓ / (ℓ + r)`.

The walk of the library on `ℤ` is, path by path, the walk `biasedWalk (1/2)` (`walk_eq_biasedWalk`): the instruction
`u` selects the step `+1` when `u < 1/2` and the step `-1` otherwise.
-/

open MeasureTheory ProbabilityTheory

namespace LaplacianGrowth.ExercisesStopping

/-! ### The walk of the library is the walk with `p = 1/2` -/

/-- FILL: the instruction `u` selects the out-edge `0` (the step `+1`) when `u < 1/2`, the out-edge `1` otherwise. -/
theorem idx_val (u : ℝ) : (BallExit.idx (d := 1) le_rfl u).val = if u < 1 / 2 then 0 else 1 := by
  show min ⌊((2 * 1 : ℕ) : ℝ) * u⌋₊ (2 * 1 - 1) = _
  by_cases h : u < 1 / 2
  · rw [if_pos h]
    have h0 : ⌊((2 * 1 : ℕ) : ℝ) * u⌋₊ = 0 := by
      rw [Nat.floor_eq_zero]
      push_cast
      linarith
    rw [h0]
    simp
  · rw [if_neg h]
    have h1 : 1 ≤ ⌊((2 * 1 : ℕ) : ℝ) * u⌋₊ := Nat.le_floor (by
      push_cast
      linarith)
    exact min_eq_right h1

/-- FILL: the walk of the library on `ℤ` from zero is the walk `biasedWalk (1/2)`. -/
theorem walk_eq_biasedWalk (ω : ℕ → ℝ) :
    ∀ n : ℕ, (zd 1).walkPath 0 ω n = fun _ => biasedWalk (1 / 2) ω n
  | 0 => rfl
  | n + 1 => by
    rw [BallExit.walkPath_succ_zd le_rfl, walk_eq_biasedWalk ω n, biasedWalk_succ]
    by_cases h : ω n < 1 / 2
    · have hi : BallExit.idx (d := 1) le_rfl (ω n) = ⟨0, by omega⟩ := Fin.ext (by rw [idx_val, if_pos h])
      rw [hi, if_pos h]
      refine (zdAux_head_lt (fun _ : Fin 1 => biasedWalk (1 / 2) ω n) 0 (show 0 < 2 * 1 by norm_num)
        (show 0 < 1 by norm_num)).trans ?_
      funext i
      rw [Pi.add_apply, Subsingleton.elim i ⟨0, by omega⟩, Pi.single_eq_same]
    · have hi : BallExit.idx (d := 1) le_rfl (ω n) = ⟨1, by omega⟩ := Fin.ext (by rw [idx_val, if_neg h])
      rw [hi, if_neg h]
      refine (zdAux_head_ge (fun _ : Fin 1 => biasedWalk (1 / 2) ω n) 1 (show 1 < 2 * 1 by norm_num)
        (show ¬ 1 < 1 by norm_num)).trans ?_
      funext i
      rw [Pi.sub_apply, Subsingleton.elim i ⟨1 - 1, by omega⟩, Pi.single_eq_same]
      ring

/-! ### The martingale `X_n` -/

theorem biasedWalk_le (p : ℝ) (ω : ℕ → ℝ) : ∀ n : ℕ, biasedWalk p ω n ≤ (n : ℤ)
  | 0 => le_refl _
  | n + 1 => by
    have ih := biasedWalk_le p ω n
    rw [biasedWalk_succ]
    split_ifs <;> push_cast <;> omega

/-- The walk with `p = 1/2`, as a real process. -/
noncomputable def simpleMart (n : ℕ) (ω : ℕ → ℝ) : ℝ := ((biasedWalk (1 / 2) ω n : ℤ) : ℝ)

/-- The increment at time `n`. -/
noncomputable def stepSign (n : ℕ) (ω : ℕ → ℝ) : ℝ := if ω n < 1 / 2 then 1 else -1

theorem simpleMart_succ (n : ℕ) (ω : ℕ → ℝ) : simpleMart (n + 1) ω = simpleMart n ω + stepSign n ω := by
  unfold simpleMart stepSign
  rw [biasedWalk_succ]
  split_ifs <;> push_cast <;> ring

theorem measurable_simpleMart (n : ℕ) : Measurable[driverSigma n] (simpleMart n) :=
  (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp (measurable_biasedWalk (1 / 2) n)

theorem integrable_simpleMart (n : ℕ) : Integrable (simpleMart n) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Integrable.of_bound
    ((measurable_simpleMart n).mono (walkSM_driverSigma_le n) le_rfl).aestronglyMeasurable (n : ℝ)
    (ae_of_all _ fun ω => ?_)
  have h1 : ((-(n : ℤ) : ℤ) : ℝ) ≤ ((biasedWalk (1 / 2) ω n : ℤ) : ℝ) := Int.cast_le.2 (neg_le_biasedWalk _ ω n)
  have h2 : ((biasedWalk (1 / 2) ω n : ℤ) : ℝ) ≤ (((n : ℤ) : ℤ) : ℝ) := Int.cast_le.2 (biasedWalk_le _ ω n)
  push_cast at h1 h2
  rw [Real.norm_eq_abs, simpleMart]
  exact abs_le.2 ⟨h1, h2⟩

theorem measurable_stepSign (n : ℕ) : Measurable (stepSign n) :=
  Measurable.ite (measurableSet_lt (measurable_pi_apply n) measurable_const) measurable_const measurable_const

theorem integrable_stepSign (n : ℕ) : Integrable (stepSign n) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine Integrable.of_bound (measurable_stepSign n).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  unfold stepSign
  split_ifs <;> norm_num

/-- The mean of an increment is zero: `(1/2) · 1 + (1/2) · (-1) = 0`. FILL (part of the martingale property of `X_n`,
asserted without proof at `chapter-solutions.tex`, lines 1738-1739). -/
theorem integral_stepSign (n : ℕ) : ∫ ω, stepSign n ω ∂driverLaw = 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hm : MeasurableSet {ω : ℕ → ℝ | ω n < 1 / 2} := measurableSet_lt (measurable_pi_apply n) measurable_const
  have hfun : stepSign n = fun ω => -1 + 2 * {ω : ℕ → ℝ | ω n < 1 / 2}.indicator (fun _ => (1 : ℝ)) ω := by
    funext ω
    unfold stepSign
    by_cases h : ω n < 1 / 2
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : ℕ → ℝ | ω n < 1 / 2} from h)]
      ring
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : ℕ → ℝ | ω n < 1 / 2} from h)]
      ring
  have hreal : driverLaw.real {ω : ℕ → ℝ | ω n < 1 / 2} = 1 / 2 := by
    unfold Measure.real
    rw [driverLaw_coord_lt n (1 / 2) (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
  rw [hfun, integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hm).const_mul _),
    integral_const_mul, integral_indicator_const _ hm, hreal, integral_const]
  simp only [probReal_univ, smul_eq_mul, mul_one, one_mul]
  norm_num

/-- `∫_s X_{n+1} = ∫_s X_n` for events `s` determined by the first `n` instructions: the instruction at time `n` is
independent of them and its increment has mean zero. -/
theorem setIntegral_simpleMart_succ (n : ℕ) (s : Set (ℕ → ℝ)) (hs : MeasurableSet[driverSigma n] s) :
    ∫ ω in s, simpleMart (n + 1) ω ∂driverLaw = ∫ ω in s, simpleMart n ω ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hsm : MeasurableSet s := walkSM_driverSigma_le n _ hs
  have hΦ : Measurable[driverSigma n] (s.indicator fun _ : ℕ → ℝ => (1 : ℝ)) := by
    letI : MeasurableSpace (ℕ → ℝ) := driverSigma n
    exact Measurable.indicator measurable_const hs
  have hind : IndepFun (s.indicator fun _ : ℕ → ℝ => (1 : ℝ)) (stepSign n) driverLaw := by
    unfold IndepFun
    refine indep_of_indep_of_le (BallExit.indep_driver_present n) hΦ.comap_le ?_
    have hW : Measurable[MeasurableSpace.comap (fun ω : ℕ → ℝ => ω n) inferInstance] (stepSign n) :=
      (Measurable.ite (measurableSet_Iio (a := (1 / 2 : ℝ))) measurable_const measurable_const).comp
        (comap_measurable (fun ω : ℕ → ℝ => ω n))
    exact hW.comap_le
  have hΦ' : Measurable (s.indicator fun _ : ℕ → ℝ => (1 : ℝ)) := hΦ.mono (walkSM_driverSigma_le n) le_rfl
  have h1 : ∫ ω in s, stepSign n ω ∂driverLaw =
      ∫ ω, (s.indicator fun _ : ℕ → ℝ => (1 : ℝ)) ω * stepSign n ω ∂driverLaw := by
    rw [← integral_indicator hsm]
    congr 1
    funext ω
    by_cases h : ω ∈ s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, one_mul]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_mul]
  have h2 : ∫ ω in s, stepSign n ω ∂driverLaw = 0 := by
    rw [h1, hind.integral_fun_mul_eq_mul_integral hΦ'.aestronglyMeasurable
      (measurable_stepSign n).aestronglyMeasurable, integral_stepSign, mul_zero]
  have h3 : ∫ ω in s, simpleMart (n + 1) ω ∂driverLaw =
      ∫ ω in s, (simpleMart n ω + stepSign n ω) ∂driverLaw :=
    integral_congr_ae (ae_of_all _ fun ω => simpleMart_succ n ω)
  rw [h3, integral_add (integrable_simpleMart n).integrableOn (integrable_stepSign n).integrableOn, h2, add_zero]

/-- Simple random walk is a martingale. FILL (`chapter-solutions.tex`, lines 1738-1739: the solution asserts that `X_{t∧τ}`
is a martingale without proof): the mean of a step is `0` and the step at time `n` is independent of the first `n`
instructions.
DIFFERENCE OF FORM (E-069): for the instruction filtration `driverFiltration`,
as the body lemma `SlicedBall.martingale_harmonic`; the book's σ(X_0, …, X_n) is coarser, and q does not
depend on the filtration. -/
theorem martingale_simpleMart : Martingale simpleMart BallExit.driverFiltration driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine martingale_of_setIntegral_eq_succ (fun n => ?_) integrable_simpleMart (fun n s hs => ?_)
  · exact (measurable_simpleMart n).stronglyMeasurable
  · exact (setIntegral_simpleMart_succ n s hs).symm

/-! ### Optional stopping -/

/-- Solution of `x.optional.stopping.simple` (a), for the walk with `p = 1/2`: `τ < ∞` almost surely, the stopped
process `X_{t ∧ τ}` is a bounded martingale, and optional stopping gives `0 = r q - ℓ (1 - q)`, hence
`q = ℓ / (ℓ + r)`. -/
theorem simple_exit (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) :
    (driverLaw {ω | ∃ n, biasedWalk (1 / 2) ω n ∈ ({(r : ℤ)} : Set ℤ) ∧
      ∀ k < n, biasedWalk (1 / 2) ω k ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)}).toReal = (ℓ : ℝ) / ((ℓ : ℝ) + r) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  obtain ⟨E, hE⟩ : ∃ E : Set (ℕ → ℝ), E = {ω | ∃ n, biasedWalk (1 / 2) ω n ∈ ({(r : ℤ)} : Set ℤ) ∧
      ∀ k < n, biasedWalk (1 / 2) ω k ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} := ⟨_, rfl⟩
  rw [← hE]
  have hEm : MeasurableSet E := by
    rw [hE]
    exact Digraph.hitP_measurableSet _ _ (fun ω => biasedWalk (1 / 2) ω) (fun n => measurable_biasedWalk' (1 / 2) n)
  have hfin := biasedTau_ae_ne_top (1 / 2) (by norm_num) (by norm_num) ℓ r
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  -- the stopped martingale is bounded
  have hbd : ∀ n : ℕ, ∀ ω : ℕ → ℝ,
      |stoppedProcess simpleMart (biasedTau (1 / 2) ℓ r) n ω| ≤ (ℓ : ℝ) + r := by
    intro n ω
    rw [BallExit.stoppedProcess_eq_toNat]
    have hne : min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
    have hmle : ((min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω)).toNat : ℕ∞) ≤ biasedTau (1 / 2) ℓ r ω := by
      rw [ENat.coe_toNat hne]
      exact min_le_right _ _
    have hI := biasedWalk_mem_Icc (1 / 2) ω ℓ r (min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω)).toNat
      (fun j hj hmem => by
        have h1 : biasedTau (1 / 2) ℓ r ω ≤ (j : ℕ∞) := Digraph.hitT_le_of_mem _ _ j hmem
        have h2 : (j : ℕ∞) < ((min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω)).toNat : ℕ∞) := by exact_mod_cast hj
        exact absurd (lt_of_lt_of_le h2 (hmle.trans h1)) (lt_irrefl _))
    have h1 : ((-(ℓ : ℤ) : ℤ) : ℝ) ≤
        ((biasedWalk (1 / 2) ω (min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω)).toNat : ℤ) : ℝ) := Int.cast_le.2 hI.1
    have h2 : ((biasedWalk (1 / 2) ω (min (n : ℕ∞) (biasedTau (1 / 2) ℓ r ω)).toNat : ℤ) : ℝ) ≤
        (((r : ℤ) : ℤ) : ℝ) := Int.cast_le.2 hI.2
    push_cast at h1 h2
    rw [simpleMart]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨-, hdost⟩ := dost_of_bound martingale_simpleMart (isStoppingTime_biasedTau (1 / 2) ℓ r) hfin
    (fun _ => (ℓ : ℝ) + r) (integrable_const _) (fun n => ae_of_all _ (hbd n))
  -- the stopped value is `r` on the event of the statement and `-ℓ` off it
  have hae : ∀ᵐ ω ∂driverLaw, stoppedValue simpleMart (biasedTau (1 / 2) ℓ r) ω =
      -(ℓ : ℝ) + ((ℓ : ℝ) + r) * E.indicator (fun _ => (1 : ℝ)) ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hω
    have hjn := (Digraph.hitT_eq_nat_iff _ _ j).1 hjeq
    have hjeq' : biasedTau (1 / 2) ℓ r ω = (j : ℕ∞) := hjeq
    have hsv : stoppedValue simpleMart (biasedTau (1 / 2) ℓ r) ω = ((biasedWalk (1 / 2) ω j : ℤ) : ℝ) := by
      rw [stoppedValue, hjeq']
      rfl
    rw [hsv]
    by_cases hω' : ω ∈ E
    · have hω'' := hω'
      rw [hE] at hω''
      obtain ⟨n, hn, hk⟩ := hω''
      have hnj : n = j := by
        rcases lt_trichotomy n j with h | h | h
        · exact absurd (Set.mem_insert_of_mem _ hn) (hjn.2 n h)
        · exact h
        · exact absurd hj (hk j h)
      have hval : biasedWalk (1 / 2) ω j = (r : ℤ) := by
        rw [← hnj]
        exact hn
      rw [Set.indicator_of_mem hω', hval]
      push_cast
      ring
    · have hval : biasedWalk (1 / 2) ω j = -(ℓ : ℤ) := by
        rcases Set.mem_insert_iff.1 hj with h | h
        · exact h
        · refine absurd ?_ hω'
          rw [hE]
          exact ⟨j, h, hjn.2⟩
      rw [Set.indicator_of_notMem hω', hval]
      push_cast
      ring
  have hint : ∫ ω, (-(ℓ : ℝ) + ((ℓ : ℝ) + r) * E.indicator (fun _ => (1 : ℝ)) ω) ∂driverLaw =
      -(ℓ : ℝ) + ((ℓ : ℝ) + r) * driverLaw.real E := by
    rw [integral_add (integrable_const _) (((integrable_const (1 : ℝ)).indicator hEm).const_mul _),
      integral_const_mul, integral_indicator_const _ hEm, integral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one, one_mul]
  have h0 : ∫ ω, simpleMart 0 ω ∂driverLaw = 0 := by
    have e : simpleMart 0 = fun _ => (0 : ℝ) := by
      funext ω
      show (((0 : ℤ) : ℤ) : ℝ) = 0
      exact Int.cast_zero
    rw [e]
    simp
  rw [integral_congr_ae hae, hint, h0] at hdost
  -- the algebra: `0 = r q - ℓ (1 - q)`
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hpos : (0 : ℝ) < (ℓ : ℝ) + r := by linarith
  show (driverLaw E).toReal = _
  rw [eq_div_iff hpos.ne']
  have hreal : driverLaw.real E = (driverLaw E).toReal := rfl
  rw [← hreal]
  linarith

theorem const_inj {a b : ℤ} : ((fun _ : Fin 1 => a) = fun _ => b) ↔ a = b :=
  ⟨fun h => congrFun h 0, fun h => by rw [h]⟩

/-- Solution of `x.optional.stopping.simple` (a) for the walk of the library. -/
theorem hitProbIn_interval (ℓ r : ℕ) (hℓ : 1 ≤ ℓ) :
    (zd 1).hitProbIn {fun _ => -(ℓ : ℤ), fun _ => (r : ℤ)} {fun _ => (r : ℤ)} 0 = (ℓ : ℝ) / ((ℓ : ℝ) + r) := by
  have hset : {ω | ∃ n, (zd 1).walkPath 0 ω n ∈ ({fun _ => (r : ℤ)} : Set (Fin 1 → ℤ)) ∧
      ∀ k < n, (zd 1).walkPath 0 ω k ∉ ({fun _ => -(ℓ : ℤ), fun _ => (r : ℤ)} : Set (Fin 1 → ℤ))} =
      {ω | ∃ n, biasedWalk (1 / 2) ω n ∈ ({(r : ℤ)} : Set ℤ) ∧
        ∀ k < n, biasedWalk (1 / 2) ω k ∉ ({-(ℓ : ℤ), (r : ℤ)} : Set ℤ)} := by
    ext ω
    refine exists_congr fun n => and_congr ?_ (forall_congr' fun k => imp_congr Iff.rfl (not_congr ?_))
    · rw [walk_eq_biasedWalk]
      exact const_inj
    · rw [walk_eq_biasedWalk]
      exact or_congr const_inj const_inj
  show (driverLaw _).toReal = _
  rw [hset]
  exact simple_exit ℓ r hℓ

end LaplacianGrowth.ExercisesStopping
