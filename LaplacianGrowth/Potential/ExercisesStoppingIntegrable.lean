import LaplacianGrowth.Potential.ExercisesStoppingHolder
import LaplacianGrowth.Potential.ExercisesStoppingReturn
import Mathlib.Analysis.PSeries

/-!
# A stopping time at which the walk is not integrable

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.stoppingtimeintegrable`, on the route of its
solution: `S = inf {n ≥ 1 : X_n = 0}` and `T = 2S` for simple random walk on `ℤ` from zero. `T` is a stopping time,
finite almost surely (FILL: recurrence of the walk, `Polya.recurrent_one`); conditionally on `S = n` the walk
between the times `n` and `2n` is a walk of `n` steps from zero, so `E[|X_T| | S = n] = E|X_n|` (conditional
measure `ProbabilityTheory.cond`), which is at least `√(n/3)` by Hölder's inequality (`abs_srw_mean_ge`,
`cond_lintegral_twiceRet_ge`), and `E[|X_T| ; S = n] ≥ √(n/3) P{S = n}` (`setLIntegral_twiceRet_ge`); by the
reflection principle and Stirling's formula the tail of `S` is of order at least `k^{-1/2}` (`noReturn_ge`), so
`E √S = ∞` (FILL: summation by parts, `√((n+1)/3) ≥ ∑_{k ≤ n} 1/(2√(3(k+1)))`, and the divergence of the harmonic
series), and consequently `E|X_T| = ∞`.
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesStopping

/-- The first return time `S = inf {n ≥ 1 : p n = 0}` of a path. -/
noncomputable def retTime (p : ℕ → Fin 1 → ℤ) : ℕ∞ :=
  Digraph.hitTime ({0} : Set (Fin 1 → ℤ)) (fun n => p (n + 1)) + 1

/-- `T = 2S` (the hint of the exercise). -/
noncomputable def twiceRet (p : ℕ → Fin 1 → ℤ) : ℕ∞ := retTime p + retTime p

/-- The paths with `S = n + 1`. -/
def retAt (n : ℕ) : Set (ℕ → Fin 1 → ℤ) := {p | p (n + 1) = 0 ∧ ∀ j < n, p (j + 1) ≠ 0}

theorem retTime_eq_iff (p : ℕ → Fin 1 → ℤ) (n : ℕ) : retTime p = ((n + 1 : ℕ) : ℕ∞) ↔ p ∈ retAt n := by
  unfold retTime
  constructor
  · intro h
    have hne : Digraph.hitTime ({0} : Set (Fin 1 → ℤ)) (fun n => p (n + 1)) ≠ ⊤ := by
      intro htop
      rw [htop, top_add] at h
      exact ENat.coe_ne_top _ h.symm
    obtain ⟨k, -, hk⟩ := Digraph.hitT_attain _ _ hne
    rw [hk] at h
    have hkn : k + 1 = n + 1 := by exact_mod_cast h
    have hkn' : k = n := by omega
    rw [hkn'] at hk
    exact (Digraph.hitT_eq_nat_iff _ _ n).1 hk
  · intro h
    rw [(Digraph.hitT_eq_nat_iff ({0} : Set (Fin 1 → ℤ)) (fun n => p (n + 1)) n).2 h, Nat.cast_add_one]

theorem retAt_prefix (n : ℕ) :
    ∀ p p' : ℕ → Fin 1 → ℤ, (∀ j ≤ n + 1, p j = p' j) → p ∈ retAt n → p' ∈ retAt n :=
  fun p p' h hp => ⟨(h (n + 1) le_rfl).symm.trans hp.1, fun j hj => by
    rw [← h (j + 1) (by omega)]
    exact hp.2 j hj⟩

theorem retAt_unique {p : ℕ → Fin 1 → ℤ} {n n' : ℕ} (h : p ∈ retAt n) (h' : p ∈ retAt n') : n = n' := by
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · exact absurd h.1 (h'.2 n hlt)
  · exact heq
  · exact absurd h'.1 (h.2 n' hgt)

/-- `T = 2S` is a stopping time for the natural filtration of the path: the event `{T ≤ n}` belongs to `ℱ_n`. -/
theorem isPathStoppingTimeENat_twiceRet : IsPathStoppingTimeENat twiceRet := by
  intro p p' k hk hpp
  have hne : Digraph.hitTime ({0} : Set (Fin 1 → ℤ)) (fun n => p (n + 1)) ≠ ⊤ := by
    intro htop
    unfold twiceRet retTime at hk
    rw [htop, top_add, top_add] at hk
    exact ENat.coe_ne_top _ hk.symm
  obtain ⟨n, -, hn⟩ := Digraph.hitT_attain _ _ hne
  have hret : retTime p = ((n + 1 : ℕ) : ℕ∞) := by
    unfold retTime
    rw [hn, Nat.cast_add_one]
  have hkn : k = (n + 1) + (n + 1) := by
    unfold twiceRet at hk
    rw [hret] at hk
    exact_mod_cast hk.symm
  have hn' := (retTime_eq_iff p n).1 hret
  have hp' : retTime p' = ((n + 1 : ℕ) : ℕ∞) := (retTime_eq_iff p' n).2
    (retAt_prefix n p p' (fun j hj => hpp j (by omega)) hn')
  unfold twiceRet
  rw [hp', hkn]
  exact (Nat.cast_add _ _).symm

theorem measurableSet_return : MeasurableSet {ω | ∃ k, 1 ≤ k ∧ (zd 1).walkPath 0 ω k = 0} := by
  have e : {ω | ∃ k, 1 ≤ k ∧ (zd 1).walkPath 0 ω k = 0} =
      ⋃ k : ℕ, {ω | 1 ≤ k ∧ (zd 1).walkPath 0 ω k = 0} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun k => (MeasurableSet.const (1 ≤ k)).inter
    (Digraph.measurable_walkPath_apply (zd 1) 0 k (measurableSet_singleton 0))

/-- `T < ∞` almost surely: the walk on `ℤ` is recurrent. -/
theorem twiceRet_ae_ne_top : ∀ᵐ ω ∂driverLaw, twiceRet ((zd 1).walkPath 0 ω) ≠ ⊤ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hrec : driverLaw {ω | ∃ k, 1 ≤ k ∧ (zd 1).walkPath 0 ω k = 0} = 1 := Polya.recurrent_one 0
  have hae : ∀ᵐ ω ∂driverLaw, ω ∈ {ω | ∃ k, 1 ≤ k ∧ (zd 1).walkPath 0 ω k = 0} :=
    (mem_ae_iff_prob_eq_one measurableSet_return).2 hrec
  filter_upwards [hae] with ω hω
  obtain ⟨k, hk1, hk0⟩ := hω
  have hmem : (fun n => (zd 1).walkPath 0 ω (n + 1)) (k - 1) ∈ ({0} : Set (Fin 1 → ℤ)) := by
    show (zd 1).walkPath 0 ω (k - 1 + 1) = 0
    rw [Nat.sub_add_cancel hk1]
    exact hk0
  have hle : Digraph.hitTime ({0} : Set (Fin 1 → ℤ)) (fun n => (zd 1).walkPath 0 ω (n + 1)) ≤ ((k - 1 : ℕ) : ℕ∞) :=
    Digraph.hitT_le_of_mem _ _ (k - 1) hmem
  have hne : Digraph.hitTime ({0} : Set (Fin 1 → ℤ)) (fun n => (zd 1).walkPath 0 ω (n + 1)) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.coe_ne_top _) hle
  obtain ⟨n, -, hn⟩ := Digraph.hitT_attain _ _ hne
  unfold twiceRet retTime
  rw [hn]
  exact_mod_cast ENat.coe_ne_top (n + 1 + (n + 1))

/-! ### The walk between the times `S` and `2S` -/

/-- Conditionally on `S = n + 1`, the walk between the times `S` and `2S` is a walk of `n + 1` steps from zero. -/
theorem setLIntegral_retAt (n : ℕ) :
    ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n},
      ENNReal.ofReal ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw =
    (∫⁻ ω', ENNReal.ofReal |srw (n + 1) ω'| ∂driverLaw) * driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} := by
  have hDσ : MeasurableSet[driverSigma (n + 1)] {ω | (zd 1).walkPath 0 ω ∈ retAt n} :=
    (zd 1).walkSM_measurableSet_prefix 0 (n + 1) (retAt n) (retAt_prefix n)
  have hDm : MeasurableSet {ω | (zd 1).walkPath 0 ω ∈ retAt n} := walkSM_driverSigma_le (n + 1) _ hDσ
  have hf : Measurable fun p : ℕ → Fin 1 → ℤ => p (n + 1) 0 :=
    (measurable_pi_apply 0).comp (measurable_pi_apply (n + 1))
  have hF : Measurable fun p : ℕ → Fin 1 → ℤ => ENNReal.ofReal |((p (n + 1) 0 : ℤ) : ℝ)| :=
    ENNReal.measurable_ofReal.comp ((measurable_of_countable fun z : ℤ => |(z : ℝ)|).comp hf)
  have h : ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n},
      ENNReal.ofReal |(((zd 1).walkPath 0 ω (n + 1 + (n + 1)) 0 : ℤ) : ℝ)| ∂driverLaw =
      ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ∫⁻ ω',
        ENNReal.ofReal |(((zd 1).walkPath ((zd 1).walkPath 0 ω (n + 1)) ω' (n + 1) 0 : ℤ) : ℝ)|
          ∂driverLaw ∂driverLaw :=
    (zd 1).walkSM_setLIntegral_markov 0 (n + 1) _ hDσ (fun p => ENNReal.ofReal |((p (n + 1) 0 : ℤ) : ℝ)|) hF
  have hL : ∀ ω ∈ {ω | (zd 1).walkPath 0 ω ∈ retAt n},
      ENNReal.ofReal ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ =
      ENNReal.ofReal |(((zd 1).walkPath 0 ω (n + 1 + (n + 1)) 0 : ℤ) : ℝ)| := fun ω hω => by
    have hT : twiceRet ((zd 1).walkPath 0 ω) = ((n + 1 + (n + 1) : ℕ) : ℕ∞) := by
      unfold twiceRet
      rw [(retTime_eq_iff _ n).2 hω]
      exact (Nat.cast_add _ _).symm
    rw [hT, ENat.toNat_coe, Real.norm_eq_abs]
  have hR : ∀ ω ∈ {ω | (zd 1).walkPath 0 ω ∈ retAt n},
      ∫⁻ ω', ENNReal.ofReal |(((zd 1).walkPath ((zd 1).walkPath 0 ω (n + 1)) ω' (n + 1) 0 : ℤ) : ℝ)| ∂driverLaw =
      ∫⁻ ω', ENNReal.ofReal |srw (n + 1) ω'| ∂driverLaw := fun ω hω => by
    have h0 : (zd 1).walkPath 0 ω (n + 1) = 0 := hω.1
    rw [h0]
    rfl
  rw [setLIntegral_congr_fun hDm hL, h, setLIntegral_congr_fun hDm hR, setLIntegral_const]

/-! ### The divergent sum -/

/-- `√(3 (k + 1))`. -/
noncomputable def uSqrt (k : ℕ) : ℝ := Real.sqrt (3 * ((k : ℝ) + 1))

theorem uSqrt_pos (k : ℕ) : 0 < uSqrt k := Real.sqrt_pos.2 (by positivity)

theorem uSqrt_sq (k : ℕ) : uSqrt k ^ 2 = 3 * ((k : ℝ) + 1) := Real.sq_sqrt (by positivity)

/-- `∑_{k ≤ n} 1 / (2 √(3 (k + 1))) ≤ √(3 (n + 1)) / 3 = √((n + 1) / 3)`. -/
theorem sum_inv_uSqrt_le (n : ℕ) : ∑ k ∈ Finset.range (n + 1), 1 / (2 * uSqrt k) ≤ uSqrt n / 3 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    have h0 := uSqrt_pos 0
    have h1 := uSqrt_sq 0
    simp only [Nat.cast_zero, zero_add, mul_one] at h1
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have ha := uSqrt_pos n
    have hb := uSqrt_pos (n + 1)
    have ha2 := uSqrt_sq n
    have hb2 := uSqrt_sq (n + 1)
    push_cast at hb2
    have key : uSqrt n / 3 + 1 / (2 * uSqrt (n + 1)) ≤ uSqrt (n + 1) / 3 := by
      rw [div_add_div _ _ (by norm_num) (mul_pos two_pos hb).ne', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [sq_nonneg (uSqrt n - uSqrt (n + 1))]
    linarith

/-! ### The conditional bound given `S = n` -/

/-- `E|X_{n+1}| ≥ √((n+1)/3)`, written `√(3(n+1))/3` (`abs_srw_mean_ge`, `chapter-solutions.tex`, lines 1805-1806). -/
theorem abs_srw_lintegral_ge (n : ℕ) :
    ENNReal.ofReal (uSqrt n / 3) ≤ ∫⁻ ω', ENNReal.ofReal |srw (n + 1) ω'| ∂driverLaw := by
  have hint : Integrable (fun ω => |srw (n + 1) ω|) driverLaw := integrable_srw (fun x => |x|) (n + 1)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => abs_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (abs_srw_mean_ge (n + 1) (by omega)))
  have hu := uSqrt_pos n
  have hu2 : uSqrt n * uSqrt n = 3 * ((n : ℝ) + 1) := by
    rw [← sq]
    exact uSqrt_sq n
  rw [Nat.cast_add_one]
  show uSqrt n / 3 = ((n : ℝ) + 1) / uSqrt n
  rw [div_eq_div_iff (by norm_num) hu.ne']
  linarith

/-- The printed conditional bound (`chapter-solutions.tex`, lines 1806-1813): `E[|X_T| | S = n + 1] ≥ √((n+1)/3)` for
every `n` with `P{S = n + 1} > 0`, the conditional expectation being the integral for the conditional measure
`driverLaw[|S = n + 1]` (Mathlib `ProbabilityTheory.cond`). By `setLIntegral_retAt` (lines 1793-1795: conditionally on
`S`, the walk between `S` and `2S` is an independent walk of length `S`) it equals `E|X_{n+1}|`, which is at least
`√((n+1)/3)` (lines 1805-1806). The values `n` with `P{S = n} = 0` (`S` is even) are those where the printed
conditional expectation is not defined; they have weight zero in the sum over `n` (`setLIntegral_twiceRet_ge`). -/
theorem cond_lintegral_twiceRet_ge (n : ℕ) (hpos : driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} ≠ 0) :
    ENNReal.ofReal (uSqrt n / 3) ≤
      ∫⁻ ω, ENNReal.ofReal
        ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖
        ∂(ProbabilityTheory.cond driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n}) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, setLIntegral_retAt n, mul_comm (∫⁻ _, _ ∂_) _,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul]
  exact abs_srw_lintegral_ge n

/-- The conditional bound multiplied out, the one-line consequence used where the sum over `n` needs it
(`chapter-solutions.tex`, line 1829): `E[|X_T| ; S = n + 1] = P{S = n + 1} E[|X_T| | S = n + 1] ≥ √((n+1)/3)
P{S = n + 1}` (both sides `0` when `P{S = n + 1} = 0`). -/
theorem setLIntegral_twiceRet_ge (n : ℕ) :
    ENNReal.ofReal (uSqrt n / 3) * driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} ≤
      ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
        ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  by_cases h0 : driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} = 0
  · rw [h0, mul_zero]
    exact bot_le
  · have e : ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
          ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw =
        driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} * ∫⁻ ω, ENNReal.ofReal
          ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖
          ∂(ProbabilityTheory.cond driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n}) := by
      rw [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
    rw [e, mul_comm]
    exact mul_le_mul' le_rfl (cond_lintegral_twiceRet_ge n h0)

/-- The tail of `S` as a sum over its values (line 1829): `P{X_j ≠ 0 for 1 ≤ j ≤ k} ≤ ∑_{n ≥ k} P{S = n + 1}`
(FILL: the walk returns to `0` almost surely, `Polya.recurrent_one`, so a path that has not returned by time `k` returns
at a time `n + 1` with `n ≥ k`). -/
theorem prob_noReturn_le_tsum (k : ℕ) :
    driverLaw {ω | ∀ j, 1 ≤ j → j ≤ k → (zd 1).walkPath 0 ω j ≠ 0} ≤
      ∑' n, (if k ≤ n then driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  classical
  have hRc : driverLaw {ω | ∃ j, 1 ≤ j ∧ (zd 1).walkPath 0 ω j = 0}ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_return).2 (Polya.recurrent_one 0)
  have e := measure_inter_conull (s := {ω | ∀ j, 1 ≤ j → j ≤ k → (zd 1).walkPath 0 ω j ≠ 0}) hRc
  rw [← e]
  refine le_trans (measure_mono (t := ⋃ n, {ω | k ≤ n ∧ (zd 1).walkPath 0 ω ∈ retAt n}) ?_) ?_
  · rintro ω ⟨hA, hex⟩
    have hex' : ∃ i, (zd 1).walkPath 0 ω (i + 1) = 0 := by
      obtain ⟨j, hj1, hj0⟩ := hex
      refine ⟨j - 1, ?_⟩
      rw [Nat.sub_add_cancel hj1]
      exact hj0
    refine Set.mem_iUnion.2 ⟨Nat.find hex', ?_, Nat.find_spec hex', fun i hi => Nat.find_min hex' hi⟩
    by_contra hlt
    exact hA (Nat.find hex' + 1) (by omega) (by omega) (Nat.find_spec hex')
  · refine le_trans (measure_iUnion_le _) (ENNReal.tsum_le_tsum fun n => ?_)
    by_cases hkn : k ≤ n
    · rw [if_pos hkn]
      exact measure_mono fun ω h => h.2
    · rw [if_neg hkn]
      have e0 : {ω | k ≤ n ∧ (zd 1).walkPath 0 ω ∈ retAt n} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, hkn, false_and, Set.mem_empty_iff_false]
      rw [e0, measure_empty]

/-- `E √(S/3) = ∞` (line 1829, "so `E√S = ∞`"), from the tail `P{S > k} ≥ B/(2√(k+1))` (`noReturn_ge`, the reflection
principle and Stirling's formula, lines 1814-1828; `prob_noReturn_le_tsum`). FILL: summation by parts,
`√((n+1)/3) ≥ ∑_{k ≤ n} 1/(2√(3(k+1)))` (`sum_inv_uSqrt_le`), and the divergence of the harmonic series. -/
theorem top_le_tsum_uSqrt_mul_prob :
    (⊤ : ENNReal) ≤ ∑' n, ENNReal.ofReal (uSqrt n / 3) * driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} := by
  obtain ⟨B, hB, hb⟩ := noReturn_ge
  have hsumC : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (1 / (2 * uSqrt k)) ≤
      ENNReal.ofReal (uSqrt n / 3) := fun n => by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by
      have := uSqrt_pos k
      exact div_nonneg zero_le_one (by linarith))]
    exact ENNReal.ofReal_le_ofReal (sum_inv_uSqrt_le n)
  -- exchange of the two sums
  have hswap : ∑' n, (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (1 / (2 * uSqrt k))) *
      driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} =
      ∑' k, ENNReal.ofReal (1 / (2 * uSqrt k)) *
        ∑' n, (if k ≤ n then driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) := by
    have h1 : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (1 / (2 * uSqrt k))) *
        driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} =
        ∑' k, (if k ≤ n then ENNReal.ofReal (1 / (2 * uSqrt k)) *
          driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) := fun n => by
      rw [tsum_eq_sum (f := fun k => if k ≤ n then ENNReal.ofReal (1 / (2 * uSqrt k)) *
          driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) (s := Finset.range (n + 1))
        (fun k hk => if_neg (fun hle => hk (Finset.mem_range.2 (Nat.lt_succ_of_le hle)))), Finset.sum_mul]
      exact Finset.sum_congr rfl fun k hk => (if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).symm
    simp_rw [h1]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    split_ifs
    · rfl
    · rw [mul_zero]
  have hterm : ∀ k : ℕ, ENNReal.ofReal (B / 8 * (1 / ((k : ℝ) + 1))) ≤
      ENNReal.ofReal (1 / (2 * uSqrt k)) *
        ∑' n, (if k ≤ n then driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) := fun k => by
    have hu := uSqrt_pos k
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs2 : Real.sqrt ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hus : uSqrt k ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
      unfold uSqrt
      rw [Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    refine le_trans ?_ (mul_le_mul' le_rfl ((hb k).trans (prob_noReturn_le_tsum k)))
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one (by linarith))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show 1 / (2 * uSqrt k) * (B / (2 * Real.sqrt ((k : ℝ) + 1))) =
        B / (4 * (uSqrt k * Real.sqrt ((k : ℝ) + 1))) by ring,
      show B / 8 * (1 / ((k : ℝ) + 1)) = B / (8 * ((k : ℝ) + 1)) by rw [div_mul_div_comm, mul_one]]
    have hpos := mul_pos hu hs
    refine div_le_div_of_nonneg_left hB.le (by linarith) ?_
    nlinarith [mul_le_mul_of_nonneg_right hus hs.le]
  -- the harmonic series diverges
  have hdiv : ∑' k : ℕ, ENNReal.ofReal (B / 8 * (1 / ((k : ℝ) + 1))) = ⊤ := by
    by_contra hne
    have hsum := ENNReal.summable_toReal hne
    have h1 : Summable fun k : ℕ => B / 8 * (1 / ((k : ℝ) + 1)) := by
      refine hsum.congr fun k => ?_
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by positivity))]
    have h2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) :=
      (summable_mul_left_iff (div_pos hB (by norm_num)).ne').1 h1
    have h3 : Summable fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      refine h2.congr fun k => ?_
      rw [Nat.cast_add_one]
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)
  -- `E √(S/3) = ∞`
  have hES : (⊤ : ENNReal) ≤ ∑' n, ENNReal.ofReal (uSqrt n / 3) *
      driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} :=
    calc (⊤ : ENNReal) = ∑' k : ℕ, ENNReal.ofReal (B / 8 * (1 / ((k : ℝ) + 1))) := hdiv.symm
      _ ≤ ∑' k, ENNReal.ofReal (1 / (2 * uSqrt k)) *
          ∑' n, (if k ≤ n then driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} else 0) :=
        ENNReal.tsum_le_tsum hterm
      _ = ∑' n, (∑ k ∈ Finset.range (n + 1), ENNReal.ofReal (1 / (2 * uSqrt k))) *
          driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} := hswap.symm
      _ ≤ ∑' n, ENNReal.ofReal (uSqrt n / 3) * driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul' (hsumC n) le_rfl
  exact hES

/-- Solution of `x.stoppingtimeintegrable`: `X_T` is not integrable for `T = 2S`. `E|X_T|` is at least the sum over the
values `n` of `S` of `E[|X_T| ; S = n] ≥ √(n/3) P{S = n}` (`setLIntegral_twiceRet_ge`, lines 1806-1813), and this sum
is infinite (`top_le_tsum_uSqrt_mul_prob`, lines 1814-1829): "consequently `E|X_T| = ∞`" (line 1829). -/
theorem not_integrable_twiceRet :
    ¬ Integrable (fun ω => (((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ))
      driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  intro hI
  have hfin : ∫⁻ ω, ENNReal.ofReal
      ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw < ⊤ :=
    (hasFiniteIntegral_iff_norm _).1 hI.2
  have hDm : ∀ n, MeasurableSet {ω | (zd 1).walkPath 0 ω ∈ retAt n} := fun n =>
    walkSM_driverSigma_le (n + 1) _
      ((zd 1).walkSM_measurableSet_prefix 0 (n + 1) (retAt n) (retAt_prefix n))
  have hDd : Pairwise (Function.onFun Disjoint fun n => {ω | (zd 1).walkPath 0 ω ∈ retAt n}) :=
    fun n n' hnn' => Set.disjoint_left.2 fun ω h h' => hnn' (retAt_unique h h')
  -- the sum over the values of `S`
  have hstep3 : ∑' n, ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
        ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw ≤
      ∫⁻ ω, ENNReal.ofReal ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw :=
    calc ∑' n, ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
          ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw
        = ∫⁻ ω in ⋃ n, {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
            ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw :=
          (lintegral_iUnion hDm hDd _).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  -- consequently `E|X_T| = ∞`
  have hchain : (⊤ : ENNReal) ≤ ∫⁻ ω, ENNReal.ofReal
      ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw :=
    calc (⊤ : ENNReal) ≤ ∑' n, ENNReal.ofReal (uSqrt n / 3) *
          driverLaw {ω | (zd 1).walkPath 0 ω ∈ retAt n} := top_le_tsum_uSqrt_mul_prob
      _ ≤ ∑' n, ∫⁻ ω in {ω | (zd 1).walkPath 0 ω ∈ retAt n}, ENNReal.ofReal
          ‖(((zd 1).walkPath 0 ω (twiceRet ((zd 1).walkPath 0 ω)).toNat 0 : ℤ) : ℝ)‖ ∂driverLaw :=
        ENNReal.tsum_le_tsum fun n => setLIntegral_twiceRet_ge n
      _ ≤ _ := hstep3
  exact absurd hfin (not_lt.2 hchain)

end LaplacianGrowth.ExercisesStopping
