import LaplacianGrowth.Potential.ExercisesExitTimeChangeWalk
import LaplacianGrowth.Potential.ExercisesStoppingSimple
import LaplacianGrowth.Potential.KilledGreenFacts

/-!
# Exercise `x.halfspace-conditioning` (`chapter-solutions.tex`, solution lines 1861-1869, book pin `65beea4`)

With `h(x) = x_d` and `p^h(x, y) = h(y)/(2d h(x))`:

1. "`h` is harmonic, so these are transition probabilities" (line 1862): `ph_nonneg`, `ph_sum`, and the stated values
   `ph_add_single_lt`, `ph_sub_single_lt`, `ph_add_last`, `ph_sub_last`.
2. "By `x.optional.stopping.simple`(a), applied to the last coordinate at the times when it changes, the walk from
   height `k ∈ [0,R]` reaches `R` before `0` with probability `k/R`" (lines 1862-1865): `reach_prob_one` (part (a) of
   `x.optional.stopping.simple`, translated from `0` to `k`) and `reach_prob` (the time change with `m = d - 1`).
3. "For `R` above the heights of the path, by the Markov property the conditioned walk follows the path with
   probability `(2d)^{-n} h(x_n)/h(x_0)`" (lines 1865-1868): `driverLaw_path` (FILL: the path has probability
   `(2d)^{-n}`), `path_inter_reach` (on the path, the event is the event of the walk after time `n`), and
   `driverLaw_inter_preimage_shiftDrivers` (the Markov property at time `n`).
4. "which is `eq:h-telescoping`" (line 1868): `prod_ph_eq`.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace LaplacianGrowth.TimeChange

open BallExit

/-! ### Step 1: the transition probabilities -/

section Step1

variable {d : ℕ}

theorem last_add_single (hd : 2 ≤ d) (x : Fin d → ℤ) (j : Fin d) :
    (x + Pi.single j 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ = x ⟨d - 1, by omega⟩ + if j.val = d - 1 then 1 else 0 := by
  simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff]
  congr 1
  by_cases h : j.val = d - 1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem last_sub_single (hd : 2 ≤ d) (x : Fin d → ℤ) (j : Fin d) :
    (x - Pi.single j 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ = x ⟨d - 1, by omega⟩ - if j.val = d - 1 then 1 else 0 := by
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff]
  congr 1
  by_cases h : j.val = d - 1
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem ph_nonneg (hd : 2 ≤ d) (x : Fin d → ℤ) (hx : 1 ≤ x ⟨d - 1, by omega⟩) (k : Fin ((zd d).deg x)) :
    0 ≤ (((zd d).head x k ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : (0 : ℝ) < ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast hx
  have hk : x ⟨d - 1, by omega⟩ - 1 ≤ (zd d).head x k ⟨d - 1, by omega⟩ := by
    obtain ⟨i, h | h⟩ := head_cases x k
    · rw [h, last_add_single hd]; split_ifs <;> omega
    · rw [h, last_sub_single hd]; split_ifs <;> omega
  have hk' : (0 : ℝ) ≤ (((zd d).head x k ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast (by omega)
  positivity

theorem ph_pair (hd : 2 ≤ d) (x : Fin d → ℤ) (hx : 1 ≤ x ⟨d - 1, by omega⟩) (i : Fin d) :
    (((x + Pi.single i 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) +
      (((x - Pi.single i 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) = 1 / d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : (0 : ℝ) < ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast hx
  rw [last_add_single hd, last_sub_single hd, ← add_div]
  push_cast
  field_simp
  ring

/-- Step 1 (line 1862): the values `p^h(x, ·)` sum to one over the `2d` neighbours (`h` is harmonic). -/
theorem ph_sum (hd : 2 ≤ d) (x : Fin d → ℤ) (hx : 1 ≤ x ⟨d - 1, by omega⟩) :
    ∑ k : Fin ((zd d).deg x),
      (((zd d).head x k ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) = 1 := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [zdAux_sum_two d ((zd d).deg x) rfl]
  simp only [zdAux_head_castAdd, zdAux_head_natAdd]
  rw [Finset.sum_congr rfl fun i _ => ph_pair hd x hx i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

/-- Step 1, the stated values (FILL): `p^h(x, x ± 𝐞_j) = 1/(2d)` for `j < d`. -/
theorem ph_add_single_lt (hd : 2 ≤ d) (x : Fin d → ℤ) (hx : 1 ≤ x ⟨d - 1, by omega⟩) (j : Fin d) (hj : j.val < d - 1) :
    (((x + Pi.single j 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) =
      1 / (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : (0 : ℝ) < ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast hx
  rw [last_add_single hd, if_neg (by omega), add_zero]
  field_simp

theorem ph_sub_single_lt (hd : 2 ≤ d) (x : Fin d → ℤ) (hx : 1 ≤ x ⟨d - 1, by omega⟩) (j : Fin d) (hj : j.val < d - 1) :
    (((x - Pi.single j 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) =
      1 / (2 * d) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx0 : (0 : ℝ) < ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) := by exact_mod_cast hx
  rw [last_sub_single hd, if_neg (by omega), sub_zero]
  field_simp

/-- Step 1, the stated values (FILL): `p^h(x, x + 𝐞_d) = (x_d + 1)/(2d x_d)`. -/
theorem ph_add_last (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (((x + Pi.single ⟨d - 1, by omega⟩ 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) /
        (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) =
      (((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) + 1) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) := by
  rw [last_add_single hd, if_pos rfl]
  push_cast
  rfl

/-- Step 1, the stated values (FILL): `p^h(x, x - 𝐞_d) = (x_d - 1)/(2d x_d)`. -/
theorem ph_sub_last (hd : 2 ≤ d) (x : Fin d → ℤ) :
    (((x - Pi.single ⟨d - 1, by omega⟩ 1 : Fin d → ℤ) ⟨d - 1, by omega⟩ : ℤ) : ℝ) /
        (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) =
      (((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) - 1) / (2 * d * ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ)) := by
  rw [last_sub_single hd, if_pos rfl]
  push_cast
  rfl

end Step1

/-! ### Step 2: reaching height `R` before height `0` -/

section Step2

/-- An event "reach `A` before leaving `B`" of the walk is measurable. -/
theorem measurableSet_reach {e : ℕ} (y : Fin e → ℤ) (A B : (Fin e → ℤ) → Prop) :
    MeasurableSet {ω : ℕ → ℝ | ∃ j, A ((zd e).walkPath y ω j) ∧ ∀ i < j, B ((zd e).walkPath y ω i)} := by
  have hm : ∀ (P : (Fin e → ℤ) → Prop) (j : ℕ), MeasurableSet {ω : ℕ → ℝ | P ((zd e).walkPath y ω j)} :=
    fun P j => (Digraph.measurable_walkPath_apply (zd e) y j) (Set.to_countable {z | P z}).measurableSet
  have hset : {ω : ℕ → ℝ | ∃ j, A ((zd e).walkPath y ω j) ∧ ∀ i < j, B ((zd e).walkPath y ω i)} =
      ⋃ j, ({ω : ℕ → ℝ | A ((zd e).walkPath y ω j)} ∩
        ⋂ i, ⋂ (_ : i < j), {ω : ℕ → ℝ | B ((zd e).walkPath y ω i)}) := by
    ext ω
    simp
  rw [hset]
  exact MeasurableSet.iUnion fun j => (hm _ j).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hm _ i)

/-- Step 2, the line (lines 1863-1864): part (a) of `x.optional.stopping.simple`, `P_0[reach r before -ℓ] = ℓ/(ℓ+r)`,
translated from `0` to `k = y_0`: from `k ∈ [1, R]` the walk on `ℤ` reaches `R` before `0` with probability `k/R`. -/
theorem reach_prob_one {e : ℕ} (he : e = 1) (y : Fin e → ℤ) (R : ℕ) (h1 : 1 ≤ y ⟨0, by omega⟩)
    (hR : y ⟨0, by omega⟩ ≤ R) :
    (driverLaw {ω : ℕ → ℝ | ∃ j, (zd e).walkPath y ω j ⟨0, by omega⟩ = R ∧
      ∀ i < j, (zd e).walkPath y ω i ⟨0, by omega⟩ ≠ 0}).toReal = ((y ⟨0, by omega⟩ : ℤ) : ℝ) / R := by
  subst he
  set i0 : Fin 1 := ⟨0, by omega⟩ with hi0
  set k : ℕ := (y i0).toNat with hkdef
  have hk : (k : ℤ) = y i0 := Int.toNat_of_nonneg (by omega)
  have hk1 : 1 ≤ k := by omega
  have hkR : k ≤ R := by omega
  have hy : y = 0 + y := (zero_add y).symm
  have hW : ∀ ω j, (zd 1).walkPath y ω j i0 = (zd 1).walkPath 0 ω j i0 + k := by
    intro ω j
    rw [hy, KilledGreenFacts.walkPath_add, Pi.add_apply, hk]
  have hfin : ∀ (f : Fin 1 → ℤ) (c : ℤ), f = (fun _ => c) ↔ f i0 = c :=
    fun f c => ⟨fun h => by rw [h], fun h => funext fun i => by rw [Subsingleton.elim i i0]; exact h⟩
  have hr : (((R - k : ℕ) : ℤ)) = R - k := by omega
  have hset : {ω : ℕ → ℝ | ∃ j, (zd 1).walkPath y ω j i0 = R ∧ ∀ i < j, (zd 1).walkPath y ω i i0 ≠ 0} =
      {ω | ∃ n, (zd 1).walkPath 0 ω n ∈ ({fun _ => ((R - k : ℕ) : ℤ)} : Set (Fin 1 → ℤ)) ∧
        ∀ i < n, (zd 1).walkPath 0 ω i ∉
          ({fun _ => -(k : ℤ), fun _ => ((R - k : ℕ) : ℤ)} : Set (Fin 1 → ℤ))} := by
    ext ω
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff, hfin, hW, hr, not_or]
    constructor
    · rintro ⟨j, hj, hlt⟩
      obtain ⟨j', hj', hlt'⟩ := (reach_first_iff (fun j => (zd 1).walkPath 0 ω j i0 + k = R)
        (fun i => (zd 1).walkPath 0 ω i i0 + k ≠ 0)).1 ⟨j, hj, hlt⟩
      refine ⟨j', by omega, fun i hi => ?_⟩
      have := hlt' i hi
      omega
    · rintro ⟨j, hj, hlt⟩
      refine ⟨j, by omega, fun i hi => ?_⟩
      have := hlt i hi
      omega
  rw [hset]
  have h := ExercisesStopping.hitProbIn_interval k (R - k) hk1
  unfold Digraph.hitProbIn at h
  rw [h, Nat.cast_sub hkR, ← hk]
  push_cast
  congr 1
  ring

variable {d : ℕ}

/-- Step 2 (lines 1862-1865): from height `k = x_d ∈ [1, R]`, the walk in `ℤ^d` reaches height `R` before height `0`
with probability `k/R`, by `reach_prob_one` applied to the last coordinate at the times when it changes. -/
theorem reach_prob (hd : 2 ≤ d) (x : Fin d → ℤ) (R : ℕ) (h1 : 1 ≤ x ⟨d - 1, by omega⟩)
    (hR : x ⟨d - 1, by omega⟩ ≤ R) :
    (driverLaw {ω : ℕ → ℝ | ∃ n, (zd d).walkPath x ω n ⟨d - 1, by omega⟩ = R ∧
      ∀ i < n, (zd d).walkPath x ω i ⟨d - 1, by omega⟩ ≠ 0}).toReal = ((x ⟨d - 1, by omega⟩ : ℤ) : ℝ) / R := by
  have hm : d - 1 < d := by omega
  have he : 1 ≤ d - (d - 1) := by omega
  set i0 : Fin (d - (d - 1)) := ⟨0, by omega⟩ with hi0
  set T := {ω' : ℕ → ℝ | ∃ j, (zd (d - (d - 1))).walkPath (proj hm x) ω' j i0 = R ∧
      ∀ i < j, (zd (d - (d - 1))).walkPath (proj hm x) ω' i i0 ≠ 0} with hT
  have hTm : MeasurableSet T :=
    measurableSet_reach (proj hm x) (fun z => z i0 = R) (fun z => z i0 ≠ 0)
  have hae : {ω : ℕ → ℝ | ∃ n, (zd d).walkPath x ω n ⟨d - 1, by omega⟩ = R ∧
      ∀ i < n, (zd d).walkPath x ω i ⟨d - 1, by omega⟩ ≠ 0} =ᵐ[driverLaw] PhiSeq d (d - 1) ⁻¹' T := by
    filter_upwards [ae_nice hm] with ω hω
    exact propext (reach_iff (fun z => z i0 = (R : ℤ)) (fun z => z i0 ≠ 0)
      (fun n => proj hm ((zd d).walkPath x ω n)) ((zd (d - (d - 1))).walkPath (proj hm x) (PhiSeq d (d - 1) ω))
      (N d (d - 1) ω) (N_zero ω) (N_succ_le ω) (N_mono ω) (N_unbounded hω)
      fun n => proj_walkPath hm (by omega) he n ω hω x)
  rw [measure_congr hae, ← Measure.map_apply measurable_PhiSeq hTm, map_PhiSeq hm, hT]
  exact reach_prob_one (by omega) (proj hm x) R h1 hR

end Step2

/-! ### Step 3: the Markov property at time `n` -/

section Step3

variable {d : ℕ}

/-- FILL (line 1866, "the walk follows the path"): the first `n` steps follow a nearest-neighbour path with probability
`(2d)^{-n}`. -/
theorem driverLaw_path (hd : 1 ≤ d) (γ : ℕ → (Fin d → ℤ)) (n : ℕ) (hadj : ∀ j < n, (zd d).Adj (γ j) (γ (j + 1))) :
    driverLaw {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} = (2 * d : ℝ≥0∞)⁻¹ ^ n := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction n with
  | zero =>
    have h : {ω : ℕ → ℝ | ∀ j ≤ 0, (zd d).walkPath (γ 0) ω j = γ j} = univ := by
      ext ω
      simp only [mem_setOf_eq, mem_univ, iff_true]
      intro j hj
      obtain rfl : j = 0 := by omega
      rfl
    rw [h, measure_univ, pow_zero]
  | succ n ih =>
    obtain ⟨k0, hk0⟩ := hadj n (by omega)
    set S : Set ℝ := {u | (zd d).head (γ n) (idx hd u) = γ (n + 1)} with hS
    have hS' : S = {u | idx hd u = k0} := by
      ext u
      exact ⟨fun h => (zd_isSimple d).2 (γ n) (h.trans hk0.symm), fun h => by
        simp only [hS, mem_setOf_eq]; rw [h]; exact hk0⟩
    have hSm : MeasurableSet S := by rw [hS']; exact measurableSet_idx hd k0
    have hset : {ω : ℕ → ℝ | ∀ j ≤ n + 1, (zd d).walkPath (γ 0) ω j = γ j} =
        {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} ∩ shiftDrivers n ⁻¹' {ω' | ω' 0 ∈ S} := by
      ext ω
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, hS]
      show _ ↔ _ ∧ (zd d).head (γ n) (idx hd (ω n)) = γ (n + 1)
      constructor
      · intro h
        refine ⟨fun j hj => h j (by omega), ?_⟩
        rw [← h n (by omega), ← walkPath_succ_zd hd]
        exact h (n + 1) le_rfl
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_or_eq_of_le hj with h | rfl
        · exact h1 j (by omega)
        · rw [walkPath_succ_zd hd, h1 n le_rfl]
          exact h2
    have hF : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} := by
      have : {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} =
          ⋂ j, ⋂ (_ : j ≤ n), {ω : ℕ → ℝ | (zd d).walkPath (γ 0) ω j = γ j} := by
        ext ω; simp
      rw [this]
      exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
        ((Digraph.measurable_walkPath_driverSigma (zd d) (γ 0) j).mono (Digraph.schr_driverSigma_mono hj) le_rfl)
          (measurableSet_singleton (γ j))
    have hB : MeasurableSet {ω' : ℕ → ℝ | ω' 0 ∈ S} := (measurable_pi_apply 0) hSm
    have h0 : driverLaw {ω' : ℕ → ℝ | ω' 0 ∈ S} = stepLaw S :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) 0).measure_preimage hSm.nullMeasurableSet
    rw [hset, driverLaw_inter_preimage_shiftDrivers n _ hF _ hB, ih fun j hj => hadj j (by omega), h0, hS',
      stepLaw_idx hd k0, pow_succ]

/-- Step 3 (lines 1865-1867): when the heights along the path lie in `[1, R)`, on the event that the walk follows the
path, it reaches `R` before `0` iff the walk after time `n`, from `x_n`, does. -/
theorem path_inter_reach (hd : 2 ≤ d) (γ : ℕ → (Fin d → ℤ)) (n R : ℕ) (h1 : ∀ j ≤ n, 1 ≤ γ j ⟨d - 1, by omega⟩)
    (hR : ∀ j ≤ n, γ j ⟨d - 1, by omega⟩ < R) :
    {ω : ℕ → ℝ | (∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j) ∧ ∃ m, (zd d).walkPath (γ 0) ω m ⟨d - 1, by omega⟩ = R ∧
        ∀ i < m, (zd d).walkPath (γ 0) ω i ⟨d - 1, by omega⟩ ≠ 0} =
      {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} ∩
        shiftDrivers n ⁻¹' {ω' | ∃ m, (zd d).walkPath (γ n) ω' m ⟨d - 1, by omega⟩ = R ∧
          ∀ i < m, (zd d).walkPath (γ n) ω' i ⟨d - 1, by omega⟩ ≠ 0} := by
  ext ω
  simp only [mem_inter_iff, mem_setOf_eq, mem_preimage]
  constructor
  · rintro ⟨hF, m, hmR, hm0⟩
    have hshift : ∀ i, (zd d).walkPath (γ n) (shiftDrivers n ω) i = (zd d).walkPath (γ 0) ω (n + i) := fun i => by
      rw [Digraph.walkPath_add, hF n le_rfl]
    have hnm : n ≤ m := by
      by_contra h
      have := hR m (by omega)
      rw [← hF m (by omega), hmR] at this
      exact lt_irrefl _ this
    refine ⟨hF, m - n, by rw [hshift, show n + (m - n) = m by omega]; exact hmR, fun i hi => ?_⟩
    rw [hshift]
    exact hm0 _ (by omega)
  · rintro ⟨hF, m, hmR, hm0⟩
    have hshift : ∀ i, (zd d).walkPath (γ n) (shiftDrivers n ω) i = (zd d).walkPath (γ 0) ω (n + i) := fun i => by
      rw [Digraph.walkPath_add, hF n le_rfl]
    refine ⟨hF, n + m, by rw [← hshift]; exact hmR, fun i hi => ?_⟩
    rcases lt_or_ge i n with h | h
    · rw [hF i h.le]
      have := h1 i h.le
      omega
    · rw [show i = n + (i - n) by omega, ← hshift]
      exact hm0 _ (by omega)

end Step3

/-! ### Step 4: the telescoping product -/

section Step4

variable {d : ℕ}

/-- Step 4 (`eq:h-telescoping`, line 1868): `∏_{j<n} h(x_{j+1})/(2d h(x_j)) = (2d)^{-n} h(x_n)/h(x_0)`. -/
theorem prod_ph_eq (hd : 2 ≤ d) (γ : ℕ → (Fin d → ℤ)) (n : ℕ) (h1 : ∀ j ≤ n, 1 ≤ γ j ⟨d - 1, by omega⟩) :
    ∏ j ∈ Finset.range n, ((γ (j + 1) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((γ j ⟨d - 1, by omega⟩ : ℤ) : ℝ)) =
      ((2 * d : ℝ) ^ n)⁻¹ * (((γ n ⟨d - 1, by omega⟩ : ℤ) : ℝ) / ((γ 0 ⟨d - 1, by omega⟩ : ℤ) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  induction n with
  | zero =>
    have : ((γ 0 ⟨d - 1, by omega⟩ : ℤ) : ℝ) ≠ 0 := by
      have := h1 0 le_rfl
      exact_mod_cast (show γ 0 ⟨d - 1, by omega⟩ ≠ 0 by omega)
    rw [Finset.prod_range_zero, pow_zero, inv_one, one_mul, div_self this]
  | succ n ih =>
    have hn : ((γ n ⟨d - 1, by omega⟩ : ℤ) : ℝ) ≠ 0 := by
      have := h1 n (by omega)
      exact_mod_cast (show γ n ⟨d - 1, by omega⟩ ≠ 0 by omega)
    rw [Finset.prod_range_succ, ih fun j hj => h1 j (by omega)]
    field_simp
    ring

end Step4

/-! ### The exercise -/

variable {d : ℕ}

/-- The conditioned probability of following the path (lines 1865-1868), for all `R` above the heights of the path. -/
theorem halfspace_conditioning (hd : 2 ≤ d) (n : ℕ) (γ : ℕ → (Fin d → ℤ)) (h1 : ∀ j ≤ n, 1 ≤ γ j ⟨d - 1, by omega⟩)
    (hadj : ∀ j < n, (zd d).Adj (γ j) (γ (j + 1))) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
      (driverLaw {ω | (∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j) ∧
          ∃ m, (zd d).walkPath (γ 0) ω m ⟨d - 1, by omega⟩ = R ∧
            ∀ i < m, (zd d).walkPath (γ 0) ω i ⟨d - 1, by omega⟩ ≠ 0}).toReal /
        (driverLaw {ω | ∃ m, (zd d).walkPath (γ 0) ω m ⟨d - 1, by omega⟩ = R ∧
          ∀ i < m, (zd d).walkPath (γ 0) ω i ⟨d - 1, by omega⟩ ≠ 0}).toReal =
      ∏ j ∈ Finset.range n, ((γ (j + 1) ⟨d - 1, by omega⟩ : ℤ) : ℝ) / (2 * d * ((γ j ⟨d - 1, by omega⟩ : ℤ) : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨(Finset.range (n + 1)).sup (fun j => (γ j ⟨d - 1, by omega⟩).toNat) + 1, fun R hR => ?_⟩
  have hlt : ∀ j ≤ n, γ j ⟨d - 1, by omega⟩ < R := by
    intro j hj
    have h2 : (γ j ⟨d - 1, by omega⟩).toNat ≤ (Finset.range (n + 1)).sup (fun j => (γ j ⟨d - 1, by omega⟩).toNat) :=
      Finset.le_sup (f := fun j => (γ j ⟨d - 1, by omega⟩).toNat) (Finset.mem_range.2 (by omega))
    have h3 := Int.self_le_toNat (γ j ⟨d - 1, by omega⟩)
    omega
  have hR0 : (0 : ℝ) < R := by
    have := hlt 0 (by omega)
    have := h1 0 (by omega)
    exact_mod_cast (show 0 < R by omega)
  have hEn : MeasurableSet {ω' : ℕ → ℝ | ∃ m, (zd d).walkPath (γ n) ω' m ⟨d - 1, by omega⟩ = R ∧
      ∀ i < m, (zd d).walkPath (γ n) ω' i ⟨d - 1, by omega⟩ ≠ 0} :=
    measurableSet_reach (γ n) (fun z => z ⟨d - 1, by omega⟩ = R) (fun z => z ⟨d - 1, by omega⟩ ≠ 0)
  have hF : MeasurableSet[driverSigma n] {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} := by
    have : {ω : ℕ → ℝ | ∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j} =
        ⋂ j, ⋂ (_ : j ≤ n), {ω : ℕ → ℝ | (zd d).walkPath (γ 0) ω j = γ j} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      ((Digraph.measurable_walkPath_driverSigma (zd d) (γ 0) j).mono (Digraph.schr_driverSigma_mono hj) le_rfl)
        (measurableSet_singleton (γ j))
  rw [path_inter_reach hd γ n R h1 hlt, driverLaw_inter_preimage_shiftDrivers n _ hF _ hEn,
    ENNReal.toReal_mul, driverLaw_path (by omega) γ n hadj,
    reach_prob hd (γ n) R (h1 n le_rfl) (hlt n le_rfl).le, reach_prob hd (γ 0) R (h1 0 (by omega)) (hlt 0 (by omega)).le,
    prod_ph_eq hd γ n h1]
  have hx0 : ((γ 0 ⟨d - 1, by omega⟩ : ℤ) : ℝ) ≠ 0 := by
    have := h1 0 (by omega)
    exact_mod_cast (show γ 0 ⟨d - 1, by omega⟩ ≠ 0 by omega)
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
    inv_pow]
  field_simp

end LaplacianGrowth.TimeChange
