import LaplacianGrowth.Potential.ExercisesExitTailsUpper
import LaplacianGrowth.Potential.KilledGreen

/-!
# The line `ℤ × {0} ⊂ ℤ²` with boundary values `4^{|k|}` (`chapter-discrete-potential-theory.tex`, pin `65beea4`)

Library lemmas for part (b) of Exercise `x.infiniteexit` (line 2685), following its solution (`chapter-solutions.tex`,
lines 1846-1859):

* Lines 1847-1851, "Take `A = ℤ × {0} ⊂ ℤ²` with the boundary values `h₀(k, 1) = h₀(k, -1) = 4^{|k|}`": `lineA`,
  `lineH` (`h₀` is written on all of `ℤ²` as `4^{|y_1|}`; only its values on `∂A` enter).
* Lines 1852-1853, "At each step a walk in `A` exits with probability `1/2`, so `τ_{∂A}` is geometric with mean two":
  `prob_line_gt_one` (one step: the two vertical steps leave `A`, the two horizontal ones stay, `P_y{τ > 1} = 1/2`),
  `prob_line_gt` (`P_x{τ > k} = 2^{-k}`, the Markov property at each step, `prob_gt_add_eq`), `line_ae_ne_top`,
  `line_expHitTime_eq` (`E_x τ = ∑_k P_x{τ > k} = 2`, `KilledGreen.lintegral_enat_eq`).
* Lines 1853-1856, "for the walk started at the origin, the event that it first takes `k` steps to the right and then
  one step upward has probability `4^{-(k+1)}`, so it contributes `1/4` to `E_0 h₀(X_{τ_{∂A}})` for every `k ≥ 0`":
  `rightUp`, `driverLaw_rightUp`, `walkPath_rightUp`, `lintegral_rightUp`.
* Line 1857, "Hence this expectation is infinite": `line_lintegral_eq_top` (the events are disjoint).
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace LaplacianGrowth.ExercisesExit

open BallExit

/-- Solution of `x.infiniteexit`, line 1847: the line `A = ℤ × {0} ⊂ ℤ²` (the second coordinate is `y 1`). -/
def lineA : Set (Fin 2 → ℤ) := {y | y 1 = 0}

/-- Solution of `x.infiniteexit`, lines 1847-1851: the boundary values `h₀(k, ±1) = 4^{|k|}`, written on `ℤ²` as
`4^{|y_0|}`. -/
noncomputable def lineH (y : Fin 2 → ℤ) : ℝ := (4 : ℝ) ^ (y 0).natAbs

theorem lineA_infinite : lineA.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => ![(k : ℤ), 0]) (fun a b h => ?_) (fun k => ?_)
  · have := congr_fun h 0
    simpa using this
  · simp [lineA]

/-- The four steps in `ℤ²`. -/
theorem head_two (y : Fin 2 → ℤ) (k : Fin (2 * 2)) :
    (zd 2).head y k = if k = 0 then y + Pi.single 0 1 else if k = 1 then y + Pi.single 1 1 else
      if k = 2 then y - Pi.single 0 1 else y - Pi.single 1 1 := by
  fin_cases k <;> simp [zd]

/-- A vertical step from the line leaves it, onto `∂A`. -/
theorem mem_bdry_of_vert {y : Fin 2 → ℤ} (hy : y ∈ lineA) (k : Fin (2 * 2)) (hk : k = 1 ∨ k = 3) :
    (zd 2).head y k ∈ (zd 2).outerBoundary lineA := by
  refine ⟨?_, y, hy, k, rfl⟩
  have hy' : y 1 = 0 := hy
  rcases hk with rfl | rfl <;> simp [head_two, lineA, hy']

/-- A horizontal step from the line stays on it, so it is not on `∂A`. -/
theorem not_mem_bdry_of_horiz {y : Fin 2 → ℤ} (hy : y ∈ lineA) (k : Fin (2 * 2)) (hk : k = 0 ∨ k = 2) :
    (zd 2).head y k ∉ (zd 2).outerBoundary lineA := by
  have hy' : y 1 = 0 := hy
  intro h
  apply h.1
  rcases hk with rfl | rfl <;> simp [head_two, lineA, hy']

/-- Solution of `x.infiniteexit`, line 1852, "At each step a walk in `A` exits with probability `1/2`": from `y ∈ A`, the
walk stays off `∂A` for one step exactly through the two horizontal steps, `P_y{τ > 1} = 1/2`. -/
theorem prob_line_gt_one {y : Fin 2 → ℤ} (hy : y ∈ lineA) :
    driverLaw {ω | ((1 : ℕ) : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath y ω)} = 2⁻¹ := by
  have hset : {ω | ((1 : ℕ) : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath y ω)} =
      {ω : ℕ → ℝ | idx one_le_two (ω 0) = 0} ∪ {ω | idx one_le_two (ω 0) = 2} := by
    ext ω
    rw [Set.mem_setOf_eq, RotorAggregate.lt_hitTime_iff]
    have h1 : (zd 2).walkPath y ω 1 = (zd 2).head y (idx one_le_two (ω 0)) := walkPath_succ_zd one_le_two y ω 0
    have h0 : (zd 2).walkPath y ω 0 = y := rfl
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · intro hω
      have hω1 := hω 1 le_rfl
      rw [h1] at hω1
      generalize idx one_le_two (ω 0) = k at hω1 ⊢
      fin_cases k
      · exact Or.inl rfl
      · exact absurd (mem_bdry_of_vert hy _ (Or.inl rfl)) hω1
      · exact Or.inr rfl
      · exact absurd (mem_bdry_of_vert hy _ (Or.inr rfl)) hω1
    · intro hk j hj
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
      · rw [h0]
        exact fun h => h.1 hy
      · rw [h1]
        exact not_mem_bdry_of_horiz hy _ hk
  have hstep : ∀ k : Fin (2 * 2), driverLaw {ω : ℕ → ℝ | idx one_le_two (ω 0) = k} = 4⁻¹ := by
    intro k
    have := (measurePreserving_eval_infinitePi (fun _ : ℕ => stepLaw) 0).measure_preimage
      (measurableSet_idx one_le_two k).nullMeasurableSet
    unfold driverLaw
    rw [show {ω : ℕ → ℝ | idx one_le_two (ω 0) = k} = (fun ω : ℕ → ℝ => ω 0) ⁻¹' {u | idx one_le_two u = k} from rfl, this,
      stepLaw_idx one_le_two k]
    norm_num
  have hm : MeasurableSet {ω : ℕ → ℝ | idx one_le_two (ω 0) = 2} :=
    show MeasurableSet ((fun ω : ℕ → ℝ => ω 0) ⁻¹' {u | idx one_le_two u = 2}) from
      (measurableSet_idx one_le_two 2).preimage (measurable_pi_apply 0)
  have hdisj : Disjoint {ω : ℕ → ℝ | idx one_le_two (ω 0) = 0} {ω | idx one_le_two (ω 0) = 2} :=
    Set.disjoint_left.2 fun ω h0 h2 => by
      simp only [Set.mem_setOf_eq] at h0 h2
      rw [h0] at h2
      exact absurd h2 (by decide)
  rw [hset, measure_union hdisj hm, hstep, hstep, ← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
    ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

/-- Solution of `x.infiniteexit`, line 1853, "so `τ_{∂A}` is geometric": `P_x{τ > k} = 2^{-k}` for `x ∈ A` (the Markov
property at each step, `prob_gt_add_eq` with `b = 1`: on `{τ > k}` the walk is in `A` at time `k`, and from there it
stays one more step with probability `1/2`). -/
theorem prob_line_gt {x : Fin 2 → ℤ} (hx : x ∈ lineA) (k : ℕ) :
    driverLaw {ω | (k : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath x ω)} = 2⁻¹ ^ k := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction k with
  | zero =>
    have : {ω | ((0 : ℕ) : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath x ω)} = Set.univ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, RotorAggregate.lt_hitTime_iff]
      intro j hj
      rw [Nat.le_zero.1 hj]
      exact fun h => h.1 hx
    rw [this, measure_univ, pow_zero]
  | succ k ih =>
    have hS : MeasurableSet {ω | (k : ℕ∞) < Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath x ω)} :=
      ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd 2) x))
        (Set.to_countable {t : ℕ∞ | (k : ℕ∞) < t}).measurableSet
    rw [prob_gt_add_eq, setLIntegral_congr_fun hS (g := fun _ => (2⁻¹ : ℝ≥0∞)) ?_, setLIntegral_const, ih,
      pow_succ, mul_comm]
    intro ω hω
    have hω' := (RotorAggregate.lt_hitTime_iff _ _ _).1 hω
    have hmem := walk_mem_or_bdry one_le_two lineA x hx ω k fun j hj => hω' j hj.le
    exact prob_line_gt_one (hmem.resolve_right (hω' k le_rfl))

/-- FILL: the exit time is almost surely finite from every `x ∈ A`. -/
theorem line_ae_ne_top {x : Fin 2 → ℤ} (hx : x ∈ lineA) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath x ω) ≠ ⊤ := by
  rw [ae_iff]
  simp only [ne_eq, not_not]
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹)
    (ENNReal.inv_lt_one.2 (by norm_num))) fun k => ?_) bot_le
  refine (measure_mono fun ω hω => ?_).trans (prob_line_gt hx k).le
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [hω]
  exact ENat.coe_lt_top k

/-- Solution of `x.infiniteexit`, line 1853, "with mean two": `E_x τ_{∂A} = ∑_k P_x{τ > k} = ∑_k 2^{-k} = 2`. -/
theorem line_expHitTime_eq {x : Fin 2 → ℤ} (hx : x ∈ lineA) :
    (zd 2).expHitTime ((zd 2).outerBoundary lineA) x = ENNReal.ofReal 2 := by
  unfold Digraph.expHitTime
  rw [KilledGreen.lintegral_enat_eq (fun ω => Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath x ω))
    ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd 2) x))]
  simp only [prob_line_gt hx]
  rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  simp

/-! ### The expectation of `h₀(X_τ)` from the origin -/

/-- The instruction sets of the event "first `k` steps to the right, then one step upward". -/
def rightUpSets (k : ℕ) (j : ℕ) : Set ℝ := if j < k then {u | idx one_le_two u = 0} else {u | idx one_le_two u = 1}

/-- Solution of `x.infiniteexit`, lines 1853-1855: "the event that it first takes `k` steps to the right and then one
step upward". -/
def rightUp (k : ℕ) : Set (ℕ → ℝ) := Set.pi (Finset.range (k + 1) : Set ℕ) (rightUpSets k)

theorem measurableSet_rightUp (k : ℕ) : MeasurableSet (rightUp k) :=
  MeasurableSet.pi (Finset.range (k + 1)).countable_toSet fun j _ => by
    unfold rightUpSets
    split_ifs
    · exact measurableSet_idx one_le_two 0
    · exact measurableSet_idx one_le_two 1

/-- Solution of `x.infiniteexit`, lines 1855-1856: this event "has probability `4^{-(k+1)}`". -/
theorem driverLaw_rightUp (k : ℕ) : driverLaw (rightUp k) = 4⁻¹ ^ (k + 1) := by
  have hm : ∀ j ∈ Finset.range (k + 1), MeasurableSet (rightUpSets k j) := fun j _ => by
    unfold rightUpSets
    split_ifs
    · exact measurableSet_idx one_le_two 0
    · exact measurableSet_idx one_le_two 1
  unfold driverLaw rightUp
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => stepLaw) hm]
  have h : ∀ j ∈ Finset.range (k + 1), stepLaw (rightUpSets k j) = 4⁻¹ := fun j _ => by
    unfold rightUpSets
    split_ifs
    · rw [stepLaw_idx one_le_two 0]; norm_num
    · rw [stepLaw_idx one_le_two 1]; norm_num
  rw [Finset.prod_congr rfl h, Finset.prod_const, Finset.card_range]

/-- On the event, the walk from the origin is at `(j, 0)` for `j ≤ k` and at `(k, 1)` at time `k + 1`. -/
theorem walkPath_rightUp {k : ℕ} {ω : ℕ → ℝ} (hω : ω ∈ rightUp k) :
    (∀ j ≤ k, (zd 2).walkPath 0 ω j = ![(j : ℤ), 0]) ∧ (zd 2).walkPath 0 ω (k + 1) = ![(k : ℤ), 1] := by
  have hω' : ∀ j ∈ Finset.range (k + 1), ω j ∈ rightUpSets k j := hω
  have hj : ∀ j ≤ k, (zd 2).walkPath 0 ω j = ![(j : ℤ), 0] := by
    intro j
    induction j with
    | zero => intro _; ext i; fin_cases i <;> rfl
    | succ j ih =>
      intro hjk
      have h1 := hω' j (Finset.mem_range.2 (by omega))
      simp only [rightUpSets, if_pos (show j < k by omega), Set.mem_setOf_eq] at h1
      rw [walkPath_succ_zd one_le_two, h1, ih (by omega), head_two]
      ext i; fin_cases i <;> simp
  refine ⟨hj, ?_⟩
  have h1 := hω' k (Finset.mem_range.2 (by omega))
  simp only [rightUpSets, lt_irrefl, if_false, Set.mem_setOf_eq] at h1
  rw [walkPath_succ_zd one_le_two, h1, hj k le_rfl, head_two]
  ext i; fin_cases i <;> simp

/-- On the event, `τ_{∂A} = k + 1` and `h₀(X_τ) = 4^k`. -/
theorem exit_rightUp {k : ℕ} {ω : ℕ → ℝ} (hω : ω ∈ rightUp k) :
    lineH ((zd 2).walkPath 0 ω (Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω)).toNat) =
      (4 : ℝ) ^ k := by
  obtain ⟨hj, hk⟩ := walkPath_rightUp hω
  have hmem : (zd 2).walkPath 0 ω (k + 1) ∈ (zd 2).outerBoundary lineA := by
    refine ⟨by rw [hk]; simp [lineA], ![(k : ℤ), 0], by simp [lineA], (1 : Fin (2 * 2)), ?_⟩
    rw [hk, head_two]
    ext i; fin_cases i <;> simp
  have hτ : Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω) = ((k + 1 : ℕ) : ℕ∞) := by
    refine le_antisymm (Digraph.hitT_le_of_mem _ _ _ hmem) (Digraph.hitT_ge_of_forall _ _ _ fun j hjm => ?_)
    by_contra hlt
    have hjA := hj j (by omega)
    rw [hjA] at hjm
    exact hjm.1 (by simp [lineA])
  rw [hτ, ENat.toNat_coe, hk]
  simp [lineH]

/-- Solution of `x.infiniteexit`, line 1856: the event "contributes `1/4` to `E_0 h₀(X_{τ_{∂A}})`". -/
theorem lintegral_rightUp (k : ℕ) :
    ∫⁻ ω in rightUp k, ENNReal.ofReal (lineH ((zd 2).walkPath 0 ω
      (Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω)).toNat)) ∂driverLaw = 4⁻¹ := by
  rw [setLIntegral_congr_fun (measurableSet_rightUp k) (fun ω hω => by rw [exit_rightUp hω]),
    setLIntegral_const, driverLaw_rightUp, ENNReal.ofReal_pow (by norm_num), pow_succ, ← mul_assoc, ← mul_pow,
    show ENNReal.ofReal 4 = 4 by norm_num, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]

/-- Solution of `x.infiniteexit`, line 1857: "Hence this expectation is infinite" (the events are disjoint). -/
theorem line_lintegral_eq_top :
    ∫⁻ ω, ENNReal.ofReal (lineH ((zd 2).walkPath 0 ω
      (Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω)).toNat)) ∂driverLaw = ⊤ := by
  have hdisj : Pairwise (Function.onFun Disjoint rightUp) := by
    intro k l hkl
    refine Set.disjoint_left.2 fun ω hk hl => ?_
    have hk' : ∀ j ∈ Finset.range (k + 1), ω j ∈ rightUpSets k j := hk
    have hl' : ∀ j ∈ Finset.range (l + 1), ω j ∈ rightUpSets l j := hl
    rcases lt_or_gt_of_ne hkl with h | h
    · have h1 := hk' k (Finset.mem_range.2 (by omega))
      have h2 := hl' k (Finset.mem_range.2 (by omega))
      simp only [rightUpSets, lt_irrefl, if_false, if_pos h, Set.mem_setOf_eq] at h1 h2
      exact absurd (h2.symm.trans h1) (by decide)
    · have h1 := hl' l (Finset.mem_range.2 (by omega))
      have h2 := hk' l (Finset.mem_range.2 (by omega))
      simp only [rightUpSets, lt_irrefl, if_false, if_pos h, Set.mem_setOf_eq] at h1 h2
      exact absurd (h2.symm.trans h1) (by decide)
  refine eq_top_iff.2 ?_
  calc (⊤ : ℝ≥0∞) = ∑' _k : ℕ, (4⁻¹ : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero (by simp)).symm
    _ = ∑' k : ℕ, ∫⁻ ω in rightUp k, ENNReal.ofReal (lineH ((zd 2).walkPath 0 ω
          (Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω)).toNat)) ∂driverLaw := by
        simp only [lintegral_rightUp]
    _ = ∫⁻ ω in ⋃ k, rightUp k, ENNReal.ofReal (lineH ((zd 2).walkPath 0 ω
          (Digraph.hitTime ((zd 2).outerBoundary lineA) ((zd 2).walkPath 0 ω)).toNat)) ∂driverLaw :=
        (lintegral_iUnion measurableSet_rightUp hdisj _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Part (b) of Exercise `x.infiniteexit`, assembled. -/
theorem infiniteexit_b : ∃ A : Set (Fin 2 → ℤ), A.Infinite ∧
    (∀ x ∈ A, ∀ᵐ ω ∂driverLaw, Digraph.hitTime ((zd 2).outerBoundary A) ((zd 2).walkPath x ω) ≠ ⊤) ∧
    ∃ h₀ : (Fin 2 → ℤ) → ℝ, (∀ y, 0 ≤ h₀ y) ∧ (¬ ∃ M : ℝ, ∀ y ∈ (zd 2).outerBoundary A, h₀ y ≤ M) ∧
      (∃ x ∈ A, ∫⁻ ω, ENNReal.ofReal (h₀ ((zd 2).walkPath x ω
        (Digraph.hitTime ((zd 2).outerBoundary A) ((zd 2).walkPath x ω)).toNat)) ∂driverLaw = ⊤) ∧
      ∃ C : ℝ, ∀ x ∈ A, (zd 2).expHitTime ((zd 2).outerBoundary A) x ≤ ENNReal.ofReal C := by
  refine ⟨lineA, lineA_infinite, fun x hx => line_ae_ne_top hx, lineH, fun y => by unfold lineH; positivity,
    ?_, ⟨0, by simp [lineA], line_lintegral_eq_top⟩, 2, fun x hx => (line_expHitTime_eq hx).le⟩
  rintro ⟨M, hM⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 4)
  have hmem : ![(k : ℤ), 1] ∈ (zd 2).outerBoundary lineA := by
    refine ⟨by simp [lineA], ![(k : ℤ), 0], by simp [lineA], (1 : Fin (2 * 2)), ?_⟩
    rw [head_two]
    ext i; fin_cases i <;> simp
  have := hM _ hmem
  simp [lineH] at this
  linarith

end LaplacianGrowth.ExercisesExit
