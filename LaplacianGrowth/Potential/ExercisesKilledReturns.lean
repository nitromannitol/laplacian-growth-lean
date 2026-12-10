import LaplacianGrowth.Potential.ExercisesKilledSplit

/-!
# The returns to the starting point before the exit of a finite set (exercise `x.returns-exit`), I

`chapter-solutions.tex` (pin `65beea4`), solution of `x.returns-exit`, lines 2001-2009. Let `A ⊂ ℤ^d`, `x ∈ A`,
`τ = τ_{A^c}`, and let `T⁺` be the first return time to `x` (`retTime`).

* Lines 2002-2004: `ϱ` is the probability that the walk returns to `x` before `τ` (the event `T⁺ < τ`), and `p_w` the
  probability that it leaves `A` at `w` before returning (the event: no return before `τ`, and `X_τ = w`).
* Lines 2004-2006, "By the strong Markov property at the returns to `x`, the probability of `k` visits and exit at `w`
  is `ϱ^{k-1} p_w`": `prob_visitsExit`, by induction on `k` from the strong Markov property at the first return
  (`prob_shift_return`, from `Digraph.driverLaw_strongMarkov`) and the path identities `visits_return`, `exit_shift`.

The number of visits is `ExercisesKilledSplit.visits A x`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesKilledReturns

open BallExit KilledGreen ExitDistribution KilledGreenFacts ExercisesKilledSplit

variable {d : ℕ}

/-! ### The first return time -/

/-- The first return time to `x`: `T⁺ = inf {n ≥ 1 : p_n = x}`, as one plus the hitting time of `x` by the path after
its first step. -/
noncomputable def retTime (x : Fin d → ℤ) (p : ℕ → Fin d → ℤ) : ℕ∞ :=
  Digraph.hitTime ({x} : Set (Fin d → ℤ)) (fun n => p (n + 1)) + 1

theorem add_one_eq_coe_succ_iff (t : ℕ∞) (j : ℕ) : t + 1 = ((j + 1 : ℕ) : ℕ∞) ↔ t = (j : ℕ∞) := by
  constructor
  · intro h
    by_cases ht : t = ⊤
    · rw [ht, top_add] at h
      exact absurd h.symm (ENat.coe_ne_top _)
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 ht
      rw [← hm] at h ⊢
      have h' : ((m + 1 : ℕ) : ℕ∞) = ((j + 1 : ℕ) : ℕ∞) := by
        rw [← h]
        push_cast
        rfl
      have h'' : m + 1 = j + 1 := by exact_mod_cast h'
      have h3 : m = j := by omega
      rw [h3]
  · intro h
    rw [h]
    push_cast
    rfl

/-- `T⁺ = k` exactly when `k = j + 1`, the path is at `x` at time `j + 1` and not at the times `1, …, j`. -/
theorem retTime_eq_iff (x : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (k : ℕ) :
    retTime x p = (k : ℕ∞) ↔ ∃ j : ℕ, k = j + 1 ∧ p (j + 1) = x ∧ ∀ i < j, p (i + 1) ≠ x := by
  cases k with
  | zero =>
    constructor
    · intro h
      exfalso
      unfold retTime at h
      simp at h
    · rintro ⟨j, hj, -⟩
      omega
  | succ j =>
    unfold retTime
    rw [add_one_eq_coe_succ_iff, Digraph.hitT_eq_nat_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨j, rfl, Set.mem_singleton_iff.1 h1, fun i hi => h2 i hi⟩
    · rintro ⟨j', hj, h1, h2⟩
      have hjj : j' = j := by omega
      subst hjj
      exact ⟨Set.mem_singleton_iff.2 h1, fun i hi => h2 i hi⟩

theorem retTime_le (x : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (b : ℕ) (h : p (b + 1) = x) :
    retTime x p ≤ ((b + 1 : ℕ) : ℕ∞) := by
  have h1 : Digraph.hitTime ({x} : Set (Fin d → ℤ)) (fun n => p (n + 1)) ≤ (b : ℕ∞) :=
    Digraph.hitT_le_of_mem _ _ b (Set.mem_singleton_iff.2 h)
  exact (add_le_add h1 le_rfl).trans (le_of_eq (Nat.cast_succ b).symm)

/-- The first return time is a stopping time. -/
theorem isPathStoppingTimeENat_retTime (x : Fin d → ℤ) : IsPathStoppingTimeENat (retTime x) := by
  intro p p' k hk h
  rw [retTime_eq_iff] at hk ⊢
  obtain ⟨j, rfl, h1, h2⟩ := hk
  refine ⟨j, rfl, ?_, fun i hi => ?_⟩
  · rw [← h (j + 1) le_rfl]
    exact h1
  · rw [← h (i + 1) (by omega)]
    exact h2 i hi

/-- At a finite return time the path is at `x`. -/
theorem apply_retTime (x : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (h : retTime x p ≠ ⊤) :
    p (retTime x p).toNat = x := by
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 h
  obtain ⟨j, rfl, hj, -⟩ := (retTime_eq_iff x p k).1 hk.symm
  rw [← hk, ENat.toNat_coe]
  exact hj

/-! ### The path after a time `k < τ_S` with `p_k = p_0` -/

/-- The point at the hitting time of `S` is the same for the path and for the path after a time `k < τ_S` at which
it is back at its starting point. -/
theorem exit_shift {V : Type*} (S : Set V) (p : ℕ → V) (k : ℕ) (hk : (k : ℕ∞) < Digraph.hitTime S p)
    (h0 : p k = p 0) :
    (fun n => p (k + n)) (Digraph.hitTime S (fun n => p (k + n))).toNat = p (Digraph.hitTime S p).toNat := by
  by_cases htop : Digraph.hitTime S p = ⊤
  · have hq : Digraph.hitTime S (fun n => p (k + n)) = ⊤ := by
      by_contra hne
      obtain ⟨i, hi, -⟩ := Digraph.hitT_attain _ _ hne
      have hle : Digraph.hitTime S p ≤ ((k + i : ℕ) : ℕ∞) := Digraph.hitT_le_of_mem S p (k + i) hi
      rw [htop] at hle
      exact ENat.coe_ne_top _ (top_le_iff.1 hle)
    rw [hq, htop, ENat.toNat_top]
    show p (k + 0) = p 0
    rw [Nat.add_zero]
    exact h0
  · obtain ⟨m, hm, hmeq⟩ := Digraph.hitT_attain _ _ htop
    rw [hmeq] at hk
    have hkm : k < m := by exact_mod_cast hk
    have hmin := ((Digraph.hitT_eq_nat_iff S p m).1 hmeq).2
    have hq : Digraph.hitTime S (fun n => p (k + n)) = ((m - k : ℕ) : ℕ∞) := by
      rw [Digraph.hitT_eq_nat_iff]
      refine ⟨?_, fun i hi => hmin (k + i) (by omega)⟩
      show p (k + (m - k)) ∈ S
      rw [show k + (m - k) = m by omega]
      exact hm
    rw [hq, hmeq, ENat.toNat_coe, ENat.toNat_coe]
    show p (k + (m - k)) = p m
    rw [show k + (m - k) = m by omega]

/-! ### The visits to `x` and the first return -/

/-- Along a path started at `x ∈ A`: the number of visits to `x` before `τ_{A^c}` is `1` (the visit at time `0`) plus,
if the path returns to `x` before `τ_{A^c}`, the number of visits of the path after the first return. -/
theorem visits_return (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (p : ℕ → Fin d → ℤ) (h0 : p 0 = x) :
    visits A x p = 1 + (if retTime x p < Digraph.hitTime Aᶜ p then
      visits A x (fun n => p ((retTime x p).toNat + n)) else 0) := by
  have hf0 : (if p 0 = x ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) = 1 := by
    rw [if_pos]
    refine ⟨h0, (RotorAggregate.lt_hitTime_iff _ p 0).2 fun j hj hjA => ?_⟩
    have hj0 : j = 0 := by omega
    rw [hj0, h0] at hjA
    exact hjA hx
  by_cases h : retTime x p < Digraph.hitTime Aᶜ p
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
    obtain ⟨j, hkj, hj1, hj2⟩ := (retTime_eq_iff x p k).1 hk.symm
    rw [← hk] at h ⊢
    rw [ENat.toNat_coe]
    subst hkj
    have e : visits A x p = ∑' m : ℕ, (if p m = x ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) := rfl
    have e' : visits A x (fun n => p (j + 1 + n)) =
        ∑' n : ℕ, (if p (j + 1 + n) = x ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ (fun n => p (j + 1 + n))
          then (1 : ℝ≥0∞) else 0) := rfl
    rw [e, e']
    have hsplit : (∑ i ∈ Finset.range (j + 1),
          (if p i = x ∧ (i : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0)) +
        ∑' n : ℕ, (if p (n + (j + 1)) = x ∧ ((n + (j + 1) : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p
          then (1 : ℝ≥0∞) else 0) =
        ∑' m : ℕ, (if p m = x ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) :=
      Summable.sum_add_tsum_nat_add' (f := fun m : ℕ =>
        if p m = x ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) ENNReal.summable
    rw [← hsplit]
    have hs : ∑ i ∈ Finset.range (j + 1),
        (if p i = x ∧ (i : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · exact hf0
      · intro m hm hm0
        rw [if_neg]
        rintro ⟨h1, -⟩
        have hm' := Finset.mem_range.1 hm
        obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
        exact hj2 i (by omega) h1
      · intro h'
        exact absurd (Finset.mem_range.2 (Nat.succ_pos j)) h'
    rw [hs]
    congr 1
    refine tsum_congr fun n => ?_
    refine if_congr ?_ rfl rfl
    rw [lt_hitTime_shift Aᶜ p (j + 1) n h, Nat.add_comm n (j + 1)]
  · rw [if_neg h, add_zero]
    have hsplit : (∑ i ∈ Finset.range 1,
          (if p i = x ∧ (i : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0)) +
        ∑' b : ℕ, (if p (b + 1) = x ∧ ((b + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p
          then (1 : ℝ≥0∞) else 0) =
        ∑' m : ℕ, (if p m = x ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) :=
      Summable.sum_add_tsum_nat_add' (f := fun m : ℕ =>
        if p m = x ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) ENNReal.summable
    rw [Finset.sum_range_one] at hsplit
    have e : visits A x p =
        (if p 0 = x ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) +
          ∑' b : ℕ, (if p (b + 1) = x ∧ ((b + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) :=
      hsplit.symm
    have hz : ∑' b : ℕ, (if p (b + 1) = x ∧ ((b + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p
        then (1 : ℝ≥0∞) else 0) = 0 := by
      refine ENNReal.tsum_eq_zero.2 fun b => ?_
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact h (lt_of_le_of_lt (retTime_le x p b h1) h2)
    rw [e, hf0, hz, add_zero]

/-! ### The strong Markov property at the first return (solution line 2004) -/

/-- The paths that return to `x` before leaving `A`: `T⁺ < τ_{A^c}`. -/
def retBefore (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
  {p | retTime x p < Digraph.hitTime Aᶜ p}

theorem retBefore_decided (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (p p' : ℕ → Fin d → ℤ) (k : ℕ)
    (hk : retTime x p = k) (hpp : ∀ j ≤ k, p j = p' j) (hp : p ∈ retBefore A x) : p' ∈ retBefore A x := by
  have hk' : retTime x p' = k := isPathStoppingTimeENat_retTime x p p' k hk hpp
  have hp1 : retTime x p < Digraph.hitTime Aᶜ p := hp
  rw [hk] at hp1
  show retTime x p' < Digraph.hitTime Aᶜ p'
  rw [hk']
  rw [RotorAggregate.lt_hitTime_iff] at hp1 ⊢
  intro j hj
  rw [← hpp j hj]
  exact hp1 j hj

theorem retBefore_event (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    {ω : ℕ → ℝ | (zd d).walkPath x ω ∈ retBefore A x ∧ retTime x ((zd d).walkPath x ω) < ⊤} =
      {ω | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
  ext ω
  constructor
  · intro h
    exact h.1
  · intro h
    have h' : retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := h
    exact ⟨h', lt_of_lt_of_le h' le_top⟩

theorem measurableSet_ret_lt (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
  rw [← retBefore_event A x]
  exact (zd d).walkSM_measurableSet_stopFinite x (isPathStoppingTimeENat_retTime x) (retBefore A x)
    (retBefore_decided A x)

/-- The strong Markov property at the first return to `x`, on the event `T⁺ < τ_{A^c}`, for events of the path after
`T⁺`: `P_x{X_{T⁺ + ·} ∈ B, T⁺ < τ_{A^c}} = P_x{T⁺ < τ_{A^c}} P_x{X ∈ B}` (`Digraph.driverLaw_strongMarkov`, with
`X_{T⁺} = x`). -/
theorem prob_shift_return (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (B : Set (ℕ → Fin d → ℤ)) (hB : MeasurableSet B) :
    driverLaw {ω | (fun n => (zd d).walkPath x ω ((retTime x ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      driverLaw {ω | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} *
        driverLaw {ω' | (zd d).walkPath x ω' ∈ B} := by
  have hSm := measurableSet_ret_lt (d := d) A x
  have key := (zd d).driverLaw_strongMarkov x (isPathStoppingTimeENat_retTime x) (retBefore A x)
    (retBefore_decided A x) B hB
  have hS2 : {ω : ℕ → ℝ | (fun n => (zd d).walkPath x ω ((retTime x ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        (zd d).walkPath x ω ∈ retBefore A x ∧ retTime x ((zd d).walkPath x ω) < ⊤} =
      {ω | (fun n => (zd d).walkPath x ω ((retTime x ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    constructor
    · intro h
      exact ⟨h.1, h.2.1⟩
    · intro h
      have h' : retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := h.2
      exact ⟨h.1, h', lt_of_lt_of_le h' le_top⟩
  rw [hS2, retBefore_event A x] at key
  have h2 : ∀ ω ∈ {ω : ℕ → ℝ | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)},
      driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω
        (retTime x ((zd d).walkPath x ω)).toNat) ω' ∈ B} =
      driverLaw {ω' | (zd d).walkPath x ω' ∈ B} := by
    intro ω hω
    have hω' : retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := hω
    rw [apply_retTime x _ (ne_top_of_lt hω')]
  rw [key, setLIntegral_congr_fun hSm h2, setLIntegral_const, mul_comm]

/-! ### `k` visits and exit at `w` (solution lines 2004-2006) -/

theorem measurable_exit (A : Set (Fin d → ℤ)) :
    Measurable fun q : ℕ → Fin d → ℤ => q (Digraph.hitTime Aᶜ q).toNat := by
  have h2 : Measurable fun r : (ℕ → Fin d → ℤ) × ℕ∞ => r.1 r.2.toNat :=
    measurable_from_prod_countable_left fun t => by exact measurable_pi_apply t.toNat
  exact h2.comp (measurable_id.prodMk (Digraph.measurable_hitTime Aᶜ))

/-- The paths with `k` visits to `x` before `τ_{A^c}` and exit at `w`. -/
def visitsExit (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (k : ℕ) (w : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
  {q | visits A x q = (k : ℝ≥0∞) ∧ q (Digraph.hitTime Aᶜ q).toNat = w}

theorem measurableSet_visitsExit (A : Set (Fin d → ℤ)) (x : Fin d → ℤ) (k : ℕ) (w : Fin d → ℤ) :
    MeasurableSet (visitsExit A x k w) := by
  have h1 : MeasurableSet {q : ℕ → Fin d → ℤ | visits A x q = (k : ℝ≥0∞)} :=
    (measurable_visits A x) (measurableSet_singleton _)
  have h2 : MeasurableSet {q : ℕ → Fin d → ℤ | q (Digraph.hitTime Aᶜ q).toNat = w} :=
    (measurable_exit A) (measurableSet_singleton w)
  exact h1.inter h2

theorem one_add_one_add_ne (c : ℝ≥0∞) : (1 : ℝ≥0∞) + (1 + c) ≠ 1 := by
  intro h
  have e : (1 : ℝ≥0∞) + (1 + c) = 1 + 0 := by rw [add_zero]; exact h
  have h3 := (ENNReal.add_right_inj ENNReal.one_ne_top).1 e
  exact one_ne_zero (add_eq_zero.1 h3).1

/-- Along a path started at `x ∈ A`, for `k ≥ 1`: `k + 1` visits and exit at `w` exactly when the path returns to `x`
before `τ_{A^c}` and the path after the first return has `k` visits and exit at `w`. -/
theorem visitsExit_succ_iff (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (p : ℕ → Fin d → ℤ) (h0 : p 0 = x)
    (k : ℕ) (hk : 1 ≤ k) (w : Fin d → ℤ) :
    p ∈ visitsExit A x (k + 1) w ↔
      ((fun n => p ((retTime x p).toNat + n)) ∈ visitsExit A x k w ∧ retTime x p < Digraph.hitTime Aᶜ p) := by
  have hv := visits_return A hx p h0
  by_cases h : retTime x p < Digraph.hitTime Aᶜ p
  · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
    have hpm : p m = x := by
      have h1 := apply_retTime x p (ne_top_of_lt h)
      rw [← hm, ENat.toNat_coe] at h1
      exact h1
    rw [if_pos h] at hv
    rw [← hm] at hv h ⊢
    rw [ENat.toNat_coe] at hv ⊢
    have hex := exit_shift Aᶜ p m h (hpm.trans h0.symm)
    constructor
    · rintro ⟨hN, hw⟩
      refine ⟨⟨?_, hex.trans hw⟩, h⟩
      have e : (1 : ℝ≥0∞) + visits A x (fun n => p (m + n)) = 1 + (k : ℝ≥0∞) := by
        rw [← hv, hN]
        push_cast
        ring
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 e
    · rintro ⟨⟨hN, hw⟩, -⟩
      refine ⟨?_, hex.symm.trans hw⟩
      show visits A x p = ((k + 1 : ℕ) : ℝ≥0∞)
      rw [hv, hN]
      push_cast
      ring
  · rw [if_neg h, add_zero] at hv
    constructor
    · rintro ⟨hN, -⟩
      rw [hv] at hN
      have h1 : (1 : ℕ) = k + 1 := by exact_mod_cast hN
      omega
    · rintro ⟨-, h'⟩
      exact absurd h' h

/-- Along a path started at `x ∈ A`: one visit and exit at `w` exactly when the path does not return to `x` before
`τ_{A^c}` and exits at `w`. -/
theorem visitsExit_one_iff (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (p : ℕ → Fin d → ℤ) (h0 : p 0 = x)
    (w : Fin d → ℤ) :
    p ∈ visitsExit A x 1 w ↔
      (¬ retTime x p < Digraph.hitTime Aᶜ p ∧ p (Digraph.hitTime Aᶜ p).toNat = w) := by
  have hv := visits_return A hx p h0
  by_cases h : retTime x p < Digraph.hitTime Aᶜ p
  · have hpm : p (retTime x p).toNat = x := apply_retTime x p (ne_top_of_lt h)
    have hvq := visits_return A hx (fun n => p ((retTime x p).toNat + n)) hpm
    rw [if_pos h, hvq] at hv
    constructor
    · rintro ⟨hN, -⟩
      rw [hv, Nat.cast_one] at hN
      exact absurd hN (one_add_one_add_ne _)
    · rintro ⟨h', -⟩
      exact absurd h h'
  · rw [if_neg h, add_zero] at hv
    constructor
    · rintro ⟨-, hw⟩
      exact ⟨h, hw⟩
    · rintro ⟨-, hw⟩
      refine ⟨?_, hw⟩
      show visits A x p = ((1 : ℕ) : ℝ≥0∞)
      rw [hv, Nat.cast_one]

/-- The strong Markov property at the first return (solution lines 2004-2005): for `k ≥ 1`,
`P_x{k + 1 visits, exit at w} = ϱ P_x{k visits, exit at w}`, `ϱ = P_x{T⁺ < τ_{A^c}}`. -/
theorem prob_visitsExit_succ (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (k : ℕ) (hk : 1 ≤ k)
    (w : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} =
      driverLaw {ω | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} *
        driverLaw {ω | (zd d).walkPath x ω ∈ visitsExit A x k w} := by
  have hS : {ω : ℕ → ℝ | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} =
      {ω | (fun n => (zd d).walkPath x ω ((retTime x ((zd d).walkPath x ω)).toNat + n)) ∈ visitsExit A x k w ∧
        retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    exact visitsExit_succ_iff A hx ((zd d).walkPath x ω) rfl k hk w
  rw [hS, prob_shift_return A x _ (measurableSet_visitsExit A x k w)]

theorem prob_visitsExit_one (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (w : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath x ω ∈ visitsExit A x 1 w} =
      driverLaw {ω | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
  have hS : {ω : ℕ → ℝ | (zd d).walkPath x ω ∈ visitsExit A x 1 w} =
      {ω | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
        (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
    ext ω
    exact visitsExit_one_iff A hx ((zd d).walkPath x ω) rfl w
  rw [hS]

/-- Solution lines 2004-2006: "By the strong Markov property at the returns to `x`, the probability of `k` visits and
exit at `w` is `ϱ^{k-1} p_w`" (written for `k + 1` visits), with `ϱ = P_x{T⁺ < τ_{A^c}}` and
`p_w = P_x{no return before τ_{A^c}, X_τ = w}`. -/
theorem prob_visitsExit (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) (w : Fin d → ℤ) (k : ℕ) :
    driverLaw {ω | (zd d).walkPath x ω ∈ visitsExit A x (k + 1) w} =
      driverLaw {ω | retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} ^ k *
        driverLaw {ω | ¬ retTime x ((zd d).walkPath x ω) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) ∧
          (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = w} := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact prob_visitsExit_one A hx w
  | succ k ih =>
    rw [prob_visitsExit_succ A hx (k + 1) (by omega) w, ih, pow_succ]
    ring

end LaplacianGrowth.ExercisesKilledReturns
