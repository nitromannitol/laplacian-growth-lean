import LaplacianGrowth.Divisible.BoundedDegree

/-!
# Visit counts, the strong Markov property and the Chernoff bound (steps 1-2)

The first sections of `BoundedDegreeC`, moved unchanged; `LaplacianGrowth.Divisible.BoundedDegreeC` imports this module.
The book lines cited below are lines of `chapter-divisible-sandpile.tex` (book `65beea4`), proof of part (c) of
`t.divsand-bounded-degree`.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.BoundedDegreeC

open Digraph DiracPlusOne BoundedDegree

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-! ### Visit counts and the strong Markov property -/

/-- `ℓ_m(v)`: the number of visits to `v` before time `m`. -/
def cnt (v : V) (m : ℕ) (p : ℕ → V) : ℕ := ∑ k ∈ Finset.range m, if p k = v then 1 else 0

theorem cnt_add' (v : V) (m k : ℕ) (p : ℕ → V) :
    cnt v (m + k) p = cnt v m p + cnt v k (fun i => p (m + i)) := by
  unfold cnt
  rw [Finset.sum_range_add]

theorem cnt_mono (v : V) {m n : ℕ} (h : m ≤ n) (p : ℕ → V) : cnt v m p ≤ cnt v n p :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem cnt_succ (v : V) (m : ℕ) (p : ℕ → V) : cnt v (m + 1) p = cnt v m p + if p m = v then 1 else 0 :=
  Finset.sum_range_succ _ _

section Markov

variable [MeasurableSpace V] [MeasurableSingletonClass V]

omit [DecidableEq V] [MeasurableSingletonClass V] in
theorem measurable_walkPath_sigma (x : V) {k m : ℕ} (h : k ≤ m) :
    Measurable[driverSigma m] fun ω => G.walkPath x ω k :=
  (measurable_walkPath_driverSigma G x k).mono (Digraph.schr_driverSigma_mono h) le_rfl

theorem measurableSet_visit (x v : V) (s m : ℕ) :
    MeasurableSet[driverSigma m] {ω | cnt v (m + 1) (G.walkPath x ω) = s ∧ G.walkPath x ω m = v} := by
  letI : MeasurableSpace (ℕ → ℝ) := driverSigma m
  have hk : ∀ k ≤ m, Measurable fun ω : ℕ → ℝ => G.walkPath x ω k := fun k hk => measurable_walkPath_sigma G x hk
  have hc : Measurable fun ω : ℕ → ℝ => cnt v (m + 1) (G.walkPath x ω) := by
    unfold cnt
    refine Finset.measurable_sum _ fun k hk' => ?_
    have := Finset.mem_range.1 hk'
    exact Measurable.ite ((hk k (by omega)) (measurableSet_singleton v)) measurable_const measurable_const
  exact (hc (measurableSet_singleton s)).inter ((hk m le_rfl) (measurableSet_singleton v))

theorem measurable_cnt (x v : V) (m : ℕ) : Measurable fun ω : ℕ → ℝ => cnt v m (G.walkPath x ω) := by
  unfold cnt
  exact Finset.measurable_sum _ fun k _ =>
    Measurable.ite ((measurable_walkPath_apply G x k) (measurableSet_singleton v)) measurable_const measurable_const

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- The events "the `s`-th visit to `v` happens at time `m`" are disjoint for distinct `m` (part of the strong Markov property
at the `s`-th visit, book lines 1240-1242). -/
theorem disjoint_visit (x v : V) (s : ℕ) {m m' : ℕ} (hne : m ≠ m') :
    Disjoint {ω | cnt v (m + 1) (G.walkPath x ω) = s ∧ G.walkPath x ω m = v}
      {ω | cnt v (m' + 1) (G.walkPath x ω) = s ∧ G.walkPath x ω m' = v} := by
  refine Set.disjoint_left.2 ?_
  rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := cnt_succ v m' (G.walkPath x ω)
    rw [if_pos h4] at this
    have h5 := cnt_mono v (show m + 1 ≤ m' by omega) (G.walkPath x ω)
    omega
  · have := cnt_succ v m (G.walkPath x ω)
    rw [if_pos h2] at this
    have h5 := cnt_mono v (show m' + 1 ≤ m by omega) (G.walkPath x ω)
    omega

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- Decomposition at the time `m < n` of the `s`-th visit to `v` (strong Markov property at successive visits, book lines
1240-1242): if the walk from `x` makes at least `s - 1 + t` visits to `v` before time `n`, then its `s`-th visit happens at some
`m < n`, and the walk restarted at time `m` (from `v`) makes at least `t` visits before time `n - m`. -/
theorem exists_visit_shift (x v : V) (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (ω : ℕ → ℝ)
    (hω : s - 1 + t ≤ cnt v n (G.walkPath x ω)) :
    ∃ m < n, (cnt v (m + 1) (G.walkPath x ω) = s ∧ G.walkPath x ω m = v) ∧
      t ≤ cnt v (n - m) (G.walkPath v (shiftDrivers m ω)) := by
  have hn : 1 ≤ n := by
    by_contra h
    have : n = 0 := by omega
    subst this
    simp [cnt] at hω
    omega
  have hex : ∃ m, s ≤ cnt v (m + 1) (G.walkPath x ω) := by
    refine ⟨n - 1, ?_⟩
    rw [Nat.sub_add_cancel hn]
    omega
  classical
  set m := Nat.find hex with hm
  have hm1 : s ≤ cnt v (m + 1) (G.walkPath x ω) := Nat.find_spec hex
  have hcm : cnt v m (G.walkPath x ω) < s := by
    by_cases h0 : m = 0
    · rw [h0]; simp [cnt]; omega
    · have := Nat.find_min hex (show m - 1 < m by omega)
      have h2 := cnt_mono v (show m - 1 + 1 ≤ m by omega) (G.walkPath x ω)
      rw [Nat.sub_add_cancel (by omega)] at this
      omega
  have hmn : m < n := by
    have hle : m ≤ n - 1 := Nat.find_min' hex (by rw [Nat.sub_add_cancel hn]; omega)
    omega
  have hsucc := cnt_succ v m (G.walkPath x ω)
  have hX : G.walkPath x ω m = v := by
    by_contra h
    rw [if_neg h] at hsucc
    omega
  rw [if_pos hX] at hsucc
  have hcnt : cnt v (m + 1) (G.walkPath x ω) = s := by omega
  refine ⟨m, hmn, ⟨hcnt, hX⟩, ?_⟩
  have hpath : (fun i => G.walkPath x ω (m + i)) = G.walkPath v (shiftDrivers m ω) := by
    funext i
    rw [G.walkPath_add x ω m i, hX]
  have hsplit := cnt_add' v m (n - m) (G.walkPath x ω)
  rw [Nat.add_sub_cancel' hmn.le, hpath] at hsplit
  omega

/-- Strong Markov property at the `s`-th visit to `v` (book lines 1240-1249): if from `v` the walk makes at least `t` visits to `v`
before time `n` with probability at most `q`, then reaching `s - 1 + t` visits before time `n` has probability at most `q` times that of
reaching `s`. Assembly: decomposition at the time of the `s`-th visit (`exists_visit_shift`), disjointness (`disjoint_visit`),
independence of the restarted walk, and the bound `q`. -/
theorem tail_step (x v : V) (n s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (q : ℝ≥0∞)
    (hq : driverLaw {ω | t ≤ cnt v n (G.walkPath v ω)} ≤ q) :
    driverLaw {ω | s - 1 + t ≤ cnt v n (G.walkPath x ω)} ≤ q * driverLaw {ω | s ≤ cnt v n (G.walkPath x ω)} := by
  set A : ℕ → Set (ℕ → ℝ) := fun m => {ω | cnt v (m + 1) (G.walkPath x ω) = s ∧ G.walkPath x ω m = v} with hA
  set B : ℕ → Set (ℕ → ℝ) := fun m => {ω | t ≤ cnt v (n - m) (G.walkPath v ω)} with hB
  have hAm : ∀ m, MeasurableSet (A m) := fun m => walkSM_driverSigma_le m _ (measurableSet_visit G x v s m)
  have hBm : ∀ m, MeasurableSet (B m) := fun m =>
    (measurable_cnt G v v (n - m)) (measurableSet_Ici (a := t))
  have hsub : {ω | s - 1 + t ≤ cnt v n (G.walkPath x ω)} ⊆ ⋃ m ∈ Finset.range n, (A m ∩ shiftDrivers m ⁻¹' B m) := by
    intro ω hω
    obtain ⟨m, hmn, hAω, hBω⟩ := exists_visit_shift G x v n s t hs ht ω hω
    simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff, Set.mem_preimage]
    exact ⟨m, hmn, hAω, hBω⟩
  have hdisj : ∀ m ∈ Finset.range n, ∀ m' ∈ Finset.range n, m ≠ m' →
      Disjoint (A m ∩ shiftDrivers m ⁻¹' B m) (A m' ∩ shiftDrivers m' ⁻¹' B m') := fun m _ m' _ hne =>
    (disjoint_visit G x v s hne).mono Set.inter_subset_left Set.inter_subset_left
  have hmeas : ∀ m ∈ Finset.range n, MeasurableSet (A m ∩ shiftDrivers m ⁻¹' B m) := fun m _ =>
    (hAm m).inter ((measurable_shiftDrivers m) (hBm m))
  calc driverLaw {ω | s - 1 + t ≤ cnt v n (G.walkPath x ω)}
      ≤ driverLaw (⋃ m ∈ Finset.range n, (A m ∩ shiftDrivers m ⁻¹' B m)) := measure_mono hsub
    _ = ∑ m ∈ Finset.range n, driverLaw (A m ∩ shiftDrivers m ⁻¹' B m) := measure_biUnion_finset hdisj hmeas
    _ = ∑ m ∈ Finset.range n, driverLaw (A m) * driverLaw (B m) :=
        Finset.sum_congr rfl fun m _ => driverLaw_inter_preimage_shiftDrivers m (A m) (measurableSet_visit G x v s m) (B m) (hBm m)
    _ ≤ ∑ m ∈ Finset.range n, driverLaw (A m) * q := by
        refine Finset.sum_le_sum fun m _ => mul_le_mul' le_rfl (le_trans (measure_mono ?_) hq)
        intro ω hω
        simp only [hB, Set.mem_setOf_eq] at hω ⊢
        exact hω.trans (cnt_mono v (Nat.sub_le n m) _)
    _ = q * driverLaw (⋃ m ∈ Finset.range n, A m) := by
        rw [← Finset.sum_mul, mul_comm]
        congr 1
        rw [measure_biUnion_finset (fun m _ m' _ hne => disjoint_visit G x v s hne) (fun m _ => hAm m)]
    _ ≤ q * driverLaw {ω | s ≤ cnt v n (G.walkPath x ω)} := by
        refine mul_le_mul' le_rfl (measure_mono ?_)
        intro ω hω
        simp only [Set.mem_iUnion, Finset.mem_range] at hω
        obtain ⟨m, hmn, h1, _⟩ := hω
        simp only [Set.mem_setOf_eq]
        have := cnt_mono v (show m + 1 ≤ n by omega) (G.walkPath x ω)
        omega

theorem lintegral_cnt (x v : V) (n : ℕ) :
    ∫⁻ ω, (cnt v n (G.walkPath x ω) : ℝ≥0∞) ∂driverLaw = ∑ k ∈ Finset.range n, driverLaw {ω | G.walkPath x ω k = v} := by
  have h1 : ∀ ω, (cnt v n (G.walkPath x ω) : ℝ≥0∞) =
      ∑ k ∈ Finset.range n, Set.indicator {ω : ℕ → ℝ | G.walkPath x ω k = v} (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    unfold cnt
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : G.walkPath x ω k = v <;> simp [Set.indicator, h]
  simp_rw [h1]
  rw [lintegral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact lintegral_indicator_one (measurable_walkPath_apply G x k (measurableSet_singleton v))
  · intro k _
    exact measurable_const.indicator (measurable_walkPath_apply G x k (measurableSet_singleton v))

/-- Markov's inequality for the number of visits (book lines 1236-1240). -/
theorem visit_markov (v : V) (n r : ℕ) (hr : 1 ≤ r)
    (hE : ∑ k ∈ Finset.range n, (driverLaw {ω | G.walkPath v ω k = v}).toReal ≤ r / 2) :
    driverLaw {ω | r ≤ cnt v n (G.walkPath v ω)} ≤ 2⁻¹ := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hmeas : Measurable fun ω : ℕ → ℝ => (cnt v n (G.walkPath v ω) : ℝ≥0∞) :=
    measurable_from_nat.comp (measurable_cnt G v v n)
  have h1 := mul_meas_ge_le_lintegral (μ := driverLaw) hmeas (r : ℝ≥0∞)
  rw [lintegral_cnt] at h1
  have hset : {ω : ℕ → ℝ | (r : ℝ≥0∞) ≤ (cnt v n (G.walkPath v ω) : ℝ≥0∞)} = {ω | r ≤ cnt v n (G.walkPath v ω)} := by
    ext ω; simp
  rw [hset] at h1
  have h2 : ∑ k ∈ Finset.range n, driverLaw {ω | G.walkPath v ω k = v} ≤ (r : ℝ≥0∞) * 2⁻¹ := by
    have hfin : ∀ k ∈ Finset.range n, driverLaw {ω | G.walkPath v ω k = v} ≠ ⊤ := fun k _ => measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.2 hfin), ENNReal.toReal_sum hfin]
    refine (ENNReal.ofReal_le_ofReal hE).trans ?_
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_natCast, div_eq_mul_inv]
    simp
  have h3 := h1.trans h2
  exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast (by omega : r ≠ 0)) (ENNReal.natCast_ne_top r)).1 h3

/-- Geometric tail of the number of visits (book lines 1240-1249). -/
theorem tail_geom (x v : V) (n r : ℕ) (hr : 1 ≤ r) (hq : driverLaw {ω | r ≤ cnt v n (G.walkPath v ω)} ≤ 2⁻¹) :
    ∀ j : ℕ, 1 ≤ j → driverLaw {ω | j * r ≤ cnt v n (G.walkPath x ω)} ≤
      2⁻¹ ^ j * driverLaw {ω | 1 ≤ cnt v n (G.walkPath x ω)} := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base =>
    have := tail_step G x v n 1 r le_rfl hr _ hq
    simpa using this
  | succ j hj ih =>
    have hq' : driverLaw {ω | r + 1 ≤ cnt v n (G.walkPath v ω)} ≤ 2⁻¹ :=
      le_trans (measure_mono fun ω hω => by simp only [Set.mem_setOf_eq] at hω ⊢; omega) hq
    have h1 := tail_step G x v n (j * r) (r + 1) (Nat.one_le_iff_ne_zero.2 (by positivity)) (by omega) _ hq'
    have heq : j * r - 1 + (r + 1) = (j + 1) * r := by
      have : 1 ≤ j * r := Nat.mul_pos (by omega) hr
      rw [add_mul, one_mul]; omega
    rw [heq] at h1
    refine h1.trans ?_
    rw [pow_succ, mul_comm (2⁻¹ ^ j) 2⁻¹, mul_assoc]
    exact mul_le_mul' le_rfl ih

omit [MeasurableSpace V] [MeasurableSingletonClass V] in
/-- FILL (book lines 1250-1255, the event `{τ_v < n}`): `ℓ_n(v) ≥ 1` (that is, `τ_v < n`) exactly when `v` is one of the sites
`X_0, …, X_{n-1}`. -/
theorem one_le_cnt_iff (v : V) (n : ℕ) (p : ℕ → V) : 1 ≤ cnt v n p ↔ v ∈ (Finset.range n).image p := by
  have hc : cnt v n p = ((Finset.range n).filter (fun k => p k = v)).card := (Finset.card_filter _ _).symm
  rw [hc, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Finset.card_pos.1 h
    rw [Finset.mem_filter] at hk
    exact ⟨k, hk.1, hk.2⟩
  · rintro ⟨k, hk, hkv⟩
    exact Finset.card_pos.2 ⟨k, Finset.mem_filter.2 ⟨hk, hkv⟩⟩

/-- Book lines 1250-1255: `∑_v P_x{τ_v < n} = E_x |{X_0, …, X_{n-1}}|`, the expected number of distinct sites visited before
time `n` (`{τ_v < n} = {ℓ_n(v) ≥ 1}`; Tonelli for the sum over `v` of the indicators). -/
theorem tsum_visited_eq [Countable V] (x : V) (n : ℕ) :
    ∑' v : V, driverLaw {ω | 1 ≤ cnt v n (G.walkPath x ω)} =
      ∫⁻ ω, (((Finset.range n).image (G.walkPath x ω)).card : ℝ≥0∞) ∂driverLaw := by
  have hm : ∀ v : V, MeasurableSet {ω : ℕ → ℝ | 1 ≤ cnt v n (G.walkPath x ω)} := fun v =>
    (measurable_cnt G x v n) (measurableSet_Ici (a := 1))
  have hpt : ∀ ω : ℕ → ℝ, (((Finset.range n).image (G.walkPath x ω)).card : ℝ≥0∞) =
      ∑' v : V, {ω : ℕ → ℝ | 1 ≤ cnt v n (G.walkPath x ω)}.indicator 1 ω := by
    intro ω
    rw [tsum_eq_sum (s := (Finset.range n).image (G.walkPath x ω))]
    · rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      have : 1 ≤ cnt v n (G.walkPath x ω) := (one_le_cnt_iff v n _).2 hv
      simp [Set.indicator, this]
    · intro v hv
      have : ¬ 1 ≤ cnt v n (G.walkPath x ω) := fun h => hv ((one_le_cnt_iff v n _).1 h)
      simp [Set.indicator, this]
  simp_rw [hpt]
  rw [lintegral_tsum fun v => (measurable_one.indicator (hm v)).aemeasurable]
  exact tsum_congr fun v => (lintegral_indicator_one (hm v)).symm

/-- Book lines 1250-1257: "Since the expected number of distinct sites visited before time `n` is at most `n`, we have
`∑_v P_x{τ_v < n} = E_x |{X_0, …, X_{n-1}}| ≤ n`" (`tsum_visited_eq`; the `n` sites `X_0, …, X_{n-1}` contain at most `n`
distinct ones). -/
theorem sum_visited_le [Countable V] (x : V) (n : ℕ) :
    ∑' v : V, driverLaw {ω | 1 ≤ cnt v n (G.walkPath x ω)} ≤ n := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [tsum_visited_eq G x n]
  calc ∫⁻ ω, (((Finset.range n).image (G.walkPath x ω)).card : ℝ≥0∞) ∂driverLaw ≤ ∫⁻ _ω, (n : ℝ≥0∞) ∂driverLaw :=
        lintegral_mono fun ω => by
          have h : ((Finset.range n).image (G.walkPath x ω)).card ≤ n :=
            Finset.card_image_le.trans (Finset.card_range n).le
          exact Nat.cast_le.2 h
    _ = n := by rw [lintegral_const, measure_univ, mul_one]

/-- The two inequalities of Step 1 at a fixed `j`: `P_x{max_v ℓ_n(v) ≥ j r} ≤ n 2^{-j}`, `r = ⌈4 D √n⌉`. -/
theorem max_visits_le [Countable V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (x : V) (n : ℕ) (hn : 1 ≤ n) (j : ℕ) (hj : 1 ≤ j) :
    driverLaw {ω | ∃ v, j * ⌈4 * D * Real.sqrt n⌉₊ ≤ cnt v n (G.walkPath x ω)} ≤ n * 2⁻¹ ^ j := by
  have hdeg : ∀ v, 0 < G.deg v := fun v => one_le_deg_of_isStronglyConnected G hc v
  have hD1 : 1 ≤ D := (hdeg x).trans_le (hD x)
  set r := ⌈4 * D * Real.sqrt n⌉₊ with hr
  have hsq : 1 ≤ Real.sqrt n := by
    rw [Real.one_le_sqrt]; exact_mod_cast hn
  have hrR : 4 * D * Real.sqrt n ≤ r := Nat.le_ceil _
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ r := by
      have : (1 : ℝ) ≤ 4 * D := by
        have : (1 : ℝ) ≤ D := by exact_mod_cast hD1
        linarith
      nlinarith
    exact_mod_cast this
  have hq : ∀ v : V, driverLaw {ω | r ≤ cnt v n (G.walkPath v ω)} ≤ 2⁻¹ := by
    intro v
    apply visit_markov G v n r hr1
    have := (universal_return G hs hsym hc D hD v n hn _ rfl).2.2
    refine this.trans ?_
    nlinarith
  calc driverLaw {ω | ∃ v, j * r ≤ cnt v n (G.walkPath x ω)}
      = driverLaw (⋃ v : V, {ω | j * r ≤ cnt v n (G.walkPath x ω)}) := by
        congr 1; ext ω; simp
    _ ≤ ∑' v : V, driverLaw {ω | j * r ≤ cnt v n (G.walkPath x ω)} := measure_iUnion_le _
    _ ≤ ∑' v : V, 2⁻¹ ^ j * driverLaw {ω | 1 ≤ cnt v n (G.walkPath x ω)} :=
        ENNReal.tsum_le_tsum fun v => tail_geom G x v n r hr1 (hq v) j hj
    _ = 2⁻¹ ^ j * ∑' v : V, driverLaw {ω | 1 ≤ cnt v n (G.walkPath x ω)} := ENNReal.tsum_mul_left
    _ ≤ 2⁻¹ ^ j * n := mul_le_mul' le_rfl (sum_visited_le G x n)
    _ = n * 2⁻¹ ^ j := mul_comm _ _

/-- Step 1 (book lines 1234-1268): `P_x{max_v ℓ_n(v) > n^{3/4}} ≤ 2 n 2^{-n^{1/4}/(4 D + 1)}`; here `a = n^{1/4}`, `n^{3/4} = a^3`. -/
theorem max_visits_bound [Countable V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (D : ℕ) (hD : ∀ v, G.deg v ≤ D) (x : V) (n : ℕ) (hn : 1 ≤ n) :
    driverLaw {ω | ∃ v, ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 3 < (cnt v n (G.walkPath x ω) : ℝ)} ≤
      ENNReal.ofReal (2 * n * (1 / 2 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4) / (4 * D + 1))) := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hdeg : ∀ v, 0 < G.deg v := fun v => one_le_deg_of_isStronglyConnected G hc v
  have hD1 : 1 ≤ D := (hdeg x).trans_le (hD x)
  have hD1R : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set a : ℝ := (n : ℝ) ^ ((1 : ℝ) / 4) with ha
  have ha1 : 1 ≤ a := Real.one_le_rpow hnR (by norm_num)
  have ha4 : a ^ 4 = n := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]; norm_num
  have hsqrt : Real.sqrt n = a ^ 2 := by
    rw [← ha4, show a ^ 4 = (a ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have ha2 : 1 ≤ a ^ 2 := by nlinarith
  set r := ⌈4 * D * Real.sqrt n⌉₊ with hr
  have hrlo : (4 : ℝ) * D * a ^ 2 ≤ r := by rw [← hsqrt]; exact Nat.le_ceil _
  have hrhi : (r : ℝ) ≤ (4 * D + 1) * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * (D : ℝ) * Real.sqrt n by positivity)
    rw [← hr, hsqrt] at this
    nlinarith
  have hrpos : (0 : ℝ) < r := by nlinarith
  have hr1 : 1 ≤ r := by
    have : (0 : ℕ) < r := by exact_mod_cast hrpos
    omega
  have h4D : (0 : ℝ) < 4 * D + 1 := by positivity
  set e : ℝ := a / (4 * D + 1) with he
  by_cases hj0 : ⌊a ^ 3 / r⌋₊ = 0
  · have hlt : a ^ 3 / r < 1 := Nat.floor_eq_zero.1 hj0
    have h1 : a ^ 3 < r := by rwa [div_lt_one hrpos] at hlt
    have h2 : a < 4 * D + 1 := by nlinarith
    have h3 : e < 1 := by rw [he, div_lt_one h4D]; exact h2
    have h4 : (1 / 2 : ℝ) ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ e :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h3.le
    rw [Real.rpow_one] at h4
    have h5 : 1 ≤ 2 * (n : ℝ) * (1 / 2 : ℝ) ^ e := by nlinarith
    exact prob_le_one.trans (ENNReal.one_le_ofReal.2 h5)
  · have hj1 : 1 ≤ ⌊a ^ 3 / r⌋₊ := Nat.one_le_iff_ne_zero.2 hj0
    set j := ⌊a ^ 3 / r⌋₊ with hj
    have hsub : {ω : ℕ → ℝ | ∃ v, a ^ 3 < (cnt v n (G.walkPath x ω) : ℝ)} ⊆
        {ω | ∃ v, j * ⌈4 * D * Real.sqrt n⌉₊ ≤ cnt v n (G.walkPath x ω)} := by
      rintro ω ⟨v, hv⟩
      refine ⟨v, ?_⟩
      have h1 : (j : ℝ) ≤ a ^ 3 / r := Nat.floor_le (by positivity)
      have h2 : (j : ℝ) * r ≤ a ^ 3 := by rwa [le_div_iff₀ hrpos] at h1
      have h3 : j * r ≤ cnt v n (G.walkPath x ω) := by exact_mod_cast h2.trans hv.le
      exact h3
    refine (measure_mono hsub).trans ((max_visits_le G hs hsym hc D hD x n hn j hj1).trans ?_)
    have hjlow : e - 1 ≤ j := by
      have h1 : a ^ 3 / r < j + 1 := Nat.lt_floor_add_one _
      have h2 : e ≤ a ^ 3 / r := by
        rw [he, div_le_div_iff₀ h4D hrpos]
        nlinarith [pow_pos (show 0 < a by linarith) 2]
      linarith
    have hpow : (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ e := by
      rw [← Real.rpow_natCast]
      refine (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hjlow).trans ?_
      rw [Real.rpow_sub (by norm_num), Real.rpow_one]
      apply le_of_eq; field_simp
    have h2inv : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal ((1 / 2 : ℝ) ^ j) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
    rw [h2inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (n : ℝ) * (1 / 2 : ℝ) ^ j ≤ n * (2 * (1 / 2 : ℝ) ^ e) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
      _ = 2 * n * (1 / 2 : ℝ) ^ e := by ring

end Markov

/-! ### Step 2: the Chernoff bound -/

section Chernoff

open ProbabilityTheory
open scoped NNReal

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- Pointwise convexity bound (book lines 1270-1273): for `|y| ≤ K`, `K > 0`,
`e^{t y} ≤ (K - y)/(2K) e^{-tK} + (K + y)/(2K) e^{tK}`. -/
theorem exp_le_chord {K y : ℝ} (hK : 0 < K) (hy : |y| ≤ K) (t : ℝ) :
    Real.exp (t * y) ≤ (K - y) / (2 * K) * Real.exp (-(t * K)) + (K + y) / (2 * K) * Real.exp (t * K) := by
  have hy' := abs_le.1 hy
  have h0 : 0 ≤ (K + y) / (2 * K) := div_nonneg (by linarith) (by linarith)
  have h1 : 0 ≤ (K - y) / (2 * K) := div_nonneg (by linarith) (by linarith)
  have hsum : (K + y) / (2 * K) + (K - y) / (2 * K) = 1 := by field_simp; ring
  have := convexOn_exp.2 (Set.mem_univ (t * K)) (Set.mem_univ (-(t * K))) h0 h1 hsum
  simp only [smul_eq_mul] at this
  have hK' : K ≠ 0 := hK.ne'
  have heq : (K + y) / (2 * K) * (t * K) + (K - y) / (2 * K) * (-(t * K)) = t * y := by
    field_simp; ring
  rw [heq] at this
  linarith

/-- The moment-generating function of a centred variable bounded by `K` (book lines 1270-1273):
`E e^{tZ} ≤ cosh(tK) ≤ e^{t² K² / 2}`. -/
theorem mgf_centered_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ : Measurable Z) {K : ℝ} (hK : 0 ≤ K) (hb : ∀ᵐ ω ∂P, |Z ω| ≤ K) (h0 : ∫ ω, Z ω ∂P = 0) (t : ℝ) :
    mgf Z P t ≤ Real.exp (K ^ 2 * t ^ 2 / 2) := by
  have hint : Integrable (fun ω => Real.exp (t * Z ω)) P := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * K)) ?_
    filter_upwards [hb] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc t * Z ω ≤ |t * Z ω| := le_abs_self _
      _ = |t| * |Z ω| := abs_mul _ _
      _ ≤ |t| * K := mul_le_mul_of_nonneg_left hω (abs_nonneg _)
  rcases hK.eq_or_lt with h | hK0
  · subst h
    have hz : ∀ᵐ ω ∂P, Z ω = 0 := hb.mono fun ω hω => abs_nonpos_iff.1 hω
    have : mgf Z P t = 1 := by
      unfold mgf
      rw [integral_congr_ae (g := fun _ => (1 : ℝ)) (hz.mono fun ω hω => by simp [hω])]
      simp
    rw [this]; simp
  · have hZi : Integrable Z P := Integrable.of_bound hZ.aestronglyMeasurable K (hb.mono fun ω hω => by
      rwa [Real.norm_eq_abs])
    have hR : Integrable (fun ω => (K - Z ω) / (2 * K) * Real.exp (-(t * K)) + (K + Z ω) / (2 * K) * Real.exp (t * K)) P := by
      refine Integrable.add ?_ ?_
      · exact ((integrable_const K).sub hZi |>.div_const (2 * K)).mul_const _
      · exact ((integrable_const K).add hZi |>.div_const (2 * K)).mul_const _
    have h1 : mgf Z P t ≤ ∫ ω, ((K - Z ω) / (2 * K) * Real.exp (-(t * K)) + (K + Z ω) / (2 * K) * Real.exp (t * K)) ∂P := by
      unfold mgf
      refine integral_mono_ae hint hR ?_
      filter_upwards [hb] with ω hω using exp_le_chord hK0 hω t
    have h2 : ∫ ω, ((K - Z ω) / (2 * K) * Real.exp (-(t * K)) + (K + Z ω) / (2 * K) * Real.exp (t * K)) ∂P =
        Real.cosh (t * K) := by
      have hfun : (fun ω => (K - Z ω) / (2 * K) * Real.exp (-(t * K)) + (K + Z ω) / (2 * K) * Real.exp (t * K)) =
          fun ω => (Real.exp (-(t * K)) + Real.exp (t * K)) / 2 +
            (Real.exp (t * K) - Real.exp (-(t * K))) / (2 * K) * Z ω := by
        funext ω; field_simp; ring
      rw [hfun, integral_add (integrable_const _) (hZi.const_mul _), integral_const_mul, h0, Real.cosh_eq]
      simp only [integral_const, probReal_univ, one_smul, mul_zero, add_zero]
      ring
    refine h1.trans (h2.le.trans ?_)
    refine (Real.cosh_le_exp_half_sq _).trans (le_of_eq ?_)
    congr 1; ring

omit [DecidableEq V] in
/-- The Chernoff bound for the weighted sum of the centred masses (book lines 1273-1281), as in the book: for `λ ≥ 0`, Markov's inequality
for `e^{λ ∑ a_v Y_v}` (`measure_ge_le_exp_mul_mgf`), the moment-generating function of the independent sum is the product of the factors
(`iIndepFun.mgf_sum`), each factor is at most `e^{λ² a_v² K²/2}` by `mgf_centered_le` (convexity), and finally `λ = b / (K² ∑ a_v²)`. -/
theorem chernoff {K μ : ℝ} (hK0 : 0 < K) (hK : ∀ᵐ s ∂ν, |s - μ| ≤ K) (hμ : ∫ s, s ∂ν = μ) (S : Finset V) (a : V → ℝ)
    {b : ℝ} (hb : 0 ≤ b) :
    (iidLaw V ν).real {σ | b ≤ ∑ v ∈ S, a v * (σ v - μ)} ≤ Real.exp (-b ^ 2 / (2 * (K ^ 2 * ∑ v ∈ S, a v ^ 2))) := by
  have hind : iIndepFun (fun (v : V) (σ : V → ℝ) => σ v) (iidLaw V ν) :=
    iIndepFun_infinitePi (P := fun _ : V => ν) (X := fun _ s => s) (fun _ => measurable_id)
  set Y : V → (V → ℝ) → ℝ := fun v σ => σ v - μ with hY
  set X : V → (V → ℝ) → ℝ := fun v σ => a v * (σ v - μ) with hX
  have hindX : iIndepFun X (iidLaw V ν) :=
    hind.comp (fun v s => a v * (s - μ)) (fun v => measurable_const.mul (measurable_id.sub measurable_const))
  have hXm : ∀ v, Measurable (X v) := fun v => by simp only [hX]; fun_prop
  have hYm : ∀ v, Measurable (Y v) := fun v => by simp only [hY]; fun_prop
  have hA0 : 0 ≤ ∑ v ∈ S, a v ^ 2 := Finset.sum_nonneg fun v _ => sq_nonneg _
  rcases hA0.eq_or_lt with hA | hApos
  · -- no weights: the right side is `exp 0 = 1`
    rw [← hA]
    simp
  set A : ℝ := ∑ v ∈ S, a v ^ 2 with hAdef
  set lam : ℝ := b / (K ^ 2 * A) with hlam
  have hKA : 0 < K ^ 2 * A := by positivity
  have hlam0 : 0 ≤ lam := div_nonneg hb hKA.le
  -- each coordinate is bounded by `K` and centred
  have hbd : ∀ v, ∀ᵐ σ ∂(iidLaw V ν), |σ v - μ| ≤ K := fun v =>
    (measurePreserving_eval_infinitePi (fun _ : V => ν) v).quasiMeasurePreserving.ae hK
  have hcentre : ∀ v, ∫ σ, (σ v - μ) ∂(iidLaw V ν) = 0 := by
    intro v
    have hint : Integrable (fun σ : V → ℝ => σ v) (iidLaw V ν) :=
      Integrable.of_bound (measurable_pi_apply v).aestronglyMeasurable (|μ| + K) ((hbd v).mono fun σ h => by
        rw [Real.norm_eq_abs]
        have : |σ v| ≤ |σ v - μ| + |μ| := by
          calc |σ v| = |(σ v - μ) + μ| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        linarith)
    rw [integral_sub hint (integrable_const μ), (coord_integral ν v).trans hμ]
    simp
  -- integrability of `exp (lam * X v)`
  have hintX : ∀ v ∈ S, Integrable (fun σ => Real.exp (lam * X v σ)) (iidLaw V ν) := by
    intro v _
    refine Integrable.of_bound (Real.measurable_exp.comp (measurable_const.mul (hXm v))).aestronglyMeasurable (Real.exp (|lam * a v| * K)) ?_
    filter_upwards [hbd v] with σ hσ
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ?_
    calc lam * X v σ = (lam * a v) * (σ v - μ) := by simp only [hX]; ring
      _ ≤ |(lam * a v) * (σ v - μ)| := le_abs_self _
      _ = |lam * a v| * |σ v - μ| := abs_mul _ _
      _ ≤ |lam * a v| * K := mul_le_mul_of_nonneg_left hσ (abs_nonneg _)
  have hintsum : Integrable (fun σ => Real.exp (lam * (∑ v ∈ S, X v) σ)) (iidLaw V ν) :=
    hindX.integrable_exp_mul_sum hXm hintX
  -- Markov's inequality
  have hmarkov := measure_ge_le_exp_mul_mgf (μ := iidLaw V ν) (X := ∑ v ∈ S, X v) b hlam0 hintsum
  have hset : {σ : V → ℝ | b ≤ ∑ v ∈ S, a v * (σ v - μ)} = {ω | b ≤ (∑ v ∈ S, X v) ω} := by
    ext σ; simp [hX, Finset.sum_apply]
  rw [hset]
  refine hmarkov.trans ?_
  -- the MGF of the independent sum is the product of the factors
  have hprod : mgf (∑ v ∈ S, X v) (iidLaw V ν) lam = ∏ v ∈ S, mgf (X v) (iidLaw V ν) lam := hindX.mgf_sum hXm S
  -- each factor: convexity (`mgf_centered_le`)
  have hfac : ∀ v ∈ S, mgf (X v) (iidLaw V ν) lam ≤ Real.exp (K ^ 2 * (a v * lam) ^ 2 / 2) := by
    intro v _
    have h1 : mgf (X v) (iidLaw V ν) lam = mgf (Y v) (iidLaw V ν) (a v * lam) := mgf_const_mul (X := Y v) (a v)
    rw [h1]
    exact mgf_centered_le (iidLaw V ν) (hYm v) hK0.le (hbd v) (hcentre v) (a v * lam)
  have hprodle : ∏ v ∈ S, mgf (X v) (iidLaw V ν) lam ≤ Real.exp (K ^ 2 * lam ^ 2 * A / 2) := by
    calc ∏ v ∈ S, mgf (X v) (iidLaw V ν) lam ≤ ∏ v ∈ S, Real.exp (K ^ 2 * (a v * lam) ^ 2 / 2) :=
          Finset.prod_le_prod (fun v _ => mgf_nonneg) hfac
      _ = Real.exp (∑ v ∈ S, K ^ 2 * (a v * lam) ^ 2 / 2) := (Real.exp_sum _ _).symm
      _ = Real.exp (K ^ 2 * lam ^ 2 * A / 2) := by
          congr 1
          rw [hAdef, Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun v _ => by ring
  calc Real.exp (-lam * b) * mgf (∑ v ∈ S, X v) (iidLaw V ν) lam
      ≤ Real.exp (-lam * b) * Real.exp (K ^ 2 * lam ^ 2 * A / 2) := by
        rw [hprod]; exact mul_le_mul_of_nonneg_left hprodle (Real.exp_pos _).le
    _ = Real.exp (-b ^ 2 / (2 * (K ^ 2 * A))) := by
        rw [← Real.exp_add]
        congr 1
        rw [hlam]
        field_simp
        ring

end Chernoff

end LaplacianGrowth.BoundedDegreeC
