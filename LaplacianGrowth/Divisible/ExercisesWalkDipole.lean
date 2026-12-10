import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Walk.StrongMarkov
import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# The dipole function, part (a): visits before a hitting time (`x.dipole-function-bounded`)

`chapter-divisible-sandpile.tex` (pin `65beea4`), exercise lines 1733-1764; solution `chapter-solutions.tex` lines
4943-4974. Let `y ≠ z`, `τ_v` the hitting time of `v`, `τ_y^+` the first positive hitting time of `y`, and
`e = P_y{τ_z < τ_y^+}`. The solution of (a) (lines 4944-4954):
* "the walk from `y` almost surely returns to `y` or hits `z`" (recurrence): `dipole_exc_add`, with
  `dipole_iUnion_exc` (an excursion from `y` that avoids `z` is the event `τ_y^+ < τ_z`);
* "the number of visits to `y` before hitting `z` ... is geometric with success probability `e`": from `y` it is at
  least `K + 1` with probability `(1 - e)^K` (`Polya.driverLaw_iter`, `dipole_mem_iter_iff`), so its expectation is
  `∑_K (1 - e)^K = 1 / e` (`dipole_visits_start`);
* "it vanishes off `{τ_y < τ_z}`, and on this event" it is the number of visits of the walk after `τ_y`
  (`dipole_count_eq`): by the strong Markov property at `τ_y` (`lintegral_strongMarkov`) its expectation from `x` is
  `P_x{τ_y < τ_z} / e` (`dipole_visits`).
FILL (the solution omits it): the expected number of visits is the series `∑_j P_x{X_j = y, j < τ_z}` (Tonelli,
`lintegral_tsum`), and `e > 0` (the denominator; `dipole_escape_pos`, from `Polya.hit_before_return_pos`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Dipole

open Digraph

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] (G : Digraph V)


/-- The visits of the walk from `x` to `x` before it hits `D`. -/
def dipoleVisits (x : V) (D : Set V) (ω : ℕ → ℝ) : Set ℕ :=
  {k | G.walkPath x ω k = x ∧ ∀ t ≤ k, G.walkPath x ω t ∉ D}

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- `K` successive excursions from `x` avoiding `D` are exactly `K + 1` visits to `x` before hitting `D`. -/
theorem dipole_mem_iter_iff (x : V) (D : Set V) (hx : x ∉ D) (K : ℕ) :
    ∀ ω : ℕ → ℝ, ω ∈ Polya.iter G x D K ↔ ((K : ℕ∞) + 1 ≤ (dipoleVisits G x D ω).encard) := by
  induction K with
  | zero =>
    intro ω
    refine ⟨fun _ => ?_, fun _ => trivial⟩
    rw [Nat.cast_zero, zero_add, ← Set.encard_singleton (0 : ℕ)]
    refine Set.encard_le_encard (Set.singleton_subset_iff.2 ⟨rfl, fun t ht => ?_⟩)
    have : t = 0 := by omega
    subst this
    exact hx
  | succ K ih =>
    intro ω
    constructor
    · intro hω
      simp only [Polya.iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage] at hω
      obtain ⟨m, ⟨hm1, hmx, -, hmD⟩, hs⟩ := hω
      have h1 := (ih _).1 hs
      have hsub : insert 0 ((fun t => m + t) '' dipoleVisits G x D (shiftDrivers m ω)) ⊆ dipoleVisits G x D ω := by
        intro t ht
        rcases ht with rfl | ⟨s, ⟨hs1, hs2⟩, rfl⟩
        · refine ⟨rfl, fun t ht => ?_⟩
          have : t = 0 := by omega
          subst this
          exact hx
        · refine ⟨?_, fun t ht => ?_⟩
          · rw [← Polya.walkPath_shift G x ω hmx s]
            exact hs1
          · by_cases htm : t < m
            · exact hmD t htm
            · have := hs2 (t - m) (by have ht' : t ≤ m + s := ht; omega)
              rwa [Polya.walkPath_shift G x ω hmx, show m + (t - m) = t by omega] at this
      have h0 : (0 : ℕ) ∉ (fun t => m + t) '' dipoleVisits G x D (shiftDrivers m ω) := by
        rintro ⟨s, -, hs0⟩
        simp only at hs0
        omega
      calc (((K + 1 : ℕ) : ℕ∞) + 1) = ((K : ℕ∞) + 1) + 1 := by push_cast; ring
        _ ≤ (dipoleVisits G x D (shiftDrivers m ω)).encard + 1 := by gcongr
        _ = (insert 0 ((fun t => m + t) '' dipoleVisits G x D (shiftDrivers m ω))).encard := by
          rw [Set.encard_insert_of_notMem h0, (add_right_injective m).injOn.encard_image]
        _ ≤ _ := Set.encard_le_encard hsub
    · intro h
      have hpos : ∃ k, 1 ≤ k ∧ k ∈ dipoleVisits G x D ω := by
        by_contra hno
        push Not at hno
        have hle : (dipoleVisits G x D ω).encard ≤ 1 := by
          rw [Set.encard_le_one_iff]
          intro a b ha hb
          have h0 : ∀ c, c ∈ dipoleVisits G x D ω → c = 0 := fun c hc => by
            by_contra hc0
            exact hno c (by omega) hc
          rw [h0 a ha, h0 b hb]
        have h2 := h.trans hle
        have h3 : (((K + 1 + 1 : ℕ)) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := by push_cast; exact h2
        have := Nat.cast_le.1 h3
        omega
      obtain ⟨k0, hk01, hk0⟩ := hpos
      have hex : ∃ m, 1 ≤ m ∧ G.walkPath x ω m = x := ⟨k0, hk01, hk0.1⟩
      have hm := Nat.find_spec hex
      have hmin : ∀ t, 1 ≤ t → t < Nat.find hex → G.walkPath x ω t ≠ x := fun t h1 h2 h3 =>
        Nat.find_min hex h2 ⟨h1, h3⟩
      have hmk : Nat.find hex ≤ k0 := Nat.find_min' hex ⟨hk01, hk0.1⟩
      simp only [Polya.iter, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage]
      refine ⟨Nat.find hex, ⟨hm.1, hm.2, hmin, fun t ht => hk0.2 t (by omega)⟩, (ih _).2 ?_⟩
      have hsub : dipoleVisits G x D ω ⊆
          insert 0 ((fun t => Nat.find hex + t) '' dipoleVisits G x D (shiftDrivers (Nat.find hex) ω)) := by
        intro t ht
        by_cases ht0 : t = 0
        · exact Or.inl ht0
        · right
          have hge : Nat.find hex ≤ t := by
            by_contra hlt
            exact hmin t (by omega) (by omega) ht.1
          refine ⟨t - Nat.find hex, ⟨?_, fun s hs => ?_⟩, by simp only; omega⟩
          · rw [Polya.walkPath_shift G x ω hm.2, show Nat.find hex + (t - Nat.find hex) = t by omega]
            exact ht.1
          · rw [Polya.walkPath_shift G x ω hm.2]
            exact ht.2 _ (by omega)
      have h2 : (((K + 1 : ℕ) : ℕ∞) + 1) ≤ (dipoleVisits G x D (shiftDrivers (Nat.find hex) ω)).encard + 1 :=
        h.trans ((Set.encard_le_encard hsub).trans
          ((Set.encard_insert_le _ _).trans (add_le_add (Set.encard_image_le _ _) le_rfl)))
      rw [ENat.add_le_add_iff_right (by simp)] at h2
      exact h2

omit [DecidableEq V] in
theorem dipole_measurableSet_visit (x y : V) (D : Set V) (j : ℕ) :
    MeasurableSet {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)} :=
  (measurable_walkPath_apply G x j (measurableSet_singleton y)).inter
    (((measurable_hitTime D).comp (measurable_walkPath G x)) ((Set.to_countable {t : ℕ∞ | (j : ℕ∞) < t}).measurableSet))

omit [DecidableEq V] in
/-- From `x ∉ D`: the expected number of visits to `x` before hitting `D` is `∑_K q^K`, `q` the probability of one
excursion from `x` avoiding `D` (the number of visits is geometric). -/
theorem dipole_visits_eq_tsum_pow (x : V) (D : Set V) (hx : x ∉ D) :
    ∑' j, driverLaw {ω | G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)} =
      ∑' K : ℕ, driverLaw (⋃ m, Polya.exc G x D m) ^ K := by
  classical
  have hD : MeasurableSet D := (Set.to_countable D).measurableSet
  have hmeas := fun j => dipole_measurableSet_visit G x x D j
  have hL : ∑' j, driverLaw {ω | G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)} =
      ∫⁻ ω, (((dipoleVisits G x D ω).encard : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    calc _ = ∑' j : ℕ, ∫⁻ ω, {ω : ℕ → ℝ | G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)}.indicator
            1 ω ∂driverLaw := by
          refine tsum_congr fun j => ?_
          rw [lintegral_indicator_one (hmeas j)]
      _ = ∫⁻ ω, ∑' j : ℕ, {ω : ℕ → ℝ | G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)}.indicator
            1 ω ∂driverLaw :=
          (lintegral_tsum fun j => ((measurable_one.indicator (hmeas j)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have : ∀ j : ℕ, {ω : ℕ → ℝ | G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)}.indicator
              (1 : (ℕ → ℝ) → ℝ≥0∞) ω = (dipoleVisits G x D ω).indicator (fun _ => (1 : ℝ≥0∞)) j := fun j => by
            have hiff : (G.walkPath x ω j = x ∧ (j : ℕ∞) < hitTime D (G.walkPath x ω)) ↔ j ∈ dipoleVisits G x D ω := by
              rw [RotorAggregate.lt_hitTime_iff]
              rfl
            by_cases h : j ∈ dipoleVisits G x D ω
            · simp [Set.indicator, h, hiff.2 h]
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (s := {ω : ℕ → ℝ | G.walkPath x ω j = x ∧
                (j : ℕ∞) < hitTime D (G.walkPath x ω)}) (fun h' => h (hiff.1 h'))]
          simp_rw [this]
          rw [← tsum_subtype, ENNReal.tsum_set_one]
  have hR : ∑' K : ℕ, driverLaw (Polya.iter G x D K) =
      ∫⁻ ω, (((dipoleVisits G x D ω).encard : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    have hm : ∀ K : ℕ, MeasurableSet (Polya.iter G x D K) := Polya.measurableSet_iter G x hD
    calc ∑' K : ℕ, driverLaw (Polya.iter G x D K)
        = ∑' K : ℕ, ∫⁻ ω, (Polya.iter G x D K).indicator 1 ω ∂driverLaw := by
          refine tsum_congr fun K => ?_
          rw [lintegral_indicator_one (hm K)]
      _ = ∫⁻ ω, ∑' K : ℕ, (Polya.iter G x D K).indicator 1 ω ∂driverLaw :=
          (lintegral_tsum fun K => ((measurable_one.indicator (hm K)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have : ∀ K : ℕ, (Polya.iter G x D K).indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
              {K : ℕ | (K : ℕ∞) + 1 ≤ (dipoleVisits G x D ω).encard}.indicator (fun _ => (1 : ℝ≥0∞)) K :=
            fun K => by
            by_cases h : ω ∈ Polya.iter G x D K
            · have h' := (dipole_mem_iter_iff G x D hx K ω).1 h
              simp [Set.indicator, h, h']
            · have h' : ¬ ((K : ℕ∞) + 1 ≤ (dipoleVisits G x D ω).encard) := fun h' =>
                h ((dipole_mem_iter_iff G x D hx K ω).2 h')
              simp [Set.indicator, h, h']
          simp_rw [this]
          rw [← tsum_subtype, ENNReal.tsum_set_one, Polya.encard_tail]
  rw [hL, ← hR]
  exact tsum_congr fun K => Polya.driverLaw_iter G x hD K

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- An excursion from `y` avoiding `z` is the event `τ_y^+ < τ_z`. -/
theorem dipole_iUnion_exc (y z : V) (hyz : y ≠ z) :
    (⋃ m, Polya.exc G y {z} m) = {ω | returnTime {y} (G.walkPath y ω) < hitTime {z} (G.walkPath y ω)} := by
  ext ω
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  constructor
  · rintro ⟨m, hm1, hmx, -, hmD⟩
    refine lt_of_le_of_lt (returnTime_le_of_mem hm1 hmx) ((RotorAggregate.lt_hitTime_iff _ _ m).2 fun t ht => ?_)
    rcases ht.lt_or_eq with h | h
    · exact hmD t h
    · rw [h, hmx]
      exact hyz
  · intro h
    have hne : hitTime {y} (fun n => G.walkPath y ω (n + 1)) ≠ ⊤ := by
      intro htop
      rw [returnTime, htop, top_add] at h
      exact not_top_lt h
    obtain ⟨j, hj, hjeq⟩ := hitT_attain _ _ hne
    have hret : returnTime {y} (G.walkPath y ω) = ((j + 1 : ℕ) : ℕ∞) := by
      rw [returnTime, hjeq]
      norm_cast
    have hbefore := ((hitT_eq_nat_iff _ _ j).1 hjeq).2
    rw [hret] at h
    have havoid := (RotorAggregate.lt_hitTime_iff _ _ _).1 h
    refine ⟨j + 1, by omega, hj, fun t ht1 ht2 htx => ?_, fun t ht => havoid t ht.le⟩
    obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    exact hbefore i (by omega) htx

omit [DecidableEq V] in
theorem dipole_measurable_returnTime (x y : V) :
    Measurable fun ω => returnTime {y} (G.walkPath x ω) := by
  have hsh : Measurable fun p : ℕ → V => fun n => p (n + 1) :=
    measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  have h1 : Measurable fun ω => hitTime {y} (fun n => G.walkPath x ω (n + 1)) :=
    (measurable_hitTime {y}).comp (hsh.comp (measurable_walkPath G x))
  exact (measurable_of_countable fun t : ℕ∞ => t + 1).comp h1

omit [DecidableEq V] in
/-- Events comparing two measurable `ℕ∞`-valued functions of the walk are measurable. -/
theorem dipole_measurableSet_rel {f g : (ℕ → ℝ) → ℕ∞} (hf : Measurable f) (hg : Measurable g)
    (r : ℕ∞ → ℕ∞ → Prop) : MeasurableSet {ω | r (f ω) (g ω)} :=
  (hf.prodMk hg) (Set.to_countable {q : ℕ∞ × ℕ∞ | r q.1 q.2}).measurableSet

omit [DecidableEq V] in
/-- Recurrence: from `y` the walk almost surely returns to `y` or hits `z` (solution line 4945), so
`P_y{τ_y^+ < τ_z} + P_y{τ_z < τ_y^+} = 1`. -/
theorem dipole_exc_add (y z : V) (hyz : y ≠ z) (hrec : G.IsRecurrentAt y) :
    driverLaw (⋃ m, Polya.exc G y {z} m) +
      driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)} = 1 := by
  rw [dipole_iUnion_exc G y z hyz]
  have hz := (measurable_hitTime ({z} : Set V)).comp (measurable_walkPath G y)
  have hr := dipole_measurable_returnTime G y y
  have hB : MeasurableSet {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)} :=
    dipole_measurableSet_rel hz hr (· < ·)
  have hdis : Disjoint {ω | returnTime {y} (G.walkPath y ω) < hitTime {z} (G.walkPath y ω)}
      {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)} :=
    Set.disjoint_left.2 fun _ h1 h2 => lt_asymm (α := ℕ∞) h1 h2
  rw [← measure_union hdis hB]
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath y ω k = y} := Eq.symm hrec
    _ ≤ _ := measure_mono fun ω ⟨k, hk1, hky⟩ => by
      have hle : returnTime {y} (G.walkPath y ω) ≤ k := returnTime_le_of_mem hk1 hky
      have hne : returnTime {y} (G.walkPath y ω) ≠ hitTime {z} (G.walkPath y ω) := by
        intro heq
        have hfin : hitTime {y} (fun n => G.walkPath y ω (n + 1)) ≠ ⊤ := by
          intro htop
          rw [returnTime, htop, top_add] at hle
          exact absurd hle (by simp)
        obtain ⟨j, hj, hjeq⟩ := hitT_attain _ _ hfin
        have hret : returnTime {y} (G.walkPath y ω) = ((j + 1 : ℕ) : ℕ∞) := by
          rw [returnTime, hjeq]
          norm_cast
        rw [hret] at heq
        have hzj := ((hitT_eq_nat_iff _ _ _).1 heq.symm).1
        have hyj : G.walkPath y ω (j + 1) = y := hj
        exact hyz (hyj.symm.trans hzj)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl h
      · exact Or.inr h

omit [DecidableEq V] in
/-- From `y`, the expected number of visits to `y` before hitting `z` is `1 / e`, `e = P_y{τ_z < τ_y^+}`
(solution lines 4945-4948). -/
theorem dipole_visits_start (y z : V) (hyz : y ≠ z) (hrec : G.IsRecurrentAt y) :
    ∑' j, driverLaw {ω | G.walkPath y ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath y ω)} =
      (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)})⁻¹ := by
  rw [dipole_visits_eq_tsum_pow G y {z} (by simpa using hyz), ENNReal.tsum_geometric]
  congr 1
  have h := dipole_exc_add G y z hyz hrec
  exact ENNReal.sub_eq_of_eq_add (measure_ne_top _ _) (by rw [add_comm, h])

omit [Countable V] in
/-- The escape probability `e = P_y{τ_z < τ_y^+}` is positive on a connected graph. -/
theorem dipole_escape_pos (hc : G.IsStronglyConnected) (hdeg : ∀ v, 0 < G.deg v) (y z : V) (hyz : y ≠ z) :
    0 < driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)} := by
  refine lt_of_lt_of_le (Polya.hit_before_return_pos G hdeg hc hyz) (measure_mono fun ω => ?_)
  rintro ⟨n, hn1, hnz, hny⟩
  show hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)
  have h1 : hitTime {z} (G.walkPath y ω) ≤ n := hitT_le_of_mem _ _ n hnz
  have h2 : (n : ℕ∞) ≤ hitTime {y} (fun k => G.walkPath y ω (k + 1)) :=
    hitT_ge_of_forall _ _ n fun j hj => by
      by_contra hlt
      exact hny (j + 1) (by omega) (by omega) hj
  have h3 : ((n + 1 : ℕ) : ℕ∞) ≤ returnTime {y} (G.walkPath y ω) := by
    unfold returnTime
    push_cast
    exact add_le_add h2 le_rfl
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self n) h3)

/-- The number of visits to `y` before hitting `z` along a path. -/
noncomputable def dipoleCount (y z : V) (p : ℕ → V) : ℝ≥0∞ :=
  ∑' j : ℕ, {q : ℕ → V | q j = y ∧ (j : ℕ∞) < hitTime {z} q}.indicator 1 p

omit [DecidableEq V] in
theorem dipole_mset_count (y z : V) (j : ℕ) :
    MeasurableSet {q : ℕ → V | q j = y ∧ (j : ℕ∞) < hitTime {z} q} := by
  rw [Set.setOf_and]
  exact (measurable_pi_apply j (measurableSet_singleton y)).inter
    ((measurable_hitTime {z}) (Set.to_countable {t : ℕ∞ | (j : ℕ∞) < t}).measurableSet)

omit [DecidableEq V] in
theorem dipole_measurable_count (y z : V) : Measurable (dipoleCount (V := V) y z) := by
  have h : ∀ j, Measurable ({q : ℕ → V | q j = y ∧ (j : ℕ∞) < hitTime {z} q}.indicator
      (1 : (ℕ → V) → ℝ≥0∞)) := fun j => measurable_one.indicator (dipole_mset_count y z j)
  have e : dipoleCount (V := V) y z = fun p => ⨆ N, ∑ j ∈ Finset.range N,
      {q : ℕ → V | q j = y ∧ (j : ℕ∞) < hitTime {z} q}.indicator (1 : (ℕ → V) → ℝ≥0∞) p := by
    funext p
    exact ENNReal.tsum_eq_iSup_nat
  rw [e]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun j _ => h j

omit [DecidableEq V] in
/-- The expected number of visits is the series of the visit probabilities. -/
theorem dipole_lintegral_count (x y z : V) :
    ∫⁻ ω, dipoleCount y z (G.walkPath x ω) ∂driverLaw =
      ∑' j, driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)} := by
  have hm : ∀ j, Measurable fun ω => {q : ℕ → V | q j = y ∧ (j : ℕ∞) < hitTime {z} q}.indicator
      (1 : (ℕ → V) → ℝ≥0∞) (G.walkPath x ω) := fun j =>
    (measurable_one.indicator (dipole_mset_count y z j)).comp (measurable_walkPath G x)
  unfold dipoleCount
  rw [lintegral_tsum fun j => (hm j).aemeasurable]
  refine tsum_congr fun j => ?_
  rw [← lintegral_indicator_one (dipole_measurableSet_visit G x y {z} j)]
  rfl

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The visits to `y` before `τ_z` happen after `τ_y`; they vanish off `{τ_y < τ_z}`, and on it they are the visits
of the path after `τ_y` (solution lines 4945-4947). -/
theorem dipole_count_eq (y z : V) (p : ℕ → V) :
    dipoleCount y z p = {q : ℕ → V | hitTime {y} q < hitTime {z} q}.indicator
      (fun q => dipoleCount y z (fun n => q ((hitTime {y} q).toNat + n))) p := by
  by_cases h : hitTime {y} p < hitTime {z} p
  · rw [Set.indicator_of_mem (show p ∈ {q : ℕ → V | hitTime {y} q < hitTime {z} q} from h)]
    obtain ⟨s, hs, hseq⟩ := hitT_attain _ _ (ne_top_of_lt h)
    have hbefore := ((hitT_eq_nat_iff _ _ s).1 hseq).2
    rw [hseq] at h
    have hsz := (RotorAggregate.lt_hitTime_iff _ _ _).1 h
    simp only [hseq, ENat.toNat_coe]
    unfold dipoleCount
    rw [← Summable.sum_add_tsum_nat_add' (k := s) ENNReal.summable]
    have h0 : ∑ i ∈ Finset.range s, {q : ℕ → V | q i = y ∧ (i : ℕ∞) < hitTime {z} q}.indicator
        (1 : (ℕ → V) → ℝ≥0∞) p = 0 := Finset.sum_eq_zero fun i hi =>
      Set.indicator_of_notMem (fun hmem => hbefore i (Finset.mem_range.1 hi) hmem.1) _
    rw [h0, zero_add]
    refine tsum_congr fun i => ?_
    have hiff : (p (i + s) = y ∧ ((i + s : ℕ) : ℕ∞) < hitTime {z} p) ↔
        (p (s + i) = y ∧ (i : ℕ∞) < hitTime {z} (fun n => p (s + n))) := by
      rw [RotorAggregate.lt_hitTime_iff, RotorAggregate.lt_hitTime_iff, add_comm i s]
      refine and_congr_right fun _ => ⟨fun h t ht => h (s + t) (by omega), fun h t ht => ?_⟩
      by_cases hts : t ≤ s
      · exact hsz t hts
      · have := h (t - s) (by omega)
        rwa [show s + (t - s) = t by omega] at this
    by_cases hmem : p (i + s) = y ∧ ((i + s : ℕ) : ℕ∞) < hitTime {z} p
    · rw [Set.indicator_of_mem (show p ∈ {q : ℕ → V | q (i + s) = y ∧ ((i + s : ℕ) : ℕ∞) < hitTime {z} q} from hmem),
        Set.indicator_of_mem (show (fun n => p (s + n)) ∈ {q : ℕ → V | q i = y ∧ (i : ℕ∞) < hitTime {z} q} from
          hiff.1 hmem)]
      rfl
    · rw [Set.indicator_of_notMem (show p ∉ {q : ℕ → V | q (i + s) = y ∧ ((i + s : ℕ) : ℕ∞) < hitTime {z} q} from
          hmem),
        Set.indicator_of_notMem (show (fun n => p (s + n)) ∉ {q : ℕ → V | q i = y ∧ (i : ℕ∞) < hitTime {z} q} from
          fun h' => hmem (hiff.2 h'))]
  · rw [Set.indicator_of_notMem (show p ∉ {q : ℕ → V | hitTime {y} q < hitTime {z} q} from h)]
    unfold dipoleCount
    refine ENNReal.tsum_eq_zero.2 fun j => Set.indicator_of_notMem (fun hmem => h ?_) _
    exact lt_of_le_of_lt (hitT_le_of_mem _ _ j hmem.1) hmem.2

omit [DecidableEq V] in
/-- (a): the expected number of visits to `y` before hitting `z`, from `x`, is `P_x{τ_y < τ_z} / e` (solution lines
4945-4952), by the strong Markov property at `τ_y`. -/
theorem dipole_visits (y z : V) (hyz : y ≠ z) (hrec : G.IsRecurrentAt y) (x : V) :
    ∑' j, driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)} =
      driverLaw {ω | hitTime {y} (G.walkPath x ω) < hitTime {z} (G.walkPath x ω)} *
        (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)})⁻¹ := by
  rw [← dipole_visits_start G y z hyz hrec, ← dipole_lintegral_count G x y z, ← dipole_lintegral_count G y y z]
  set E : Set (ℕ → V) := {q | hitTime {y} q < hitTime {z} q} with hE
  set S : Set (ℕ → ℝ) := {ω | G.walkPath x ω ∈ E ∧ hitTime {y} (G.walkPath x ω) < ⊤} with hS
  have hSE : S = {ω | hitTime {y} (G.walkPath x ω) < hitTime {z} (G.walkPath x ω)} := by
    ext ω
    exact ⟨fun h => h.1, fun h => ⟨h, (ne_top_of_lt h).lt_top⟩⟩
  have hSm : MeasurableSet S := by
    rw [hSE]
    exact dipole_measurableSet_rel ((measurable_hitTime {y}).comp (measurable_walkPath G x))
      ((measurable_hitTime {z}).comp (measurable_walkPath G x)) (· < ·)
  have hEdec : ∀ p p' (k : ℕ), hitTime {y} p = k → (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E := by
    intro p p' k hk hpp hp
    have hk' : hitTime {y} p' = k := isPathStoppingTimeENat_hitTime {y} p p' k hk hpp
    show hitTime {y} p' < hitTime {z} p'
    have hp' : hitTime {y} p < hitTime {z} p := hp
    rw [hk] at hp'
    rw [hk', RotorAggregate.lt_hitTime_iff]
    intro t ht
    rw [← hpp t ht]
    exact (RotorAggregate.lt_hitTime_iff _ _ _).1 hp' t ht
  have hSM := G.lintegral_strongMarkov x (isPathStoppingTimeENat_hitTime {y}) E hEdec (dipoleCount y z)
    (dipole_measurable_count y z)
  -- `X_{τ_y} = y` on `S`
  have hXT : ∀ ω ∈ S, G.walkPath x ω (hitTime {y} (G.walkPath x ω)).toNat = y := by
    intro ω hω
    obtain ⟨s, hs, hseq⟩ := hitT_attain _ _ (hω.2.ne)
    rw [hseq, ENat.toNat_coe]
    exact hs
  calc ∫⁻ ω, dipoleCount y z (G.walkPath x ω) ∂driverLaw
      = ∫⁻ ω, S.indicator (fun ω => dipoleCount y z
          (fun n => G.walkPath x ω ((hitTime {y} (G.walkPath x ω)).toNat + n))) ω ∂driverLaw := by
        refine lintegral_congr fun ω => ?_
        rw [dipole_count_eq y z (G.walkPath x ω), hSE]
        rfl
    _ = ∫⁻ ω in S, dipoleCount y z
          (fun n => G.walkPath x ω ((hitTime {y} (G.walkPath x ω)).toNat + n)) ∂driverLaw :=
        lintegral_indicator hSm _
    _ = ∫⁻ ω in S, ∫⁻ ω', dipoleCount y z
          (G.walkPath (G.walkPath x ω (hitTime {y} (G.walkPath x ω)).toNat) ω') ∂driverLaw ∂driverLaw := hSM
    _ = ∫⁻ _ in S, ∫⁻ ω', dipoleCount y z (G.walkPath y ω') ∂driverLaw ∂driverLaw :=
        setLIntegral_congr_fun hSm fun ω hω => by rw [hXT ω hω]
    _ = _ := by
        rw [setLIntegral_const, hSE, mul_comm]


end LaplacianGrowth.Dipole
