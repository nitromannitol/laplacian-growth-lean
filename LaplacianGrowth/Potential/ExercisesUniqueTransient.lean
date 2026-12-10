import LaplacianGrowth.Potential.ExercisesUniqueGreen
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic

/-!
# Harmonic measure in the transient case (`x.transient-harmonic-measure`)

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.transient-harmonic-measure` (lines 3326-3357),
solution `chapter-solutions.tex` lines 2741-2800. Simple random walk from `y` is `(zd d).walkPath y` under `driverLaw`,
`τ_K` is `Digraph.hitTime K` and `τ_K^+` is `Digraph.returnTime K`. The steps of the printed solution, in order:

* Lines 2742-2750: `𝒢(y) → 0` and `𝒢(y - v)/𝒢(y) → 1` as `|y| → ∞`, from `t.greenasymp`
  (`ExercisesUniqueGreen.tendsto_zdGreen_zero`, `HighDimHarmonic.tendsto_zdGreen_sub_div`).
* (a), lines 2752-2761: the strong Markov property at the first visit to `x` gives
  `P_y{τ_x < ∞} = 𝒢(y - x)/𝒢(0)` (`hitProb_point_mul_zdGreen_zero`), which bounds `P_y{X_{τ_K} = x}`
  (`zdHitProb_le_hitProb_point`) and tends to `0` (`tendsto_zdHitProb_zero`).
* (b), lines 2764-2783: the reversal of the paths from `y` that first hit `K` at `x`, and the splitting of the visits to
  `y` at `τ_K^+`, give
  `P_y{X_{τ_K} = x} = 2d [𝒢(y - x) - ∑_{v ∈ K} P_x{τ_K^+ < ∞, X_{τ_K^+} = v} 𝒢(y - v)]`. This display, by the same
  argument (reversal at a fixed time, `HighDimHarmonic.hitTime_reversal`; summing over the paths; strong Markov
  splitting at `τ_K^+`), is the library lemma `HighDimHarmonic.zdHitProb_eq` (`p.hd-harmonic`(b) of the chapter on
  external DLA proves the same display, lines 753-765 there).
* (b), lines 2784-2791: dividing by `2d 𝒢(y)`, `eq:solution-transient-limit`:
  `P_y{X_{τ_K} = x}/(2d 𝒢(y)) → 1 - P_x{τ_K^+ < ∞} = esc_K(x)` (`tendsto_zdHitProb_div`).
* (b), lines 2793-2797: `cap(K) > 0`: if every escape probability vanished, the strong Markov property at the successive
  returns would give infinitely many visits to `K` (`driverLaw_le_visits_eq_one`), which contradicts transience
  (`lintegral_visits_ne_top`); `zdCap_pos`.
* (b), lines 2797-2799: summing `eq:solution-transient-limit` over `x ∈ K` gives
  `P_y{τ_K < ∞}/(2d 𝒢(y)) → cap(K)` (`zdHitFiniteProb_eq_sum_zdHitProb`, `tendsto_zdHitFiniteProb_div`), and dividing
  the two limits proves (b) (`tendsto_conditional`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesUniqueTransient

open ExternalDLA.HighDimHarmonic

variable {d : ℕ}

/-! ### Part (a) (solution lines 2752-2761) -/

/-- Solution lines 2752-2755: by the strong Markov property at the first visit to `x`, the expected number of visits
to `x` by a walk from `y`, `2d 𝒢(x - y)`, is `P_y{τ_x < ∞}` times the expected number of visits to `x` by a walk from
`x`, `2d 𝒢(0)`: `P_y{τ_x < ∞} 𝒢(0) = 𝒢(x - y)`. -/
theorem hitProb_point_mul_zdGreen_zero (hd : 3 ≤ d) (x y : Fin d → ℤ) :
    (driverLaw {ω | Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤}).toReal * zdGreen d 0 =
      zdGreen d (x - y) := by
  have hT := Digraph.isPathStoppingTimeENat_hitTime ({x} : Set (Fin d → ℤ))
  have h := tsum_walk_prob_split y x hT
  rw [tsum_walk_prob_eq hd] at h
  -- the walk is not at `x` before `τ_x`
  have h0 : ∀ j : ℕ, driverLaw {ω | (zd d).walkPath y ω j = x ∧
      (j : ℕ∞) < Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω)} = 0 := by
    intro j
    convert measure_empty (μ := driverLaw)
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
    exact fun hj => Digraph.hitT_le_of_mem _ _ j (Set.mem_singleton_iff.2 hj)
  simp only [h0, tsum_zero, zero_add, Set.mem_univ, true_and] at h
  have hS : MeasurableSet {ω | Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤} := by
    simpa using (zd d).walkSM_measurableSet_stopFinite y hT Set.univ (fun _ _ _ _ _ h => h)
  -- on `{τ_x < ∞}`, `X_{τ_x} = x`
  have hcongr : ∀ ω ∈ {ω | Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤},
      ∑' k, driverLaw {ω' | (zd d).walkPath ((zd d).walkPath y ω
        (Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat) ω' k = x} =
      ENNReal.ofReal (2 * d * zdGreen d 0) := by
    intro ω hω
    have hlt : Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤ := hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hlt.ne
    rw [hjeq, ENat.toNat_coe, Set.mem_singleton_iff.1 hj, tsum_walk_prob_eq hd, sub_self]
  rw [setLIntegral_congr_fun hS hcongr, setLIntegral_const] at h
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hG : ∀ v, 0 ≤ 2 * d * zdGreen d v := fun v =>
    mul_nonneg hdpos.le ((KilledGreen.crude_potential d hd).1 _).le
  have hreal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (hG _), ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG _)] at hreal
  have e : 2 * d * zdGreen d (x - y) = 2 * d * ((driverLaw {ω | Digraph.hitTime ({x} : Set (Fin d → ℤ))
      ((zd d).walkPath y ω) < ⊤}).toReal * zdGreen d 0) := by rw [hreal]; ring
  exact (mul_left_cancel₀ hdpos.ne' e).symm

/-- Solution lines 2757-2760: `P_y{X_{τ_K} = x} ≤ P_y{τ_x < ∞}` (a walk that enters `K` at `x` visits `x`). -/
theorem zdHitProb_le_hitProb_point (K : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    zdHitProb d K y x ≤
      (driverLaw {ω | Digraph.hitTime ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤}).toReal := by
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  obtain ⟨hne, hx⟩ := hω
  have h := Digraph.hitT_le_of_mem ({x} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) _ (Set.mem_singleton_iff.2 hx)
  exact lt_of_le_of_lt h (ENat.coe_lt_top _)

/-- `x.transient-harmonic-measure`(a) (solution lines 2752-2761):
`P_y{X_{τ_K} = x} ≤ P_y{τ_x < ∞} = 𝒢(y - x)/𝒢(0) → 0` as `|y| → ∞`, since `𝒢 → 0` (lines 2742-2750). -/
theorem tendsto_zdHitProb_zero (hd : 3 ≤ d) (K : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    Tendsto (fun y => zdHitProb d K y x) cofinite (𝓝 0) := by
  have hd1 : 1 ≤ d := by omega
  have hG0 := (KilledGreen.crude_potential d hd).1 0
  have hlim : Tendsto (fun y : Fin d → ℤ => zdGreen d (y - x) / zdGreen d 0) cofinite (𝓝 0) := by
    simpa using ((ExercisesUniqueGreen.tendsto_zdGreen_zero hd).comp
      (sub_left_injective (b := x)).tendsto_cofinite).div_const (zdGreen d 0)
  refine squeeze_zero (fun y => ENNReal.toReal_nonneg) (fun y => ?_) hlim
  refine (zdHitProb_le_hitProb_point K x y).trans (le_of_eq ?_)
  rw [eq_div_iff hG0.ne', hitProb_point_mul_zdGreen_zero hd x y, zdGreen_sub_comm hd1]

/-! ### Part (b) (solution lines 2764-2799) -/

/-- `eq:solution-transient-limit` (solution lines 2784-2791): dividing the display of lines 2778-2783
(`HighDimHarmonic.zdHitProb_eq`) by `2d 𝒢(y)` and letting `|y| → ∞`, the limits `𝒢(y - v)/𝒢(y) → 1` (the sum over
`K` being finite) give `P_y{X_{τ_K} = x}/(2d 𝒢(y)) → 1 - P_x{τ_K^+ < ∞} = esc_K(x)`.
DIFFERENCE OF FORM (E-071): the path reversal of the solution is the body's
p.hd-harmonic (b), the same display, landed in kernel form via `kP_symm`. -/
theorem tendsto_zdHitProb_div (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ K) :
    Tendsto (fun y => zdHitProb d K y x / (2 * d * zdGreen d y)) cofinite (𝓝 (zdEsc d K x)) := by
  obtain ⟨r, hr⟩ : ∃ r : (Fin d → ℤ) → ℝ, ∀ z, r z =
      (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal :=
    ⟨_, fun z => rfl⟩
  have hsumr : ∑ z ∈ K, r z = 1 - zdEsc d K x := by
    simp only [hr]
    exact sum_returnProb_eq K hx
  have h2d : (2 * d : ℝ) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hnum : Tendsto (fun y => zdGreen d (y - x) / zdGreen d y -
      ∑ z ∈ K, zdGreen d (y - z) / zdGreen d y * r z) cofinite (𝓝 (zdEsc d K x)) := by
    have h := (tendsto_zdGreen_sub_div hd x).sub
      (tendsto_finsetSum K fun z _ => (tendsto_zdGreen_sub_div hd z).mul_const (r z))
    simp only [one_mul] at h
    rwa [hsumr, sub_sub_cancel] at h
  refine hnum.congr' ?_
  filter_upwards [K.eventually_cofinite_notMem] with y hy
  rw [zdHitProb_eq hd hx hy]
  simp only [← hr]
  rw [sub_div, Finset.mul_sum, Finset.sum_div]
  congr 1
  · exact (mul_div_mul_left _ _ h2d).symm
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [mul_div_mul_left _ _ h2d]
    ring

/-- The number of visits `∑_{n ≥ 0} 1{p_n ∈ K}` of a path `p` to `K`, in `ℝ≥0∞`. -/
noncomputable def visits (K : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) : ℝ≥0∞ :=
  ∑' n, K.indicator (fun _ => (1 : ℝ≥0∞)) (p n)

/-- Sanity: a path that starts in `K` visits `K` at least once. -/
example (K : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) (h : p 0 ∈ K) : 1 ≤ visits K p := by
  unfold visits
  calc (1 : ℝ≥0∞) = K.indicator (fun _ => (1 : ℝ≥0∞)) (p 0) := by rw [Set.indicator_of_mem h]
    _ ≤ _ := ENNReal.le_tsum (f := fun n => K.indicator (fun _ => (1 : ℝ≥0∞)) (p n)) 0

theorem measurable_visits (K : Set (Fin d → ℤ)) : Measurable (visits K) :=
  Measurable.tsum fun n =>
    (measurable_const.indicator (Set.to_countable K).measurableSet).comp (measurable_pi_apply n)

/-- A path that starts in `K` and returns to `K` at the time `t = τ_K^+ ≥ 1` visits `K` once more than its continuation
from time `t`: `1 + visits(p_{t+·}) ≤ visits(p)`. -/
theorem one_add_visits_shift_le {K : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (h0 : p 0 ∈ K)
    (ht : Digraph.returnTime K p < ⊤) :
    1 + visits K (fun n => p ((Digraph.returnTime K p).toNat + n)) ≤ visits K p := by
  have hne : Digraph.hitTime K (fun n => p (n + 1)) ≠ ⊤ := by
    intro h'
    unfold Digraph.returnTime at ht
    rw [h', top_add] at ht
    exact lt_irrefl _ ht
  obtain ⟨m, -, hmeq⟩ := Digraph.hitT_attain K _ hne
  have hT : (Digraph.returnTime K p).toNat = m + 1 := by
    unfold Digraph.returnTime
    rw [hmeq]
    exact_mod_cast ENat.toNat_coe (m + 1)
  rw [hT]
  unfold visits
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (f := fun n => K.indicator (fun _ => (1 : ℝ≥0∞)) (p n))
    (k := m + 1)]
  refine add_le_add ?_ (le_of_eq (tsum_congr fun n => by simp only [Nat.add_comm (m + 1) n]))
  calc (1 : ℝ≥0∞) = K.indicator (fun _ => (1 : ℝ≥0∞)) (p 0) := by rw [Set.indicator_of_mem h0]
    _ ≤ ∑ i ∈ Finset.range (m + 1), K.indicator (fun _ => (1 : ℝ≥0∞)) (p i) :=
        Finset.single_le_sum (f := fun i => K.indicator (fun _ => (1 : ℝ≥0∞)) (p i)) (fun _ _ => zero_le)
          (Finset.mem_range.2 (Nat.succ_pos m))

/-- Solution lines 2793-2797: if from every point of `K` the walk returns to `K` almost surely, then the strong Markov
property at the successive returns gives at least `k` visits to `K`, for every `k`, almost surely: by induction on
`k`, splitting at the first return `τ_K^+` (`Digraph.driverLaw_strongMarkov`), where the walk is in `K`.
FILL: the printed "infinitely many visits" is formalized as "at least `k` visits almost surely, for every `k`", the
successive returns being this induction at the first return. -/
theorem driverLaw_le_visits_eq_one (K : Set (Fin d → ℤ))
    (hret : ∀ x ∈ K, driverLaw {ω | Digraph.returnTime K ((zd d).walkPath x ω) < ⊤} = 1) :
    ∀ k : ℕ, ∀ x ∈ K, driverLaw {ω | (k : ℝ≥0∞) ≤ visits K ((zd d).walkPath x ω)} = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  intro k
  induction k with
  | zero => intro x _; simp
  | succ k ih =>
    intro x hx
    have hT := isPathStoppingTimeENat_returnTime K
    set B : Set (ℕ → Fin d → ℤ) := {p | (k : ℝ≥0∞) ≤ visits K p} with hB
    have hBm : MeasurableSet B := measurableSet_le measurable_const (measurable_visits K)
    have hsm := (zd d).driverLaw_strongMarkov x hT Set.univ (fun _ _ _ _ _ h => h) B hBm
    have hS : MeasurableSet {ω | (zd d).walkPath x ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧
        Digraph.returnTime K ((zd d).walkPath x ω) < ⊤} :=
      (zd d).walkSM_measurableSet_stopFinite x hT Set.univ (fun _ _ _ _ _ h => h)
    have hcongr : ∀ ω ∈ {ω | (zd d).walkPath x ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧
        Digraph.returnTime K ((zd d).walkPath x ω) < ⊤},
        driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω
          (Digraph.returnTime K ((zd d).walkPath x ω)).toNat) ω' ∈ B} = 1 :=
      fun ω hω => ih _ (mem_of_returnTime_lt_top hω.2)
    rw [setLIntegral_congr_fun hS hcongr, setLIntegral_const, one_mul] at hsm
    have hS1 : driverLaw {ω | (zd d).walkPath x ω ∈ (Set.univ : Set (ℕ → Fin d → ℤ)) ∧
        Digraph.returnTime K ((zd d).walkPath x ω) < ⊤} = 1 := by
      simpa using hret x hx
    refine le_antisymm prob_le_one ?_
    calc (1 : ℝ≥0∞) = _ := hS1.symm
      _ = _ := hsm.symm
      _ ≤ _ := ?_
    refine measure_mono fun ω hω => ?_
    obtain ⟨h1, -, h3⟩ := hω
    have h0 : (zd d).walkPath x ω 0 ∈ K := by simpa [Digraph.walkPath] using hx
    have h := one_add_visits_shift_le h0 h3
    show ((k + 1 : ℕ) : ℝ≥0∞) ≤ visits K ((zd d).walkPath x ω)
    calc ((k + 1 : ℕ) : ℝ≥0∞) = 1 + (k : ℝ≥0∞) := by push_cast; ring
      _ ≤ 1 + visits K (fun n => (zd d).walkPath x ω
            ((Digraph.returnTime K ((zd d).walkPath x ω)).toNat + n)) := add_le_add le_rfl h1
      _ ≤ _ := h

/-- "Transience" (solution line 2797): for `d ≥ 3` the expected number of visits to a finite set `K` by a walk from
`x` is finite, `∑_{v ∈ K} 2d 𝒢(v - x)` (`HighDimHarmonic.tsum_walk_prob_eq`). -/
theorem lintegral_visits_ne_top (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    ∫⁻ ω, visits (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ∂driverLaw ≠ ⊤ := by
  have hm : ∀ n, MeasurableSet {ω | (zd d).walkPath x ω n ∈ (K : Set (Fin d → ℤ))} := fun n =>
    (Digraph.measurable_walkPath_apply (zd d) x n) (Set.to_countable _).measurableSet
  unfold visits
  rw [lintegral_tsum (f := fun n ω => (K : Set (Fin d → ℤ)).indicator (fun _ => (1 : ℝ≥0∞))
      ((zd d).walkPath x ω n)) fun n => ((measurable_const.indicator (Set.to_countable _).measurableSet).comp
    (Digraph.measurable_walkPath_apply (zd d) x n)).aemeasurable]
  have hn : ∀ n, ∫⁻ ω, (K : Set (Fin d → ℤ)).indicator (fun _ => (1 : ℝ≥0∞)) ((zd d).walkPath x ω n) ∂driverLaw =
      ∑ v ∈ K, driverLaw {ω | (zd d).walkPath x ω n = v} := fun n => by
    have e1 : ∫⁻ ω, (K : Set (Fin d → ℤ)).indicator (fun _ => (1 : ℝ≥0∞)) ((zd d).walkPath x ω n) ∂driverLaw =
        driverLaw {ω | (zd d).walkPath x ω n ∈ (K : Set (Fin d → ℤ))} := by
      rw [← lintegral_indicator_one (hm n)]
      refine lintegral_congr fun ω => ?_
      by_cases h : (zd d).walkPath x ω n ∈ (K : Set (Fin d → ℤ))
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈ {ω | (zd d).walkPath x ω n ∈
          (K : Set (Fin d → ℤ))} from h)]
        rfl
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉ {ω | (zd d).walkPath x ω n ∈
          (K : Set (Fin d → ℤ))} from h)]
    have e2 : {ω | (zd d).walkPath x ω n ∈ (K : Set (Fin d → ℤ))} = ⋃ v ∈ K, {ω | (zd d).walkPath x ω n = v} := by
      ext ω
      simp
    rw [e1, e2, measure_biUnion_finset (f := fun v => {ω | (zd d).walkPath x ω n = v})
      (fun v _ v' _ hvv' => Set.disjoint_left.2 fun ω h h' => hvv' (h.symm.trans h'))
      fun v _ => (Digraph.measurable_walkPath_apply (zd d) x n) (measurableSet_singleton v)]
  rw [tsum_congr hn, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [tsum_walk_prob_eq hd]
  exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top

/-- Solution lines 2793-2797: `cap(K) > 0`. If `esc_K(x) = 0` for every `x ∈ K`, then from every point of `K` the walk
returns to `K` almost surely; the strong Markov property at the successive returns gives infinitely many visits to the
finite set `K` (`driverLaw_le_visits_eq_one`), so the expected number of visits is infinite, which contradicts
transience (`lintegral_visits_ne_top`). FILL: "contradicts transience" is formalized as the finiteness of the expected
number of visits to `K`, `∑_{v ∈ K} 2d 𝒢(v - x)`, against at least `k` visits almost surely for every `k`. -/
theorem zdCap_pos (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) : 0 < zdCap d K := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [zdCap_coe_finset]
  by_contra hlt
  have hle : ∑ x ∈ K, zdEsc d (K : Set (Fin d → ℤ)) x ≤ 0 := not_lt.1 hlt
  have h0 : ∀ x ∈ K, zdEsc d K x = 0 := fun x hx =>
    (Finset.sum_eq_zero_iff_of_nonneg fun z _ => zdEsc_nonneg _ z).1
      (le_antisymm hle (Finset.sum_nonneg fun z _ => zdEsc_nonneg _ z)) x hx
  -- from every point of `K` the walk returns to `K` almost surely
  have hret : ∀ x ∈ (K : Set (Fin d → ℤ)),
      driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} = 1 := by
    intro x hx
    have hm : MeasurableSet {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤} :=
      ((measurable_returnTime _).comp (Digraph.measurable_walkPath (zd d) x)) (measurableSet_singleton ⊤)
    have hz : driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤} = 0 := by
      have h := h0 x hx
      rw [zdEsc_of_mem hx, ENNReal.toReal_eq_zero_iff] at h
      exact h.resolve_right (measure_ne_top _ _)
    have hc : {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} =
        {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤}ᶜ := by
      ext ω
      simp [lt_top_iff_ne_top]
    rw [hc, prob_compl_eq_one_sub hm, hz, tsub_zero]
  obtain ⟨x, hx⟩ := hK
  -- infinitely many visits, almost surely
  have hall := driverLaw_le_visits_eq_one (K : Set (Fin d → ℤ)) hret
  have hae : ∀ᵐ ω ∂driverLaw, visits (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤ := by
    have hk : ∀ k : ℕ, ∀ᵐ ω ∂driverLaw, (k : ℝ≥0∞) ≤ visits (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) := by
      intro k
      have hmk : MeasurableSet {ω | (k : ℝ≥0∞) ≤ visits (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)} :=
        measurableSet_le measurable_const ((measurable_visits _).comp (Digraph.measurable_walkPath (zd d) x))
      exact ae_iff.2 ((prob_compl_eq_zero_iff hmk).2 (hall k x hx))
    filter_upwards [ae_all_iff.2 hk] with ω hω
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨k, hk⟩ := exists_nat_ge (r : ℝ)
    calc (r : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal hk
      _ ≤ _ := hω k
  apply lintegral_visits_ne_top hd K x
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

/-- `P_y{τ_K < ∞} = ∑_{x ∈ K} P_y{X_{τ_K} = x}` (solution line 2797, "summing over `x ∈ K`"; FILL: the event
`{τ_K < ∞}` is the disjoint union over the sites of `K` of `{τ_K < ∞, X_{τ_K} = x}`). -/
theorem zdHitFiniteProb_eq_sum_zdHitProb (K : Finset (Fin d → ℤ)) (y : Fin d → ℤ) :
    zdHitFiniteProb d K y = ∑ x ∈ K, zdHitProb d K y x := by
  have hT := Digraph.isPathStoppingTimeENat_hitTime (K : Set (Fin d → ℤ))
  have hXT : Measurable fun ω => (zd d).walkPath y ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat := by
    simpa using (zd d).walkSM_measurable_stopped y hT 0
  have hTm : MeasurableSet {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤} :=
    (((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) y)) (measurableSet_singleton ⊤)).compl
  have hm : ∀ x, MeasurableSet {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤ ∧
      (zd d).walkPath y ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat = x} := fun x =>
    hTm.inter (hXT (measurableSet_singleton x))
  have hU : {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤} =
      ⋃ x ∈ K, {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤ ∧
        (zd d).walkPath y ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat = x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    refine ⟨fun h => ⟨_, ?_, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ h
    rw [hjeq, ENat.toNat_coe]
    exact hj
  unfold zdHitFiniteProb zdHitProb
  rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, hU, measure_biUnion_finset
    (fun x _ x' _ hxx' => Set.disjoint_left.2 fun ω h h' => hxx' (h.2.symm.trans h'.2)) fun x _ => hm x]

/-- Solution lines 2797-2798: summing `eq:solution-transient-limit` over `x ∈ K`,
`P_y{τ_K < ∞}/(2d 𝒢(y)) → ∑_{x ∈ K} esc_K(x) = cap(K)`. -/
theorem tendsto_zdHitFiniteProb_div (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) :
    Tendsto (fun y => zdHitFiniteProb d K y / (2 * d * zdGreen d y)) cofinite (𝓝 (zdCap d K)) := by
  have h := tendsto_finsetSum K fun x hx => tendsto_zdHitProb_div hd K hx
  rw [← zdCap_coe_finset] at h
  refine h.congr fun y => ?_
  rw [zdHitFiniteProb_eq_sum_zdHitProb, Finset.sum_div]

/-- `x.transient-harmonic-measure`(b) (solution lines 2784-2799): dividing `eq:solution-transient-limit`
(`tendsto_zdHitProb_div`) by the limit `P_y{τ_K < ∞}/(2d 𝒢(y)) → cap(K)` (`tendsto_zdHitFiniteProb_div`), which is
positive (`zdCap_pos`), gives `P_y{X_{τ_K} = x | τ_K < ∞} → esc_K(x)/cap(K)`. -/
theorem tendsto_conditional (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) {x : Fin d → ℤ}
    (hx : x ∈ K) :
    Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite (𝓝 (zdEsc d K x / zdCap d K)) := by
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  refine ((tendsto_zdHitProb_div hd K hx).div (tendsto_zdHitFiniteProb_div hd K)
    (zdCap_pos hd K hK).ne').congr fun y => ?_
  have hc : 2 * d * zdGreen d y ≠ 0 := (mul_pos hdpos ((KilledGreen.crude_potential d hd).1 y)).ne'
  rw [Pi.div_apply, div_div_div_cancel_right₀ hc]

end LaplacianGrowth.ExercisesUniqueTransient
