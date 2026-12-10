import LaplacianGrowth.Divisible.PoissonClocksChainBound
import LaplacianGrowth.Divisible.Thorough
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Poisson clocks (`E.poisson2`): what holds almost surely

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 486-491: the bound of the display of lines 483-488 tends to
`0`, "and taking a countable union over `v₀ ∈ V` and positive integer upper bounds for `t₀`" (lines 489-490), almost
surely for every `v₀` and every positive integer `n` there is `N` such that `A_N(v₀, n)` does not occur
(`ae_backwardChain`). "Almost surely no two clocks ring simultaneously" (line 491, `ae_ringTime_ne`). FILL: almost
surely the increments of the clocks are positive (`ae_increment_pos`), so that the ring times of a clock are positive
and increasing (lines 164-166).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

universe u

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- The event `A_N(v₀, t₀)` (`E.poisson2`, 65beea4 lines 479-482): there are clock rings `t₀ > t_1 > ⋯ > t_N > 0` at vertices
`v_1, …, v_N` with `v_j = v_{j-1}` or `v_j ∼ v_{j-1}` for `1 ≤ j ≤ N`. -/
def backwardChain (v₀ : V) (t₀ : ℝ) (N : ℕ) : Set (V × ℕ → ℝ) :=
  {ω | ∃ (w : Fin (N + 1) → V) (τ : Fin (N + 1) → ℝ), w 0 = v₀ ∧ τ 0 = t₀ ∧ StrictAnti τ ∧
    0 < τ (Fin.last N) ∧ ∀ j : Fin N, (∃ k : ℕ, 1 ≤ k ∧ τ j.succ = ringTime ω (w j.succ) k) ∧
      (w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ))}

/-- What holds almost surely for the clocks (`E.poisson2`, 65beea4 lines 486-491): the increments are positive, and for every
vertex `v₀` and every positive integer upper bound `n + 1` for `t₀` some `A_N(v₀, n + 1)` does not occur. -/
def IsGoodClocks (ω : V × ℕ → ℝ) : Prop :=
  (∀ v j, 0 < ω (v, j)) ∧ ∀ (v₀ : V) (n : ℕ), ∃ N, ω ∉ backwardChain G v₀ ((n : ℝ) + 1) N

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [DecidableEq V] in
/-- FILL (`E.poisson`, 65beea4 lines 164-166): almost surely the increments of the clocks are positive. -/
lemma ae_increment_pos [Countable V] (hν : ν = expMeasure 1) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), ∀ v j, 0 < ω (v, j) := by
  subst hν
  have h0 : ∀ᵐ x ∂(expMeasure 1), (0 : ℝ) < x := by
    rw [ae_iff]
    refine measure_mono_null (t := Iic (0 : ℝ)) (fun x hx => not_lt.1 hx) ?_
    rw [← ofReal_cdf, cdf_expMeasure_eq one_pos]
    simp
  rw [ae_all_iff]
  intro v
  rw [ae_all_iff]
  intro j
  exact (measurePreserving_eval_infinitePi (fun _ : V × ℕ => expMeasure 1) (v, j)).quasiMeasurePreserving.ae h0

/-- `E.poisson2`, 65beea4 lines 483-491: the bound `(deg_max + 1)^N t₀^N / N!` tends to `0`, so almost surely, for every `v₀` and
every positive integer upper bound for `t₀`, some `A_N(v₀, t₀)` does not occur (a countable union over `v₀ ∈ V` and
the integers). -/
theorem ae_backwardChain [Countable V] {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (hν : ν = expMeasure 1) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), ∀ (v₀ : V) (n : ℕ), ∃ N, ω ∉ backwardChain G v₀ ((n : ℝ) + 1) N := by
  rw [ae_all_iff]
  intro v₀
  rw [ae_all_iff]
  intro n
  rw [ae_iff]
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle : ∀ N, iidLaw (V × ℕ) ν {ω | ¬ ∃ N, ω ∉ backwardChain G v₀ ((n : ℝ) + 1) N} ≤
      ENNReal.ofReal ((((D : ℝ) + 1) * ((n : ℝ) + 1)) ^ N / (N.factorial : ℝ)) := by
    intro N
    refine (measure_mono fun ω hω => ?_).trans
      ((measure_backward_chain_le G hD ν hν v₀ hn N).trans_eq (by rw [mul_pow]))
    by_contra h
    exact hω ⟨N, h⟩
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal ((((D : ℝ) + 1) * ((n : ℝ) + 1)) ^ N / (N.factorial : ℝ)))
      atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      (FloorSemiring.tendsto_pow_div_factorial_atTop (((D : ℝ) + 1) * ((n : ℝ) + 1)))
    rwa [ENNReal.ofReal_zero] at h
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' hlim hle)

/-- `E.poisson2`, 65beea4 line 491: "Almost surely no two clocks ring simultaneously", for two rings at different vertices. -/
theorem ae_ringTime_ne (hν : ν = expMeasure 1) {v v' : V} (hvv : v ≠ v') (k k' : ℕ) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), ringTime ω v (k + 1) ≠ ringTime ω v' k' := by
  haveI := BoundedDegree.iidLaw_isProbabilityMeasure (V := V × ℕ) ν
  have hatom : ∀ c : ℝ, ν {c} = 0 := fun c => by
    rw [hν]
    exact (withDensity_absolutelyContinuous volume (exponentialPDF 1)) (measure_singleton c)
  set A : Set (ℝ × (V × ℕ → ℝ)) := {p | p.1 + ringGap p.2 v 1 k = ringTime p.2 v' k'} with hA
  have hAm : MeasurableSet A :=
    measurableSet_eq_fun (measurable_fst.add ((measurable_ringGap v 1 k).comp measurable_snd))
      ((measurable_ringTime v' k').comp measurable_snd)
  have hrt : ∀ ω : V × ℕ → ℝ, ringTime ω v (k + 1) = ω (v, 0) + ringGap ω v 1 k := fun ω => by
    have h := ringTime_add ω v 0 (k + 1)
    rw [Nat.zero_add] at h
    rw [h, ringGap_succ']
    simp [ringTime]
  have hind : Measurable fun p : ℝ × (V × ℕ → ℝ) => A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) p :=
    measurable_one.indicator hAm
  have hSm : MeasurableSet {ω : V × ℕ → ℝ | (ω (v, 0), ω) ∈ A} :=
    ((measurable_pi_apply (v, 0)).prodMk measurable_id) hAm
  have h1 : iidLaw (V × ℕ) ν {ω | (ω (v, 0), ω) ∈ A} =
      ∫⁻ ω, A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (ω (v, 0), ω) ∂(iidLaw (V × ℕ) ν) := by
    rw [← lintegral_indicator_one hSm]
    rfl
  have h2 : ∀ ω : V × ℕ → ℝ,
      ∫⁻ ω', A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (ω' (v, 0), ω) ∂(iidLaw (V × ℕ) ν) = 0 := fun ω => by
    have hc := lintegral_coord ν (v, 0) (h := fun s => A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (s, ω))
      (hind.comp measurable_prodMk_right)
    have hsub : ∀ s : ℝ, A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (s, ω) ≤
        ({ringTime ω v' k' - ringGap ω v 1 k} : Set ℝ).indicator 1 s := by
      intro s
      by_cases hs : (s, ω) ∈ A
      · have h3 : s + ringGap ω v 1 k = ringTime ω v' k' := hs
        have h4 : s ∈ ({ringTime ω v' k' - ringGap ω v 1 k} : Set ℝ) := by
          rw [mem_singleton_iff]
          linarith
        rw [indicator_of_mem hs, indicator_of_mem h4]
        exact le_of_eq rfl
      · rw [indicator_of_notMem hs]
        exact bot_le
    refine nonpos_iff_eq_zero.1 (hc.le.trans ((lintegral_mono hsub).trans ?_))
    rw [lintegral_indicator_one (measurableSet_singleton _)]
    exact (hatom _).le
  rw [ae_iff]
  have hset : {ω : V × ℕ → ℝ | ¬ ringTime ω v (k + 1) ≠ ringTime ω v' k'} = {ω | (ω (v, 0), ω) ∈ A} := by
    ext ω
    simp [hA, hrt]
  have h3 : ∫⁻ ω, A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (ω (v, 0), ω) ∂(iidLaw (V × ℕ) ν) =
      ∫⁻ ω, ∫⁻ ω', A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (ω' (v, 0), ω)
        ∂(iidLaw (V × ℕ) ν) ∂(iidLaw (V × ℕ) ν) := by
    refine lintegral_infinitePi_of_dependsOn ν (X := fun ω => ω (v, 0))
      (Ψ := fun s ω => A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (s, ω)) (measurable_pi_apply _) hind
      (S := {(v, 0)})
      (T := ((Finset.range k).image fun j => (v, 1 + j)) ∪ (Finset.range k').image fun j => (v', j)) ?_ ?_ ?_
    · exact fun a b h => h (v, 0) (by simp)
    · intro s a b hab
      have e1 : ringGap a v 1 k = ringGap b v 1 k :=
        dependsOn_ringGap v 1 k fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hi)))
      have e2 : ringTime a v' k' = ringTime b v' k' :=
        dependsOn_ringTime v' k' fun i hi => hab i (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 hi)))
      have hiff : (s, a) ∈ A ↔ (s, b) ∈ A := by
        show (s + ringGap a v 1 k = ringTime a v' k') ↔ (s + ringGap b v 1 k = ringTime b v' k')
        rw [e1, e2]
      show A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (s, a) = A.indicator (1 : ℝ × (V × ℕ → ℝ) → ℝ≥0∞) (s, b)
      by_cases hb : (s, b) ∈ A
      · rw [indicator_of_mem (hiff.2 hb), indicator_of_mem hb]
        rfl
      · rw [indicator_of_notMem (fun h => hb (hiff.1 h)), indicator_of_notMem hb]
    · rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_singleton] at hp
      subst hp
      rcases Finset.mem_union.1 hp' with h3 | h3
      · obtain ⟨j, _, h4⟩ := Finset.mem_image.1 h3
        have h5 : 1 + j = 0 := (Prod.ext_iff.1 h4).2
        omega
      · obtain ⟨j, _, h4⟩ := Finset.mem_image.1 h3
        exact hvv (Prod.ext_iff.1 h4).1.symm
  rw [hset, h1, h3]
  simp [h2]

/-- `E.poisson2`, 65beea4 lines 486-491: almost surely the clocks are as in `IsGoodClocks`. -/
theorem ae_isGoodClocks (hc : G.IsStronglyConnected) {D : ℕ} (hD : ∀ v, G.deg v ≤ D) (hν : ν = expMeasure 1) :
    ∀ᵐ ω ∂(iidLaw (V × ℕ) ν), IsGoodClocks G ω := by
  haveI : Countable V := Digraph.countable_of_isStronglyConnected G hc
  filter_upwards [ae_increment_pos ν hν, ae_backwardChain G ν hD hν] with ω h1 h2
  exact ⟨h1, h2⟩

end LaplacianGrowth.PoissonClocks
