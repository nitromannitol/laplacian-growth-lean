import LaplacianGrowth.Continuum.ExercisesBrownianInfinitySegmentLaw
import LaplacianGrowth.Continuum.ExercisesBrownianInfinityULift

/-!
# Harmonic measure from infinity: the two exercises (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The exercises `x.harmonic-measure-infinity` (chapter line 2762; solution `chapter-solutions.tex`, lines 1405-1438) and
`x.segment-harmonic-measure` (chapter line 2771; solution lines 1440-1483), each as one theorem whose statement is the
frozen statement (`Book/Statements/ContinuousPotentialExercisesBrownianInfinity.lean`), proved from
`ExercisesBrownianInfinity*` by the printed solutions.
-/

open MeasureTheory Filter Topology Metric Set
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

open LaplacianGrowth.Continuum.Brownian

/-- `x.harmonic-measure-infinity` (65beea4 chapter line 2762; solution lines 1405-1438). `h = exitFun F K` with `F` the
extension of `f` by `0` off `K` (FILL: measurable and bounded since `K` is compact; only the values on `K` enter).
`h` is harmonic off `K` (lines 1412-1416, `isMVHarmonicOn_exitFun`). `D = 𝔹̄(0, ρ)` contains `K` in its interior. For
`z ∉ D`, `h(z) = E_z[h(Z_{τ_{∂D}})] = u(ρ/z)` (lines 1417-1432, `exitFun_eq_outerPoisson`), and `u(ρ/z) → u(0)`
(lines 1432-1433, `exists_abs_exitFun_sub_lt`). By Fubini's theorem `u(0) = ∫ F dν` for `ν(A)` the average over
`w ∈ ∂D` of `P_w{Z_{τ_K} ∈ A}` (lines 1433-1437, `integral_harmonicMeasureInfty`), a probability measure on `K` since
`τ_K < ∞` almost surely (`harmonicMeasureInfty_compl`). The hypothesis `P_z{τ_K < ∞} = 1` is used for the process of
`exists_isPlanarBrownian_univ` (`ae_hit_of_prob_eq_one`). -/
theorem exists_harmonicMeasure_infinity :
  ∀ K : Set ℂ, IsCompact K →
    (∀ z ∉ K, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z K 0 ω < ⊤} = 1) →
    ∃ ν : Measure ℂ, IsProbabilityMeasure ν ∧ ν Kᶜ = 0 ∧
      ∀ f : ℂ → ℝ, ContinuousOn f K → ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            |(∫ ω in {ω | hittingAfter Z K 0 ω < ⊤}, f (stoppedValue Z (hittingAfter Z K 0) ω) ∂P) -
              ∫ y, f y ∂ν| < ε := by
  intro K hK hhit
  have hKc := hK.isClosed
  have hlaw : ∀ y ∉ K, ∀ᵐ w ∂brownianLaw, pathHit K (fun t => y + w t) < ⊤ ∧ hitPos K (fun t => y + w t) ∈ K := by
    intro y hy
    obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hcont⟩ := exists_isPlanarBrownian_univ.{u} y
    exact ae_hit_of_prob_eq_one hZ hm hcont hKc (hhit y hy P Z hZ hm hcont)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℂ)
  set ρ := max r 1 with hρdef
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hKρ : K ⊆ ball 0 ρ := hr.trans (ball_subset_ball (le_max_left _ _))
  have hsph : ∀ y : ℂ, ‖y‖ = ρ → y ∉ K := fun y hy hyK => by
    have := mem_ball_zero_iff.1 (hKρ hyK)
    rw [hy] at this
    exact lt_irrefl _ this
  have hhitθ : ∀ θ : ℝ, ∀ᵐ w ∂brownianLaw, pathHit K (fun t => startPt ρ θ + w t) < ⊤ ∧
      hitPos K (fun t => startPt ρ θ + w t) ∈ K := fun θ =>
    hlaw _ (hsph _ (mem_sphere_zero_iff_norm.1 (startPt_mem_sphere hρ θ)))
  refine ⟨harmonicMeasureInfty K ρ, isProbabilityMeasure_harmonicMeasureInfty K ρ,
    harmonicMeasureInfty_compl hKc hhitθ, fun f hf ε hε => ?_⟩
  classical
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  set F := K.piecewise f 0 with hFdef
  have hFm : Measurable F := hf.measurable_piecewise continuousOn_const hKc.measurableSet
  have hFC : ∀ y, |F y| ≤ max C 0 := fun y => by
    by_cases hy : y ∈ K
    · rw [hFdef, Set.piecewise_eq_of_mem _ _ _ hy, ← Real.norm_eq_abs]
      exact (hC y hy).trans (le_max_left _ _)
    · rw [hFdef, Set.piecewise_eq_of_notMem _ _ _ hy]
      simp
  obtain ⟨M, hM⟩ := exists_abs_exitFun_sub_lt hKc hFm hFC hρ hKρ hε
  refine ⟨M, fun z hz Ω _ P _ Z hZ hm hcont => ?_⟩
  have e1 : ∫ ω in {ω | hittingAfter Z K 0 ω < ⊤}, f (MeasureTheory.stoppedValue Z (hittingAfter Z K 0) ω) ∂P =
      ∫ ω in {ω | hittingAfter Z K 0 ω < ⊤}, F (MeasureTheory.stoppedValue Z (hittingAfter Z K 0) ω) ∂P :=
    setIntegral_congr_fun (measurableSet_hittingAfter_lt_top hm hcont hKc) fun ω hω =>
      (Set.piecewise_eq_of_mem _ _ _ (stoppedValue_hittingAfter_mem hcont hKc hω)).symm
  have hae : ∀ᵐ y ∂harmonicMeasureInfty K ρ, y ∈ K := mem_ae_iff.2 (harmonicMeasureInfty_compl hKc hhitθ)
  have e2 : ∫ y, f y ∂harmonicMeasureInfty K ρ = ∫ y, F y ∂harmonicMeasureInfty K ρ :=
    integral_congr_ae (hae.mono fun y hy => (Set.piecewise_eq_of_mem _ _ _ hy).symm)
  have hfin : ∀ θ : ℝ, ∀ᵐ w ∂brownianLaw, pathHit K (fun t => startPt ρ θ + w t) < ⊤ := fun θ =>
    (hhitθ θ).mono fun w hw => hw.1
  rw [e1, e2, setIntegral_exit_eq hZ hm hcont hKc hFm, integral_harmonicMeasureInfty K hfin hFm hFC]
  exact hM z hz

/-- `x.segment-harmonic-measure` (65beea4 chapter line 2771; solution lines 1440-1483). `φ(w) = ½(w + w⁻¹)` and its
inverse `ψ` (lines 1441-1447, `ExercisesBrownianInfinityJoukowski`). Brownian motion hits `[-1, 1]` almost surely
(lines 1449-1459, `measure_hit_segment_eq_one`: `l.harmonic-exit` on `D_R` with `1 - log|ψ(z)|/log R`, and `R → ∞`).
For `f` continuous on `[-1, 1]` (bounded, `IsCompact.exists_bound_of_continuousOn`), `E_z f(Z_{τ_{[-1,1]}}) = G(ψ(z))`
with `G(w) = u(1/w)`, `u` the Poisson integral of `y ↦ f(φ(ȳ))` (lines 1461-1471, `setIntegral_segment_eq`), which
tends to `u(0)` as `|z| → ∞` (lines 1471-1474, `exists_abs_segG_sub_lt`), and `u(0) = ∫_{-1}^1 f(x)/(π√(1 - x²)) dx`
(lines 1474-1483, `circleAverage_segData_eq_density`). -/
theorem segment_harmonicMeasure :
  (∀ z : ℂ, ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
      IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
        P {ω | hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0 ω < ⊤} = 1) ∧
    ∀ f : ℂ → ℝ, ContinuousOn f ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) → ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ z : ℂ, M ≤ ‖z‖ →
        ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℂ),
          IsPlanarBrownian P Z z → (∀ t, Measurable (Z t)) → (∀ ω, Continuous fun t => Z t ω) →
            |(∫ ω in {ω | hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0 ω < ⊤},
                f (stoppedValue Z (hittingAfter Z ((fun t : ℝ => (t : ℂ)) '' Set.Icc (-1) 1) 0) ω) ∂P) -
              ∫ x in Set.Ioo (-1 : ℝ) 1, f (x : ℂ) / (Real.pi * Real.sqrt (1 - x ^ 2))| < ε := by
  refine ⟨fun z Ω _ P _ Z hZ hm hcont => measure_hit_segment_eq_one hZ hm hcont, fun f hf ε hε => ?_⟩
  obtain ⟨C, hC⟩ := isCompact_segment.exists_bound_of_continuousOn hf
  have hb : ∀ x ∈ ExercisesBrownianInfinity.segment, |f x| ≤ C := fun x hx => by
    rw [← Real.norm_eq_abs]
    exact hC x hx
  obtain ⟨M, hM1, hM⟩ := exists_abs_segG_sub_lt hf hb hε
  refine ⟨M, fun z hz Ω _ P _ Z hZ hm hcont => ?_⟩
  have hzS : z ∉ ExercisesBrownianInfinity.segment := fun h => by linarith [norm_le_one_of_mem_segment h]
  change |(∫ ω in {ω | hittingAfter Z ExercisesBrownianInfinity.segment 0 ω < ⊤},
    f (MeasureTheory.stoppedValue Z (hittingAfter Z ExercisesBrownianInfinity.segment 0) ω) ∂P) - _| < ε
  rw [setIntegral_segment_eq hZ hm hcont hzS hf hb, ← circleAverage_segData_eq_density hf]
  exact hM z hz

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
