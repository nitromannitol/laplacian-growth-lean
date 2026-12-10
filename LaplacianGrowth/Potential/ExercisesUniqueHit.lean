import LaplacianGrowth.Potential.ExercisesUniqueGreen
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.OptionalStopping
import LaplacianGrowth.Potential.BallExit
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic

/-!
# Uniqueness of the Green function (`x.greenunique`, part (c))

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.greenunique`(c) (lines 3257-3261), solution
`chapter-solutions.tex` lines 2615-2620. The steps of the printed solution, in order:

* `d ≥ 3` (lines 2615-2618): `u` is bounded (it tends to `b` by part (b); `exists_bound_of_tendsto`); `u(X_n) → b` on
  `{τ_K = ∞}` because the transient walk tends to infinity (`ae_tendsto_walkPath_cofinite`); bounded convergence for
  the martingale `u(X_{n∧τ_K})` (`greenunique_c_three`).
* `d = 2` (lines 2618-2620): `u - s U_K` is bounded, harmonic off `K` and equal to `u` on `K`, so
  `eq:beurling-optional-stopping` proves the formula (`greenunique_c_two`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesUniqueHit

variable {d : ℕ}

/-- A real function bounded off a finite set is bounded. -/
theorem exists_bound_of_eventually {α : Type*} {f : α → ℝ} {C : ℝ} (h : ∀ᶠ x in cofinite, |f x| ≤ C) :
    ∃ C' : ℝ, ∀ x, |f x| ≤ C' := by
  have hS : {x | ¬|f x| ≤ C}.Finite := Filter.eventually_cofinite.1 h
  refine ⟨|C| + ∑ x ∈ hS.toFinset, |f x|, fun x => ?_⟩
  have hsum : 0 ≤ ∑ x ∈ hS.toFinset, |f x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases hx : |f x| ≤ C
  · linarith [le_abs_self C]
  · have hmem : x ∈ hS.toFinset := hS.mem_toFinset.2 hx
    have := Finset.single_le_sum (f := fun x => |f x|) (fun _ _ => abs_nonneg _) hmem
    linarith [abs_nonneg C]

/-- A real function on `ℤ^d` with a limit at infinity is bounded (solution line 2615: "if `d ≥ 3`, then `u` is
bounded", since `u → b` by part (b)). -/
theorem exists_bound_of_tendsto {f : (Fin d → ℤ) → ℝ} {b : ℝ} (h : Tendsto f cofinite (𝓝 b)) :
    ∃ C : ℝ, ∀ x, |f x| ≤ C := by
  refine exists_bound_of_eventually (C := |b| + 1) ?_
  filter_upwards [h.eventually (Metric.closedBall_mem_nhds b one_pos)] with x hx
  rw [Real.dist_eq] at hx
  have := abs_sub_abs_le_abs_sub (f x) b
  linarith

/-! ### `d = 2` (solution lines 2618-2620) -/

/-- `x.greenunique`(c) for `d = 2` (solution lines 2618-2620): with `s = ∑_{y ∈ K} Δ^∙ u(y)` and `U_K` of
`l.external-harmonic-measure-exists`(b), `u - s U_K` is bounded (`u - s a → b` by part (b), and `U_K - a` is bounded),
harmonic off `K` (`Δ^∙ U_K = 0` off `K`) and equal to `u` on `K` (`U_K = 0` on `K`), so
`eq:beurling-optional-stopping` (`ExternalHarmonicMeasure.hitExp_eq`) gives `u(x) - s U_K(x) = E_x[u(X_{τ_K})]`. -/
theorem greenunique_c_two (K : Finset (Fin 2 → ℤ)) (hK : K.Nonempty) (u : (Fin 2 → ℤ) → ℝ)
    (hu : ∀ x ∉ K, (zd 2).laplacian u x = 0) (b : ℝ)
    (hlim : Tendsto (fun x => u x - (∑ y ∈ K, (zd 2).laplacian u y) * potentialKernel 2 x) cofinite (𝓝 b))
    (z₀ : Fin 2 → ℤ) (hz₀ : z₀ ∈ K) (U : (Fin 2 → ℤ) → ℝ)
    (hU : ∀ x, U x = ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (x - v) -
      ∑ v ∈ K, extHarmonicMeasure (K : Set (Fin 2 → ℤ)) v * potentialKernel 2 (z₀ - v)) (x : Fin 2 → ℤ) :
    u x = (∑ y ∈ K, (zd 2).laplacian u y) * U x + zdHitExp 2 (K : Set (Fin 2 → ℤ)) u x := by
  set s := ∑ y ∈ K, (zd 2).laplacian u y with hs
  have hK' : (K : Set (Fin 2 → ℤ)).Nonempty := Finset.coe_nonempty.2 hK
  obtain ⟨-, hU0, hUharm, -, C, R, hCR⟩ :=
    (ExternalHarmonicMeasure.external_harmonic_measure_exists K hK).2.1 z₀ hz₀ U hU
  -- `u - s U_K` is bounded
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ z, |u z - s * U z| ≤ C' := by
    refine exists_bound_of_eventually (C := |b| + 1 + |s| * C) ?_
    filter_upwards [hlim.eventually (Metric.closedBall_mem_nhds b one_pos),
      (GreenIntegral.tendsto_norm_zd_cofinite 2).eventually_ge_atTop R] with z h1 h2
    rw [Real.dist_eq] at h1
    have h3 : |s * (U z - potentialKernel 2 z)| ≤ |s| * C := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCR z h2) (abs_nonneg s)
    have e : u z - s * U z = (u z - s * potentialKernel 2 z - b) + b - s * (U z - potentialKernel 2 z) := by ring
    rw [e]
    obtain ⟨a1, a2⟩ := abs_le.1 h1
    obtain ⟨c1, c2⟩ := abs_le.1 h3
    rw [abs_le]
    constructor <;> linarith [neg_abs_le b, le_abs_self b]
  -- `u - s U_K` is harmonic off `K`
  have hharm : ∀ z ∉ (K : Set (Fin 2 → ℤ)), (zd 2).laplacian (fun z => u z - s * U z) z = 0 := by
    intro z hz
    rw [KilledGreen.laplacian_sub_apply, KilledGreen.laplacian_const_mul, hu z hz, hUharm z hz, mul_zero, sub_zero]
  have hstop := ExternalHarmonicMeasure.hitExp_eq (K : Set (Fin 2 → ℤ)) hK' (fun z => u z - s * U z) hC' hharm x
  -- `u - s U_K = u` on `K`, where the walk is at `τ_K`
  have hcongr : zdHitExp 2 (K : Set (Fin 2 → ℤ)) (fun z => u z - s * U z) x = zdHitExp 2 (K : Set (Fin 2 → ℤ)) u x := by
    unfold zdHitExp
    refine integral_congr_ae ((ExternalHarmonicMeasure.hitTime_ne_top_ae _ hK' x).mono fun ω hω => ?_)
    have hm := ExternalHarmonicMeasure.walk_hit_mem x ω hω
    simp only [hU0 _ hm, mul_zero, sub_zero]
  have hfin : zdHitExp 2 (K : Set (Fin 2 → ℤ)) u x = u x - s * U x := by rw [← hcongr]; exact hstop
  linarith

/-! ### `d ≥ 3` (solution lines 2615-2618) -/

/-- Before the hitting time of `K` the walk is outside `K`, so the compensator `∑_{k<m} Δ^∙ g(X_k)` of the martingale
`M_m = g(X_m) - (2d)⁻¹ ∑_{k<m} Δ^∙ g(X_k)` vanishes when `g` is harmonic off `K`: the stopped martingale is
`g(X_{m∧τ_K})`. -/
theorem Mg_eq_of_le {K : Set (Fin d → ℤ)} {g : (Fin d → ℤ) → ℝ} (hh : ∀ z ∉ K, (zd d).laplacian g z = 0)
    (y : Fin d → ℤ) (ω : ℕ → ℝ) (m : ℕ) (hm : (m : ℕ∞) ≤ Digraph.hitTime K ((zd d).walkPath y ω)) :
    KilledGreen.Mg g y m ω = g ((zd d).walkPath y ω m) := by
  have hsum : ∑ k ∈ Finset.range m, (zd d).laplacian g ((zd d).walkPath y ω k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => hh _ fun hmem => ?_
    have h1 := Digraph.hitT_le_of_mem K ((zd d).walkPath y ω) k hmem
    have h2 : ((k : ℕ) : ℕ∞) < (m : ℕ∞) := by exact_mod_cast Finset.mem_range.1 hk
    exact absurd (lt_of_lt_of_le h2 hm) (not_lt.2 h1)
  unfold KilledGreen.Mg
  rw [hsum]
  ring

/-- Solution line 2616, "the transient walk tends to infinity", FILL: for `d ≥ 3`, almost surely the walk visits each
site finitely often (Borel-Cantelli: the expected number of visits to `v`, `2d 𝒢(v - x)`, is finite,
`HighDimHarmonic.tsum_walk_prob_eq`), so it eventually leaves every finite set. -/
theorem ae_tendsto_walkPath_cofinite (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, Tendsto ((zd d).walkPath x ω) atTop cofinite := by
  have hv : ∀ v : Fin d → ℤ, ∀ᵐ ω ∂driverLaw, ¬∃ᶠ n in atTop, (zd d).walkPath x ω n = v := by
    intro v
    have h := measure_setOf_frequently_eq_zero (μ := driverLaw)
      (p := fun n ω => (zd d).walkPath x ω n = v) (by
        rw [ExternalDLA.HighDimHarmonic.tsum_walk_prob_eq hd]; exact ENNReal.ofReal_ne_top)
    exact ae_iff.2 (by simp only [not_not]; exact h)
  filter_upwards [ae_all_iff.2 hv] with ω hω
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cofinite] at hs
  have h := (Filter.eventually_all_finite (p := fun v n => (zd d).walkPath x ω n ≠ v) hs).2
    fun v _ => Filter.not_frequently.1 (hω v)
  filter_upwards [h] with n hn
  by_contra hns
  exact hn _ hns rfl

/-- The stopped values `u(X_{n∧τ_K})` converge almost surely, to `u(X_{τ_K})` on `{τ_K < ∞}` (the sequence is
eventually constant) and to `b` on `{τ_K = ∞}` (the walk tends to infinity, `ae_tendsto_walkPath_cofinite`, and
`u → b`). -/
theorem ae_tendsto_stopped (hd : 3 ≤ d) (K : Set (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ) (b : ℝ)
    (hlim : Tendsto u cofinite (𝓝 b)) (x : Fin d → ℤ) :
    ∀ᵐ ω ∂driverLaw, Tendsto (fun n : ℕ => u ((zd d).walkPath x ω
        (min (n : ℕ∞) (Digraph.hitTime K ((zd d).walkPath x ω))).toNat)) atTop
      (𝓝 ((if Digraph.hitTime K ((zd d).walkPath x ω) ≠ ⊤ then
          u ((zd d).walkPath x ω (Digraph.hitTime K ((zd d).walkPath x ω)).toNat) else 0) +
        {ω | Digraph.hitTime K ((zd d).walkPath x ω) = ⊤}.indicator (fun _ => b) ω)) := by
  filter_upwards [ae_tendsto_walkPath_cofinite hd x] with ω hω
  by_cases hT : Digraph.hitTime K ((zd d).walkPath x ω) = ⊤
  · rw [if_neg (not_not.2 hT), Set.indicator_of_mem (show ω ∈ {ω | Digraph.hitTime K ((zd d).walkPath x ω) = ⊤}
      from hT), zero_add]
    simp only [hT, min_top_right, ENat.toNat_coe]
    exact hlim.comp hω
  · rw [if_pos hT, Set.indicator_of_notMem (show ω ∉ {ω | Digraph.hitTime K ((zd d).walkPath x ω) = ⊤}
      from hT), add_zero]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hT
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
    rw [← hk, min_eq_right (by exact_mod_cast hn)]

/-- `x.greenunique`(c) for `d ≥ 3` (solution lines 2615-2618): `u` is bounded (`exists_bound_of_tendsto`), so
`u(X_{n∧τ_K})` is a bounded martingale (`KilledGreen.martingale_Mg` stopped at `τ_K`, `Mg_eq_of_le`) with
`E_x[u(X_{n∧τ_K})] = u(x)`; it converges to `u(X_{τ_K})` on `{τ_K < ∞}` and to `b` on `{τ_K = ∞}`
(`ae_tendsto_stopped`), and bounded convergence gives
`u(x) = E_x[u(X_{τ_K}) 1{τ_K < ∞}] + b P_x{τ_K = ∞}`.
DIFFERENCE OF FORM (E-070): the martingale u(X_{n∧τ_K}) is the library's
compensated martingale `martingale_Mg` stopped at τ_K (printed stopping identity), equal to u(X_{n∧τ_K}) since Δu = 0
off K. -/
theorem greenunique_c_three (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (u : (Fin d → ℤ) → ℝ)
    (hu : ∀ x ∉ K, (zd d).laplacian u x = 0) (b : ℝ) (hlim : Tendsto u cofinite (𝓝 b)) (x : Fin d → ℤ) :
    u x = (∫ ω, (if Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≠ ⊤ then
          u ((zd d).walkPath x ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat)
        else 0) ∂driverLaw) +
      b * (driverLaw {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hd1 : 1 ≤ d := by omega
  obtain ⟨C, hC⟩ := exists_bound_of_tendsto hlim
  set T : (ℕ → ℝ) → ℕ∞ := fun ω => Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) with hTdef
  have hM := KilledGreen.martingale_Mg hd1 u hC x
  have hT : IsStoppingTime BallExit.driverFiltration T := BallExit.isStoppingTime_hitTime (d := d) x _
  -- the stopped martingale is `u(X_{n∧τ_K})`
  have hstop : ∀ n, stoppedProcess (KilledGreen.Mg u x) T n =
      fun ω => u ((zd d).walkPath x ω (min (n : ℕ∞) (T ω)).toNat) := by
    intro n
    funext ω
    rw [BallExit.stoppedProcess_eq_toNat]
    have hne : min (n : ℕ∞) (T ω) ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n) (min_le_left _ _)
    exact Mg_eq_of_le (K := (K : Set (Fin d → ℤ))) (fun z hz => hu z hz) x ω _
      ((ENat.coe_toNat hne).le.trans (min_le_right _ _))
  -- `E_x[u(X_{n∧τ_K})] = u(x)`
  have hE : ∀ n : ℕ, ∫ ω, u ((zd d).walkPath x ω (min (n : ℕ∞) (T ω)).toNat) ∂driverLaw = u x := by
    intro n
    have h := dost_expectation_stopped hM hT n
    simp only [hstop n] at h
    rw [h]
    simp [KilledGreen.Mg, Digraph.walkPath]
  -- the limit and its two pieces
  set A : (ℕ → ℝ) → ℝ := fun ω => if T ω ≠ ⊤ then u ((zd d).walkPath x ω (T ω).toNat) else 0 with hA
  set E : Set (ℕ → ℝ) := {ω | T ω = ⊤} with hEdef
  have hEm : MeasurableSet E :=
    ((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) x)) (measurableSet_singleton ⊤)
  have hmeasF : ∀ n : ℕ, AEStronglyMeasurable (fun ω => u ((zd d).walkPath x ω (min (n : ℕ∞) (T ω)).toNat)) driverLaw :=
    fun n => by rw [← hstop n]; exact (dost_integrable_stoppedProcess hM hT n).aestronglyMeasurable
  have hlimae := ae_tendsto_stopped hd (K : Set (Fin d → ℤ)) u b hlim x
  have hconv := tendsto_integral_of_dominated_convergence (fun _ => C) hmeasF (integrable_const C)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _) hlimae
  have hval : ∫ ω, (A ω + E.indicator (fun _ => b) ω) ∂driverLaw = u x :=
    tendsto_nhds_unique (hconv.congr hE) tendsto_const_nhds
  -- integrability of the two pieces
  haveI := ExercisesUniqueGreen.cofinite_neBot (d := d) hd1
  have hb : |b| ≤ C := le_of_tendsto' hlim.abs fun z => hC z
  have hsum_meas : AEStronglyMeasurable (fun ω => A ω + E.indicator (fun _ => b) ω) driverLaw :=
    aestronglyMeasurable_of_tendsto_ae _ hmeasF hlimae
  have hIint : Integrable (E.indicator fun _ => b) driverLaw := (integrable_const b).indicator hEm
  have hAint : Integrable A driverLaw := by
    refine Integrable.of_bound ((hsum_meas.sub hIint.aestronglyMeasurable).congr
      (ae_of_all _ fun ω => by simp)) C (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    by_cases h : T ω ≠ ⊤
    · simp only [hA, if_pos h]; exact hC _
    · simp only [hA, if_neg h, abs_zero]; exact (abs_nonneg b).trans hb
  rw [integral_add hAint hIint, integral_indicator_const b hEm, smul_eq_mul, measureReal_def, mul_comm] at hval
  exact hval.symm

end LaplacianGrowth.ExercisesUniqueHit
