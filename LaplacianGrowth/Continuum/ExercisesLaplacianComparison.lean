import LaplacianGrowth.Continuum.ExercisesLaplacianTaylor
import LaplacianGrowth.Continuum.DirichletUniqueness

/-!
# The minimum of a `C²` function with `Δu ≤ 0` (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Library lemmas for Exercise `x.comparison-with-laplacian` (line 2263): for a bounded domain `Ω ⊂ ℝ^d` and
`u ∈ C²(Ω) ∩ C(Ω̄)` with `Δu ≤ 0`, `min_{Ω̄} u = min_{∂Ω} u`, "without using Lemmas `l.minimumprinciple` and
`l.equivalentdefs`". The proof is the solution (lines 348-366 of `chapter-solutions.tex`), in its order; neither of the
two lemmas is used. Map of the Lean names to the solution:

* Lines 349-353, "For `ε > 0`, let `v_ε(x) ≔ u(x) - ε|x|²`": the function `fun z => u z - ε * ‖z‖ ^ 2`.
* Line 354, "Since `Δv_ε < 0`": `euclLaplacian_const_mul_norm_sq` (`Δ(ε|x|²) = 2dε`) and `euclLaplacian_sub`, inside
  `not_isLocalMin_sub_mul_norm_sq`.
* Lines 354-356, "the function `v_ε` has no interior minimum (at such a minimum its Hessian would be nonnegative
  definite, so its Laplacian would be nonnegative)": `not_isLocalMin_sub_mul_norm_sq`, with
  `fderiv_fderiv_nonneg_of_isLocalMin` for the Hessian.
* Lines 356-364, "Hence for every `x ∈ Ω̄`, `u(x) - ε|x|² ≥ min_{∂Ω} u - ε max_{Ω̄} |z|²`": the step `hstep` of
  `exists_isMinOn_frontier`. FILLs: `v_ε` is continuous on the compact `Ω̄`, so its minimum is attained at some `p`;
  `p ∉ Ω` by the previous step, so `p ∈ ∂Ω`; `∂Ω` is compact and nonempty (`Ω` is nonempty, bounded, and `d ≥ 1`), so
  `min_{∂Ω} u` is attained at some `y`; `max_{Ω̄} |z|²` is attained at some `m` (`Ω̄` is compact).
* Line 365, "Letting `ε ↓ 0` proves the claim": the end of `exists_isMinOn_frontier` (both sides of the inequality of
  lines 356-364 converge as `ε ↓ 0`, `le_of_tendsto_of_tendsto`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesLaplacian

variable {d : ℕ}

/-- `Δ(ε|x|²) = 2dε` (solution of `x.comparison-with-laplacian`, line 354, for "`Δv_ε < 0`"). -/
theorem euclLaplacian_const_mul_norm_sq (ε : ℝ) (p : EucSpace d) :
    euclLaplacian d (fun z : EucSpace d => ε * ‖z‖ ^ 2) p = 2 * d * ε := by
  have h := LaplacianRadial.euclLaplacian_comp_sq (f := fun s : ℝ => ε * s) (S := univ) isOpen_univ
    (contDiff_const.mul contDiff_id).contDiffOn 0 p (mem_univ _)
  simp only [sub_zero] at h
  have hd1 : deriv (fun s : ℝ => ε * s) = fun _ => ε := by
    funext s
    exact ((hasDerivAt_id s).const_mul ε).deriv.trans (mul_one ε)
  rw [h, hd1]
  simp

/-- Solution of `x.comparison-with-laplacian`, lines 354-356: "Since `Δv_ε < 0`, the function `v_ε` has no interior
minimum (at such a minimum its Hessian would be nonnegative definite, so its Laplacian would be nonnegative)", for
`v_ε(x) = u(x) - ε|x|²` with `u ∈ C²(Ω)`, `Δu ≤ 0` in `Ω` and `ε > 0`: here `Δv_ε = Δu - 2dε < 0`. -/
theorem not_isLocalMin_sub_mul_norm_sq (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hΔ : ∀ x ∈ Ω, euclLaplacian d u x ≤ 0) {ε : ℝ} (hε : 0 < ε) {p : EucSpace d}
    (hp : p ∈ Ω) : ¬ IsLocalMin (fun z => u z - ε * ‖z‖ ^ 2) p := by
  intro hmin
  have hv : ContDiff ℝ 2 (fun z : EucSpace d => ε * ‖z‖ ^ 2) := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hw : ContDiffOn ℝ 2 (fun z => u z - ε * ‖z‖ ^ 2) Ω := hu.sub hv.contDiffOn
  obtain ⟨hw1, hw2⟩ := twice_differentiable_of_contDiffOn hΩ hw hp
  have hnn : 0 ≤ euclLaplacian d (fun z => u z - ε * ‖z‖ ^ 2) p := by
    rw [DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv]
    exact Finset.sum_nonneg fun i _ =>
      fderiv_fderiv_nonneg_of_isLocalMin hw1 hw2.hasFDerivAt hmin (eucBasis d i)
  rw [euclLaplacian_sub (hu.contDiffAt (hΩ.mem_nhds hp)) hv.contDiffAt,
    euclLaplacian_const_mul_norm_sq] at hnn
  have h1 := hΔ p hp
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2 : 0 < 2 * (d : ℝ) * ε := mul_pos (mul_pos two_pos hd0) hε
  linarith

/-- Exercise `x.comparison-with-laplacian` (line 2263; solution lines 348-366): let `Ω ⊂ ℝ^d` (`d ≥ 1`) be bounded
and open, and `u ∈ C²(Ω) ∩ C(Ω̄)` with `Δu ≤ 0` in `Ω`. If `Ω̄` is nonempty, the minimum of `u` over `Ω̄` is attained
at a point of `∂Ω`, that is, `min_{Ω̄} u = min_{∂Ω} u`. For `ε > 0` the function `v_ε = u - ε|x|²` attains its minimum
over `Ω̄` on `∂Ω` (`not_isLocalMin_sub_mul_norm_sq`), so `u(x) - ε|x|² ≥ min_{∂Ω} u - ε max_{Ω̄} |z|²` on `Ω̄`;
"letting `ε ↓ 0` proves the claim". -/
theorem exists_isMinOn_frontier (hd : 1 ≤ d) {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {u : EucSpace d → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hc : ContinuousOn u (closure Ω)) (hΔ : ∀ x ∈ Ω, euclLaplacian d u x ≤ 0) (hne : (closure Ω).Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x := by
  have hK : IsCompact (closure Ω) := hbdd.isCompact_closure
  -- FILL: `∂Ω` is compact and nonempty, so `min_{∂Ω} u` is attained
  have hfrne : (frontier Ω).Nonempty :=
    nonempty_frontier_iff.2 ⟨closure_nonempty_iff.1 hne, fun h => not_isBounded_univ hd (h ▸ hbdd)⟩
  have hfrK : IsCompact (frontier Ω) := hK.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y, hy, hymin⟩ := hfrK.exists_isMinOn hfrne (hc.mono frontier_subset_closure)
  -- lines 356-364: the constant `max_{z ∈ Ω̄} |z|²`, attained at some `m ∈ Ω̄`
  obtain ⟨m, -, hmmax⟩ := hK.exists_isMaxOn hne (continuous_norm.pow 2).continuousOn
  -- lines 356-364: `u(x) - ε|x|² ≥ min_{∂Ω} u - ε max_{Ω̄} |z|²` on `Ω̄`
  have hstep : ∀ ε : ℝ, 0 < ε → ∀ x ∈ closure Ω, u y - ε * ‖m‖ ^ 2 ≤ u x - ε * ‖x‖ ^ 2 := by
    intro ε hε x hx
    have hvc : ContinuousOn (fun z => u z - ε * ‖z‖ ^ 2) (closure Ω) :=
      hc.sub (by fun_prop : Continuous fun z : EucSpace d => ε * ‖z‖ ^ 2).continuousOn
    obtain ⟨p, hp, hpmin⟩ := hK.exists_isMinOn hne hvc
    have hpΩ : p ∉ Ω := fun hpΩ => not_isLocalMin_sub_mul_norm_sq hd hΩ hu hΔ hε hpΩ
      (hpmin.isLocalMin (mem_of_superset (hΩ.mem_nhds hpΩ) subset_closure))
    have hpfr : p ∈ frontier Ω := by
      rw [hΩ.frontier_eq]
      exact ⟨hp, hpΩ⟩
    have h1 : u p - ε * ‖p‖ ^ 2 ≤ u x - ε * ‖x‖ ^ 2 := hpmin hx
    have h2 : u y ≤ u p := hymin hpfr
    have h3 : ε * ‖p‖ ^ 2 ≤ ε * ‖m‖ ^ 2 := mul_le_mul_of_nonneg_left (hmmax hp) hε.le
    linarith
  -- line 365: letting `ε ↓ 0`
  refine ⟨y, hy, fun x hx => ?_⟩
  have hl1 : Tendsto (fun ε : ℝ => u y - ε * ‖m‖ ^ 2) (𝓝[>] 0) (𝓝 (u y)) :=
    ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  have hl2 : Tendsto (fun ε : ℝ => u x - ε * ‖x‖ ^ 2) (𝓝[>] 0) (𝓝 (u x)) :=
    ((continuous_const.sub (continuous_id.mul continuous_const)).tendsto' 0 _ (by simp)).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hl1 hl2 (eventually_nhdsWithin_of_forall fun ε hε => hstep ε hε x hx)

end LaplacianGrowth.Continuum.ExercisesLaplacian
