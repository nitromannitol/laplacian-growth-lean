import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Preimages of null sets under a nonconstant holomorphic map (`x.conformalsuper`, solution lines 633-641)

For Exercise `x.conformalsuper` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2402;
solution in `chapter-solutions.tex`, lines 620-681). The paragraph of lines 633-641: "The critical points of the
nonconstant holomorphic map `ψ` are discrete, and the complement of the critical points is covered by countably many
open sets on which `ψ` has a locally Lipschitz inverse, so `ψ⁻¹(N)` is null, hence `u_n ∘ ψ → u ∘ ψ` almost everywhere
in `Ω₁`." Here `Ω₁ ⊂ ℂ` is open and preconnected (a domain) and `ψ` is holomorphic and not constant on `Ω₁`.

* `eventually_deriv_ne_zero`, `volume_critical_eq_zero`: the critical points are discrete, hence a null set;
* `volume_eq_zero_iff_hausdorffMeasure`, `volume_noncritical_preimage_eq_zero`: near a point with `ψ' ≠ 0`, `ψ` has
  a local inverse (the inverse function theorem, Mathlib's `HasStrictDerivAt.localInverse`), which is Lipschitz near
  the image point (Mathlib's `HasStrictFDerivAt.exists_lipschitzOnWith`), and a Lipschitz map sends null sets to null
  sets (Mathlib's `LipschitzOnWith.hausdorffMeasure_image_le`, with the null sets of `volume` and of `μH[2]` on `ℂ`
  the same); countably many such open sets cover the noncritical points (Mathlib's `measure_null_of_locally_null`,
  which takes the countable subcover);
* `volume_inter_preimage_eq_zero`: `ψ⁻¹(N) ∩ Ω₁` is null for every null set `N`;
* `ae_comp_of_ae`: hence a property holding almost everywhere in `Ω₂` holds at `ψ(z)` for almost every `z ∈ Ω₁`
  (with `N` the exceptional set of the property, lines 633-634).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ConformalSuper

variable {Ω₁ : Set ℂ} {ψ : ℂ → ℂ}

/-- Solution line 634, "the critical points of the nonconstant holomorphic map `ψ` are discrete": near each point of
the domain `Ω₁`, `ψ' ≠ 0` off that point. FILL: `ψ'` is holomorphic on `Ω₁`; if its zeros accumulated at a point of
the domain, `ψ'` would vanish on `Ω₁` (the identity theorem, Mathlib's
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero`) and `ψ` would be constant there. -/
theorem eventually_deriv_ne_zero (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) {z₀ : ℂ} (hz₀ : z₀ ∈ Ω₁) :
    ∀ᶠ z in 𝓝[≠] z₀, deriv ψ z ≠ 0 := by
  have han : AnalyticOnNhd ℂ (deriv ψ) Ω₁ := (hψ.analyticOnNhd hΩ₁).deriv
  by_contra h
  rw [Filter.not_eventually] at h
  simp only [not_not] at h
  have hzero := han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hz₀ h
  refine hnc (hΩ₁.exists_is_const_of_fderiv_eq_zero hconn hψ fun z hz => ?_)
  have h0 : deriv ψ z = 0 := hzero hz
  rw [(hψ.differentiableAt (hΩ₁.mem_nhds hz)).hasDerivAt.hasFDerivAt.fderiv, h0]
  ext
  simp

/-- Solution line 634: the critical points `{z ∈ Ω₁ : ψ'(z) = 0}` form a null set (a discrete set in `ℂ`). FILL: a
discrete set is countable, here through Mathlib's `measure_null_of_locally_null`: each critical point has a
neighbourhood containing no other critical point. -/
theorem volume_critical_eq_zero (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) : volume {z | z ∈ Ω₁ ∧ deriv ψ z = 0} = 0 := by
  refine measure_null_of_locally_null _ fun z hz => ?_
  have h := eventually_deriv_ne_zero hΩ₁ hconn hψ hnc hz.1
  rw [eventually_nhdsWithin_iff] at h
  refine ⟨{w | w ∈ Ω₁ ∧ deriv ψ w = 0} ∩ {w | w ∈ ({z}ᶜ : Set ℂ) → deriv ψ w ≠ 0},
    inter_mem_nhdsWithin _ h, measure_mono_null (fun w hw => ?_) (measure_singleton z)⟩
  by_contra hwz
  exact hw.2 hwz hw.1.2

/-- FILL for solution line 637 ("so `ψ⁻¹(N)` is null"): in `ℂ`, the null sets of Lebesgue measure are the null sets of
the two-dimensional Hausdorff measure `μH[2]`, the measure that Lipschitz maps control (`μHE[2]`, a multiple of
`μH[2]` by a nonzero constant, is an additive Haar measure on `ℂ`, as is `volume`). -/
theorem volume_eq_zero_iff_hausdorffMeasure (s : Set ℂ) : volume s = 0 ↔ μH[((2 : ℕ) : ℝ)] s = 0 := by
  haveI : (μHE[2] : Measure ℂ).IsAddHaarMeasure := by
    have h := MeasureTheory.isAddHaarMeasure_euclideanHausdorffMeasure (E := ℂ)
    rwa [Complex.finrank_real_complex] at h
  have e : (μHE[2] : Measure ℂ) s = 0 ↔ μH[((2 : ℕ) : ℝ)] s = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_eq_zero,
      ENNReal.coe_eq_zero]
    simp only [Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or]
  rw [← e]
  exact ⟨fun h => Measure.absolutelyContinuous_isAddHaarMeasure (μHE[2] : Measure ℂ) volume h,
    fun h => Measure.absolutelyContinuous_isAddHaarMeasure volume (μHE[2] : Measure ℂ) h⟩

/-- Solution lines 635-637: "the complement of the critical points is covered by countably many open sets on which
`ψ` has a locally Lipschitz inverse, so `ψ⁻¹(N)` is null" (on the noncritical points). Near `z` with `ψ'(z) ≠ 0` the
inverse function theorem gives the local inverse `g` of `ψ` (`g(ψ(w)) = w` near `z`), strictly differentiable at
`ψ(z)` and hence Lipschitz on a neighbourhood `t` of `ψ(z)` (Mathlib's `HasStrictFDerivAt.exists_lipschitzOnWith`).
Near `z` the points of `ψ⁻¹(N)` lie in `g(N ∩ t)`, and a Lipschitz map sends the null set `N ∩ t` to a null set
(`LipschitzOnWith.hausdorffMeasure_image_le`, with `volume_eq_zero_iff_hausdorffMeasure`). The countably many open
sets: Mathlib's `measure_null_of_locally_null` takes the countable subcover of these neighbourhoods. -/
theorem volume_noncritical_preimage_eq_zero (hΩ₁ : IsOpen Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁) {N : Set ℂ}
    (hN : volume N = 0) : volume {z | z ∈ Ω₁ ∧ deriv ψ z ≠ 0 ∧ ψ z ∈ N} = 0 := by
  refine measure_null_of_locally_null _ fun z hz => ?_
  have hstrict : HasStrictDerivAt ψ (deriv ψ z) z := ((hψ.analyticOnNhd hΩ₁) z hz.1).hasStrictDerivAt
  set g := HasStrictDerivAt.localInverse ψ (deriv ψ z) z hstrict hz.2.1
  obtain ⟨K, t, ht, hgL⟩ := (hstrict.to_localInverse hz.2.1).hasStrictFDerivAt.exists_lipschitzOnWith
  have hleft : ∀ᶠ w in 𝓝 z, g (ψ w) = w := hstrict.eventually_left_inverse hz.2.1
  have hψt : ∀ᶠ w in 𝓝 z, ψ w ∈ t := hstrict.hasDerivAt.continuousAt.preimage_mem_nhds ht
  set S := {z | z ∈ Ω₁ ∧ deriv ψ z ≠ 0 ∧ ψ z ∈ N}
  refine ⟨S ∩ {w | g (ψ w) = w ∧ ψ w ∈ t}, inter_mem_nhdsWithin _ (hleft.and hψt), ?_⟩
  have hsub : S ∩ {w | g (ψ w) = w ∧ ψ w ∈ t} ⊆ g '' (N ∩ t) := fun w hw => ⟨ψ w, ⟨hw.1.2.2, hw.2.2⟩, hw.2.1⟩
  refine measure_mono_null hsub ((volume_eq_zero_iff_hausdorffMeasure _).2 (le_antisymm ?_ (zero_le)))
  have h0 : μH[((2 : ℕ) : ℝ)] (N ∩ t) = 0 :=
    (volume_eq_zero_iff_hausdorffMeasure _).1 (measure_mono_null inter_subset_left hN)
  calc μH[((2 : ℕ) : ℝ)] (g '' (N ∩ t)) ≤ (K : ENNReal) ^ ((2 : ℕ) : ℝ) * μH[((2 : ℕ) : ℝ)] (N ∩ t) :=
        (hgL.mono inter_subset_right).hausdorffMeasure_image_le (by positivity)
    _ = 0 := by rw [h0, mul_zero]

/-- Solution lines 633-637: `ψ⁻¹(N)` is null (in `Ω₁`) for every null set `N`: the critical points are a null set
(`volume_critical_eq_zero`) and so are the noncritical points of `ψ⁻¹(N)` (`volume_noncritical_preimage_eq_zero`). -/
theorem volume_inter_preimage_eq_zero (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) {N : Set ℂ} (hN : volume N = 0) : volume (Ω₁ ∩ ψ ⁻¹' N) = 0 := by
  refine measure_mono_null (fun z hz => ?_) (measure_union_null (volume_critical_eq_zero hΩ₁ hconn hψ hnc)
    (volume_noncritical_preimage_eq_zero hΩ₁ hψ hN))
  by_cases h : deriv ψ z = 0
  · exact Or.inl ⟨hz.1, h⟩
  · exact Or.inr ⟨hz.1, h, hz.2⟩

/-- Solution lines 638-641, "hence `u_n ∘ ψ → u ∘ ψ` almost everywhere in `Ω₁`", for any property `p`: if `p` holds
almost everywhere in `Ω₂ ⊃ ψ(Ω₁)`, then `p(ψ(z))` holds for almost every `z ∈ Ω₁` (`N` is the set of the points of
`Ω₂` where `p` fails). -/
theorem ae_comp_of_ae (hΩ₁ : IsOpen Ω₁) (hconn : IsPreconnected Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁)
    (hnc : ¬ ∃ c : ℂ, ∀ z ∈ Ω₁, ψ z = c) {Ω₂ : Set ℂ} (hΩ₂ : IsOpen Ω₂) (hmaps : MapsTo ψ Ω₁ Ω₂)
    {p : ℂ → Prop} (h : ∀ᵐ w ∂(volume.restrict Ω₂), p w) : ∀ᵐ z ∂(volume.restrict Ω₁), p (ψ z) := by
  rw [ae_restrict_iff' hΩ₂.measurableSet, ae_iff] at h
  rw [ae_restrict_iff' hΩ₁.measurableSet, ae_iff]
  refine measure_mono_null (fun z hz => ?_) (volume_inter_preimage_eq_zero hΩ₁ hconn hψ hnc h)
  simp only [mem_setOf_eq, Classical.not_imp] at hz
  exact ⟨hz.1, fun h' => hz.2 (h' (hmaps hz.1))⟩

end LaplacianGrowth.Continuum.ConformalSuper
