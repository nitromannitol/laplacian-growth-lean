import LaplacianGrowth.Continuum.BrownianBridge

/-!
# Planar Brownian motion on a probability space of every universe

The statements of the section on planar Brownian motion quantify over the processes on probability spaces of one
universe `u` (`Book/Statements/ContinuousPotentialBrownian.lean`, file header, reason 1: "on spaces of another universe
by transport along `ULift`, not in the library"). This file gives that transport: for every `z` there is a planar
Brownian motion started at `z`, with measurable values and continuous paths, on a probability space in `Type u`
(`exists_isPlanarBrownian_univ`). It is used where a proof needs a process started at a given point, for instance to
apply a hypothesis "`P_z{τ_K < ∞} = 1` for every `z`" stated in universe `u`.

FILL (not discussed in the book; the book has one probability space for each starting point).
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

namespace LaplacianGrowth.Continuum.ExercisesBrownianInfinity

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- A measurable equivalence `e : Ω' ≃ Ω` has law `P` under the image measure `P.map e.symm`. -/
theorem hasLaw_equiv (e : Ω' ≃ᵐ Ω) (P : Measure Ω) : HasLaw e P (P.map e.symm) where
  aemeasurable := e.measurable.aemeasurable
  map_eq := by
    rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- A real Brownian motion is carried over to the image measure along a measurable equivalence. -/
theorem isBrownianReal_comp_equiv (e : Ω' ≃ᵐ Ω) {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) :
    IsBrownianReal (fun t ω' => B t (e ω')) (P.map e.symm) where
  hasLaw I := (hB.hasLaw I).comp (hasLaw_equiv e P)
  cont := by
    rw [e.symm.measurableEmbedding.ae_map_iff]
    filter_upwards [hB.cont] with ω hω
    simpa only [MeasurableEquiv.apply_symm_apply] using hω

/-- The image of `P.map e.symm` under `F ∘ e` is the image of `P` under `F`. -/
theorem map_comp_equiv (e : Ω' ≃ᵐ Ω) (P : Measure Ω) {β : Type*} [MeasurableSpace β] {F : Ω → β}
    (hF : Measurable F) : (P.map e.symm).map (fun ω' => F (e ω')) = P.map F := by
  show (P.map e.symm).map (F ∘ e) = P.map F
  rw [Measure.map_map (hF.comp e.measurable) e.symm.measurable]
  congr 1
  funext ω
  simp

/-- Independence of two processes with measurable values is carried over to the image measure along a measurable
equivalence. -/
theorem indepFun_comp_equiv (e : Ω' ≃ᵐ Ω) {P : Measure Ω} [IsProbabilityMeasure P] {B₁ B₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : ∀ t, Measurable (B₁ t)) (h₂ : ∀ t, Measurable (B₂ t))
    (hind : IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P) :
    IndepFun (fun ω' t => B₁ t (e ω')) (fun ω' t => B₂ t (e ω')) (P.map e.symm) := by
  have hf : Measurable fun ω t => B₁ t ω := measurable_pi_lambda _ h₁
  have hg : Measurable fun ω t => B₂ t ω := measurable_pi_lambda _ h₂
  haveI : IsProbabilityMeasure (P.map e.symm) := Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable
  refine (indepFun_iff_map_prod_eq_prod_map_map (hf.comp e.measurable).aemeasurable
    (hg.comp e.measurable).aemeasurable).2 ?_
  have e1 := map_comp_equiv e P hf
  have e2 := map_comp_equiv e P hg
  have e3 := map_comp_equiv e P (hf.prodMk hg)
  simp only [Function.comp_def] at e1 e2 e3 ⊢
  rw [e1, e2, e3]
  exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hind

/-- FILL (file header): for every `z` there is a planar Brownian motion started at `z`, with measurable values and
continuous paths, on a probability space in the universe `u`: the process of `BrownianBridge.exists_isPlanarBrownian`
(on a space in `Type`) carried along `ULift`. -/
theorem exists_isPlanarBrownian_univ (z : ℂ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ),
      IsProbabilityMeasure P ∧ IsPlanarBrownian P Z z ∧ (∀ t, Measurable (Z t)) ∧
        ∀ ω, Continuous fun t => Z t ω := by
  obtain ⟨Ω₀, mΩ₀, P₀, Z₀, hP₀, hZ₀, hm₀, hc₀⟩ := BrownianBridge.exists_isPlanarBrownian z
  obtain ⟨B₁, B₂, hB₁, hB₂, hind, hZeq⟩ := hZ₀
  have h₁ : ∀ t, Measurable (B₁ t) := fun t => by
    have e : B₁ t = fun ω => (Z₀ t ω).re - z.re := funext fun ω => by rw [hZeq]; simp
    rw [e]
    exact (Complex.measurable_re.comp (hm₀ t)).sub measurable_const
  have h₂ : ∀ t, Measurable (B₂ t) := fun t => by
    have e : B₂ t = fun ω => (Z₀ t ω).im - z.im := funext fun ω => by rw [hZeq]; simp
    rw [e]
    exact (Complex.measurable_im.comp (hm₀ t)).sub measurable_const
  let e : ULift.{u} Ω₀ ≃ᵐ Ω₀ := MeasurableEquiv.ulift
  refine ⟨ULift.{u} Ω₀, inferInstance, P₀.map e.symm, fun t ω' => Z₀ t (e ω'),
    Measure.isProbabilityMeasure_map e.symm.measurable.aemeasurable, ⟨fun t ω' => B₁ t (e ω'), fun t ω' => B₂ t (e ω'),
      isBrownianReal_comp_equiv e hB₁, isBrownianReal_comp_equiv e hB₂, indepFun_comp_equiv e h₁ h₂ hind,
      fun t ω' => hZeq t (e ω')⟩, fun t => (hm₀ t).comp e.measurable, fun ω' => hc₀ (e ω')⟩

end LaplacianGrowth.Continuum.ExercisesBrownianInfinity
