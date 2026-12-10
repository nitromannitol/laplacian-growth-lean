import LaplacianGrowth.Continuum.ExercisesBrownianDefs
import LaplacianGrowth.Continuum.BrownianBridge
import LatticeProb.Prob.BrownianMarkov
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic

/-!
# Brownian motion in `ℝ^d`: the bridge to the Lattice-Probability library, and the increments

FILL: standard facts, not printed. The solution of `x.brownian-motion-superharmonic-nonnegative`
(`chapter-solutions.tex`, pin 65beea4) uses at lines 1328-1330 that "`Z_t - Z_s` is independent of `(Z_r)_{0 ≤ r ≤ s}`
with the law of `√(t-s) N`", `N` a standard Gaussian vector (line 1318). Brownian motion in `ℝ^d` is
`Continuum.IsBrownianEuc P Z x` (`Z_t = x + (B¹_t, …, B^d_t)`, independent real Brownian motions). The
Lattice-Probability library (namespace `LatticeProb`, pinned at 99cfc20) has `IsBrownianSpace d y W P`: generator
`Δ/(2d)`, coordinates `1/√d` times real Brownian motions. The rescaling between the two is in SPACE, by `1/√d`, as
`Continuum/BrownianBridge.lean` does with `1/√2` for the plane.

* `exists_isBrownianEuc` (existence): for every `d` and `x`, a probability space with a Brownian motion from `x`, with
  measurable values and every path continuous.
* `IsBrownianEuc.isBrownianSpace`, `isBrownianEuc_of_isBrownianSpace` (transfer both ways): if `Z` is Brownian from
  `x` then `(1/√d) Z` is the library's Brownian motion from `(1/√d) x`, and conversely.
* `IsBrownianEuc.indep_sub`, `IsBrownianEuc.indepFun_sub_past` (independence of the increment from the past, lines
  1328-1329) and `IsBrownianEuc.map_sub` (its law, line 1329-1330): for `s ≤ t`, `Z_t - Z_s` is independent of the
  natural filtration of `Z` at `s`, and its law is the law of `√(t-s) N` for `N` with law Mathlib's
  `stdGaussian (EucSpace d)` (the measure of `LatticeProb.GaussConc.integral_inner_mul_stdGaussian`).

To upstream: Lattice-Probability.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianD

open LaplacianGrowth.Continuum.Planar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}

/-! ### The rescaling by `1/√d` -/

/-- The point of `ℝ^d` that the library uses for `x`: `(1/√d) x` (FILL: the factor is forced by the library's
generator `Δ/(2d)`). -/
def eucLibPoint (d : ℕ) (x : EucSpace d) : EucSpace d := (Real.sqrt d)⁻¹ • x

/-- The process of `ℝ^d` that the library uses for a process `Z`: `(1/√d) Z_t` (FILL). -/
def eucLibProcess (Z : ℝ≥0 → Ω → EucSpace d) : ℝ≥0 → Ω → EucSpace d := fun t ω => eucLibPoint d (Z t ω)

/-- Multiplying by `√d` undoes `eucLibPoint` (for `d = 0` the space is a point). -/
theorem sqrt_smul_eucLibPoint (v : EucSpace d) : Real.sqrt d • eucLibPoint d v = v := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · ext i
    exact i.elim0
  · rw [eucLibPoint, smul_smul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.2 (by exact_mod_cast hd)), one_smul]

/-- FILL (measure theory): `eucLibPoint` generates the Borel sets of `ℝ^d`, because `√d •` is a measurable left
inverse. -/
theorem comap_eucLibPoint :
    MeasurableSpace.comap (eucLibPoint d) (inferInstance : MeasurableSpace (EucSpace d)) =
      (inferInstance : MeasurableSpace (EucSpace d)) := by
  have hf : Measurable (eucLibPoint d) := by
    unfold eucLibPoint
    fun_prop
  have hg : Measurable fun v : EucSpace d => Real.sqrt d • v := by fun_prop
  refine le_antisymm hf.comap_le ?_
  have hid : (fun v : EucSpace d => Real.sqrt d • v) ∘ eucLibPoint d = id := funext sqrt_smul_eucLibPoint
  calc (inferInstance : MeasurableSpace (EucSpace d))
      = MeasurableSpace.comap ((fun v : EucSpace d => Real.sqrt d • v) ∘ eucLibPoint d) inferInstance := by
        rw [hid, MeasurableSpace.comap_id]
    _ = MeasurableSpace.comap (eucLibPoint d)
          (MeasurableSpace.comap (fun v : EucSpace d => Real.sqrt d • v) inferInstance) :=
        MeasurableSpace.comap_comp.symm
    _ ≤ MeasurableSpace.comap (eucLibPoint d) inferInstance := MeasurableSpace.comap_mono hg.comap_le

/-- FILL (for "`(Z_r)_{0 ≤ r ≤ s}`", line 1329 of `chapter-solutions.tex`): the natural filtration of `eucLibProcess Z`
is the natural filtration of `Z`. -/
theorem natural_eucLibProcess {Z : ℝ≥0 → Ω → EucSpace d} (hm : ∀ t, StronglyMeasurable (Z t))
    (hmL : ∀ t, StronglyMeasurable (eucLibProcess Z t)) :
    Filtration.natural (eucLibProcess Z) hmL = Filtration.natural Z hm := by
  apply Filtration.ext
  funext i
  show (⨆ j, ⨆ (_ : j ≤ i), MeasurableSpace.comap (eucLibProcess Z j) inferInstance) =
    ⨆ j, ⨆ (_ : j ≤ i), MeasurableSpace.comap (Z j) inferInstance
  refine iSup_congr fun j => iSup_congr fun _ => ?_
  show MeasurableSpace.comap (eucLibPoint d ∘ Z j) inferInstance = _
  rw [← MeasurableSpace.comap_comp, comap_eucLibPoint]

/-! ### Transfer -/

/-- TRANSFER (FILL): if `Z` is a Brownian motion in `ℝ^d` from `x`, then `(1/√d) Z` is the library's Brownian motion
from `(1/√d) x`. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.isBrownianSpace {Z : ℝ≥0 → Ω → EucSpace d}
    {x : EucSpace d} (hZ : IsBrownianEuc P Z x) :
    LatticeProb.IsBrownianSpace d (eucLibPoint d x) (eucLibProcess Z) P := by
  obtain ⟨B, hB, hind, hZ⟩ := hZ
  have hc : ∀ t ω i, eucLibProcess Z t ω i = (Real.sqrt d)⁻¹ * (x i + B i t ω) := by
    intro t ω i
    simp [eucLibProcess, eucLibPoint, hZ, mul_add]
  have hx : ∀ i, eucLibPoint d x i = (Real.sqrt d)⁻¹ * x i := by
    intro i
    simp [eucLibPoint]
  refine ⟨?_, fun i => ?_, ?_⟩
  · have h0 : ∀ᵐ ω ∂P, ∀ i, B i 0 ω = 0 := ae_all_iff.2 fun i => (hB i).eval_zero_ae_eq_zero
    filter_upwards [h0] with ω hω
    have hz : (WithLp.toLp 2 fun i => B i 0 ω : EucSpace d) = 0 := by
      ext i
      simp [hω i]
    show eucLibPoint d (Z 0 ω) = eucLibPoint d x
    rw [hZ, hz, add_zero]
  · have hd : Real.sqrt d ≠ 0 := Real.sqrt_ne_zero'.2 (by exact_mod_cast Fin.pos i)
    have he : (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt d * (eucLibProcess Z t ω i - eucLibPoint d x i)) = B i := by
      funext t ω
      rw [hc, hx, ← mul_sub, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]
      ring
    rw [he]
    exact hB i
  · have hφ : ∀ i : Fin d, Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt d)⁻¹ * (x i + g t) := fun i =>
      measurable_pi_lambda _ fun t => ((measurable_pi_apply t).const_add _).const_mul _
    have h := hind.comp _ hφ
    have e : (fun (i : Fin d) (ω : Ω) (t : ℝ≥0) => eucLibProcess Z t ω i) =
        fun i => (fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt d)⁻¹ * (x i + g t)) ∘ fun ω t => B i t ω := by
      funext i ω t
      exact hc t ω i
    rw [e]
    exact h

/-- TRANSFER BACK (FILL): if `W` is the library's Brownian motion in `ℝ^d` from `y`, then `√d W` is a Brownian
motion in `ℝ^d` from `√d y`, with the coordinates `B^i = √d (W^i - y^i)`. -/
theorem isBrownianEuc_of_isBrownianSpace {W : ℝ≥0 → Ω → EucSpace d} {y : EucSpace d}
    (hW : LatticeProb.IsBrownianSpace d y W P) :
    IsBrownianEuc P (fun t ω => Real.sqrt d • W t ω) (Real.sqrt d • y) := by
  have hφ : ∀ i : Fin d, Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt d * (g t - y i) := fun i =>
    measurable_pi_lambda _ fun t => ((measurable_pi_apply t).sub_const _).const_mul _
  refine ⟨fun i t ω => Real.sqrt d * (W t ω i - y i), hW.coord, hW.indep.comp _ hφ, fun t ω => ?_⟩
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Existence -/

/-- EXISTENCE of Brownian motion in `ℝ^d` (FILL for "Brownian motion started at a point `x`", exercise
`x.brownian-motion-superharmonic-nonnegative`): for every `d` and `x ∈ ℝ^d` there are a probability space and a
process on it that is a Brownian motion in `ℝ^d` from `x`, with measurable values and every path continuous. From
the library's `exists_isBrownianSpace_cont d ((1/√d) x)` and `isBrownianEuc_of_isBrownianSpace`. -/
theorem exists_isBrownianEuc (d : ℕ) (x : EucSpace d) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Z : ℝ≥0 → Ω → EucSpace d),
      @IsProbabilityMeasure Ω mΩ P ∧ @IsBrownianEuc Ω mΩ P d Z x ∧ (∀ t, @Measurable Ω _ mΩ _ (Z t)) ∧
        ∀ ω, Continuous fun t => Z t ω := by
  obtain ⟨Ω, mΩ, P, W, hW, hm, hcont⟩ := LatticeProb.exists_isBrownianSpace_cont d (eucLibPoint d x)
  have h := isBrownianEuc_of_isBrownianSpace hW
  rw [sqrt_smul_eucLibPoint] at h
  exact ⟨Ω, mΩ, P, _, hW.isProbabilityMeasure, h,
    fun t => (measurable_const_smul (Real.sqrt d)).comp (hm t).measurable,
    fun ω => (continuous_const_smul (Real.sqrt d)).comp (hcont ω)⟩

/-! ### The increments: independence of the past and law -/

/-- The product rule for an event of the past at `s` and an event of the increment `Z_t - Z_s` (FILL for lines
1328-1329 of `chapter-solutions.tex`): the library's strong Markov property
`LatticeProb.IsBrownianSpace.hasStrongMarkovRestart` at the constant time `s`, read for `Z` through the transfer. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.measure_inter_sub {Z : ℝ≥0 → Ω → EucSpace d}
    {x : EucSpace d} (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {s t : ℝ≥0} (hst : s ≤ t) (E : Set Ω)
    (hE : MeasurableSet[Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s] E)
    (A : Set (EucSpace d)) (hA : MeasurableSet A) :
    P (E ∩ {ω | Z t ω - Z s ω ∈ A}) = P E * P {ω | Z t ω - Z s ω ∈ A} := by
  have hW := hZ.isBrownianSpace
  haveI : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmL : ∀ t, StronglyMeasurable (eucLibProcess Z t) := fun t =>
    (((hm t).const_smul (Real.sqrt d)⁻¹)).stronglyMeasurable
  have hcontL : ∀ ω, Continuous fun t => eucLibProcess Z t ω := fun ω =>
    (continuous_const_smul (Real.sqrt d)⁻¹).comp (hcont ω)
  have hSM := hW.hasStrongMarkovRestart hmL hcontL
  rw [LatticeProb.natFiltration, natural_eucLibProcess (fun t => (hm t).stronglyMeasurable) hmL] at hSM
  have hτ : IsStoppingTime (Filtration.natural Z fun t => (hm t).stronglyMeasurable)
      fun ω => (((fun _ : Ω => s) ω : ℝ≥0) : ℝ≥0∞) :=
    isStoppingTime_const _ s
  have hE' : MeasurableSet[hτ.measurableSpace] E := by
    have h := IsStoppingTime.measurableSpace_const (Filtration.natural Z fun t => (hm t).stronglyMeasurable) s
    rw [← h] at hE
    exact hE
  have hΓ : MeasurableSet ((fun g : ℝ≥0 → EucSpace d => Real.sqrt d • g (t - s)) ⁻¹' A) :=
    ((measurable_pi_apply (t - s)).const_smul (Real.sqrt d)) hA
  have e : {ω | (fun r => eucLibProcess Z ((fun _ : Ω => s) ω + r) ω - eucLibProcess Z ((fun _ : Ω => s) ω) ω) ∈
      (fun g : ℝ≥0 → EucSpace d => Real.sqrt d • g (t - s)) ⁻¹' A} = {ω | Z t ω - Z s ω ∈ A} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, eucLibProcess, add_tsub_cancel_of_le hst]
    rw [eucLibPoint, eucLibPoint, ← smul_sub, ← eucLibPoint, sqrt_smul_eucLibPoint]
  have h := hSM.restart (fun _ => s) hτ E hE' _ hΓ
  have h1 := hSM.restart (fun _ => s) hτ Set.univ MeasurableSet.univ _ hΓ
  rw [e] at h h1
  rw [Set.univ_inter, measure_univ, one_mul] at h1
  rw [h, h1]

/-- INDEPENDENCE OF THE INCREMENT FROM THE PAST (FILL for "`Z_t - Z_s` is independent of `(Z_r)_{0 ≤ r ≤ s}`",
lines 1328-1329 of `chapter-solutions.tex`, pin 65beea4): for a Brownian motion in `ℝ^d` with measurable values and
continuous paths and `s ≤ t`, the σ-algebra of `Z_t - Z_s` is independent of the natural filtration of `Z` at `s`. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.indep_sub {Z : ℝ≥0 → Ω → EucSpace d} {x : EucSpace d}
    (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (Filtration.natural Z (fun t => (hm t).stronglyMeasurable) s)
      (MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance) P := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  refine (Indep_iff _ _ _).2 ?_
  rintro E _ hE ⟨A, hA, rfl⟩
  exact hZ.measure_inter_sub hm hcont hst E hE A hA

/-- The same independence as random variables (FILL for lines 1328-1329): `Z_t - Z_s` is independent of the path
`(Z_r)_{0 ≤ r ≤ s}`. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.indepFun_sub_past {Z : ℝ≥0 → Ω → EucSpace d}
    {x : EucSpace d} (hZ : IsBrownianEuc P Z x) (hm : ∀ t, Measurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {s t : ℝ≥0} (hst : s ≤ t) :
    IndepFun (fun ω => Z t ω - Z s ω) (fun ω (r : Set.Iic s) => Z r ω) P := by
  have h := (hZ.indep_sub hm hcont hst).symm
  rw [Filtration.natural_eq_comap] at h
  exact h

/-- The law of `c N` for `N` with law `stdGaussian`: the image of the product of `d` standard real Gaussians under
`v ↦ toLp (c v)`. -/
theorem map_pi_gaussianReal (c : ℝ) :
    ((Measure.pi fun _ : Fin d => gaussianReal 0 1).map fun v i => c * v i).map (WithLp.toLp 2) =
      (stdGaussian (EucSpace d)).map fun v => c • v := by
  rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- THE LAW OF THE INCREMENT (FILL for "with the law of `√(t-s) N`", lines 1329-1330 of `chapter-solutions.tex`, pin
65beea4, `N` a standard Gaussian vector, line 1318): for a Brownian motion in `ℝ^d` and `s ≤ t`, the law of
`Z_t - Z_s` is the image of `stdGaussian (EucSpace d)` under `v ↦ √(t-s) v`. The coordinates `B^i_t - B^i_s` are
independent with law `N(0, t-s)`, which is the law of `√(t-s)` times a standard real Gaussian. -/
theorem _root_.LaplacianGrowth.Continuum.IsBrownianEuc.map_sub {Z : ℝ≥0 → Ω → EucSpace d} {x : EucSpace d}
    (hZ : IsBrownianEuc P Z x) {s t : ℝ≥0} (hst : s ≤ t) :
    P.map (fun ω => Z t ω - Z s ω) = (stdGaussian (EucSpace d)).map fun v => Real.sqrt ((t : ℝ) - s) • v := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  obtain ⟨B, hB, hind, hZ⟩ := hZ
  have hts : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (by exact_mod_cast hst)
  have hinc : (fun ω => Z t ω - Z s ω) = WithLp.toLp 2 ∘ fun ω (i : Fin d) => B i t ω - B i s ω := by
    funext ω
    ext i
    simp [hZ]
  have hae : ∀ i, AEMeasurable (fun ω => B i t ω - B i s ω) P := fun i =>
    ((hB i).aemeasurable t).sub ((hB i).aemeasurable s)
  have hindF : iIndepFun (fun (i : Fin d) ω => B i t ω - B i s ω) P :=
    hind.comp (fun _ (g : ℝ≥0 → ℝ) => g t - g s) fun _ => (measurable_pi_apply t).sub (measurable_pi_apply s)
  have hpi := (iIndepFun_iff_map_fun_eq_pi_map hae).1 hindF
  have hlaw : ∀ i, P.map (fun ω => B i t ω - B i s ω) =
      (gaussianReal 0 1).map fun y => Real.sqrt ((t : ℝ) - s) * y := by
    intro i
    have h := ((hB i).hasLaw_sub t s).map_eq
    rw [show (fun ω => B i t ω - B i s ω) = B i t - B i s from rfl, h, gaussianReal_map_const_mul, mul_zero]
    congr 1
    ext
    simp [Real.sq_sqrt hts, coe_nndist, Real.dist_eq, abs_of_nonneg hts]
  simp_rw [hlaw] at hpi
  rw [hinc, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (aemeasurable_pi_lambda _ hae), hpi,
    ← map_pi_gaussianReal]
  congr 1
  exact (Measure.pi_map_pi fun _ => (measurable_const_mul _).aemeasurable).symm

end LaplacianGrowth.Continuum.BrownianD
