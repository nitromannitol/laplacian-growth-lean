import LaplacianGrowth.Continuum.Planar
import LatticeProb.Prob.BrownianExit
import LatticeProb.Prob.BrownianContAll
import LatticeProb.Prob.BrownianStrongMarkov
import Mathlib.Probability.Independence.Basic

/-!
# Planar Brownian motion: the bridge to the Lattice-Probability library

Section "Harmonic Measure and the Beurling Estimate" of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex` line 1441) fixes a planar Brownian motion `Z`; our notion is
`Continuum.IsPlanarBrownian P Z z` (`ℂ`, standard coordinates). The Lattice-Probability library (namespace `LatticeProb`,
pinned at 99cfc20) has the existence of Brownian motion with continuous paths and the strong Markov property, for its
`IsBrownianSpace d x B P`: Brownian motion on `ℝ^d` with generator `Δ/(2d)`, whose coordinates are `1/√d` times real
Brownian motions. This file passes between the two.

The rescaling is in SPACE, not in time: `libPoint z = (1/√2) (Re z, Im z)` and `libProcess Z t = libPoint (Z t)`. If
`Z = z + B¹ + i B²` with `B¹, B²` independent real Brownian motions, then `√2 (libProcess Z t - libPoint z)` has the
coordinates `B¹_t, B²_t`, which is the library's definition for `d = 2`.

* `exists_isPlanarBrownian` (existence): for every `z : ℂ` there are a probability space and a planar Brownian motion
  from `z` on it, with measurable values and every path continuous.
* `IsPlanarBrownian.isBrownianSpace` (transfer): a planar Brownian motion from `z` gives the library's
  `IsBrownianSpace 2 (libPoint z) (libProcess Z) P`.

* `IsPlanarBrownian.strongMarkov_restart`, `IsPlanarBrownian.restart_isPlanarBrownian`,
  `IsPlanarBrownian.indep_restart` (strong Markov property, in our terms): when `Z_t` is measurable for every `t`
  and every path is continuous, for a finite stopping time `τ` of the natural
  filtration of `Z`, the restarted process `Z_{τ+t} - Z_τ` is a planar Brownian motion from `0`, independent of the
  past at `τ`; so `Z_{τ+t} = Z_τ + (Z_{τ+t} - Z_τ)` is a planar Brownian motion from the point `Z_τ`, independent of
  the past. This is the form used at the times `T_k` in the proof of `l.harmonic-exit` (lines 1473-1475).

All are FILLs for the book, which takes planar Brownian motion and its strong Markov property as known (line 1441 and
the proof of `l.harmonic-exit`, lines 1473-1475).

The frozen statements of the items on planar Brownian motion (`Book/Statements/ContinuousPotentialBrownian.lean`) are
quantified over the processes to which these results apply: `IsPlanarBrownian P Z z` with `Z_t` measurable for every
`t` and every path continuous; `exists_isPlanarBrownian` shows that such a process exists from every point.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.BrownianBridge

open LaplacianGrowth.Continuum.Planar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### The identification `ℂ ≃ ℝ²` in the normalization of the library -/

/-- The point of `ℝ²` that the library uses for `z ∈ ℂ`: `(1/√2) (Re z, Im z)`, the image of `z` under
`planarEquiv : ℂ ≃ₗᵢ[ℝ] ℝ²` divided by `√2`. The factor is forced by the library's generator `Δ/(2d)` with `d = 2`
(FILL for line 1441 of the chapter on continuous potential theory, pin 65beea4). -/
def libPoint (z : ℂ) : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 2)⁻¹ • planarEquiv z

/-- The process of `ℝ²` that the library uses for a process `Z` of `ℂ`: `libPoint (Z_t)` (FILL for line 1441). -/
def libProcess (Z : ℝ≥0 → Ω → ℂ) : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω => libPoint (Z t ω)

/-- First coordinate of `libPoint z`: `Re z / √2`. -/
theorem libPoint_apply_zero (z : ℂ) : libPoint z 0 = (Real.sqrt 2)⁻¹ * z.re := by
  simp [libPoint, planarEquiv]

/-- Second coordinate of `libPoint z`: `Im z / √2`. -/
theorem libPoint_apply_one (z : ℂ) : libPoint z 1 = (Real.sqrt 2)⁻¹ * z.im := by
  simp [libPoint, planarEquiv]

/-! ### Two independent random variables form an independent family -/

/-- FILL (measure theory, used in `IsPlanarBrownian.isBrownianSpace`): a family indexed by `Fin 2` whose two members
are independent is an independent family. -/
theorem iIndepFun_fin_two [IsProbabilityMeasure P] {β : Type*} [MeasurableSpace β] {f : Fin 2 → Ω → β}
    (h : IndepFun (f 0) (f 1) P) : iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S
  have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    revert S
    decide
  rcases hcases with rfl | rfl | rfl | rfl
  · intro sets _
    simp
  · intro sets _
    simp
  · intro sets _
    simp
  · intro sets hS
    rw [Finset.prod_pair (by decide), Finset.set_biInter_insert, Finset.set_biInter_singleton]
    exact h.measure_inter_preimage_eq_mul _ _ (hS 0 (by simp)) (hS 1 (by simp))

/-! ### Existence -/

/-- EXISTENCE of planar Brownian motion (FILL for line 1441 of the chapter on continuous potential theory, pin
65beea4, "Throughout this section `Z` is planar Brownian motion", and for `P_z` in `l.harmonic-exit`, line 1456): for
every `z ∈ ℂ` there are a probability space and a process `Z` on it that is a planar Brownian motion from `z`, with
`Z_t` measurable for every `t` and every path continuous.

From the library's `exists_isBrownianSpace_cont 2 0`, a motion `B` on `ℝ²` from the origin whose coordinates are `1/√2`
times independent real Brownian motions: `Z_t = z + √2 B_t(0) + i √2 B_t(1)` (rescaling in space by `√2`, no time
change). -/
theorem exists_isPlanarBrownian (z : ℂ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ) (Z : ℝ≥0 → Ω → ℂ),
      @IsProbabilityMeasure Ω mΩ P ∧ @IsPlanarBrownian Ω mΩ P Z z ∧ (∀ t, @Measurable Ω ℂ mΩ _ (Z t)) ∧
        ∀ ω, Continuous fun t => Z t ω := by
  obtain ⟨Ω, mΩ, P, B, hB, hm, hcont⟩ := LatticeProb.exists_isBrownianSpace_cont 2 0
  have hφ : Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt 2 * g t :=
    measurable_pi_lambda _ fun t => (measurable_pi_apply t).const_mul _
  refine ⟨Ω, mΩ, P,
    fun t ω => z + ((Real.sqrt 2 * B t ω 0 : ℝ) : ℂ) + ((Real.sqrt 2 * B t ω 1 : ℝ) : ℂ) * Complex.I,
    hB.isProbabilityMeasure,
    ⟨fun t ω => Real.sqrt 2 * B t ω 0, fun t ω => Real.sqrt 2 * B t ω 1, ?_, ?_, ?_, fun t ω => rfl⟩, ?_, ?_⟩
  · simpa using hB.coord 0
  · simpa using hB.coord 1
  · exact (hB.indep.indepFun (i := 0) (j := 1) (by decide)).comp hφ hφ
  · intro t
    have h0 : Measurable fun ω => B t ω 0 :=
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) => v 0).comp (hm t).measurable
    have h1 : Measurable fun ω => B t ω 1 :=
      (by fun_prop : Measurable fun v : EuclideanSpace ℝ (Fin 2) => v 1).comp (hm t).measurable
    fun_prop
  · intro ω
    have h0 : Continuous fun t => B t ω 0 :=
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0).comp (hcont ω)
    have h1 : Continuous fun t => B t ω 1 :=
      (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 1).comp (hcont ω)
    fun_prop

/-! ### Transfer -/

/-- TRANSFER (FILL for line 1441 of the chapter on continuous potential theory, pin 65beea4; it lets the library's
theorems, in particular the strong Markov property used in the proof of `l.harmonic-exit`, lines 1473-1475, be applied
to our process): if `Z` is a planar Brownian motion from `z`, then `libProcess Z = (1/√2) (Re Z, Im Z)` is the
library's Brownian motion on `ℝ²` from `libPoint z = (1/√2) (Re z, Im z)`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.isBrownianSpace {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) : LatticeProb.IsBrownianSpace 2 (libPoint z) (libProcess Z) P := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hZ⟩ := hZ
  haveI : IsProbabilityMeasure P := h₁.isGaussianProcess.isProbabilityMeasure
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have hc0 : ∀ t ω, libProcess Z t ω 0 = (Real.sqrt 2)⁻¹ * (z.re + B₁ t ω) := by
    intro t ω
    simp [libProcess, libPoint_apply_zero, hZ]
  have hc1 : ∀ t ω, libProcess Z t ω 1 = (Real.sqrt 2)⁻¹ * (z.im + B₂ t ω) := by
    intro t ω
    simp [libProcess, libPoint_apply_one, hZ]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h₁.eval_zero_ae_eq_zero, h₂.eval_zero_ae_eq_zero] with ω a b
    show libPoint (Z 0 ω) = libPoint z
    rw [hZ, a, b]
    simp
  · intro i
    fin_cases i
    · have he : (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt (2 : ℕ) * (libProcess Z t ω 0 - libPoint z 0)) = B₁ := by
        funext t ω
        rw [hc0, libPoint_apply_zero, Nat.cast_ofNat]
        field_simp
        ring
      simpa using he ▸ h₁
    · have he : (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt (2 : ℕ) * (libProcess Z t ω 1 - libPoint z 1)) = B₂ := by
        funext t ω
        rw [hc1, libPoint_apply_one, Nat.cast_ofNat]
        field_simp
        ring
      simpa using he ▸ h₂
  · refine iIndepFun_fin_two ?_
    have hφ : ∀ c : ℝ, Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt 2)⁻¹ * (c + g t) := fun c =>
      measurable_pi_lambda _ fun t => ((measurable_pi_apply t).const_add _).const_mul _
    have h := hind.comp (hφ z.re) (hφ z.im)
    have e0 : (fun (ω : Ω) (t : ℝ≥0) => libProcess Z t ω 0) =
        (fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt 2)⁻¹ * (z.re + g t)) ∘ fun ω t => B₁ t ω := by
      funext ω t
      exact hc0 t ω
    have e1 : (fun (ω : Ω) (t : ℝ≥0) => libProcess Z t ω 1) =
        (fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => (Real.sqrt 2)⁻¹ * (z.im + g t)) ∘ fun ω t => B₂ t ω := by
      funext ω t
      exact hc1 t ω
    rw [e0, e1]
    exact h

/-! ### The strong Markov property in our terms -/

/-- The inverse of `libPoint`: `v ↦ √2 (v(0) + i v(1))` (FILL for line 1441). -/
def libPointInv (v : EuclideanSpace ℝ (Fin 2)) : ℂ := Real.sqrt 2 • planarEquiv.symm v

/-- `libPointInv` undoes `libPoint` on differences: `libPointInv (libPoint a - libPoint b) = a - b`. -/
theorem libPointInv_libPoint_sub (a b : ℂ) : libPointInv (libPoint a - libPoint b) = a - b := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [libPointInv, libPoint, libPoint, ← smul_sub, ← map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply,
    smul_smul, mul_inv_cancel₀ h2, one_smul]

/-- `libPointInv` undoes `libPoint`. -/
theorem libPointInv_libPoint (a : ℂ) : libPointInv (libPoint a) = a := by
  have h := libPointInv_libPoint_sub a 0
  have h0 : libPoint 0 = 0 := by simp [libPoint]
  rwa [h0, sub_zero, sub_zero] at h

/-- `libPoint` is continuous. -/
theorem continuous_libPoint : Continuous libPoint := by
  unfold libPoint
  fun_prop

/-- `libPointInv` is continuous. -/
theorem continuous_libPointInv : Continuous libPointInv := by
  unfold libPointInv
  fun_prop

/-- FILL (measure theory): `libPoint` generates the Borel sets of `ℂ`, because it has the measurable inverse
`libPointInv`. -/
theorem comap_libPoint :
    MeasurableSpace.comap libPoint (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 2))) =
      (inferInstance : MeasurableSpace ℂ) := by
  refine le_antisymm continuous_libPoint.measurable.comap_le ?_
  have hid : (libPointInv ∘ libPoint) = id := funext libPointInv_libPoint
  calc (inferInstance : MeasurableSpace ℂ)
      = MeasurableSpace.comap (libPointInv ∘ libPoint) inferInstance := by rw [hid, MeasurableSpace.comap_id]
    _ = MeasurableSpace.comap libPoint (MeasurableSpace.comap libPointInv inferInstance) :=
        MeasurableSpace.comap_comp.symm
    _ ≤ MeasurableSpace.comap libPoint inferInstance :=
        MeasurableSpace.comap_mono continuous_libPointInv.measurable.comap_le

/-- FILL (for "the path up to time `T_k`" in the proof of `l.harmonic-exit`, line 1475 of the chapter on continuous
potential theory, pin 65beea4): the natural filtration of `libProcess Z`, to which the library's strong Markov
property refers, is the natural filtration of `Z`. -/
theorem natFiltration_libProcess {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, StronglyMeasurable (Z t))
    (hmL : ∀ t, StronglyMeasurable (libProcess Z t)) :
    LatticeProb.natFiltration (libProcess Z) hmL = Filtration.natural Z hm := by
  apply Filtration.ext
  funext i
  show (⨆ j, ⨆ (_ : j ≤ i), MeasurableSpace.comap (libProcess Z j) inferInstance) =
    ⨆ j, ⨆ (_ : j ≤ i), MeasurableSpace.comap (Z j) inferInstance
  refine iSup_congr fun j => iSup_congr fun _ => ?_
  show MeasurableSpace.comap (libPoint ∘ Z j) inferInstance = _
  rw [← MeasurableSpace.comap_comp, comap_libPoint]

/-- FILL: the restarted path `t ↦ Z_{ρ+t} - Z_ρ` at a measurable random time `ρ` is a measurable function of `ω`, for
a process with measurable values and continuous paths. -/
theorem measurable_restart {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, StronglyMeasurable (Z t))
    (hcont : ∀ ω, Continuous fun t => Z t ω) {ρ : Ω → ℝ≥0} (hρ : Measurable ρ) :
    Measurable fun ω (t : ℝ≥0) => Z (ρ ω + t) ω - Z (ρ ω) ω := by
  have hjoint : StronglyMeasurable (Function.uncurry Z) :=
    stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable hcont hm
  refine measurable_pi_lambda _ fun t => ?_
  exact (hjoint.measurable.comp ((hρ.add measurable_const).prodMk measurable_id)).sub
    (hjoint.measurable.comp (hρ.prodMk measurable_id))

/-- The restart identity for any filtration equal to the natural filtration of `libProcess Z`: the library's strong
Markov property `LatticeProb.IsBrownianSpace.hasStrongMarkovRestart`, read on paths in `ℂ` through `libPointInv`. -/
theorem strongMarkov_restart_aux {Z : ℝ≥0 → Ω → ℂ} {z : ℂ} (hZ : IsPlanarBrownian P Z z)
    (hmL : ∀ t, StronglyMeasurable (libProcess Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    {𝔽 : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)}
    (h𝔽 : 𝔽 = LatticeProb.natFiltration (libProcess Z) hmL)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime 𝔽 fun ω => (τ ω : ℝ≥0∞))
    (E : Set Ω) (hE : MeasurableSet[hτ.measurableSpace] E) (Γ : Set (ℝ≥0 → ℂ)) (hΓ : MeasurableSet Γ) :
    P (E ∩ {ω | (fun t => Z (τ ω + t) ω - Z (τ ω) ω) ∈ Γ}) = P E * P {ω | (fun t => Z t ω - Z 0 ω) ∈ Γ} := by
  subst h𝔽
  have hΛ : Measurable fun (g : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) => libPointInv (g t) :=
    measurable_pi_lambda _ fun t => continuous_libPointInv.measurable.comp (measurable_pi_apply t)
  have hcontL : ∀ ω, Continuous fun t => libProcess Z t ω := fun ω => continuous_libPoint.comp (hcont ω)
  have h := (hZ.isBrownianSpace.hasStrongMarkovRestart hmL hcontL).restart τ hτ E hE _ (hΛ hΓ)
  have e1 : {ω | (fun t => libProcess Z (τ ω + t) ω - libProcess Z (τ ω) ω) ∈
      (fun (g : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) => libPointInv (g t)) ⁻¹' Γ} =
      {ω | (fun t => Z (τ ω + t) ω - Z (τ ω) ω) ∈ Γ} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, libProcess, libPointInv_libPoint_sub]
  have e2 : {ω | (fun t => libProcess Z t ω - libProcess Z 0 ω) ∈
      (fun (g : ℝ≥0 → EuclideanSpace ℝ (Fin 2)) (t : ℝ≥0) => libPointInv (g t)) ⁻¹' Γ} =
      {ω | (fun t => Z t ω - Z 0 ω) ∈ Γ} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, libProcess, libPointInv_libPoint_sub]
  rwa [e1, e2] at h

/-- STRONG MARKOV PROPERTY of planar Brownian motion, restart identity (FILL for "By the strong Markov property at
`T_k`" in the proof of `l.harmonic-exit`, lines 1473-1475 of the chapter on continuous potential theory, pin 65beea4).
Let `Z` be a planar Brownian motion from `z` with measurable values and continuous paths, `τ` a finite stopping time of
its natural filtration, `E` an event of the past at `τ` and `Γ` a measurable set of paths. Then
`P(E ∩ {Z_{τ+·} - Z_τ ∈ Γ}) = P(E) P{Z_· - Z_0 ∈ Γ}`.
From the library's `IsBrownianSpace.hasStrongMarkovRestart` through `IsPlanarBrownian.isBrownianSpace`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.strongMarkov_restart {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (Filtration.natural Z hm) fun ω => (τ ω : ℝ≥0∞))
    (E : Set Ω) (hE : MeasurableSet[hτ.measurableSpace] E) (Γ : Set (ℝ≥0 → ℂ)) (hΓ : MeasurableSet Γ) :
    P (E ∩ {ω | (fun t => Z (τ ω + t) ω - Z (τ ω) ω) ∈ Γ}) = P E * P {ω | (fun t => Z t ω - Z 0 ω) ∈ Γ} :=
  strongMarkov_restart_aux hZ
    (fun t => (continuous_libPoint.measurable.comp (hm t).measurable).stronglyMeasurable) hcont
    (natFiltration_libProcess hm _).symm τ hτ E hE Γ hΓ

/-- FILL (line 1441): if `Z` is a planar Brownian motion from `z`, then `Z_t - Z_0` is a planar Brownian motion from
`0`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.sub_start {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) : IsPlanarBrownian P (fun t ω => Z t ω - Z 0 ω) 0 := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hZ⟩ := hZ
  have hψ : Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => g (0 + t) - g 0 :=
    measurable_pi_lambda _ fun t => (measurable_pi_apply (0 + t)).sub (measurable_pi_apply 0)
  refine ⟨fun t ω => B₁ (0 + t) ω - B₁ 0 ω, fun t ω => B₂ (0 + t) ω - B₂ 0 ω, h₁.shift 0, h₂.shift 0,
    hind.comp hψ hψ, fun t ω => ?_⟩
  show Z t ω - Z 0 ω =
    0 + ((B₁ (0 + t) ω - B₁ 0 ω : ℝ) : ℂ) + ((B₂ (0 + t) ω - B₂ 0 ω : ℝ) : ℂ) * Complex.I
  rw [hZ, hZ, zero_add t]
  push_cast
  ring

/-- FILL (line 1441): being a planar Brownian motion from `0` depends only on the law of the path. If `X` is a planar
Brownian motion from `0`, `Y` has continuous paths, and the paths of `X` and `Y` have the same law, then `Y` is a
planar Brownian motion from `0`. -/
theorem isPlanarBrownian_of_map_eq {X Y : ℝ≥0 → Ω → ℂ} (hX : IsPlanarBrownian P X 0)
    (hXm : Measurable fun ω (t : ℝ≥0) => X t ω) (hYm : Measurable fun ω (t : ℝ≥0) => Y t ω)
    (hYc : ∀ ω, Continuous fun t => Y t ω)
    (hlaw : P.map (fun ω (t : ℝ≥0) => Y t ω) = P.map (fun ω (t : ℝ≥0) => X t ω)) : IsPlanarBrownian P Y 0 := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hX⟩ := hX
  haveI : IsProbabilityMeasure P := h₁.isGaussianProcess.isProbabilityMeasure
  have hre : B₁ = fun t ω => (X t ω).re := by
    funext t ω
    simp [hX]
  have him : B₂ = fun t ω => (X t ω).im := by
    funext t ω
    simp [hX]
  clear hX
  subst hre him
  have key : ∀ {α : Type} [MeasurableSpace α] {Φ : (ℝ≥0 → ℂ) → α}, Measurable Φ →
      P.map (fun ω => Φ fun t => Y t ω) = P.map (fun ω => Φ fun t => X t ω) := by
    intro α _ Φ hΦ
    have a := Measure.map_map (μ := P) hΦ hYm
    have b := Measure.map_map (μ := P) hΦ hXm
    rw [hlaw] at a
    exact a.symm.trans b
  have hR : Measurable fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).re :=
    measurable_pi_lambda _ fun t => Complex.measurable_re.comp (measurable_pi_apply t)
  have hI : Measurable fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).im :=
    measurable_pi_lambda _ fun t => Complex.measurable_im.comp (measurable_pi_apply t)
  refine ⟨fun t ω => (Y t ω).re, fun t ω => (Y t ω).im, ⟨⟨fun I => ?_⟩, ?_⟩, ⟨⟨fun I => ?_⟩, ?_⟩, ?_, fun t ω => ?_⟩
  · have hΦ : Measurable fun g : ℝ≥0 → ℂ => I.restrict fun t => (g t).re := (Finset.measurable_restrict I).comp hR
    exact ⟨(hΦ.comp hYm).aemeasurable, (key hΦ).trans (h₁.hasLaw I).map_eq⟩
  · exact Filter.Eventually.of_forall fun ω => Complex.continuous_re.comp (hYc ω)
  · have hΦ : Measurable fun g : ℝ≥0 → ℂ => I.restrict fun t => (g t).im := (Finset.measurable_restrict I).comp hI
    exact ⟨(hΦ.comp hYm).aemeasurable, (key hΦ).trans (h₂.hasLaw I).map_eq⟩
  · exact Filter.Eventually.of_forall fun ω => Complex.continuous_im.comp (hYc ω)
  · have hx := (indepFun_iff_map_prod_eq_prod_map_map (hR.comp hXm).aemeasurable (hI.comp hXm).aemeasurable).1 hind
    refine (indepFun_iff_map_prod_eq_prod_map_map (hR.comp hYm).aemeasurable (hI.comp hYm).aemeasurable).2 ?_
    have e := key (hR.prodMk hI)
    have e1 : P.map ((fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).re) ∘ fun ω t => Y t ω) =
        P.map ((fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).re) ∘ fun ω t => X t ω) := key hR
    have e2 : P.map ((fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).im) ∘ fun ω t => Y t ω) =
        P.map ((fun (g : ℝ≥0 → ℂ) (t : ℝ≥0) => (g t).im) ∘ fun ω t => X t ω) := key hI
    rw [e1, e2]
    exact e.trans hx
  · rw [zero_add, Complex.re_add_im]

/-- STRONG MARKOV PROPERTY of planar Brownian motion, the restarted process (FILL for "By the strong Markov property at
`T_k`", proof of `l.harmonic-exit`, lines 1473-1475 of the chapter on continuous potential theory, pin 65beea4): for a
planar Brownian motion `Z` with measurable values and continuous paths and a finite stopping time `τ` of its natural
filtration, the restarted process `t ↦ Z_{τ+t} - Z_τ` is a planar Brownian motion from `0`. So
`Z_{τ+t} = Z_τ + (Z_{τ+t} - Z_τ)` is a planar Brownian motion from the point `Z_τ`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.restart_isPlanarBrownian {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (Filtration.natural Z hm) fun ω => (τ ω : ℝ≥0∞)) :
    IsPlanarBrownian P (fun t ω => Z (τ ω + t) ω - Z (τ ω) ω) 0 := by
  have hYm : Measurable fun ω (t : ℝ≥0) => Z (τ ω + t) ω - Z (τ ω) ω :=
    measurable_restart hm hcont (LatticeProb.measurable_of_isStoppingTime hτ)
  have hXm : Measurable fun ω (t : ℝ≥0) => Z t ω - Z 0 ω :=
    measurable_pi_lambda _ fun t => (hm t).measurable.sub (hm 0).measurable
  refine isPlanarBrownian_of_map_eq hZ.sub_start hXm hYm
    (fun ω => ((hcont ω).comp (continuous_const_add (τ ω))).sub continuous_const) ?_
  refine Measure.ext fun Γ hΓ => ?_
  rw [Measure.map_apply hYm hΓ, Measure.map_apply hXm hΓ]
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  have h := hZ.strongMarkov_restart hm hcont τ hτ Set.univ MeasurableSet.univ Γ hΓ
  rw [Set.univ_inter, measure_univ, one_mul] at h
  exact h

/-- STRONG MARKOV PROPERTY of planar Brownian motion, independence of the past (FILL for "given the path up to time
`T_k`", proof of `l.harmonic-exit`, line 1475 of the chapter on continuous potential theory, pin 65beea4): when
`Z_t` is measurable for every `t` and every path is continuous, the restarted process `t ↦ Z_{τ+t} - Z_τ` is
independent of the past at the finite stopping time `τ`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.indep_restart {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hm : ∀ t, StronglyMeasurable (Z t)) (hcont : ∀ ω, Continuous fun t => Z t ω)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime (Filtration.natural Z hm) fun ω => (τ ω : ℝ≥0∞)) :
    Indep hτ.measurableSpace
      (MeasurableSpace.comap (fun ω (t : ℝ≥0) => Z (τ ω + t) ω - Z (τ ω) ω) inferInstance) P := by
  haveI : IsProbabilityMeasure P := hZ.isBrownianSpace.isProbabilityMeasure
  refine (Indep_iff _ _ _).2 ?_
  rintro t1 t2 ht1 ⟨Γ, hΓ, rfl⟩
  have h := hZ.strongMarkov_restart hm hcont τ hτ Set.univ MeasurableSet.univ Γ hΓ
  rw [Set.univ_inter, measure_univ, one_mul] at h
  show P (t1 ∩ {ω | (fun t => Z (τ ω + t) ω - Z (τ ω) ω) ∈ Γ}) =
    P t1 * P {ω | (fun t => Z (τ ω + t) ω - Z (τ ω) ω) ∈ Γ}
  rw [hZ.strongMarkov_restart hm hcont τ hτ t1 ht1 Γ hΓ, h]

end LaplacianGrowth.Continuum.BrownianBridge
