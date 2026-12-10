import LaplacianGrowth.Potential.GreenZd
import LaplacianGrowth.Potential.DiscretePolynomial
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.HittingTime

/-!
# Continuous potential theory: definitions (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

The notions used by the frozen statements of the chapter (`LaplacianGrowth/Book/Statements/ContinuousPotential.lean`),
with a sanity instance for each new one.
/-!
# The statements of `chapter-continuous-potential-theory.tex`

One `Prop` per labelled result of the body of the chapter (book pin `65beea4`, lines 1-2143; the exercises start at
line 2145), in book order. Docstring line numbers are the `\label` lines of `65beea4`. `d.harmonic` and
`d.superharmonic` are the definitions `IsMVHarmonicOn` and `IsSuperharmonicOn`; `d.ballaverage` is Mathlib's average
over the open ball, identified with the book's formula by the `Prop` `d_ballaverage`.

Notions taken from Mathlib: the average `⨍` (book `d.ballaverage`), the surface measure of the unit sphere
`Measure.toSphere` (book lines 306-315: Mathlib's `toSphere_apply'` is the book's cone formula
`S(A) = d · Leb(cone(A) ∩ 𝔹(0, 1))`), `LowerSemicontinuousOn` / `UpperSemicontinuousOn` (the book's sequential
definition, line 125, for functions on a subset of `ℝ^d` with values in `[-∞, +∞]`), `ContDiffOn`, `HasCompactSupport`,
`tsupport`, `TendstoUniformlyOn`, `connectedComponentIn`, `frontier` (the book's `∂`), `IsPreconnected` (the book's
"connected"), `MvPolynomial`, the convolution `σ ⋆ 𝒢` (the book's potential `𝒢σ`, line 966, "the convolution `𝒢σ`",
line 1174), real Brownian motion `ProbabilityTheory.IsBrownianReal`, and the hitting time `MeasureTheory.hittingAfter`
with the process read at it, `MeasureTheory.stoppedValue` (the book's `τ_F = inf {t ≥ 0 : Z_t ∈ F}`, lines 1441-1442, in
`[0, ∞]`).

Notions taken from the library: `EucSpace d = ℝ^d`, `euclLaplacian` (`Δ`), `contGreen` (`𝒢`, real valued, with the
value `0` at the origin; the book's convention `𝒢(0) = +∞` is written out where it matters), `unitBallVolume` (`ω_d`),
`eucBasis`, `mvLaplacian`, `MvDegLE`, `IsHarmonicR` (the `C²`, `Δ h = 0` characterization used by the frozen discrete
statements; see the bridge at the end).

New notions (Mathlib has none), in `LaplacianGrowth.Continuum`, each with a sanity instance below its definitions:
harmonic functions by the mean value property (`IsMVHarmonicAt`, `IsMVHarmonicOn`, book `d.harmonic`; Mathlib's
`InnerProductSpace.HarmonicOnNhd` and the library's `IsHarmonicR` are the `C²` notion, which the book proves equivalent
only at line 375, from `t.harmonicsmooth` and `l.equivalentdefs`), `L¹` and ball averages for functions with values in
`[-∞, +∞]` (`IsEL1On`, `eBallAvg`; Mathlib's `Integrable` and `⨍` are for real functions), superharmonic and subharmonic
functions (`IsSuperharmonicAt`, `IsSuperharmonicOn`, `IsSubharmonicOn`, book `d.superharmonic`), the spherical average
in `ℝ^d` (`sphereAvg`, line 321; Mathlib's `circleAverage` is planar only), the Poisson kernel of the unit ball of `ℝ^d`
(`poissonKernel`, line 476; Mathlib's `poissonKernel` is the planar kernel only), the arcsine law (`arcsineLaw`,
line 1315), planar Brownian motion (`IsPlanarBrownian`, lines 1441-1442), the circular projection (`circProj`,
lines 1700-1701), and the fold across a line (`foldHalfPlane`, `foldAcross`, lines 1851-1856).
-/
-/

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

universe u

namespace LaplacianGrowth.Continuum

section General

variable {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]

/-- `d.harmonic` (65beea4 line 37), at a point: there is a neighbourhood `U` of `x` with `u ∈ L¹(U)` and
`u(y) = Avg_r u(y) = ⨍_{𝔹(y, r)} u` for every open ball `𝔹(y, r) ⊂ U` (`r > 0`). The book also asks `U ⊂ Ω`; for open `Ω`
this is no restriction (replace `U` by `U ∩ Ω`: both conditions pass to subsets), so the point notion does not mention
`Ω`, and only the values of `u` on `Ω` enter `IsMVHarmonicOn Ω u`. -/
def IsMVHarmonicAt (u : E → ℝ) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, IntegrableOn u U ∧
    ∀ y : E, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U → u y = ⨍ z in Metric.ball y r, u z

/-- `d.harmonic` (65beea4 line 37): `u` is harmonic on `Ω` if it is harmonic at every point of `Ω`. -/
def IsMVHarmonicOn (Ω : Set E) (u : E → ℝ) : Prop := ∀ x ∈ Ω, IsMVHarmonicAt u x

/-- `u ∈ L¹(W)` for `u` with values in `[-∞, +∞]` (65beea4 line 157): `u` is finite almost everywhere on `W` and its real
part is integrable there (Mathlib's `Integrable` is for functions with values in a normed space). -/
def IsEL1On (u : E → EReal) (W : Set E) : Prop :=
  (∀ᵐ y ∂(volume.restrict W), u y ≠ ⊤ ∧ u y ≠ ⊥) ∧ IntegrableOn (fun y => (u y).toReal) W

/-- The ball average `Avg_r u(x) = ⨍_{𝔹(x, r)} u` (`d.ballaverage`, 65beea4 line 17) of a function with values in
`[-∞, +∞]` that is in `L¹(𝔹(x, r))`: the average of the real parts, `u` being finite almost everywhere there. It is
used only for balls on which `u` is integrable (a ball inside the neighbourhood `W` of `d.superharmonic`, or a ball whose
closure lies in the open set where `u` is superharmonic). -/
noncomputable def eBallAvg (u : E → EReal) (x : E) (r : ℝ) : ℝ := ⨍ y in Metric.ball x r, (u y).toReal

/-- `d.superharmonic` (65beea4 lines 157-159), at a point: there is a neighbourhood `W` of `x` with `u ∈ L¹(W)` and
`u(y) ≥ Avg_r u(y)` for every open ball `𝔹(y, r) ⊂ W` (`r > 0`); see `IsMVHarmonicAt` for the condition `W ⊂ Ω`. -/
def IsSuperharmonicAt (u : E → EReal) (x : E) : Prop :=
  ∃ W ∈ 𝓝 x, IsEL1On u W ∧ ∀ y : E, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ W → (eBallAvg u y r : EReal) ≤ u y

/-- `d.superharmonic` (65beea4 lines 157 and 162): `u : Ω → ℝ ∪ {+∞}` (here: `u ≠ -∞` on `Ω`) is superharmonic at every
point of `Ω`. -/
def IsSuperharmonicOn (Ω : Set E) (u : E → EReal) : Prop :=
  (∀ x ∈ Ω, u x ≠ ⊥) ∧ ∀ x ∈ Ω, IsSuperharmonicAt u x

/-- `d.superharmonic` (65beea4 line 162): `u` is subharmonic on `Ω` if `-u` is superharmonic on `Ω` (so `u` takes values
in `ℝ ∪ {-∞}`). -/
def IsSubharmonicOn (Ω : Set E) (u : E → EReal) : Prop := IsSuperharmonicOn Ω (fun x => -u x)

/-- Sanity (`IsEL1On`, `eBallAvg`, `IsSuperharmonicAt`): a function harmonic at `x`, with values in `ℝ ⊂ [-∞, +∞]`, is
superharmonic at `x`. -/
theorem IsMVHarmonicAt.isSuperharmonicAt {u : E → ℝ} {x : E} (h : IsMVHarmonicAt u x) :
    IsSuperharmonicAt (fun y => (u y : EReal)) x := by
  obtain ⟨U, hU, hint, hmv⟩ := h
  refine ⟨U, hU, ⟨Filter.Eventually.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simpa only [EReal.toReal_coe] using hint
  · intro y r hr hsub
    simp only [eBallAvg, EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.2 (hmv y r hr hsub).symm.le

/-- Sanity (`IsSuperharmonicOn`): a function harmonic on `Ω` is superharmonic on `Ω`. -/
theorem IsMVHarmonicOn.isSuperharmonicOn {Ω : Set E} {u : E → ℝ} (h : IsMVHarmonicOn Ω u) :
    IsSuperharmonicOn Ω (fun y => (u y : EReal)) :=
  ⟨fun _ _ => EReal.coe_ne_bot _, fun x hx => (h x hx).isSuperharmonicAt⟩

end General

/-- The surface measure `S` of the unit sphere `∂𝔹(0, 1) ⊂ ℝ^d` (65beea4 lines 306-315), Mathlib's `toSphere` of
Lebesgue measure; its total mass is `d ω_d` (`unitSphereMeasure_univ`). -/
noncomputable abbrev unitSphereMeasure (d : ℕ) : Measure (Metric.sphere (0 : EucSpace d) 1) :=
  (volume : Measure (EucSpace d)).toSphere

/-- The spherical average `avg_r u(x) = (d ω_d r^{d-1})⁻¹ ∫_{∂𝔹(x, r)} u dS` (65beea4 line 321), written on the unit
sphere through `y ↦ x + r y`, which carries `r^{d-1} S` to the surface measure of `∂𝔹(x, r)`. Used for `r > 0`. -/
noncomputable def sphereAvg {d : ℕ} (u : EucSpace d → ℝ) (x : EucSpace d) (r : ℝ) : ℝ :=
  ⨍ y, u (x + r • (y : EucSpace d)) ∂unitSphereMeasure d

/-- The Poisson kernel `P(x, y) = (1 - |x|²)/|x - y|^d` of the unit ball of `ℝ^d` (65beea4 line 476,
`eq:thepoissonkernel`), used for `x ∈ 𝔹(0, 1)` and `y ∈ ∂𝔹(0, 1)`. -/
noncomputable def poissonKernel {d : ℕ} (x y : EucSpace d) : ℝ := (1 - ‖x‖ ^ 2) / ‖x - y‖ ^ d

/-- The potential `𝒢σ(x) = ∫ 𝒢(x - y) σ(y) dy` (65beea4 line 966, `eq:thepotential`): Mathlib's convolution `σ ⋆ 𝒢`
for the product of reals, `(σ ⋆ 𝒢)(x) = ∫ σ(y) 𝒢(x - y) dy` (`contPotential_apply`). Used for `σ` bounded, measurable,
with compact support; the value `𝒢(0)` enters only on the null set `y = x`. -/
noncomputable def contPotential (d : ℕ) (σ : EucSpace d → ℝ) : EucSpace d → ℝ :=
  convolution σ (contGreen d) (ContinuousLinearMap.mul ℝ ℝ) volume

/-- The arcsine law `μ_{α,β}(dt) = dt/(π √((t - α)(β - t)))` on `(α, β)` (65beea4 line 1315); used for `α < β`. -/
noncomputable def arcsineLaw (α β : ℝ) : Measure ℝ :=
  (volume : Measure ℝ).withDensity
    ((Set.Ioo α β).indicator fun t => ENNReal.ofReal (1 / (Real.pi * Real.sqrt ((t - α) * (β - t)))))

/-- `Z` is a planar Brownian motion started at `z` under `P` (65beea4 lines 1441-1442; `ℝ²` is `ℂ`):
`Z_t = z + B¹_t + i B²_t` for independent real Brownian motions `B¹, B²` (Mathlib's `IsBrownianReal`: started at `0`,
the finite dimensional laws of Brownian motion, almost surely continuous paths). Mathlib has real Brownian motion only.
Frozen: the frozen statements of `LaplacianGrowth/Book/Statements/ContinuousPotentialBrownian.lean` use it, so it is
frozen with them and must not change. Existence from every point, the link with `IsBrownianSpace 2` of the
Lattice-Probability library and the strong Markov property are in `Continuum/BrownianBridge.lean`; invariance under
rotations and reflections is in `Continuum/Brownian/Invariance.lean`. -/
def IsPlanarBrownian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) (z : ℂ) : Prop :=
  ∃ B₁ B₂ : ℝ≥0 → Ω → ℝ, ProbabilityTheory.IsBrownianReal B₁ P ∧ ProbabilityTheory.IsBrownianReal B₂ P ∧
    ProbabilityTheory.IndepFun (fun ω t => B₁ t ω) (fun ω t => B₂ t ω) P ∧
    ∀ t ω, Z t ω = z + (B₁ t ω : ℂ) + (B₂ t ω : ℂ) * Complex.I

/-- The circular projection `K* = {|z| : z ∈ K}` (65beea4 lines 1700-1701), as a subset of the positive real axis of `ℂ`.
Frozen: the frozen statement `t_beurling_projection` of
`LaplacianGrowth/Book/Statements/ContinuousPotentialBrownian.lean` uses it, so it must not change. -/
def circProj (K : Set ℂ) : Set ℂ := (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) '' K

/-- The open half-plane `ℍ_ℓ` bounded by the line `ℓ = ℝ e^{iθ}` that contains the negative real axis (65beea4 line 1851;
`ℓ` is not the real axis, `sin θ ≠ 0`): the points `z` with `Im(z e^{-iθ})` of the sign of `Im(-e^{-iθ}) = sin θ`. -/
noncomputable def foldHalfPlane (θ : ℝ) : Set ℂ :=
  {z | 0 < (z * Complex.exp (-((θ : ℂ) * Complex.I))).im * Real.sin θ}

/-- The fold `𝓕_ℓ E = (E ∖ ℍ_ℓ) ∪ 𝓡_ℓ(E ∩ ℍ_ℓ)` across `ℓ = ℝ e^{iθ}` (65beea4 line 1856), `𝓡_ℓ z = e^{2iθ} z̄` the reflection
in `ℓ`. -/
noncomputable def foldAcross (θ : ℝ) (E : Set ℂ) : Set ℂ :=
  (E \ foldHalfPlane θ) ∪
    (fun z => Complex.exp (2 * (θ : ℂ) * Complex.I) * (starRingEnd ℂ) z) '' (E ∩ foldHalfPlane θ)

section Sanity

/-! ### Sanity instances of the new notions -/

/-- Sanity (`IsMVHarmonicOn`): a constant function is harmonic on `ℝ^d`. -/
theorem isMVHarmonicOn_const (d : ℕ) (c : ℝ) :
    IsMVHarmonicOn (Set.univ : Set (EucSpace d)) (fun _ => c) := by
  intro x _
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, integrableOn_const measure_ball_lt_top.ne, ?_⟩
  intro y r hr _
  exact (setAverage_const (Metric.measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne c).symm

/-- Sanity (`eBallAvg`): the ball average of a constant is the constant. -/
theorem eBallAvg_const {d : ℕ} (c : ℝ) (x : EucSpace d) {r : ℝ} (hr : 0 < r) :
    eBallAvg (fun _ => (c : EReal)) x r = c := by
  simp only [eBallAvg, EReal.toReal_coe]
  exact setAverage_const (Metric.measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne c

/-- Sanity (`unitSphereMeasure`, normalization of `avg_r`, 65beea4 lines 315-321): the surface measure of the unit sphere
of `ℝ^d` has total mass `d ω_d`. -/
theorem unitSphereMeasure_univ (d : ℕ) :
    (unitSphereMeasure d Set.univ).toReal = d * unitBallVolume d := by
  simp [unitSphereMeasure, unitBallVolume, ENNReal.toReal_mul]

/-- Sanity (`sphereAvg`): the spherical average of a constant is the constant (`d ≥ 1`). -/
theorem sphereAvg_const (d : ℕ) (c : ℝ) (x : EucSpace (d + 1)) (r : ℝ) :
    sphereAvg (fun _ => c) x r = c := by
  haveI : NeZero (unitSphereMeasure (d + 1)) := ⟨by
    simp [unitSphereMeasure]⟩
  unfold sphereAvg
  exact average_const _ c

/-- Sanity (`poissonKernel`): the Poisson kernel is positive for `x` in the open unit ball and `y` on the unit sphere. -/
theorem poissonKernel_pos {d : ℕ} {x y : EucSpace d} (hx : ‖x‖ < 1) (hy : ‖y‖ = 1) :
    0 < poissonKernel x y := by
  have hxy : x - y ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [h, hy] at hx
    exact lt_irrefl _ hx
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  exact div_pos h1 (pow_pos (norm_pos_iff.2 hxy) d)

/-- Sanity (`poissonKernel`): `P(0, y) = 1` on the unit sphere (65beea4 line 524). -/
theorem poissonKernel_zero_left {d : ℕ} {y : EucSpace d} (hy : ‖y‖ = 1) : poissonKernel 0 y = 1 := by
  simp [poissonKernel, hy]

/-- Bridge (`contPotential`): Mathlib's convolution `σ ⋆ 𝒢` is the book's `𝒢σ(x) = ∫ 𝒢(x - y) σ(y) dy`
(65beea4 line 966). -/
theorem contPotential_apply (d : ℕ) (σ : EucSpace d → ℝ) (x : EucSpace d) :
    contPotential d σ x = ∫ y, contGreen d (x - y) * σ y := by
  rw [contPotential, convolution_mul]
  congr 1
  funext y
  ring

/-- Sanity (`IsPlanarBrownian`): a planar Brownian motion started at `z` is at `z` at time `0`, almost surely.
(Existence from every point: `BrownianBridge.exists_isPlanarBrownian` in `Continuum/BrownianBridge.lean`.) -/
theorem IsPlanarBrownian.ae_eval_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) : ∀ᵐ ω ∂P, Z 0 ω = z := by
  obtain ⟨B₁, B₂, h₁, h₂, -, hZ⟩ := hZ
  filter_upwards [h₁.eval_zero_ae_eq_zero, h₂.eval_zero_ae_eq_zero] with ω h1 h2
  rw [hZ, h1, h2]
  simp

/-- Sanity (`circProj`): the circular projection of `{i}` is `{1}`. -/
example : circProj {Complex.I} = {1} := by
  simp [circProj]

/-- Sanity (`foldHalfPlane`): for a line `ℓ = ℝ e^{iθ}` other than the real axis, `ℍ_ℓ` contains the negative real
axis. -/
theorem ofReal_mem_foldHalfPlane {θ a : ℝ} (hθ : Real.sin θ ≠ 0) (ha : a < 0) : (a : ℂ) ∈ foldHalfPlane θ := by
  have hexp : -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  simp only [foldHalfPlane, Set.mem_setOf_eq, hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    Real.sin_neg]
  nlinarith [mul_self_pos.2 hθ]

/-- Sanity (`foldAcross`): the fold across the imaginary axis (`θ = π/2`) maps `{-1}` to `{1}`. -/
example : foldAcross (Real.pi / 2) {-1} = {1} := by
  have hmem : (-1 : ℂ) ∈ foldHalfPlane (Real.pi / 2) := by
    have h := ofReal_mem_foldHalfPlane (θ := Real.pi / 2) (a := -1) (by simp) (by norm_num)
    simpa using h
  have h1 : ({-1} : Set ℂ) \ foldHalfPlane (Real.pi / 2) = ∅ :=
    Set.sdiff_eq_empty.2 (Set.singleton_subset_iff.2 hmem)
  have h2 : ({-1} : Set ℂ) ∩ foldHalfPlane (Real.pi / 2) = {-1} :=
    Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hmem)
  have h3 : Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -1 := by
    rw [show 2 * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = (Real.pi : ℂ) * Complex.I by push_cast; ring]
    exact Complex.exp_pi_mul_I
  rw [foldAcross, h1, h2, Set.empty_union, Set.image_singleton]
  simp only [h3]
  simp

end Sanity

end LaplacianGrowth.Continuum

/-! Moved from `MultipleSources/OvalExterior.lean` (shared by several modules). -/

namespace LaplacianGrowth.MultipleSources.OvalExterior

noncomputable section

open MeasureTheory Filter Topology Set Metric
open LaplacianGrowth LaplacianGrowth.Continuum
variable {a : ℝ}

/-- FILL: the sum of two functions harmonic at `x` is harmonic at `x` (in the intersection of the two neighbourhoods,
the mean value property is linear). -/
theorem isMVHarmonicAt_add {u v : ℂ → ℝ} {x : ℂ} (hu : IsMVHarmonicAt u x) (hv : IsMVHarmonicAt v x) :
    IsMVHarmonicAt (fun z => u z + v z) x := by
  obtain ⟨U, hU, hUi, hUm⟩ := hu
  obtain ⟨V, hV, hVi, hVm⟩ := hv
  refine ⟨U ∩ V, inter_mem hU hV, (hUi.mono_set inter_subset_left).add (hVi.mono_set inter_subset_right),
    fun y r hr hsub => ?_⟩
  have h1 := hUm y r hr (hsub.trans inter_subset_left)
  have h2 := hVm y r hr (hsub.trans inter_subset_right)
  simp only [setAverage_eq] at h1 h2 ⊢
  rw [integral_add (hUi.mono_set (hsub.trans inter_subset_left)) (hVi.mono_set (hsub.trans inter_subset_right)),
    smul_add, ← h1, ← h2]

end

end LaplacianGrowth.MultipleSources.OvalExterior
