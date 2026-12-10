import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Green function, potential kernel and lattice approximation on `ℤ^d` and `δℤ^d`: definitions

Book definitions from `chapter-discrete-potential-theory.tex` (pin `65beea4`): discrete balls, the Green function `𝒢`, the potential kernel `a`, the killed
Green function, exit expectations, and the lattice `δℤ^d` approximating `ℝ^d`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

universe u

namespace LaplacianGrowth

/-- The Euclidean norm `|x|` of a site `x ∈ ℤ^d`. -/
noncomputable def zdNorm {d : ℕ} (x : Fin d → ℤ) : ℝ := Real.sqrt (∑ i, ((x i : ℤ) : ℝ) ^ 2)

/-- The discrete ball `𝔹^∙_r = 𝔹^∙(0, r) = {y ∈ ℤ^d : |y| < r}` (65beea4 lines 44-45). -/
def zdBall (d : ℕ) (r : ℝ) : Set (Fin d → ℤ) := {y | zdNorm y < r}

/-- `𝒢_n(x) = (1/2d) E_0 ∑_{k=0}^n 1{X_k = x}` (65beea4 line 402), for simple random walk from the origin of `ℤ^d`. -/
noncomputable def zdGreenN (d n : ℕ) (x : Fin d → ℤ) : ℝ :=
  (1 / (2 * d : ℝ)) * ∑ k ∈ Finset.range (n + 1), (driverLaw {ω | (zd d).walkPath 0 ω k = x}).toReal

/-- The potential kernel `a(x) = lim_{n→∞} (𝒢_n(0) - 𝒢_n(x))` (65beea4 lines 546-553, `eq:potentialkerneldef`), `limUnder` of the sequence (the existence
of the limit is asserted by the statements that need it). -/
noncomputable def potentialKernel (d : ℕ) (x : Fin d → ℤ) : ℝ := limUnder atTop fun n => zdGreenN d n 0 - zdGreenN d n x

/-- The Green function of the book (65beea4 lines 530-539 and 565): `𝒢(x) = lim_{n→∞} 𝒢_n(x)` for `d ≥ 3`, and `𝒢 = -a` for `d = 1, 2`. -/
noncomputable def zdGreen (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  if d ≤ 2 then - potentialKernel d x else limUnder atTop fun n => zdGreenN d n x

/-- The killed Green function `𝒢_A(x, y) = (1/2d) ∑_{n≥0} P_x{X_n = y, n < τ_{A^c}}` (65beea4 lines 827-834, `eq:thegreenkernel`), in `ℝ≥0∞` (it is
finite for the sets considered). -/
noncomputable def zdKilledGreen (d : ℕ) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) : ℝ≥0∞ :=
  (2 * d : ℝ≥0∞)⁻¹ * ∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}

/-- `E_x[f(X_{τ_{∂A}})]` for simple random walk on `ℤ^d` from `x`, `X_τ` read at the (almost surely finite) exit time `τ_{∂A}`. -/
noncomputable def zdExitExp (d : ℕ) (A : Set (Fin d → ℤ)) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  ∫ ω, f ((zd d).walkPath x ω (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat) ∂driverLaw

/-- `ω_d`, the volume of the unit ball of `ℝ^d`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- `a_d = 1/(d (d - 2) ω_d)` (65beea4 `chapter-discrete-potential-theory.tex` line 785;
`chapter-continuous-potential-theory.tex` line 977). -/
noncomputable def greenConstAd (d : ℕ) : ℝ := 1 / (d * (d - 2) * unitBallVolume d)

/-- `κ = (2 γ_E + log 8)/(4π)` (65beea4 line 797), `γ_E` Euler's constant. -/
noncomputable def potentialKappa : ℝ := (2 * Real.eulerMascheroniConstant + Real.log 8) / (4 * Real.pi)

/-- `ℝ^d` with the Euclidean norm. -/
abbrev EucSpace (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The `i`th coordinate vector `𝐞_i` of `ℝ^d`. -/
noncomputable def eucBasis (d : ℕ) (i : Fin d) : EucSpace d := EuclideanSpace.single i 1

/-- The lattice `δℤ^d ⊂ ℝ^d`. -/
def latticeDelta (d : ℕ) (δ : ℝ) : Set (EucSpace d) := {x | ∀ i, ∃ z : ℤ, x i = δ * z}

/-- `Ω_δ^+ = {x ∈ Ω ∩ δℤ^d : x + t 𝐞_i ∈ Ω for every t ∈ [-δ, δ] and 1 ≤ i ≤ d}` (65beea4 line 1070, `eq:interiorlatticepoints`). -/
def interiorLatticePoints (d : ℕ) (δ : ℝ) (Ω : Set (EucSpace d)) : Set (EucSpace d) :=
  {x | x ∈ Ω ∧ x ∈ latticeDelta d δ ∧ ∀ i, ∀ t ∈ Set.Icc (-δ) δ, x + t • eucBasis d i ∈ Ω}

/-- The discrete Laplacian on `δℤ^d`, `Δ_δ^∙ f(x) = δ^{-2} ∑_{y ∼ x} (f(y) - f(x))` over the `2d` neighbours `x ± δ 𝐞_i` (65beea4 line 1055). -/
noncomputable def discreteLapDelta (d : ℕ) (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  (δ ^ 2)⁻¹ * ∑ i, ((f (x + δ • eucBasis d i) - f x) + (f (x - δ • eucBasis d i) - f x))

/-- The Laplacian of `ℝ^d`, `Δ f(x) = ∑_i ∂_i² f(x)`. -/
noncomputable def euclLaplacian (d : ℕ) (f : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  ∑ i, iteratedFDeriv ℝ 2 f x ![eucBasis d i, eucBasis d i]

/-- The pure partial derivative `∂^k f / ∂x_i^k (x)`. -/
noncomputable def purePartial (d k : ℕ) (f : EucSpace d → ℝ) (i : Fin d) (x : EucSpace d) : ℝ :=
  iteratedFDeriv ℝ k f x (fun _ => eucBasis d i)

/-- `h` is harmonic in the open set `Ω ⊂ ℝ^d`: `C²` with `Δ h = 0`. -/
def IsHarmonicR (d : ℕ) (Ω : Set (EucSpace d)) (h : EucSpace d → ℝ) : Prop :=
  ContDiffOn ℝ 2 h Ω ∧ ∀ x ∈ Ω, euclLaplacian d h x = 0

/-- The outer boundary `∂U` of `U ⊂ δℤ^d` in `δℤ^d`: the sites of `δℤ^d ∖ U` that differ by `δ` in exactly one coordinate from a site of `U`. -/
def latticeOuterBoundary (d : ℕ) (δ : ℝ) (U : Set (EucSpace d)) : Set (EucSpace d) :=
  {y | y ∈ latticeDelta d δ ∧ y ∉ U ∧ ∃ x ∈ U, ∃ i, y = x + δ • eucBasis d i ∨ y = x - δ • eucBasis d i}

/-- The embedding `ℤ^d ⊂ ℝ^d`. -/
noncomputable def zdToEuc (d : ℕ) (x : Fin d → ℤ) : EucSpace d := WithLp.toLp 2 fun i => (x i : ℝ)

/-- The discrete ball `𝔹^∙(x, r) = {y ∈ ℤ^d : |y - x| < r}` centred at `x` (65beea4 `chapter-discrete-potential-theory.tex` lines 44-45). -/
def zdBallAt (d : ℕ) (x : Fin d → ℤ) (r : ℝ) : Set (Fin d → ℤ) := {y | zdNorm (y - x) < r}

/-- The Green function `𝒢_{ℝ^d}` of `ℝ^d`, `-(1/2π) log |x|` for `d = 2` and `a_d |x|^{2-d}` for `d ≥ 3` (65beea4 `chapter-continuous-potential-theory.tex` line 971,
`eq:greenkernel`). -/
noncomputable def contGreen (d : ℕ) (x : EucSpace d) : ℝ :=
  if d = 2 then -(1 / (2 * Real.pi)) * Real.log ‖x‖ else greenConstAd d * ‖x‖ ^ (2 - (d : ℝ))

/-- `P_y{τ_K < ∞, X_{τ_K} = z}` for simple random walk on `ℤ^d` from `y`, `τ_K` the hitting time of `K` (65beea4 `chapter-discrete-potential-theory.tex` line 2400). -/
noncomputable def zdHitProb (d : ℕ) (K : Set (Fin d → ℤ)) (y z : Fin d → ℤ) : ℝ :=
  (driverLaw {ω | Digraph.hitTime K ((zd d).walkPath y ω) ≠ ⊤ ∧
    (zd d).walkPath y ω (Digraph.hitTime K ((zd d).walkPath y ω)).toNat = z}).toReal

/-- `E_y[F(X_{τ_K})]` for simple random walk on `ℤ^d` from `y` (`τ_K` is almost surely finite when it is used; the value at an infinite hitting time is the junk value `F(X_0)`). -/
noncomputable def zdHitExp (d : ℕ) (K : Set (Fin d → ℤ)) (F : (Fin d → ℤ) → ℝ) (y : Fin d → ℤ) : ℝ :=
  ∫ ω, F ((zd d).walkPath y ω (Digraph.hitTime K ((zd d).walkPath y ω)).toNat) ∂driverLaw

/-- The harmonic measure of `K` from infinity, `ℋ_K(z) = lim_{|y|→∞} P_y{X_{τ_K} = z}` (65beea4 `chapter-discrete-potential-theory.tex` line 2403,
`d.external-harmonic-measure`); `|y| → ∞` is the cofinite filter of `ℤ²`, and `limUnder` is the junk value `0` if the limit does not exist
(its existence is part of `l.external-harmonic-measure-exists`). -/
noncomputable def extHarmonicMeasure (K : Set (Fin 2 → ℤ)) (z : Fin 2 → ℤ) : ℝ :=
  limUnder cofinite fun y => zdHitProb 2 K y z

end LaplacianGrowth

/-! Moved from `Potential/BallExit.lean` (shared by several modules). -/

namespace LaplacianGrowth.BallExit

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
variable {d : ℕ}

theorem zdNorm_nonneg (y : Fin d → ℤ) : 0 ≤ zdNorm y := Real.sqrt_nonneg _

end

end LaplacianGrowth.BallExit

/-! Moved from `Continuum/DistributionalSuper.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.DistributionalSuper

noncomputable section

open MeasureTheory Filter Topology Set Metric
variable {d : ℕ}
variable {u : EucSpace d → ℝ}

/-- Translation: `∫_{𝔹(y, r)} ū(z - t) dz = ∫_{𝔹(y - t, r)} ū`. -/
theorem integral_ball_sub (ū : EucSpace d → ℝ) (y t : EucSpace d) (r : ℝ) :
    ∫ z in ball y r, ū (z - t) = ∫ w in ball (y - t) r, ū w := by
  have hpre : (fun z : EucSpace d => z - t) ⁻¹' ball (y - t) r = ball y r := by
    ext z
    simp [mem_ball]
  have h := (measurePreserving_sub_right (volume : Measure (EucSpace d)) t).setIntegral_preimage_emb
    (measurableEmbedding_subRight t) ū (ball (y - t) r)
  rwa [hpre] at h

end

end LaplacianGrowth.Continuum.DistributionalSuper

/-! Moved from `Continuum/Planar.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.Planar

noncomputable section

open MeasureTheory Filter Topology Set Metric Complex

/-- The identification of `ℂ` with `ℝ²` (book line 379): `z ↦ (Re z, Im z)`, a linear isometry
(also the reading of the library's `𝒢` and `𝒢σ` of `ℝ²` on `ℂ`, 65beea4 line 29). -/
noncomputable def planarEquiv : ℂ ≃ₗᵢ[ℝ] EucSpace 2 := Complex.orthonormalBasisOneI.repr

end

end LaplacianGrowth.Continuum.Planar

/-! Moved from `Growth/DivisibleScaling/AbelianBallBoundsCube.lean` (shared by several modules). -/

namespace LaplacianGrowth.DivisibleScaling.AbelianBall

noncomputable section

open LaplacianGrowth Digraph
variable {d : ℕ}

theorem zdNorm_eq_norm_zdToEuc (x : Fin d → ℤ) : zdNorm x = ‖zdToEuc d x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [zdToEuc, zdNorm, Real.norm_eq_abs, sq_abs]

end

end LaplacianGrowth.DivisibleScaling.AbelianBall

/-! Moved from `Continuum/GreenIntegrable.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.GreenIntegrable

noncomputable section

open MeasureTheory Metric Set Filter
variable {d : ℕ}

/-- `𝒢` is measurable (`-(1/2π) log |x|` for `d = 2`, `a_d |x|^{2-d}` for `d ≥ 3`; the value at `0` is irrelevant). -/
theorem measurable_contGreen (d : ℕ) : Measurable (contGreen d) := by
  by_cases h : d = 2
  · have hfun : contGreen d = fun x => -(1 / (2 * Real.pi)) * Real.log ‖x‖ := by
      funext x
      simp [contGreen, h]
    rw [hfun]
    exact (Real.measurable_log.comp measurable_norm).const_mul _
  · have hfun : contGreen d = fun x => greenConstAd d * ‖x‖ ^ (2 - (d : ℝ)) := by
      funext x
      simp [contGreen, h]
    rw [hfun]
    exact (measurable_norm.pow_const _).const_mul _

end

end LaplacianGrowth.Continuum.GreenIntegrable

/-! Moved from `Growth/DivisibleScaling/AbelianBallBoundsCube.lean` (shared by several modules). -/

namespace LaplacianGrowth.DivisibleScaling.AbelianBall

noncomputable section

open LaplacianGrowth Digraph
variable {d : ℕ}

theorem zdNorm_zero' : zdNorm (0 : Fin d → ℤ) = 0 := by
  simp [zdNorm]

end

end LaplacianGrowth.DivisibleScaling.AbelianBall

/-! Moved from `Potential/DirichletConvergence.lean` (shared by several modules). -/

namespace LaplacianGrowth.DirichletConvergence

noncomputable section

open Filter Topology
variable {d : ℕ}

/-- The embedding `z ↦ δ z` of `ℤ^d` into the lattice `δℤ^d ⊂ ℝ^d`. -/
noncomputable def phi (d : ℕ) (δ : ℝ) (z : Fin d → ℤ) : EucSpace d := δ • zdToEuc d z

end

end LaplacianGrowth.DirichletConvergence

/-! Moved from `Potential/ExercisesCompactnessScaling.lean` (shared by several modules). -/

namespace LaplacianGrowth.CompactnessScaling

noncomputable section

open Metric
open LaplacianGrowth
variable {d : ℕ}

theorem lat_add_single (δ : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    DirichletConvergence.phi d δ (z + Pi.single i 1) = DirichletConvergence.phi d δ z + δ • eucBasis d i := by
  ext j
  by_cases h : j = i
  · subst h
    simp [DirichletConvergence.phi, zdToEuc, eucBasis]
    ring
  · simp [DirichletConvergence.phi, zdToEuc, eucBasis, h]

end

end LaplacianGrowth.CompactnessScaling

/-! Moved from `Potential/ExercisesCompactnessScaling.lean` (shared by several modules). -/

namespace LaplacianGrowth.CompactnessScaling

noncomputable section

open Metric
open LaplacianGrowth
variable {d : ℕ}

theorem lat_sub_single (δ : ℝ) (z : Fin d → ℤ) (i : Fin d) :
    DirichletConvergence.phi d δ (z - Pi.single i 1) = DirichletConvergence.phi d δ z - δ • eucBasis d i := by
  ext j
  by_cases h : j = i
  · subst h
    simp [DirichletConvergence.phi, zdToEuc, eucBasis]
    ring
  · simp [DirichletConvergence.phi, zdToEuc, eucBasis, h]

end

end LaplacianGrowth.CompactnessScaling

/-! Moved from `Potential/DirichletConvergence.lean` (shared by several modules). -/

namespace LaplacianGrowth.DirichletConvergence

noncomputable section

open Filter Topology
variable {d : ℕ}

theorem phi_mem_latticeDelta (δ : ℝ) (z : Fin d → ℤ) : phi d δ z ∈ latticeDelta d δ :=
  fun i => ⟨z i, by simp [phi, zdToEuc]⟩

end

end LaplacianGrowth.DirichletConvergence

/-! Moved from `Continuum/DivergenceBall.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.DivergenceBall

noncomputable section

open MeasureTheory Filter Topology Set Metric
variable {d : ℕ}

/-- The Laplacian as the sum of the second derivatives `D(Dv)(z)(𝐞_i)(𝐞_i)` (`iteratedFDeriv_two_apply`). -/
theorem euclLaplacian_eq_sum_fderiv_fderiv (v : EucSpace d → ℝ) (z : EucSpace d) :
    euclLaplacian d v z = ∑ i, fderiv ℝ (fderiv ℝ v) z (eucBasis d i) (eucBasis d i) := by
  unfold euclLaplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

end

end LaplacianGrowth.Continuum.DivergenceBall

/-! Moved from `Continuum/BrownianD/GaussHeat.lean` (shared by several modules). -/

namespace LaplacianGrowth.Continuum.GaussHeat

noncomputable section

open MeasureTheory ProbabilityTheory Set
variable {d : ℕ}
local notation "γ" => stdGaussian (EucSpace d)

theorem norm_eucBasis' (i : Fin d) : ‖eucBasis d i‖ = 1 := by
  simp [eucBasis]

end

end LaplacianGrowth.Continuum.GaussHeat

/-! Moved from `Growth/ExternalDLA/HighDimCapacity.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExternalDLA.HighDimCapacity

noncomputable section

open Filter Topology
open LaplacianGrowth
variable {d : ℕ}

/-- A coordinate of a site is at most its norm, `|y_k| ≤ |y|` (used at line 803). -/
theorem abs_coord_le_zdNorm (y : Fin d → ℤ) (k : Fin d) : |((y k : ℤ) : ℝ)| ≤ zdNorm y := by
  unfold zdNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => ((y j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ k))

end

end LaplacianGrowth.ExternalDLA.HighDimCapacity

/-! Moved from `Growth/DivisibleScaling/Defs.lean` (shared by several modules). -/

namespace LaplacianGrowth

noncomputable section

open Filter

/-- `|t 𝐞₁| = |t|`. -/
theorem norm_smul_eucBasis {d : ℕ} (t : ℝ) (i : Fin d) : ‖t • eucBasis d i‖ = |t| := by
  rw [norm_smul, Real.norm_eq_abs]
  simp [eucBasis]

end

end LaplacianGrowth

/-! Moved from `Potential/GreenContinuumIntegral.lean` (shared by several modules). -/

namespace LaplacianGrowth.GreenContinuum

noncomputable section

open MeasureTheory Filter Topology Set Real

/-- FILL: `ω_d > 0`, needed to divide by `ω_d` in the last equality of book 2278. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact ENNReal.toReal_pos (Metric.measure_ball_pos volume _ one_pos).ne'
    (measure_ball_lt_top).ne

end

end LaplacianGrowth.GreenContinuum

/-! Moved from `Growth/ExternalDLA/HighDimHarmonicGreen.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExternalDLA.HighDimHarmonic

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal
variable {d : ℕ}

/-- The constant `a_d = 1/(d (d - 2) ω_d)` of `t.greenasymp` is positive for `d ≥ 3` (lines 707-708). -/
theorem greenConstAd_pos_of_three_le (hd : 3 ≤ d) : 0 < greenConstAd d := by
  unfold greenConstAd
  have h3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hω := GreenContinuum.unitBallVolume_pos d
  exact div_pos one_pos (mul_pos (mul_pos (by linarith) (by linarith)) hω)

end

end LaplacianGrowth.ExternalDLA.HighDimHarmonic
