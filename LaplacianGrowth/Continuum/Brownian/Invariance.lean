import LaplacianGrowth.Continuum.Basic
import LaplacianGrowth.Continuum.BrownianBridge
import LatticeProb.Prob.BrownianExit
import LatticeProb.Prob.BrownianPathLaw
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Moments.Covariance

/-!
# Planar Brownian motion: invariance under rotations and reflections, uniqueness of the law

To upstream: Lattice-Probability (the statements about `IsBrownianSpace` use only that library's vocabulary).

The section on harmonic measure of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`) "uses only the strong Markov property of planar Brownian motion, its
invariance under rotations and reflections, neighborhood recurrence (Theorem 3.20 of [MP]), and the fact that a given
point is almost surely not hit" (line 2830). The strong Markov property is in `Continuum/BrownianBridge.lean`. This
file has the invariance under rotations (used at line 1474, "By the strong Markov property at `T_k` and rotation
invariance", and at line 2125, "so by rotational invariance") and under the reflection across the real axis (used at
lines 1779-1781, "reflection across the real axis maps Brownian motion from `z` to Brownian motion from `z̄`", and at
lines 1835-1836, "the law of `Z_T` is symmetric under reflection across the real axis"). The book takes these as known
and gives no proof: every result of this file is a FILL.

In the vocabulary of the Lattice-Probability library (any dimension `d`):

* `isGaussianProcess_sigma_of_iIndepFun`: finitely many independent Gaussian processes are jointly Gaussian.
* `isBrownianReal_sum_mul`, `iIndepFun_sum_mul`: if `W_1, ..., W_n` are independent real Brownian motions and the rows
  `u_i` are orthonormal, then the processes `∑_j u_{ij} W_j` are independent real Brownian motions.
* `isBrownianSpace_linearIsometryEquiv`: if `B` is a Brownian motion on `ℝ^d` from `x` and `A` is a linear isometry of
  `ℝ^d`, then `A B` is a Brownian motion on `ℝ^d` from `A x`.

In our vocabulary:

* `isPlanarBrownian_of_isBrownianSpace`: the converse of the bridge `IsPlanarBrownian.isBrownianSpace`.
* `IsPlanarBrownian.linearIsometryEquiv`, `IsPlanarBrownian.rotate`, `IsPlanarBrownian.conj`: the image of a planar
  Brownian motion from `z` under a real linear isometry `L` of `ℂ`, in particular under `w ↦ c w` with `|c| = 1` and
  under `w ↦ w̄`, is a planar Brownian motion from `L z`.
* `IsPlanarBrownian.map_path_eq`: two planar Brownian motions from the same point, with measurable values, have the
  same law on the space of paths `ℝ≥0 → ℂ` (product σ-algebra).
* `IsPlanarBrownian.map_rotate_eq`, `IsPlanarBrownian.map_conj_eq`: the law of the path of a planar Brownian motion
  from `0` is invariant under rotations and under the reflection across the real axis.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.Planar LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-! ### Independent Gaussian processes are jointly Gaussian -/

/-- FILL (Gaussian processes; used for the invariance of Brownian motion under linear isometries): finitely many
independent real Gaussian processes `W_i`, `i ∈ ι`, on the same index set `T` are jointly Gaussian, that is, the
process `(i, t) ↦ W_i(t)` on `ι × T` is Gaussian. -/
theorem isGaussianProcess_sigma_of_iIndepFun {ι T : Type*} [Finite ι] {W : ι → T → Ω → ℝ}
    (hW : ∀ i, IsGaussianProcess (W i) P) (hind : iIndepFun (fun i ω t => W i t ω) P) :
    IsGaussianProcess (fun (p : (_ : ι) × T) ω => W p.1 p.2 ω) P := by
  classical
  refine ⟨fun I => ?_⟩
  let J : Finset T := I.image fun p => p.2
  have hJ : ∀ p : I, p.1.2 ∈ J := fun p => Finset.mem_image_of_mem _ p.2
  have h1 : ∀ i, HasGaussianLaw (fun ω => J.restrict (W i · ω)) P := fun i => (hW i).hasGaussianLaw J
  have h2 : iIndepFun (fun i ω => J.restrict (W i · ω)) P :=
    hind.comp (fun _ => J.restrict) fun _ => Finset.measurable_restrict J
  have h3 : HasGaussianLaw (fun ω i => J.restrict (W i · ω)) P := h2.hasGaussianLaw h1
  let L : (ι → J → ℝ) →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p : I =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => ℝ) ⟨p.1.2, hJ p⟩).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => J → ℝ) p.1.1)
  exact h3.map_of_measurable L L.continuous.measurable

/-! ### Orthonormal combinations of independent real Brownian motions -/

section Combination

variable {ι κ : Type*} [Fintype ι] {W : ι → ℝ≥0 → Ω → ℝ}

omit [Fintype ι] in
/-- FILL: for independent real Brownian motions `W_j`, `cov(W_j(s), W_k(t))` is `min s t` if `j = k` and `0`
otherwise. -/
theorem covariance_eval_of_iIndepFun [DecidableEq ι] (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t => W j t ω) P) (j k : ι) (s t : ℝ≥0) :
    cov[W j s, W k t; P] = if j = k then ((min s t : ℝ≥0) : ℝ) else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [if_pos rfl]
    exact (hW j).toIsPreBrownianReal.covariance_eval s t
  · rw [if_neg hjk]
    have h := (hind.indepFun hjk).comp (measurable_pi_apply s) (measurable_pi_apply t)
    exact h.covariance_eq_zero ((hW j).isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      ((hW k).isGaussianProcess.hasGaussianLaw_eval t).memLp_two

/-- FILL (covariances by bilinearity): for independent real Brownian motions `W_j` and real coefficients `u`,
`cov(∑_j u_{ij} W_j(s), ∑_k u_{lk} W_k(t)) = (∑_j u_{ij} u_{lj}) min(s, t)`. -/
theorem covariance_sum_mul (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t => W j t ω) P)
    (u : κ → ι → ℝ) (i l : κ) (s t : ℝ≥0) :
    cov[fun ω => ∑ j, u i j * W j s ω, fun ω => ∑ k, u l k * W k t ω; P] =
      (∑ j, u i j * u l j) * ((min s t : ℝ≥0) : ℝ) := by
  classical
  haveI : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hL : ∀ (a : ℝ) j (r : ℝ≥0), MemLp (fun ω => a * W j r ω) 2 P := fun a j r =>
    ((hW j).isGaussianProcess.hasGaussianLaw_eval r).memLp_two.const_mul a
  rw [covariance_fun_sum_fun_sum (fun j => hL (u i j) j s) (fun k => hL (u l k) k t), Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ k, cov[fun ω => u i j * W j s ω, fun ω => u l k * W k t ω; P] =
      if j = k then u i j * u l j * ((min s t : ℝ≥0) : ℝ) else 0 := by
    intro k
    rw [covariance_const_mul_left, covariance_const_mul_right, covariance_eval_of_iIndepFun hW hind]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl, if_pos rfl]
      ring
    · rw [if_neg hjk, if_neg hjk]
      ring
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq]
  simp

/-- FILL: for independent real Brownian motions `W_j`, the processes `V_i = ∑_j u_{ij} W_j`, `i ∈ κ`, are jointly
Gaussian. -/
theorem isGaussianProcess_sum_mul (hW : ∀ j, IsBrownianReal (W j) P) (hind : iIndepFun (fun j ω t => W j t ω) P)
    (u : κ → ι → ℝ) :
    IsGaussianProcess (fun (p : (_ : κ) × ℝ≥0) ω => ∑ j, u p.1 j * W j p.2 ω) P := by
  classical
  have hG := isGaussianProcess_sigma_of_iIndepFun (fun j => (hW j).isGaussianProcess) hind
  refine hG.of_isGaussianProcess fun p => ?_
  let I : Finset ((_ : ι) × ℝ≥0) := Finset.univ.image fun j => ⟨j, p.2⟩
  have hI : ∀ j, (⟨j, p.2⟩ : (_ : ι) × ℝ≥0) ∈ I := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  refine ⟨I, ∑ j, u p.1 j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) ⟨⟨j, p.2⟩, hI j⟩, fun ω => ?_⟩
  simp

/-- FILL (the step behind the invariance of Brownian motion under linear isometries): if `W_j`, `j ∈ ι`, are
independent real Brownian motions and the rows of `u` are orthonormal, `∑_j u_{ij} u_{lj} = δ_{il}`, then each
`V_i = ∑_j u_{ij} W_j` is a real Brownian motion: a centered Gaussian process with `cov(V_i(s), V_i(t)) = min(s, t)`
and almost surely continuous paths. -/
theorem isBrownianReal_sum_mul [DecidableEq κ] (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t => W j t ω) P) (u : κ → ι → ℝ)
    (hu : ∀ i l, ∑ j, u i j * u l j = if i = l then 1 else 0) (i : κ) :
    IsBrownianReal (fun t ω => ∑ j, u i j * W j t ω) P := by
  have hG : IsGaussianProcess (fun (t : ℝ≥0) ω => ∑ j, u i j * W j t ω) P :=
    (isGaussianProcess_sum_mul hW hind u).comp_right fun t => ⟨i, t⟩
  refine ⟨hG.isPreBrownianReal_of_covariance (fun t => ?_) fun s t hst => ?_, ?_⟩
  · rw [integral_finsetSum _ fun j _ => ((hW j).toIsPreBrownianReal.integrable_eval t).const_mul (u i j)]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [integral_const_mul, (hW j).toIsPreBrownianReal.integral_eval, mul_zero]
  · rw [covariance_sum_mul hW hind u i i s t, hu, if_pos rfl, one_mul, min_eq_left hst]
  · have hall : ∀ᵐ ω ∂P, ∀ j, Continuous fun t => W j t ω := ae_all_iff.2 fun j => (hW j).cont
    filter_upwards [hall] with ω hω
    exact continuous_finsetSum _ fun j _ => (hω j).const_mul (u i j)

/-- FILL (the step behind the invariance of Brownian motion under linear isometries): if `W_j`, `j ∈ ι`, are
independent real Brownian motions and the rows of `u` are orthonormal, then the processes `V_i = ∑_j u_{ij} W_j` are
independent: they are jointly Gaussian with `cov(V_i(s), V_l(t)) = 0` for `i ≠ l`. -/
theorem iIndepFun_sum_mul [DecidableEq κ] (hW : ∀ j, IsBrownianReal (W j) P)
    (hind : iIndepFun (fun j ω t => W j t ω) P) (u : κ → ι → ℝ)
    (hu : ∀ i l, ∑ j, u i j * u l j = if i = l then 1 else 0) :
    iIndepFun (fun (i : κ) ω (t : ℝ≥0) => ∑ j, u i j * W j t ω) P := by
  refine IsGaussianProcess.iIndepFun_of_covariance_eq_zero (S := fun _ : κ => ℝ≥0)
    (X := fun i t ω => ∑ j, u i j * W j t ω) (isGaussianProcess_sum_mul hW hind u) (fun i t => ?_)
    fun i l hil s t => ?_
  · exact (isBrownianReal_sum_mul hW hind u hu i).toIsPreBrownianReal.aemeasurable t
  · rw [covariance_sum_mul hW hind u i l s t, hu, if_neg hil, zero_mul]

end Combination

/-! ### Invariance of the library's Brownian motion under linear isometries -/

section Isometry

variable {d : ℕ}

/-- The coefficients of a linear isometry `A` of `ℝ^d`: `(A v)_i = ∑_j u_{ij} v_j` with `u_i = A⁻¹ e_i`. -/
theorem linearIsometryEquiv_apply_eq_sum (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (A v) i = ∑ j, (A.symm (EuclideanSpace.single i 1)) j * v j := by
  have h := A.symm.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (A v)
  rw [LinearIsometryEquiv.symm_apply_apply, EuclideanSpace.inner_single_left] at h
  rw [PiLp.inner_apply] at h
  simp only [map_one, one_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]

/-- The rows `u_i = A⁻¹ e_i` of a linear isometry `A` of `ℝ^d` are orthonormal. -/
theorem linearIsometryEquiv_sum_mul (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (i l : Fin d) :
    ∑ j, (A.symm (EuclideanSpace.single i 1)) j * (A.symm (EuclideanSpace.single l 1)) j =
      if i = l then 1 else 0 := by
  rw [← linearIsometryEquiv_apply_eq_sum A (A.symm (EuclideanSpace.single l 1)) i,
    LinearIsometryEquiv.apply_symm_apply]
  by_cases hil : i = l
  · subst hil
    simp
  · simp [hil]

/-- INVARIANCE UNDER LINEAR ISOMETRIES of Brownian motion on `ℝ^d` (FILL for "rotation invariance", line 1474 of the
chapter on continuous potential theory, pin 65beea4, and for lines 1779-1781, 2125; the book takes it as known): if `B`
is the library's Brownian motion on `ℝ^d` from `x` and `A` is a linear isometry of `ℝ^d`, then `A B` is the library's
Brownian motion from `A x`.

The coordinates `W_j = √d (B_j - x_j)` are independent real Brownian motions, and
`√d ((A B)_i - (A x)_i) = ∑_j u_{ij} W_j` with the orthonormal rows `u_i = A⁻¹ e_i`
(`isBrownianReal_sum_mul`, `iIndepFun_sum_mul`). -/
theorem isBrownianSpace_linearIsometryEquiv {x : EuclideanSpace ℝ (Fin d)}
    {B : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} (hB : LatticeProb.IsBrownianSpace d x B P)
    (A : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    LatticeProb.IsBrownianSpace d (A x) (fun t ω => A (B t ω)) P := by
  have hWind : iIndepFun (fun (j : Fin d) ω (t : ℝ≥0) => Real.sqrt d * (B t ω j - x j)) P :=
    hB.indep.comp (fun j (g : ℝ≥0 → ℝ) t => Real.sqrt d * (g t - x j)) fun j =>
      measurable_pi_lambda _ fun t => ((measurable_pi_apply t).sub_const _).const_mul _
  have hu := linearIsometryEquiv_sum_mul A
  have hcoord : ∀ (i : Fin d) (t : ℝ≥0) (ω : Ω), Real.sqrt d * ((A (B t ω)) i - (A x) i) =
      ∑ j, (A.symm (EuclideanSpace.single i 1)) j * (Real.sqrt d * (B t ω j - x j)) := by
    intro i t ω
    rw [← PiLp.sub_apply, ← map_sub, linearIsometryEquiv_apply_eq_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [PiLp.sub_apply]
      ring
  refine ⟨hB.start.mono fun ω h => congrArg A h, fun i => ?_, ?_⟩
  · have h := isBrownianReal_sum_mul hB.coord hWind _ hu i
    have he : (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt d * ((A (B t ω)) i - (A x) i)) =
        fun t ω => ∑ j, (A.symm (EuclideanSpace.single i 1)) j * (Real.sqrt d * (B t ω j - x j)) := by
      funext t ω
      exact hcoord i t ω
    rw [he]
    exact h
  · have h := (iIndepFun_sum_mul hB.coord hWind _ hu).comp
      (fun i (g : ℝ≥0 → ℝ) t => (A x) i + (Real.sqrt d)⁻¹ * g t) fun i =>
        measurable_pi_lambda _ fun t => ((measurable_pi_apply t).const_mul _).const_add _
    have he : (fun (i : Fin d) (ω : Ω) (t : ℝ≥0) => (A (B t ω)) i) = fun i =>
        (fun (g : ℝ≥0 → ℝ) t => (A x) i + (Real.sqrt d)⁻¹ * g t) ∘
          fun ω t => ∑ j, (A.symm (EuclideanSpace.single i 1)) j * (Real.sqrt d * (B t ω j - x j)) := by
      funext i ω t
      have hd : Real.sqrt d ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast i.pos)).ne'
      have h := hcoord i t ω
      simp only [Function.comp_apply]
      rw [← h]
      field_simp
      ring
    rw [he]
    exact h

end Isometry

/-! ### The converse of the bridge -/

variable {Z : ℝ≥0 → Ω → ℂ} {z : ℂ}

/-- THE CONVERSE OF THE BRIDGE (FILL for line 1441 of the chapter on continuous potential theory, pin 65beea4,
"Throughout this section `Z` is planar Brownian motion"): if `libProcess Z = (1/√2) (Re Z, Im Z)` is the library's
Brownian motion on `ℝ²` from `libPoint z`, then `Z` is a planar Brownian motion from `z`. With
`IsPlanarBrownian.isBrownianSpace` the two notions are equivalent. -/
theorem isPlanarBrownian_of_isBrownianSpace
    (hB : LatticeProb.IsBrownianSpace 2 (libPoint z) (libProcess Z) P) : IsPlanarBrownian P Z z := by
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have e0 : ∀ (t : ℝ≥0) (ω : Ω), Real.sqrt (2 : ℕ) * (libProcess Z t ω 0 - libPoint z 0) = (Z t ω).re - z.re := by
    intro t ω
    simp only [libProcess, libPoint_apply_zero, Nat.cast_ofNat]
    field_simp
  have e1 : ∀ (t : ℝ≥0) (ω : Ω), Real.sqrt (2 : ℕ) * (libProcess Z t ω 1 - libPoint z 1) = (Z t ω).im - z.im := by
    intro t ω
    simp only [libProcess, libPoint_apply_one, Nat.cast_ofNat]
    field_simp
  have c0 : IsBrownianReal (fun t ω => (Z t ω).re - z.re) P := by
    have h := hB.coord 0
    rwa [show (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt (2 : ℕ) * (libProcess Z t ω 0 - libPoint z 0)) =
      fun t ω => (Z t ω).re - z.re from funext fun t => funext fun ω => e0 t ω] at h
  have c1 : IsBrownianReal (fun t ω => (Z t ω).im - z.im) P := by
    have h := hB.coord 1
    rwa [show (fun (t : ℝ≥0) (ω : Ω) => Real.sqrt (2 : ℕ) * (libProcess Z t ω 1 - libPoint z 1)) =
      fun t ω => (Z t ω).im - z.im from funext fun t => funext fun ω => e1 t ω] at h
  refine ⟨_, _, c0, c1, ?_, fun t ω => ?_⟩
  · have hφ : ∀ a : ℝ, Measurable fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt (2 : ℕ) * (g t - a) := fun a =>
      measurable_pi_lambda _ fun t => ((measurable_pi_apply t).sub_const _).const_mul _
    have h := (hB.indep.indepFun (i := 0) (j := 1) (by decide)).comp (hφ (libPoint z 0)) (hφ (libPoint z 1))
    have f0 : (fun (ω : Ω) (t : ℝ≥0) => (Z t ω).re - z.re) =
        (fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt (2 : ℕ) * (g t - libPoint z 0)) ∘
          fun ω t => libProcess Z t ω 0 := by
      funext ω t
      exact (e0 t ω).symm
    have f1 : (fun (ω : Ω) (t : ℝ≥0) => (Z t ω).im - z.im) =
        (fun (g : ℝ≥0 → ℝ) (t : ℝ≥0) => Real.sqrt (2 : ℕ) * (g t - libPoint z 1)) ∘
          fun ω t => libProcess Z t ω 1 := by
      funext ω t
      exact (e1 t ω).symm
    rw [f0, f1]
    exact h
  · apply Complex.ext <;> simp

/-! ### Rotation and reflection -/

/-- INVARIANCE UNDER LINEAR ISOMETRIES of planar Brownian motion (FILL; the common statement of
`IsPlanarBrownian.rotate` and `IsPlanarBrownian.conj`): if `Z` is a planar Brownian motion from `z` and `L` is a real
linear isometry of `ℂ`, then `L Z` is a planar Brownian motion from `L z`. From
`isBrownianSpace_linearIsometryEquiv` through the bridge and its converse. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.linearIsometryEquiv (hZ : IsPlanarBrownian P Z z)
    (L : ℂ ≃ₗᵢ[ℝ] ℂ) : IsPlanarBrownian P (fun t ω => L (Z t ω)) (L z) := by
  have h := isBrownianSpace_linearIsometryEquiv hZ.isBrownianSpace (planarEquiv.symm.trans (L.trans planarEquiv))
  have e : ∀ w : ℂ, (planarEquiv.symm.trans (L.trans planarEquiv)) (libPoint w) = libPoint (L w) := by
    intro w
    simp only [libPoint, map_smul, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  simp only [libProcess, e] at h
  exact isPlanarBrownian_of_isBrownianSpace h

/-- ROTATION INVARIANCE of planar Brownian motion (FILL for "By the strong Markov property at `T_k` and rotation
invariance", line 1474 of the chapter on continuous potential theory, pin 65beea4, proof of `l.harmonic-exit`, and for
"so by rotational invariance", line 2125; the book takes it as known): if `Z` is a planar Brownian motion from `z` and
`|c| = 1`, then `c Z` is a planar Brownian motion from `c z`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.rotate (hZ : IsPlanarBrownian P Z z) {c : ℂ}
    (hc : ‖c‖ = 1) : IsPlanarBrownian P (fun t ω => c * Z t ω) (c * z) :=
  hZ.linearIsometryEquiv (rotation ⟨c, by simp [Submonoid.unitSphere, hc]⟩)

/-- REFLECTION INVARIANCE of planar Brownian motion (FILL for "reflection across the real axis maps Brownian motion
from `z` to Brownian motion from `z̄`", lines 1779-1781 of the chapter on continuous potential theory, pin 65beea4,
proof of `l.reflection`; the book takes it as known): if `Z` is a planar Brownian motion from `z`, then `Z̄` is a planar
Brownian motion from `z̄`. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.conj (hZ : IsPlanarBrownian P Z z) :
    IsPlanarBrownian P (fun t ω => (starRingEnd ℂ) (Z t ω)) ((starRingEnd ℂ) z) :=
  hZ.linearIsometryEquiv Complex.conjLIE

/-! ### Uniqueness of the law -/

/-- FILL: the real and imaginary parts `B¹_t = Re(Z_t - z)`, `B²_t = Im(Z_t - z)` of a planar Brownian motion with
measurable values are measurable. -/
theorem measurable_parts {B₁ B₂ : ℝ≥0 → Ω → ℝ} (hm : ∀ t, Measurable (Z t))
    (hZe : ∀ t ω, Z t ω = z + (B₁ t ω : ℂ) + (B₂ t ω : ℂ) * Complex.I) :
    (Measurable fun ω (t : ℝ≥0) => B₁ t ω) ∧ Measurable fun ω (t : ℝ≥0) => B₂ t ω := by
  refine ⟨measurable_pi_lambda _ fun t => ?_, measurable_pi_lambda _ fun t => ?_⟩
  · have h : B₁ t = fun ω => (Z t ω - z).re := by
      funext ω
      simp [hZe]
    rw [h]
    exact Complex.measurable_re.comp ((hm t).sub_const z)
  · have h : B₂ t = fun ω => (Z t ω - z).im := by
      funext ω
      simp [hZe]
    rw [h]
    exact Complex.measurable_im.comp ((hm t).sub_const z)

/-- UNIQUENESS OF THE LAW of planar Brownian motion (FILL for line 1441 of the chapter on continuous potential theory,
pin 65beea4, "`Z` is planar Brownian motion", and for `P_z` in `l.harmonic-exit`, line 1456: the law of the path
depends only on the starting point): two planar Brownian motions from `z` with measurable values, possibly on two
probability spaces, have the same law on the space of paths `ℝ≥0 → ℂ` with the product σ-algebra.

The path of `Z` is a measurable image of the pair (path of `B¹`, path of `B²`); the pair has the product law by
independence, and the law of each factor is determined (`LatticeProb.map_path_eq_of_isPreBrownianReal`). -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.map_path_eq {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} {Z' : ℝ≥0 → Ω' → ℂ} (hZ : IsPlanarBrownian P Z z) (hZ' : IsPlanarBrownian P' Z' z)
    (hm : ∀ t, Measurable (Z t)) (hm' : ∀ t, Measurable (Z' t)) :
    P.map (fun ω t => Z t ω) = P'.map (fun ω t => Z' t ω) := by
  obtain ⟨B₁, B₂, h₁, h₂, hind, hZe⟩ := hZ
  obtain ⟨B₁', B₂', h₁', h₂', hind', hZe'⟩ := hZ'
  haveI : IsProbabilityMeasure P := h₁.isGaussianProcess.isProbabilityMeasure
  haveI : IsProbabilityMeasure P' := h₁'.isGaussianProcess.isProbabilityMeasure
  obtain ⟨hp₁, hp₂⟩ := measurable_parts hm hZe
  obtain ⟨hp₁', hp₂'⟩ := measurable_parts hm' hZe'
  have hΦ : Measurable fun (g : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ≥0) => z + (g.1 t : ℂ) + (g.2 t : ℂ) * Complex.I :=
    measurable_pi_lambda _ fun t =>
      ((Complex.measurable_ofReal.comp ((measurable_pi_apply t).comp measurable_fst)).const_add z).add
        ((Complex.measurable_ofReal.comp ((measurable_pi_apply t).comp measurable_snd)).mul_const Complex.I)
  have e : (fun ω (t : ℝ≥0) => Z t ω) =
      (fun (g : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ≥0) => z + (g.1 t : ℂ) + (g.2 t : ℂ) * Complex.I) ∘
        fun ω => (fun t => B₁ t ω, fun t => B₂ t ω) := by
    funext ω t
    exact hZe t ω
  have e' : (fun ω (t : ℝ≥0) => Z' t ω) =
      (fun (g : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) (t : ℝ≥0) => z + (g.1 t : ℂ) + (g.2 t : ℂ) * Complex.I) ∘
        fun ω => (fun t => B₁' t ω, fun t => B₂' t ω) := by
    funext ω t
    exact hZe' t ω
  rw [e, e', ← Measure.map_map hΦ (hp₁.prodMk hp₂), ← Measure.map_map hΦ (hp₁'.prodMk hp₂'),
    (indepFun_iff_map_prod_eq_prod_map_map hp₁.aemeasurable hp₂.aemeasurable).1 hind,
    (indepFun_iff_map_prod_eq_prod_map_map hp₁'.aemeasurable hp₂'.aemeasurable).1 hind',
    LatticeProb.map_path_eq_of_isPreBrownianReal h₁.toIsPreBrownianReal h₁'.toIsPreBrownianReal
      (fun t => (measurable_pi_apply t).comp hp₁) (fun t => (measurable_pi_apply t).comp hp₁'),
    LatticeProb.map_path_eq_of_isPreBrownianReal h₂.toIsPreBrownianReal h₂'.toIsPreBrownianReal
      (fun t => (measurable_pi_apply t).comp hp₂) (fun t => (measurable_pi_apply t).comp hp₂')]

/-! ### Invariance of the law -/

/-- ROTATION INVARIANCE OF THE LAW of planar Brownian motion from `0` (FILL for "rotation invariance", line 1474 of the
chapter on continuous potential theory, pin 65beea4, proof of `l.harmonic-exit`: this is the form used there, for the
restarted process): if `Z` is a planar Brownian motion from `0` with measurable values and `|c| = 1`, then the paths of
`c Z` and of `Z` have the same law. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.map_rotate_eq (hZ : IsPlanarBrownian P Z 0)
    (hm : ∀ t, Measurable (Z t)) {c : ℂ} (hc : ‖c‖ = 1) :
    P.map (fun ω t => c * Z t ω) = P.map (fun ω t => Z t ω) := by
  have h := hZ.rotate hc
  rw [mul_zero] at h
  exact h.map_path_eq hZ (fun t => (hm t).const_mul c) hm

/-- REFLECTION INVARIANCE OF THE LAW of planar Brownian motion from `0` (FILL for "the law of `Z_T` is symmetric under
reflection across the real axis", lines 1835-1836 of the chapter on continuous potential theory, pin 65beea4, proof of
`l.reflection`): if `Z` is a planar Brownian motion from `0` with measurable values, then the paths of `Z̄` and of `Z`
have the same law. -/
theorem _root_.LaplacianGrowth.Continuum.IsPlanarBrownian.map_conj_eq (hZ : IsPlanarBrownian P Z 0)
    (hm : ∀ t, Measurable (Z t)) :
    P.map (fun ω t => (starRingEnd ℂ) (Z t ω)) = P.map (fun ω t => Z t ω) := by
  have h := hZ.conj
  rw [map_zero] at h
  exact h.map_path_eq hZ (fun t => Complex.continuous_conj.measurable.comp (hm t)) hm

end LaplacianGrowth.Continuum.Brownian
