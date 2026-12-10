import LaplacianGrowth.Continuum.Averages
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.HarmonicSmooth
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Superharmonic functions by the distributional Laplacian (`chapter-continuous-potential-theory.tex`, 65beea4)

`t.distributionalsuper` (statement lines 796-802, proof lines 804-842): for `u` continuous on an open `Ω ⊂ ℝ^d`, `u` is
superharmonic in `Ω` if and only if `∫ u Δψ ≤ 0` for all nonnegative `C^∞` functions `ψ` with compact support in `Ω`.

The proof follows the book's proof, in the book's order (FILL = a step the book leaves to the reader):

* **Setup** (lines 805-809): `Ω_r = {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}` (line 29, `Ωr`), `u_ε = u * φ_ε` on `Ω_ε` (`uEps`; the mollifier
  `φ_ε` is `mollifierScaled` of `Continuum/HarmonicSmooth.lean`). FILL: `u` is only defined and continuous on `Ω`, so the
  convolution is localized: `u_ε(x)` only sees `u` on `𝔹̄(x, ε) ⊂ Ω`, so near `x₀ ∈ Ω_ε` it agrees with the convolution of the
  continuous compactly supported function `ū` (`exists_continuous_extension`, `u` times a cutoff) with `φ_ε`.
  `u_ε` is `C^∞` on `Ω_ε` (`contDiffAt_uEps`), `Δu_ε = u * Δφ_ε` (`euclLaplacian_uEps`, from
  `euclLaplacian_convolution`: differentiate under the integral sign, Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right`),
  and `u_ε → u` uniformly on compact subsets of `Ω` (`uEps_uniform`: `|u_ε(y) - u(y)| ≤ sup_{|z|<ε} |u(y - z) - u(y)|`,
  `u` uniformly continuous on compact sets).
* **(⇒)** (lines 811-826): `Avg_r u_ε = (Avg_r u) * φ_ε` by Fubini's theorem, `Avg_r u ≤ u` on `Ω_r` by
  `l.monotonicityofaverages` (`Averages.ballAvg_le_center`), hence `Avg_r u_ε ≤ u_ε` on `Ω_{r+ε}`
  (`setAverage_uEps_le`), so `u_ε` is superharmonic in `Ω_ε` (`isSuperharmonicOn_uEps`, FILL
  `isSuperharmonicOn_of_ballAvg_le`: the neighbourhood `W` of Definition `d.superharmonic`), `Δu_ε ≤ 0` there by
  `l.equivalentdefs`, `∫ u_ε Δψ = ∫ ψ Δu_ε ≤ 0` by integrating by parts twice (`integral_mul_laplacian_eq`), and
  `ε ↓ 0` by uniform convergence on the support of `ψ` (`integral_mul_laplacian_nonpos`).
* **(⇐)** (lines 828-841): for `x ∈ Ω_ε`, `ψ(y) = φ_ε(x - y)` gives `Δu_ε(x) = ∫ u Δψ ≤ 0` (`laplacian_uEps_nonpos`), so by
  `l.equivalentdefs` `u_ε` is superharmonic and continuous in `Ω_ε`, and `l.limitsuperharmonic` (`Averages.limit_superharmonic`)
  applied along `ε_n = 1/(n+1)` (the sets `Ω_{ε_n}` increase to `Ω`, `iUnion_Ωr_eq`) gives the superharmonicity of `u`
  (`isSuperharmonicOn_of_integral_nonpos`).
-/

open MeasureTheory Filter Topology Set Metric
open scoped Pointwise

namespace LaplacianGrowth.Continuum.DistributionalSuper

variable {d : ℕ}

theorem natCast_le_top (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top

/-! ### The sets `Ω_r` and the functions `u_ε` (lines 29, 805-806) -/

section Setup

/-- `Ω_r = {x ∈ Ω : 𝔹̄(x, r) ⊂ Ω}` (65beea4 line 29, recalled at lines 679 and 806: "we consider `u_ε` on `Ω_ε`"). -/
def Ωr (Ω : Set (EucSpace d)) (r : ℝ) : Set (EucSpace d) := {x | x ∈ Ω ∧ closedBall x r ⊆ Ω}

theorem mem_Ωr_iff {Ω : Set (EucSpace d)} {r : ℝ} (hr : 0 ≤ r) {x : EucSpace d} :
    x ∈ Ωr Ω r ↔ closedBall x r ⊆ Ω :=
  ⟨fun h => h.2, fun h => ⟨h (mem_closedBall_self hr), h⟩⟩

theorem Ωr_antitone {Ω : Set (EucSpace d)} {r s : ℝ} (h : r ≤ s) : Ωr Ω s ⊆ Ωr Ω r :=
  fun _ hx => ⟨hx.1, (closedBall_subset_closedBall h).trans hx.2⟩

/-- FILL (compactness): a closed ball inside an open set has room to spare. -/
theorem exists_closedBall_subset {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {x : EucSpace d} {r : ℝ} (hr : 0 < r)
    (hx : closedBall x r ⊆ Ω) : ∃ δ > 0, closedBall x (r + δ) ⊆ Ω := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall x r).exists_thickening_subset_open hΩ hx
  refine ⟨δ / 2, half_pos hδ, subset_trans ?_ hsub⟩
  rw [thickening_closedBall hδ hr.le]
  exact closedBall_subset_ball (by linarith)

/-- `Ω_r` is open for `Ω` open (used at line 838, "the open set `Ω_ε`"). -/
theorem isOpen_Ωr {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {r : ℝ} (hr : 0 < r) : IsOpen (Ωr Ω r) := by
  refine isOpen_iff.2 fun x hx => ?_
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset hΩ hr hx.2
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [mem_Ωr_iff hr.le]
  refine (closedBall_subset_closedBall' ?_).trans hsub
  have : dist y x < δ := hy
  linarith

/-- The sets `Ω_{1/(n+1)}` increase to `Ω` (line 838, "these sets increase to `Ω` as `ε ↓ 0`"). -/
theorem iUnion_Ωr_eq {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) :
    (⋃ n : ℕ, Ωr Ω (1 / ((n : ℝ) + 1))) = Ω := by
  refine subset_antisymm (iUnion_subset fun n x hx => hx.1) fun x hx => ?_
  obtain ⟨ε, hε, hεΩ⟩ := isOpen_iff.1 hΩ x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact mem_iUnion.2 ⟨n, hx, (closedBall_subset_ball hn).trans hεΩ⟩

theorem monotone_Ωr (Ω : Set (EucSpace d)) : Monotone fun n : ℕ => Ωr Ω (1 / ((n : ℝ) + 1)) := by
  intro n m hnm
  refine Ωr_antitone ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hnm
  exact one_div_le_one_div_of_le hn hnm'

/-- A closed ball `𝔹̄(y, r) ⊂ Ω_ε` has `𝔹̄(y, r + ε) ⊂ Ω` (the radius bookkeeping of line 814, `Ω_{r+ε}`). -/
theorem closedBall_add_subset {Ω : Set (EucSpace d)} {y : EucSpace d} {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (h : closedBall y r ⊆ Ωr Ω ε) : closedBall y (r + ε) ⊆ Ω := by
  intro z hz
  have hz' : z ∈ closedBall y r + closedBall (0 : EucSpace d) ε := by
    rw [closedBall_add_closedBall hr hε, add_zero]
    exact hz
  obtain ⟨w, hw, s, hs, rfl⟩ := Set.mem_add.1 hz'
  refine (h hw).2 ?_
  simpa [mem_closedBall, dist_eq_norm] using hs

/-- The functions `u_ε = u * φ_ε` (65beea4 line 805), `φ_ε` the scaled spherically symmetric mollifier
(`mollifierScaled`); the book considers `u_ε` on `Ω_ε` only. -/
noncomputable def uEps (u : EucSpace d → ℝ) (ε : ℝ) : EucSpace d → ℝ :=
  convolution u (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume

theorem uEps_apply (u : EucSpace d → ℝ) (ε : ℝ) (x : EucSpace d) :
    uEps u ε x = ∫ y, u y * mollifierScaled d ε (x - y) := by
  simp only [uEps]
  rw [convolution_mul]

/-- `(f * g)(x) = ∫ f(x - t) g(t) dt` (the substitution `y = x - t` in the convolution integral). -/
theorem convolution_eq_integral_sub (f g : EucSpace d → ℝ) (x : EucSpace d) :
    convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume x = ∫ t, f (x - t) * g t := by
  rw [convolution_mul]
  have h := integral_sub_left_eq_self (fun y => f y * g (x - y)) volume x
  simpa using h.symm

/-- FILL (cutoff): `u` continuous on the open set `Ω` and `K ⊂ Ω` compact: there is a continuous function `ū` with compact
support that agrees with `u` on `K` (`u` times a cutoff that is `1` on `K` and supported in a compact subset of `Ω`). -/
theorem exists_continuous_extension {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ}
    (hu : ContinuousOn u Ω) {K : Set (EucSpace d)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ ū : EucSpace d → ℝ, Continuous ū ∧ HasCompactSupport ū ∧ ∀ x ∈ K, ū x = u x := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  have hδ2 : 0 < δ / 2 := half_pos hδ
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_continuous_one_zero_of_isCompact hK
    (isOpen_thickening (δ := δ / 2) (E := K)).isClosed_compl
    (disjoint_compl_right_iff_subset.2 (self_subset_thickening hδ2 K))
  have hK' : IsCompact (cthickening (δ / 2) K) := hK.cthickening
  have hK'Ω : cthickening (δ / 2) K ⊆ Ω :=
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K).trans hsub
  have hzero : ∀ x, x ∉ cthickening (δ / 2) K → χ x = 0 := fun x hx =>
    hχ0 (show x ∈ (thickening (δ / 2) K)ᶜ from fun h => hx (thickening_subset_cthickening _ _ h))
  refine ⟨fun x => χ x * u x, ?_, HasCompactSupport.intro hK' fun x hx => by simp [hzero x hx],
    fun x hx => by simp [hχ1 hx]⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ Ω
  · exact χ.continuous.continuousAt.mul (hu.continuousAt (hΩ.mem_nhds hx))
  · have hxK : x ∉ cthickening (δ / 2) K := fun h => hx (hK'Ω h)
    have hev : (fun y => χ y * u y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hxK] with y hy
      simp [hzero y hy]
    exact continuousAt_const.congr hev.symm

end Setup

/-! ### Localizing `u_ε` (lines 805-806) -/

section Localize

variable {u : EucSpace d → ℝ}

/-- FILL: `u_ε(x)` only sees `u` on `𝔹̄(x, ε)`: if `ū = u` on `K ⊃ 𝔹̄(x, ε)`, then `u_ε(x) = (ū * φ_ε)(x)`. -/
theorem uEps_eq_convolution_of_eqOn {ε : ℝ} (hε : 0 < ε) {ū : EucSpace d → ℝ} {K : Set (EucSpace d)}
    (hū : ∀ x ∈ K, ū x = u x) {x : EucSpace d} (hx : closedBall x ε ⊆ K) :
    uEps u ε x = convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  rw [uEps_apply, convolution_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : ‖x - y‖ < ε
  · have hyK : y ∈ K := hx (by rw [mem_closedBall, dist_comm, dist_eq_norm]; exact hy.le)
    simp only [hū y hyK]
  · simp only [mollifierScaled_eq_zero hε (not_lt.1 hy), mul_zero]

theorem exists_local_closedBall {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {ε : ℝ} (hε : 0 < ε) {x : EucSpace d}
    (hx : x ∈ Ωr Ω ε) :
    ∃ δ > 0, closedBall x (ε + δ) ⊆ Ω ∧ ∀ z ∈ ball x δ, closedBall z ε ⊆ closedBall x (ε + δ) := by
  obtain ⟨δ, hδ, hsub⟩ := exists_closedBall_subset hΩ hε hx.2
  refine ⟨δ, hδ, hsub, fun z hz => closedBall_subset_closedBall' ?_⟩
  have : dist z x < δ := hz
  linarith

/-- Near `x₀ ∈ Ω_ε`, `u_ε` is the convolution of the continuous compactly supported `ū` with `φ_ε`. -/
theorem exists_eventuallyEq_convolution {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) {ε : ℝ}
    (hε : 0 < ε) {x : EucSpace d} (hx : x ∈ Ωr Ω ε) :
    ∃ ū : EucSpace d → ℝ, Continuous ū ∧
      uEps u ε =ᶠ[𝓝 x] convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume ∧
      ∀ y ∈ closedBall x ε, ū y = u y := by
  obtain ⟨δ, hδ, hK, hball⟩ := exists_local_closedBall hΩ hε hx
  obtain ⟨ū, hūc, -, hūK⟩ := exists_continuous_extension hΩ hu (isCompact_closedBall x (ε + δ)) hK
  refine ⟨ū, hūc, ?_, fun y hy => hūK y (closedBall_subset_closedBall (by linarith) hy)⟩
  filter_upwards [ball_mem_nhds x hδ] with z hz
  exact uEps_eq_convolution_of_eqOn hε hūK (hball z hz)

/-- `u_ε` is `C^∞` on `Ω_ε` (65beea4 line 806, "As in Section `s.harmonic`, `u_ε` is `C^∞` on `Ω_ε`"). -/
theorem contDiffAt_uEps {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) {ε : ℝ} (hε : 0 < ε)
    {x : EucSpace d} (hx : x ∈ Ωr Ω ε) : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps u ε) x := by
  obtain ⟨ū, hūc, hev, -⟩ := exists_eventuallyEq_convolution hΩ hu hε hx
  exact ((hasCompactSupport_mollifierScaled hε).contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    hūc.locallyIntegrable (contDiff_mollifierScaled d ε)).contDiffAt.congr_of_eventuallyEq hev

theorem contDiffOn_uEps {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) {ε : ℝ} (hε : 0 < ε) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps u ε) (Ωr Ω ε) :=
  fun _ hx => (contDiffAt_uEps hΩ hu hε hx).contDiffWithinAt

end Localize

/-! ### The Laplacian of a convolution (line 806, `Δu_ε = u * Δφ_ε`) -/

section Calculus

variable {f g : EucSpace d → ℝ}

theorem contDiff_fderiv_apply' (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (e : EucSpace d) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => fderiv ℝ g z e) :=
  (hg.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const

/-- The directional derivative of a convolution falls on the smooth factor: `D(f * g)(x) v = (f * Dg(·) v)(x)`, for `f` locally
integrable and `g` of class `C¹` with compact support (differentiation under the integral sign). -/
theorem fderiv_convolution_apply (hf : LocallyIntegrable f volume) (hg : ContDiff ℝ 1 g) (hcg : HasCompactSupport g)
    (x v : EucSpace d) :
    fderiv ℝ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) x v =
      convolution f (fun z => fderiv ℝ g z v) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  rw [(hcg.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg x).fderiv,
    convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hf (hcg.fderiv ℝ)
      (hg.continuous_fderiv one_ne_zero)]

/-- `Δv(x) = ∑_i ∂_i(∂_i v)(x)`, with `∂_i v = Dv(·)(𝐞_i)`, for `v ∈ C²(V)`, `V` open, `x ∈ V`. -/
theorem euclLaplacian_eq_sum_fderiv_apply {v : EucSpace d → ℝ} {V : Set (EucSpace d)} (hV : IsOpen V)
    (hv : ContDiffOn ℝ 2 v V) {x : EucSpace d} (hx : x ∈ V) :
    euclLaplacian d v x = ∑ i, fderiv ℝ (fun w => fderiv ℝ v w (eucBasis d i)) x (eucBasis d i) := by
  rw [DivergenceBall.euclLaplacian_eq_sum_fderiv_fderiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(DivergenceBall.hasFDerivAt_fderiv_apply hV hv hx (eucBasis d i)).fderiv]
  rfl

theorem convolution_sum_right {ι : Type*} (s : Finset ι) {h : ι → EucSpace d → ℝ}
    (hf : LocallyIntegrable f volume) (hc : ∀ i, Continuous (h i)) (hs : ∀ i, HasCompactSupport (h i))
    (x : EucSpace d) :
    convolution f (fun z => ∑ i ∈ s, h i z) (ContinuousLinearMap.mul ℝ ℝ) volume x =
      ∑ i ∈ s, convolution f (h i) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  simp only [convolution_mul, Finset.mul_sum]
  exact integral_finsetSum s fun i _ =>
    (hs i).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hf (hc i) x

/-- `Δ(f * g) = f * Δg` (65beea4 line 806, "`Δu_ε = u * Δφ_ε`"), for `f` locally integrable and `g` a `C^∞` function with
compact support: apply `fderiv_convolution_apply` twice for each `∂_i²`. -/
theorem euclLaplacian_convolution (hf : LocallyIntegrable f volume)
    (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (hcg : HasCompactSupport g) (x : EucSpace d) :
    euclLaplacian d (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) x =
      convolution f (euclLaplacian d g) (ContinuousLinearMap.mul ℝ ℝ) volume x := by
  have htop := natCast_le_top
  have hFsm : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) :=
    hcg.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hg
  have hgLap : euclLaplacian d g = fun z => ∑ i ∈ Finset.univ,
      fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i) :=
    funext fun z => euclLaplacian_eq_sum_fderiv_apply isOpen_univ ((hg.of_le (htop 2)).contDiffOn) (mem_univ z)
  have hcont : ∀ i, Continuous (fun z => fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i)) :=
    fun i => (contDiff_fderiv_apply' (contDiff_fderiv_apply' hg (eucBasis d i)) (eucBasis d i)).continuous
  have hcs : ∀ i, HasCompactSupport
      (fun z => fderiv ℝ (fun w => fderiv ℝ g w (eucBasis d i)) z (eucBasis d i)) :=
    fun i => (hcg.fderiv_apply ℝ (eucBasis d i)).fderiv_apply ℝ (eucBasis d i)
  rw [euclLaplacian_eq_sum_fderiv_apply isOpen_univ ((hFsm.of_le (htop 2)).contDiffOn) (mem_univ x), hgLap,
    convolution_sum_right Finset.univ hf hcont hcs]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h4 : (fun w => fderiv ℝ (convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume) w (eucBasis d i)) =
      convolution f (fun z => fderiv ℝ g z (eucBasis d i)) (ContinuousLinearMap.mul ℝ ℝ) volume :=
    funext fun w => fderiv_convolution_apply hf (hg.of_le (htop 1)) hcg w _
  rw [h4]
  exact fderiv_convolution_apply hf ((contDiff_fderiv_apply' hg (eucBasis d i)).of_le (htop 1))
    (hcg.fderiv_apply ℝ (eucBasis d i)) x _

/-- `Δ` commutes with the reflection `y ↦ -y` (FILL: `Δ[φ(x - ·)](y) = (Δφ)(x - y)`, lines 833-834, `∫ u(y)(Δφ_ε)(x - y) dy =
∫ u Δψ dy` for `ψ(y) = φ_ε(x - y)`; the two sign changes of `∂_i²` cancel). -/
theorem euclLaplacian_comp_neg {f : EucSpace d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f) (z : EucSpace d) :
    euclLaplacian d (fun y => f (-y)) z = euclLaplacian d f (-z) := by
  have hneg : (fun y => f (-y)) = f ∘ (-(ContinuousLinearMap.id ℝ (EucSpace d)) : EucSpace d →L[ℝ] EucSpace d) := by
    funext y
    simp
  unfold euclLaplacian
  rw [hneg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hf z (natCast_le_top _)]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, neg_apply,
    ContinuousLinearMap.id_apply]
  have hm : (fun j : Fin 2 => -(![eucBasis d i, eucBasis d i] j)) =
      fun j : Fin 2 => (-1 : ℝ) • ![eucBasis d i, eucBasis d i] j := by
    funext j
    simp
  rw [hm, ContinuousMultilinearMap.map_smul_univ]
  simp

/-- `Δ[f(x - ·)](y) = (Δf)(x - y)` for `f` of class `C^∞`: translation (`iteratedFDeriv_comp_add_left`) and
reflection (`euclLaplacian_comp_neg`). -/
theorem euclLaplacian_comp_sub_left {f : EucSpace d → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (x y : EucSpace d) :
    euclLaplacian d (fun w => f (x - w)) y = euclLaplacian d f (x - y) := by
  have h1 : (fun w => f (x - w)) = fun w => (fun v => f (x + v)) (-w) := by
    funext w
    simp [sub_eq_add_neg]
  have h2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v => f (x + v)) :=
    hf.comp (contDiff_const.add contDiff_id)
  rw [h1, euclLaplacian_comp_neg h2]
  simp only [euclLaplacian, iteratedFDeriv_comp_add_left]
  rw [← sub_eq_add_neg]

/-- `Δf(z) = 0` away from the support of `f`. -/
theorem euclLaplacian_eq_zero_of_notMem_tsupport {f : EucSpace d → ℝ} {z : EucSpace d} (hz : z ∉ tsupport f) :
    euclLaplacian d f z = 0 := by
  have h : iteratedFDeriv ℝ 2 f z = 0 := by
    by_contra hne
    exact hz (support_iteratedFDeriv_subset (𝕜 := ℝ) 2 hne)
  simp [euclLaplacian, h]

theorem tsupport_mollifierScaled_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (mollifierScaled d ε) ⊆ closedBall (0 : EucSpace d) ε := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (mollifierScaled_eq_zero hε (not_le.1 h).le)

/-- `Δu_ε(x) = ∫ u(y) (Δφ_ε)(x - y) dy` for `x ∈ Ω_ε` (65beea4 line 806 and lines 833-834): near `x` the function `u_ε` is the
convolution of the continuous compactly supported `ū` with `φ_ε` (`exists_eventuallyEq_convolution`), whose Laplacian is
`ū * Δφ_ε` (`euclLaplacian_convolution`), and `Δφ_ε` vanishes off `𝔹̄(0, ε)` where `ū = u`. -/
theorem euclLaplacian_uEps {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω)
    {ε : ℝ} (hε : 0 < ε) {x : EucSpace d} (hx : x ∈ Ωr Ω ε) :
    euclLaplacian d (uEps u ε) x = ∫ y, u y * euclLaplacian d (mollifierScaled d ε) (x - y) := by
  obtain ⟨ū, hūc, hev, hūu⟩ := exists_eventuallyEq_convolution hΩ hu hε hx
  have hlap : euclLaplacian d (uEps u ε) x = euclLaplacian d
      (convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume) x := by
    unfold euclLaplacian
    rw [(hev.iteratedFDeriv ℝ 2).eq_of_nhds]
  rw [hlap, euclLaplacian_convolution hūc.locallyIntegrable (contDiff_mollifierScaled d ε)
    (hasCompactSupport_mollifierScaled hε), convolution_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : x - y ∈ tsupport (mollifierScaled d ε)
  · have hy' : y ∈ closedBall x ε := by
      have := tsupport_mollifierScaled_subset hε hy
      rw [mem_closedBall_zero_iff] at this
      rw [mem_closedBall, dist_comm, dist_eq_norm]
      exact this
    simp only [hūu y hy']
  · simp only [euclLaplacian_eq_zero_of_notMem_tsupport hy, mul_zero]

end Calculus

/-! ### `u_ε → u` uniformly on compact subsets of `Ω` (lines 807-809) -/

section Uniform

variable {u : EucSpace d → ℝ}

/-- Lines 807-809: `|u_ε(y) - u(y)| ≤ sup_{|z|<ε} |u(y - z) - u(y)|` (`∫ φ_ε = 1`, `φ_ε ≥ 0`, `φ_ε = 0` off `𝔹(0, ε)`), and
`u` is uniformly continuous on a compact neighbourhood of `K`; so `u_ε → u` uniformly on the compact `K ⊂ Ω`. -/
theorem uEps_uniform {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω) {K : Set (EucSpace d)}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∀ η > 0, ∃ ε₁ > 0, ∀ ε, 0 < ε → ε < ε₁ → ∀ x ∈ K, |uEps u ε x - u x| ≤ η := by
  intro η hη
  obtain ⟨δ0, hδ0, hsub⟩ := hK.exists_thickening_subset_open hΩ hKΩ
  have hK'c : IsCompact (cthickening (δ0 / 2) K) := hK.cthickening
  have hK'Ω : cthickening (δ0 / 2) K ⊆ Ω :=
    (cthickening_subset_thickening' hδ0 (half_lt_self hδ0) K).trans hsub
  obtain ⟨ū, hūc, -, hūK⟩ := exists_continuous_extension hΩ hu hK'c hK'Ω
  have huc : UniformContinuousOn u (cthickening (δ0 / 2) K) :=
    hK'c.uniformContinuousOn_of_continuous (hu.mono hK'Ω)
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.uniformContinuousOn_iff.1 huc η hη
  refine ⟨min (δ0 / 2) δ1, lt_min (half_pos hδ0) hδ1, fun ε hε hεlt x hx => ?_⟩
  have hε0 : ε < δ0 / 2 := hεlt.trans_le (min_le_left _ _)
  have hε1 : ε < δ1 := hεlt.trans_le (min_le_right _ _)
  have hball : closedBall x ε ⊆ cthickening (δ0 / 2) K := fun y hy =>
    mem_cthickening_of_dist_le y x (δ0 / 2) K hx (by have := mem_closedBall.1 hy; linarith)
  have hxK' : x ∈ cthickening (δ0 / 2) K := self_subset_cthickening K hx
  have hφint : Integrable (mollifierScaled d ε) := integrable_mollifierScaled hε
  have hφc : Continuous (mollifierScaled d ε) := (contDiff_mollifierScaled d ε).continuous
  have hint2 : Integrable (fun t => ū (x - t) * mollifierScaled d ε t) :=
    ((hūc.comp (continuous_const.sub continuous_id)).mul hφc).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScaled hε).mul_left
  have hdiff : (∫ t, ū (x - t) * mollifierScaled d ε t) - ū x =
      ∫ t, (ū (x - t) - ū x) * mollifierScaled d ε t := by
    simp_rw [sub_mul]
    rw [integral_sub hint2 (hφint.const_mul _), integral_const_mul, integral_mollifierScaled hε, mul_one]
  have hbound : ∀ t, ‖(ū (x - t) - ū x) * mollifierScaled d ε t‖ ≤ η * mollifierScaled d ε t := by
    intro t
    by_cases ht : ‖t‖ < ε
    · have hd : dist (x - t) x = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      have hxt : x - t ∈ cthickening (δ0 / 2) K := hball (by rw [mem_closedBall, hd]; exact ht.le)
      have h1 := hδ1' (x - t) hxt x hxK' (by rw [hd]; exact ht.trans hε1)
      rw [Real.dist_eq, ← hūK _ hxt, ← hūK x hxK'] at h1
      rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (mollifierScaled_nonneg hε t)]
      exact mul_le_mul_of_nonneg_right h1.le (mollifierScaled_nonneg hε t)
    · simp [mollifierScaled_eq_zero hε (not_lt.1 ht)]
  rw [uEps_eq_convolution_of_eqOn hε hūK hball, convolution_eq_integral_sub, ← hūK x hxK', hdiff]
  calc |∫ t, (ū (x - t) - ū x) * mollifierScaled d ε t|
      = ‖∫ t, (ū (x - t) - ū x) * mollifierScaled d ε t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t, η * mollifierScaled d ε t :=
        norm_integral_le_of_norm_le (hφint.const_mul η) (Eventually.of_forall hbound)
    _ = η := by rw [integral_const_mul, integral_mollifierScaled hε, mul_one]

end Uniform

/-! ### (⇒), Fubini: `Avg_r u_ε ≤ u_ε` on `Ω_{r+ε}` (lines 811-814) -/

section Fubini

variable {u : EucSpace d → ℝ}

/-- Fubini's theorem (65beea4 lines 813-814, "`Avg_r u_ε = (Avg_r u) * φ_ε`") for a continuous function `ū` with compact support
(near `𝔹̄(y, r)`, `u_ε` is `ū * φ_ε`, `exists_continuous_extension`): `Avg_r (ū * φ_ε)(y) = ∫ φ_ε(t) Avg_r ū(y - t) dt`, which is
`((Avg_r ū) * φ_ε)(y)`. Here `(ū * φ_ε)(z) = ∫ ū(z - t) φ_ε(t) dt`; integrate over `z ∈ 𝔹(y, r)` and interchange the integrals.
FILL (the book applies Fubini's theorem without comment): the integrand is bounded by `M φ_ε(t) 1_{𝔹(y,r)}(z)`, `M = sup |ū|`,
and `|𝔹(y - t, r)| = |𝔹(y, r)|` normalizes the averages. -/
theorem setAverage_convolution_eq {ū : EucSpace d → ℝ} (hūc : Continuous ū) (hūs : HasCompactSupport ū) {ε : ℝ}
    (hε : 0 < ε) (y : EucSpace d) (r : ℝ) :
    Integrable (fun t => mollifierScaled d ε t * ⨍ w in ball (y - t) r, ū w) ∧
      ⨍ z in ball y r, convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume z =
        ∫ t, mollifierScaled d ε t * ⨍ w in ball (y - t) r, ū w := by
  have hφc : Continuous (mollifierScaled d ε) := (contDiff_mollifierScaled d ε).continuous
  have hφint : Integrable (mollifierScaled d ε) := integrable_mollifierScaled hε
  have hφnn : ∀ t, 0 ≤ mollifierScaled d ε t := mollifierScaled_nonneg hε
  obtain ⟨M, hM⟩ := hūc.bounded_above_of_compact_support hūs
  have hprod : Integrable (Function.uncurry fun (z t : EucSpace d) => ū (z - t) * mollifierScaled d ε t)
      ((volume.restrict (ball y r)).prod volume) := by
    have hMφ : Integrable (fun p : EucSpace d × EucSpace d => M * mollifierScaled d ε p.2)
        ((volume.restrict (ball y r)).prod volume) :=
      (integrableOn_const (C := M) measure_ball_lt_top.ne).mul_prod hφint
    refine hMφ.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact ((hūc.comp (continuous_fst.sub continuous_snd)).mul (hφc.comp continuous_snd)).aestronglyMeasurable
    · show ‖ū (p.1 - p.2) * mollifierScaled d ε p.2‖ ≤ M * mollifierScaled d ε p.2
      rw [norm_mul, Real.norm_of_nonneg (hφnn _)]
      exact mul_le_mul_of_nonneg_right (hM _) (hφnn _)
  have hfub := integral_integral_swap hprod
  have hinner : ∀ t, ∫ z in ball y r, ū (z - t) * mollifierScaled d ε t =
      mollifierScaled d ε t * ∫ w in ball (y - t) r, ū w := fun t => by
    rw [integral_mul_const, mul_comm, integral_ball_sub]
  have hcenter : ∀ t, volume.real (ball (y - t) r) = volume.real (ball y r) := fun t =>
    (Measure.addHaar_real_ball_center volume (y - t) r).trans (Measure.addHaar_real_ball_center volume y r).symm
  have havg : ∀ t, mollifierScaled d ε t * ⨍ w in ball (y - t) r, ū w =
      (volume.real (ball y r))⁻¹ * (mollifierScaled d ε t * ∫ w in ball (y - t) r, ū w) := fun t => by
    rw [setAverage_eq, smul_eq_mul, hcenter t]
    ring
  have hint1 : Integrable (fun t => mollifierScaled d ε t * ∫ w in ball (y - t) r, ū w) := by
    refine hprod.integral_prod_right.congr (Eventually.of_forall fun t => ?_)
    exact hinner t
  have hrhs : ∫ t, mollifierScaled d ε t * ⨍ w in ball (y - t) r, ū w =
      (volume.real (ball y r))⁻¹ * ∫ t, mollifierScaled d ε t * ∫ w in ball (y - t) r, ū w := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall havg)
  refine ⟨?_, ?_⟩
  · refine (hint1.const_mul (volume.real (ball y r))⁻¹).congr (Eventually.of_forall fun t => ?_)
    exact (havg t).symm
  · rw [hrhs, setAverage_eq, smul_eq_mul]
    congr 1
    calc ∫ z in ball y r, convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume z
        = ∫ z in ball y r, ∫ t, ū (z - t) * mollifierScaled d ε t :=
          setIntegral_congr_fun measurableSet_ball fun z _ => convolution_eq_integral_sub _ _ z
      _ = ∫ t, ∫ z in ball y r, ū (z - t) * mollifierScaled d ε t := hfub
      _ = ∫ t, mollifierScaled d ε t * ∫ w in ball (y - t) r, ū w :=
          integral_congr_ae (Eventually.of_forall hinner)

/-- Lines 811-814: for `u` superharmonic and continuous in `Ω` and `𝔹̄(y, r + ε) ⊂ Ω` (`y ∈ Ω_{r+ε}`),
`Avg_r u_ε(y) = ((Avg_r u) * φ_ε)(y) ≤ u_ε(y)`: the equality is Fubini's theorem (`setAverage_convolution_eq`), the inequality
is `Avg_r u ≤ u` on `Ω_r` (`l.monotonicityofaverages`, `Averages.ballAvg_le_center`) at the points `y - t`, `|t| < ε`, where
`φ_ε ≠ 0`, together with `φ_ε ≥ 0`. -/
theorem setAverage_uEps_le {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) {ε : ℝ} (hε : 0 < ε) {y : EucSpace d} {r : ℝ}
    (hr : 0 < r) (hy : closedBall y (r + ε) ⊆ Ω) :
    ⨍ z in ball y r, uEps u ε z ≤ uEps u ε y := by
  obtain ⟨ū, hūc, hūs, hūK⟩ := exists_continuous_extension hΩ hu (isCompact_closedBall y (r + ε)) hy
  have hφc : Continuous (mollifierScaled d ε) := (contDiff_mollifierScaled d ε).continuous
  have hφnn : ∀ t, 0 ≤ mollifierScaled d ε t := mollifierScaled_nonneg hε
  have hūsh : ∀ t, ‖t‖ < ε → closedBall (y - t) r ⊆ closedBall y (r + ε) := fun t ht =>
    closedBall_subset_closedBall' (by
      have : dist (y - t) y = ‖t‖ := by rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      linarith)
  -- `u_ε = ū * φ_ε` on `𝔹̄(y, r)`
  have hequ : ∀ z ∈ closedBall y r, uEps u ε z =
      convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume z := fun z hz =>
    uEps_eq_convolution_of_eqOn hε hūK (closedBall_subset_closedBall' (by
      have := mem_closedBall.1 hz
      linarith))
  obtain ⟨hint1, hFubini⟩ := setAverage_convolution_eq hūc hūs hε y r
  -- `Avg_r ū(y - t) ≤ ū(y - t)` for `|t| < ε`, where `φ_ε(t) ≠ 0`
  have hJ : ∀ t, mollifierScaled d ε t ≠ 0 → ⨍ w in ball (y - t) r, ū w ≤ ū (y - t) := by
    intro t ht0
    have ht : ‖t‖ < ε := by
      by_contra h
      exact ht0 (mollifierScaled_eq_zero hε (not_lt.1 h))
    have hsub := hūsh t ht
    have hcong : ⨍ w in ball (y - t) r, ū w = ⨍ w in ball (y - t) r, u w :=
      setAverage_congr_fun measurableSet_ball
        (Eventually.of_forall fun w hw => hūK w (hsub (ball_subset_closedBall hw)))
    rw [hcong, hūK _ (hsub (mem_closedBall_self hr.le))]
    exact Averages.ballAvg_le_center hd hsup hu hr (hsub.trans hy)
  have hint2 : Integrable (fun t => mollifierScaled d ε t * ū (y - t)) :=
    (hφc.mul (hūc.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hasCompactSupport_mollifierScaled hε).mul_right
  calc ⨍ z in ball y r, uEps u ε z
      = ⨍ z in ball y r, convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume z :=
        setAverage_congr_fun measurableSet_ball
          (Eventually.of_forall fun z hz => hequ z (ball_subset_closedBall hz))
    _ = ∫ t, mollifierScaled d ε t * ⨍ w in ball (y - t) r, ū w := hFubini
    _ ≤ ∫ t, mollifierScaled d ε t * ū (y - t) := by
        refine integral_mono hint1 hint2 fun t => ?_
        by_cases h0 : mollifierScaled d ε t = 0
        · simp [h0]
        · exact mul_le_mul_of_nonneg_left (hJ t h0) (hφnn t)
    _ = convolution ū (mollifierScaled d ε) (ContinuousLinearMap.mul ℝ ℝ) volume y := by
        rw [convolution_eq_integral_sub]
        exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
    _ = uEps u ε y := (hequ y (mem_closedBall_self hr.le)).symm

end Fubini

/-! ### (⇒): `u_ε` is superharmonic in `Ω_ε` (lines 814-816) -/

section Superharmonic

variable {u : EucSpace d → ℝ}

/-- FILL (Definition `d.superharmonic`, lines 157-159): a function continuous on the open set `Ω'` with `Avg_r v(y) ≤ v(y)` for
all balls `𝔹̄(y, r) ⊂ Ω'` is superharmonic in `Ω'`: the neighbourhood of `x ∈ Ω'` is `W = 𝔹(x, ρ)` with `𝔹̄(x, ρ) ⊂ Ω'`;
`v ∈ L¹(W)` since `v` is continuous on the compact `𝔹̄(x, ρ)`; a ball `𝔹(y, r) ⊂ W` has `𝔹̄(y, r) ⊂ 𝔹̄(x, ρ) ⊂ Ω'`. -/
theorem isSuperharmonicOn_of_ballAvg_le {Ω' : Set (EucSpace d)} (hΩ' : IsOpen Ω') {v : EucSpace d → ℝ}
    (hv : ContinuousOn v Ω')
    (h : ∀ (y : EucSpace d) (r : ℝ), 0 < r → closedBall y r ⊆ Ω' → ⨍ z in ball y r, v z ≤ v y) :
    IsSuperharmonicOn Ω' (fun x => (v x : EReal)) := by
  refine ⟨fun x _ => EReal.coe_ne_bot _, fun x hx => ?_⟩
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ' x hx
  have hρ : 0 < ε / 2 := half_pos hε
  have hcl : closedBall x (ε / 2) ⊆ Ω' := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  refine ⟨ball x (ε / 2), ball_mem_nhds x hρ,
    ⟨.of_forall fun y => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, fun y r hr hyr => ?_⟩
  · simp only [EReal.toReal_coe]
    exact ((hv.mono hcl).integrableOn_compact (isCompact_closedBall x _)).mono_set ball_subset_closedBall
  · have hcl' : closedBall y r ⊆ Ω' := by
      rw [← closure_ball y hr.ne']
      exact (closure_mono hyr).trans (closure_ball_subset_closedBall.trans hcl)
    simp only [eBallAvg, EReal.toReal_coe, EReal.coe_le_coe_iff]
    exact h y r hr hcl'

/-- Line 815, "Hence `u_ε` is superharmonic in `Ω_ε`" (from `setAverage_uEps_le`, `𝔹̄(y, r) ⊂ Ω_ε` gives `𝔹̄(y, r + ε) ⊂ Ω`). -/
theorem isSuperharmonicOn_uEps {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) {ε : ℝ} (hε : 0 < ε) :
    IsSuperharmonicOn (Ωr Ω ε) (fun x => (uEps u ε x : EReal)) :=
  isSuperharmonicOn_of_ballAvg_le (isOpen_Ωr hΩ hε) (contDiffOn_uEps hΩ hu hε).continuousOn
    fun _ _ hr hyr => setAverage_uEps_le hd hΩ hu hsup hε hr (closedBall_add_subset hr.le hε.le hyr)

end Superharmonic

/-! ### (⇒): integrating by parts twice (lines 819-822) -/

section IBP

/-- A product `h k` with `h` continuous on a compact `S ⊃ support k` and `k` continuous is integrable. -/
theorem integrable_mul_of_support_subset {S : Set (EucSpace d)} (hS : IsCompact S) {h k : EucSpace d → ℝ}
    (hh : ContinuousOn h S) (hk : Continuous k) (hsupp : Function.support k ⊆ S) : Integrable (fun x => h x * k x) := by
  have hsub : Function.support (fun x => h x * k x) ⊆ S := fun x hx => hsupp (right_ne_zero_of_mul hx)
  exact (integrableOn_iff_integrable_of_support_subset hsub).1 ((hh.mul hk.continuousOn).integrableOn_compact hS)

/-- One integration by parts, `∫ f ∂_e g = -∫ ∂_e f g`, for `f ∈ C¹(V)` and `g ∈ C¹` with `tsupport g ⊂ S ⊂ V` compact
(no boundary terms: `g` has compact support; Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). -/
theorem integral_mul_fderiv_eq_neg {S V : Set (EucSpace d)} (hS : IsCompact S) (hSV : S ⊆ V) (hV : IsOpen V)
    {f g : EucSpace d → ℝ} (hf : ContDiffOn ℝ 1 f V) (hg : ContDiff ℝ 1 g) (hgS : tsupport g ⊆ S)
    (e : EucSpace d) : ∫ x, f x * fderiv ℝ g x e = -∫ x, fderiv ℝ f x e * g x := by
  have hfc : ContinuousOn f V := hf.continuousOn
  have hf'c : ContinuousOn (fun x => fderiv ℝ f x e) V :=
    (hf.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hgc : Continuous g := hg.continuous
  have hg'c : Continuous (fun x => fderiv ℝ g x e) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgs : Function.support g ⊆ S := (subset_tsupport g).trans hgS
  have hg's : Function.support (fun x => fderiv ℝ g x e) ⊆ S :=
    (subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ e).trans hgS)
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_ ?_ ?_
  · exact integrable_mul_of_support_subset hS (hf'c.mono hSV) hgc hgs
  · exact integrable_mul_of_support_subset hS (hfc.mono hSV) hg'c hg's
  · exact integrable_mul_of_support_subset hS (hfc.mono hSV) hgc hgs
  · exact fun x hx => ((hf.differentiableOn one_ne_zero) x (hSV (hgS hx))).differentiableAt
      (hV.mem_nhds (hSV (hgS hx)))
  · exact fun x _ => hg.differentiable one_ne_zero x

/-- Lines 819-822: `∫ F Δψ = ∫ ψ ΔF` for `F ∈ C²(V)` and `ψ ∈ C^∞` with compact support in `V` ("integrating by parts twice, there
are no boundary terms since `ψ` has compact support"): for each `i`, `∫ F ∂_i²ψ = -∫ ∂_i F ∂_i ψ = ∫ ∂_i² F ψ`. -/
theorem integral_mul_laplacian_eq {V : Set (EucSpace d)} (hV : IsOpen V) {F ψ : EucSpace d → ℝ}
    (hF : ContDiffOn ℝ 2 F V) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ)
    (hψV : tsupport ψ ⊆ V) : ∫ x, F x * euclLaplacian d ψ x = ∫ x, ψ x * euclLaplacian d F x := by
  have htop := natCast_le_top
  have hSc : IsCompact (tsupport ψ) := hψc
  have h2ψ : ∀ x, euclLaplacian d ψ x =
      ∑ i, fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i) := fun x =>
    euclLaplacian_eq_sum_fderiv_apply isOpen_univ (hψ.of_le (htop 2)).contDiffOn (mem_univ x)
  have h2F : ∀ x ∈ V, euclLaplacian d F x =
      ∑ i, fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i) := fun x hx =>
    euclLaplacian_eq_sum_fderiv_apply hV hF hx
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ F)) V :=
    (hF.fderiv_of_isOpen hV (by norm_num)).continuousOn_fderiv_of_isOpen hV le_rfl
  have hcont2F : ∀ i, ContinuousOn
      (fun x => fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i)) V := fun i => by
    refine ((hdd.clm_apply (continuousOn_const (c := eucBasis d i))).clm_apply
      (continuousOn_const (c := eucBasis d i))).congr fun x hx => ?_
    rw [(DivergenceBall.hasFDerivAt_fderiv_apply hV hF hx _).fderiv]
    rfl
  have hcoord : ∀ i, ∫ x, F x * fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i) =
      ∫ x, fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i) * ψ x := fun i => by
    have hg1 : ContDiff ℝ 1 (fun z => fderiv ℝ ψ z (eucBasis d i)) :=
      (contDiff_fderiv_apply' hψ (eucBasis d i)).of_le (htop 1)
    have hsupp1 : tsupport (fun z => fderiv ℝ ψ z (eucBasis d i)) ⊆ tsupport ψ :=
      tsupport_fderiv_apply_subset ℝ (eucBasis d i)
    have step1 := integral_mul_fderiv_eq_neg hSc hψV hV (hF.of_le (by norm_num)) hg1 hsupp1 (eucBasis d i)
    have hG : ContDiffOn ℝ 1 (fun w => fderiv ℝ F w (eucBasis d i)) V :=
      (hF.fderiv_of_isOpen hV (by norm_num)).clm_apply contDiffOn_const
    have step2 := integral_mul_fderiv_eq_neg hSc hψV hV hG (hψ.of_le (htop 1)) (subset_refl _) (eucBasis d i)
    rw [step1, step2, neg_neg]
  have hI1 : ∀ i, Integrable
      (fun x => F x * fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i)) := fun i =>
    integrable_mul_of_support_subset hSc (hF.continuousOn.mono hψV)
      (contDiff_fderiv_apply' (contDiff_fderiv_apply' hψ (eucBasis d i)) (eucBasis d i)).continuous
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ (eucBasis d i)).trans
        (tsupport_fderiv_apply_subset ℝ (eucBasis d i))))
  have hI2 : ∀ i, Integrable
      (fun x => fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i) * ψ x) := fun i =>
    integrable_mul_of_support_subset hSc ((hcont2F i).mono hψV) hψ.continuous (subset_tsupport ψ)
  calc ∫ x, F x * euclLaplacian d ψ x
      = ∫ x, ∑ i, F x * fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [h2ψ x, Finset.mul_sum]
    _ = ∑ i, ∫ x, F x * fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i) :=
        integral_finsetSum _ fun i _ => hI1 i
    _ = ∑ i, ∫ x, fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i) * ψ x :=
        Finset.sum_congr rfl fun i _ => hcoord i
    _ = ∫ x, ∑ i, fderiv ℝ (fun w => fderiv ℝ F w (eucBasis d i)) x (eucBasis d i) * ψ x :=
        (integral_finsetSum _ fun i _ => hI2 i).symm
    _ = ∫ x, ψ x * euclLaplacian d F x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        by_cases hx : x ∈ tsupport ψ
        · rw [h2F x (hψV hx), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        · simp [image_eq_zero_of_notMem_tsupport hx]

end IBP

/-! ### (⇒): `ε ↓ 0` (lines 825-826) -/

section Forward

variable {u : EucSpace d → ℝ}

theorem continuous_euclLaplacian {ψ : EucSpace d → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    Continuous (euclLaplacian d ψ) := by
  have htop : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := natCast_le_top 2
  have h : euclLaplacian d ψ = fun x => ∑ i,
      fderiv ℝ (fun w => fderiv ℝ ψ w (eucBasis d i)) x (eucBasis d i) :=
    funext fun x => euclLaplacian_eq_sum_fderiv_apply isOpen_univ (hψ.of_le htop).contDiffOn (mem_univ x)
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    (contDiff_fderiv_apply' (contDiff_fderiv_apply' hψ (eucBasis d i)) (eucBasis d i)).continuous

/-- Lines 811-826, `(⇒)`: if `u` is superharmonic and continuous in `Ω`, then `∫ u Δψ ≤ 0` for nonnegative `C^∞` `ψ` with compact
support in `Ω`. For all small `ε`, `tsupport ψ ⊂ Ω_ε`; `∫ u_ε Δψ = ∫ ψ Δu_ε ≤ 0` (`integral_mul_laplacian_eq`, `Δu_ε ≤ 0` by
`l.equivalentdefs` from the superharmonicity of `u_ε`, `isSuperharmonicOn_uEps`); and `u_ε → u` uniformly on `tsupport ψ`
(`uEps_uniform`), so `∫ u Δψ ≤ ∫ u_ε Δψ + η ∫ |Δψ| ≤ η ∫ |Δψ|` for every `η > 0`. -/
theorem integral_mul_laplacian_nonpos {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) {ψ : EucSpace d → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hψ0 : ∀ x, 0 ≤ ψ x) : ∫ x, u x * euclLaplacian d ψ x ≤ 0 := by
  have htop := natCast_le_top
  have hSc : IsCompact (tsupport ψ) := hψc
  obtain ⟨δ, hδ, hsub⟩ := hSc.exists_thickening_subset_open hΩ hψΩ
  -- for small `ε`, `tsupport ψ ⊂ Ω_ε`
  have hSε : ∀ ε : ℝ, 0 < ε → ε ≤ δ / 2 → tsupport ψ ⊆ Ωr Ω ε := by
    intro ε hε hεδ x hx
    refine (mem_Ωr_iff hε.le).2 fun y hy => hsub ?_
    rw [mem_thickening_iff]
    exact ⟨x, hx, by have := mem_closedBall.1 hy; linarith⟩
  have hΔc : Continuous (euclLaplacian d ψ) := continuous_euclLaplacian hψ
  have hΔs : Function.support (euclLaplacian d ψ) ⊆ tsupport ψ := fun x hx =>
    by_contra fun h => hx (euclLaplacian_eq_zero_of_notMem_tsupport h)
  have hΔcs : HasCompactSupport (euclLaplacian d ψ) :=
    HasCompactSupport.intro hSc fun x hx => euclLaplacian_eq_zero_of_notMem_tsupport hx
  -- `∫ u_ε Δψ = ∫ ψ Δu_ε ≤ 0`
  have hI : ∀ ε : ℝ, 0 < ε → ε ≤ δ / 2 → ∫ x, uEps u ε x * euclLaplacian d ψ x ≤ 0 := by
    intro ε hε hεδ
    have hV := isOpen_Ωr hΩ hε
    have hF2 : ContDiffOn ℝ 2 (uEps u ε) (Ωr Ω ε) := (contDiffOn_uEps hΩ hu hε).of_le (htop 2)
    have hlap := laplacian_nonpos_of_isSuperharmonicOn hd hV hF2 (isSuperharmonicOn_uEps hd hΩ hu hsup hε)
    rw [integral_mul_laplacian_eq hV hF2 hψ hψc (hSε ε hε hεδ)]
    refine integral_nonpos fun x => ?_
    by_cases hx : x ∈ tsupport ψ
    · exact mul_nonpos_of_nonneg_of_nonpos (hψ0 x) (hlap x (hSε ε hε hεδ hx))
    · simp [image_eq_zero_of_notMem_tsupport hx]
  -- `ε ↓ 0`
  have hintu : Integrable (fun x => u x * euclLaplacian d ψ x) :=
    integrable_mul_of_support_subset hSc (hu.mono hψΩ) hΔc hΔs
  have hΔint : Integrable (euclLaplacian d ψ) := hΔc.integrable_of_hasCompactSupport hΔcs
  set C := ∫ x, |euclLaplacian d ψ x| with hC
  have hC0 : 0 ≤ C := integral_nonneg fun x => abs_nonneg _
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hη' : 0 < η / (C + 1) := div_pos hη (by linarith)
  obtain ⟨ε₁, hε₁, hunif⟩ := uEps_uniform hΩ hu hSc hψΩ _ hη'
  have hεpos : 0 < min (ε₁ / 2) (δ / 2) := lt_min (half_pos hε₁) (half_pos hδ)
  have hεδ : min (ε₁ / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
  have hεε₁ : min (ε₁ / 2) (δ / 2) < ε₁ := (min_le_left _ _).trans_lt (half_lt_self hε₁)
  set ε := min (ε₁ / 2) (δ / 2) with hε
  have hintU : Integrable (fun x => uEps u ε x * euclLaplacian d ψ x) :=
    integrable_mul_of_support_subset hSc
      ((contDiffOn_uEps hΩ hu hεpos).continuousOn.mono (hSε ε hεpos hεδ)) hΔc hΔs
  have hbound : (∫ x, u x * euclLaplacian d ψ x) - ∫ x, uEps u ε x * euclLaplacian d ψ x ≤
      η / (C + 1) * C := by
    rw [← integral_sub hintu hintU]
    calc ∫ x, (u x * euclLaplacian d ψ x - uEps u ε x * euclLaplacian d ψ x)
        ≤ ∫ x, η / (C + 1) * |euclLaplacian d ψ x| := by
          refine integral_mono (hintu.sub hintU) (hΔint.abs.const_mul _) fun x => ?_
          by_cases hx : x ∈ tsupport ψ
          · calc u x * euclLaplacian d ψ x - uEps u ε x * euclLaplacian d ψ x
                = (u x - uEps u ε x) * euclLaplacian d ψ x := by ring
              _ ≤ |(u x - uEps u ε x) * euclLaplacian d ψ x| := le_abs_self _
              _ = |u x - uEps u ε x| * |euclLaplacian d ψ x| := abs_mul _ _
              _ ≤ η / (C + 1) * |euclLaplacian d ψ x| := by
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  rw [abs_sub_comm]
                  exact hunif ε hεpos hεε₁ x hx
          · simp [euclLaplacian_eq_zero_of_notMem_tsupport hx]
      _ = η / (C + 1) * C := by rw [integral_const_mul]
  have hle : η / (C + 1) * C ≤ η := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have := hI ε hεpos hεδ
  linarith

end Forward

/-! ### (⇐) (lines 828-841) -/

section Backward

variable {u : EucSpace d → ℝ}

/-- Lines 828-834: for `x ∈ Ω_ε`, `ψ(y) = φ_ε(x - y)` is nonnegative and `C^∞` with `tsupport ψ ⊂ 𝔹̄(x, ε) ⊂ Ω`, so
`Δu_ε(x) = ∫ u(y)(Δφ_ε)(x - y) dy = ∫ u Δψ dy ≤ 0`. -/
theorem laplacian_uEps_nonpos {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) (hu : ContinuousOn u Ω)
    (hdist : ∀ ψ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) → ∫ x, u x * euclLaplacian d ψ x ≤ 0)
    {ε : ℝ} (hε : 0 < ε) {x : EucSpace d} (hx : x ∈ Ωr Ω ε) : euclLaplacian d (uEps u ε) x ≤ 0 := by
  rw [euclLaplacian_uEps hΩ hu hε hx]
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => mollifierScaled d ε (x - y)) :=
    (contDiff_mollifierScaled d ε).comp (contDiff_const.sub contDiff_id)
  have hcs : HasCompactSupport (fun y => mollifierScaled d ε (x - y)) :=
    (hasCompactSupport_mollifierScaled hε).comp_homeomorph (Homeomorph.subLeft x)
  have hts : tsupport (fun y => mollifierScaled d ε (x - y)) ⊆ Ω := by
    refine (closure_minimal (fun y hy => ?_) isClosed_closedBall).trans hx.2
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    by_contra h
    exact hy (mollifierScaled_eq_zero hε (not_le.1 h).le)
  have h := hdist _ hψ hcs hts fun y => mollifierScaled_nonneg hε _
  simpa only [euclLaplacian_comp_sub_left (contDiff_mollifierScaled d ε) x] using h

/-- Lines 837-841, `(⇐)`: `Δu_ε ≤ 0` in `Ω_ε`, so by `l.equivalentdefs` `u_ε` is superharmonic and continuous in the open set `Ω_ε`;
the sets `Ω_{ε_n}`, `ε_n = 1/(n+1)`, increase to `Ω` and `u_{ε_n} → u` uniformly on compact subsets of `Ω`, so
`l.limitsuperharmonic` (`Averages.limit_superharmonic`) shows that `u` is superharmonic in `Ω`. -/
theorem isSuperharmonicOn_of_integral_nonpos {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω)
    (hu : ContinuousOn u Ω)
    (hdist : ∀ ψ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      tsupport ψ ⊆ Ω → (∀ x, 0 ≤ ψ x) → ∫ x, u x * euclLaplacian d ψ x ≤ 0) :
    IsSuperharmonicOn Ω (fun y => (u y : EReal)) := by
  have htop2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := natCast_le_top 2
  have hεpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hsup : ∀ n : ℕ, IsSuperharmonicOn (Ωr Ω (1 / ((n : ℝ) + 1)))
        (fun y => (uEps u (1 / ((n : ℝ) + 1)) y : EReal)) ∧
      ContinuousOn (uEps u (1 / ((n : ℝ) + 1))) (Ωr Ω (1 / ((n : ℝ) + 1))) := fun n =>
    ⟨(isSuperharmonicOn_iff_laplacian_nonpos hd (isOpen_Ωr hΩ (hεpos n))
      ((contDiffOn_uEps hΩ hu (hεpos n)).of_le htop2)).2
        fun x hx => laplacian_uEps_nonpos hΩ hu hdist (hεpos n) hx,
      (contDiffOn_uEps hΩ hu (hεpos n)).continuousOn⟩
  have hconv : ∀ K ⊆ Ω, IsCompact K →
      TendstoUniformlyOn (fun n : ℕ => uEps u (1 / ((n : ℝ) + 1))) u atTop K := by
    intro K hKΩ hK
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨ε₁, hε₁, h⟩ := uEps_uniform hΩ hu hK hKΩ (η / 2) (half_pos hη)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε₁
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hnN : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    rw [dist_comm, Real.dist_eq]
    exact lt_of_le_of_lt (h _ (hεpos n) (hnN.trans_lt hN) x hx) (half_lt_self hη)
  exact (Averages.limit_superharmonic hd (fun n => isOpen_Ωr hΩ (hεpos n)) (monotone_Ωr Ω) (iUnion_Ωr_eq hΩ)
    hsup hconv).1

end Backward

/-- `t.distributionalsuper` (65beea4 lines 796-842): for `u` continuous on an open `Ω ⊂ ℝ^d`, `u` is superharmonic in `Ω` if and only
if `∫ u Δψ ≤ 0` for all nonnegative `C^∞` functions `ψ` with compact support in `Ω`. -/
theorem isSuperharmonicOn_iff_integral_mul_laplacian_nonpos {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω)
    {u : EucSpace d → ℝ} (hu : ContinuousOn u Ω) :
    IsSuperharmonicOn Ω (fun y => (u y : EReal)) ↔
      ∀ ψ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        (∀ x, 0 ≤ ψ x) → ∫ x, u x * euclLaplacian d ψ x ≤ 0 :=
  ⟨fun hsup _ hψ hψc hψΩ hψ0 => integral_mul_laplacian_nonpos hd hΩ hu hsup hψ hψc hψΩ hψ0,
    isSuperharmonicOn_of_integral_nonpos hd hΩ hu⟩

end LaplacianGrowth.Continuum.DistributionalSuper
