import LaplacianGrowth.Continuum.DistributionalSuper
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The mollification step of `x.brownian-motion-superharmonic-nonnegative` (`chapter-solutions.tex`, pin `65beea4`)

Book lines written out here (the first paragraph of the solution, lines 1313-1316): "Let `ρ_ε` be a smooth radial
approximate identity. For small `ε` the functions `f_ε = f * ρ_ε` are smooth and superharmonic on a fixed neighborhood of
`D̄`, so `Δf_ε ≤ 0` there, and they converge uniformly to `f` there." And the cut-off of lines 1336-1337 ("`f_ε` times a
smooth compactly supported function equal to `1` near `D̄`"), also used at lines 1352-1353.

* `ρ_ε` is the scaled radial mollifier `mollifierScaled d ε` (`Continuum/HarmonicSmooth.lean`), and `f_ε = f * ρ_ε` is
  `DistributionalSuper.uEps f ε` (`Continuum/DistributionalSuper.lean`, which localizes the convolution of a function
  that is continuous only on the open set `U`).
* "smooth ... on a fixed neighborhood of `D̄`": the neighbourhood is `W = thickening (δ/2) D̄`, `δ > 0` with
  `thickening δ D̄ ⊆ U`, and "small" is `0 < ε ≤ δ/4`; then every `x ∈ W` has `𝔹̄(x, ε) ⊆ U` (`W ⊆ Ω_ε`), so `f_ε` is
  `C^∞` on `W` (`contDiffOn_uEps`).
* "and superharmonic": `isSuperharmonicOn_uEps` (the ball averages of `f_ε` are the `ρ_ε`-mixtures of those of `f`).
* "so `Δf_ε ≤ 0` there": `l.equivalentdefs` (`laplacian_nonpos_of_isSuperharmonicOn`).
* "they converge uniformly to `f` there": `uEps_uniform` on the compact `closure W ⊆ U`, as `ε ↓ 0`
  (`TendstoUniformlyOn` along `𝓝[>] 0`, and along any sequence `ε_n ↓ 0`).
* The smaller neighbourhood `V = thickening (δ/4) D̄` has compact closure inside `W`.
* Cut-off (lines 1336-1337): FILL, the existence of a smooth compactly supported function equal to `1` near a compact set
  and supported in a given open neighbourhood of it (Mathlib's smooth Urysohn lemma
  `exists_contMDiff_zero_iff_one_iff_of_isClosed`), and the product `f_ε χ` is `C^∞` with compact support and equals
  `f_ε` near `closure V`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped Manifold ContDiff

namespace LaplacianGrowth.Continuum.BrownianD.Mollify

open LaplacianGrowth.Continuum.DistributionalSuper

variable {d : ℕ}

/-! ### The fixed neighbourhoods of `D̄` -/

/-- The `δ/4`-step from a point of `thickening (δ/2) K`: the closed ball of radius `ε ≤ δ/4` lies in `thickening δ K`. -/
theorem closedBall_subset_thickening {K : Set (EucSpace d)} {δ ε : ℝ} (hεδ : ε ≤ δ / 4) {x : EucSpace d}
    (hx : x ∈ thickening (δ / 2) K) : closedBall x ε ⊆ thickening δ K := by
  intro y hy
  obtain ⟨z, hz, hxz⟩ := mem_thickening_iff.1 hx
  refine mem_thickening_iff.2 ⟨z, hz, ?_⟩
  have h1 : dist y x ≤ ε := mem_closedBall.1 hy
  have h2 := dist_triangle y x z
  have hδ : 0 < δ := by
    have := dist_nonneg (x := x) (y := z)
    linarith
  linarith

/-- Lines 1313-1315, "a fixed neighborhood of `D̄`": for `D` bounded with `closure D ⊆ U` open, there is `δ > 0` with
`thickening δ D̄ ⊆ U`; `W = thickening (δ/2) D̄` and `V = thickening (δ/4) D̄` are open, `D̄ ⊆ V`,
`closure V ⊆ W`, the closures of `V` and `W` are compact, `closure W ⊆ U`, and `W ⊆ Ω_ε` for `0 < ε ≤ δ/4`. -/
theorem exists_nhds_closure {D U : Set (EucSpace d)} (hDb : Bornology.IsBounded D) (hU : IsOpen U)
    (hDU : closure D ⊆ U) :
    ∃ δ > 0, IsOpen (thickening (δ / 4) (closure D)) ∧ IsOpen (thickening (δ / 2) (closure D)) ∧
      closure D ⊆ thickening (δ / 4) (closure D) ∧
      closure (thickening (δ / 4) (closure D)) ⊆ thickening (δ / 2) (closure D) ∧
      IsCompact (closure (thickening (δ / 4) (closure D))) ∧
      IsCompact (closure (thickening (δ / 2) (closure D))) ∧
      closure (thickening (δ / 2) (closure D)) ⊆ U ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ δ / 4 → thickening (δ / 2) (closure D) ⊆ Ωr U ε := by
  have hK : IsCompact (closure D) := hDb.isCompact_closure
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hU hDU
  have h4 : 0 < δ / 4 := by positivity
  have hcl : ∀ r, 0 < r → r < δ → closure (thickening r (closure D)) ⊆ U := fun r _ hr =>
    (closure_thickening_subset_cthickening r _).trans ((cthickening_subset_thickening' hδ hr _).trans hsub)
  have hcpt : ∀ r, IsCompact (closure (thickening r (closure D))) := fun r =>
    hK.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening r _)
  refine ⟨δ, hδ, isOpen_thickening, isOpen_thickening, self_subset_thickening h4 _, ?_, hcpt _, hcpt _,
    hcl _ (by positivity) (by linarith), fun ε hε hεδ x hx => ⟨hsub (closedBall_subset_thickening hεδ hx
      (mem_closedBall_self hε.le)), (closedBall_subset_thickening hεδ hx).trans hsub⟩⟩
  exact (closure_thickening_subset_cthickening _ _).trans
    (cthickening_subset_thickening' (by positivity) (by linarith) _)

/-! ### `f_ε` is smooth and superharmonic, `Δf_ε ≤ 0`, on the fixed neighbourhood (lines 1313-1315) -/

/-- Lines 1313-1315: on an open `W ⊆ Ω_ε`, `f_ε = f * ρ_ε` is `C^∞`, superharmonic, and `Δf_ε ≤ 0` (the last by
`l.equivalentdefs`, from the superharmonicity). -/
theorem uEps_smooth_superharmonic (hd : 1 ≤ d) {U W : Set (EucSpace d)} (hU : IsOpen U) (hW : IsOpen W)
    {f : EucSpace d → ℝ} (hf : ContinuousOn f U) (hsup : IsSuperharmonicOn U (fun y => (f y : EReal)))
    {ε : ℝ} (hε : 0 < ε) (hWε : W ⊆ Ωr U ε) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps f ε) W ∧
      IsSuperharmonicOn W (fun y => (uEps f ε y : EReal)) ∧ ∀ x ∈ W, euclLaplacian d (uEps f ε) x ≤ 0 := by
  have hc : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps f ε) W := (contDiffOn_uEps hU hf hε).mono hWε
  have hs : IsSuperharmonicOn W (fun y => (uEps f ε y : EReal)) :=
    ⟨fun x hx => (isSuperharmonicOn_uEps hd hU hf hsup hε).1 x (hWε hx),
      fun x hx => (isSuperharmonicOn_uEps hd hU hf hsup hε).2 x (hWε hx)⟩
  exact ⟨hc, hs, laplacian_nonpos_of_isSuperharmonicOn hd hW (hc.of_le (natCast_le_top 2)) hs⟩

/-- Line 1316, "they converge uniformly to `f` there": `f_ε → f` uniformly on a set `K` with compact closure inside `U`, as
`ε ↓ 0` (`uEps_uniform`). -/
theorem tendstoUniformlyOn_uEps {U K : Set (EucSpace d)} (hU : IsOpen U) {f : EucSpace d → ℝ}
    (hf : ContinuousOn f U) (hK : IsCompact (closure K)) (hKU : closure K ⊆ U) :
    TendstoUniformlyOn (fun ε => uEps f ε) f (𝓝[>] (0 : ℝ)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  obtain ⟨ε₁, hε₁, h⟩ := uEps_uniform hU hf hK hKU (η / 2) (half_pos hη)
  filter_upwards [Ioo_mem_nhdsGT hε₁] with ε hε x hx
  rw [dist_comm, Real.dist_eq]
  exact (h ε hε.1 hε.2 x (subset_closure hx)).trans_lt (half_lt_self hη)

/-- Lines 1313-1316, assembled: for `D` bounded, `U` open with `closure D ⊆ U`, `f` continuous and superharmonic on `U`,
there are open `V ⊆ W` with `D̄ ⊆ V`, `closure V ⊆ W`, `closure V` and `closure W` compact, `closure W ⊆ U`, and
`ε₀ > 0` such that for `0 < ε ≤ ε₀` the function `f_ε = f * ρ_ε` is `C^∞`, superharmonic and has `Δf_ε ≤ 0` on `W`, and
`f_ε → f` uniformly on `W` as `ε ↓ 0`. -/
theorem exists_mollification (hd : 1 ≤ d) {D U : Set (EucSpace d)} (hDb : Bornology.IsBounded D) (hU : IsOpen U)
    (hDU : closure D ⊆ U) {f : EucSpace d → ℝ} (hf : ContinuousOn f U)
    (hsup : IsSuperharmonicOn U (fun y => (f y : EReal))) :
    ∃ V W : Set (EucSpace d), ∃ ε₀ > (0 : ℝ), IsOpen V ∧ IsOpen W ∧ closure D ⊆ V ∧ closure V ⊆ W ∧
      IsCompact (closure V) ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps f ε) W ∧
          IsSuperharmonicOn W (fun y => (uEps f ε y : EReal)) ∧ ∀ x ∈ W, euclLaplacian d (uEps f ε) x ≤ 0) ∧
      TendstoUniformlyOn (fun ε => uEps f ε) f (𝓝[>] (0 : ℝ)) W := by
  obtain ⟨δ, hδ, hVo, hWo, hDV, hVW, hVc, hWc, hWU, hΩ⟩ := exists_nhds_closure hDb hU hDU
  exact ⟨_, _, δ / 4, by positivity, hVo, hWo, hDV, hVW, hVc, hWc, hWU,
    fun ε hε hεδ => uEps_smooth_superharmonic hd hU hWo hf hsup hε (hΩ ε hε hεδ),
    tendstoUniformlyOn_uEps hU hf hWc hWU⟩

/-! ### The cut-off (lines 1336-1337, 1352-1353) -/

/-- FILL (lines 1336-1337, "a smooth compactly supported function equal to `1` near `D̄`"): for `K` compact inside the
open `W`, there is a `C^∞` function `χ` with compact support, `tsupport χ ⊆ W`, equal to `1` on an open set containing
`K` (Mathlib's smooth Urysohn lemma for the closed sets `cthickening a K` and the complement of `thickening (2a) K`). -/
theorem exists_cutoff {K W : Set (EucSpace d)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      ∃ O : Set (EucSpace d), IsOpen O ∧ K ⊆ O ∧ EqOn χ 1 O := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_thickening_subset_open hW hKW
  have ha : 0 < δ / 4 := by positivity
  have hdisj : Disjoint (thickening (2 * (δ / 4)) K)ᶜ (cthickening (δ / 4) K) := by
    refine disjoint_compl_left_iff_subset.2 (cthickening_subset_thickening' (by positivity) (by linarith) K)
  obtain ⟨χ, hχ, -, h0, h1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (I := 𝓘(ℝ, EucSpace d))
    (n := (⊤ : ℕ∞)) isOpen_thickening.isClosed_compl isClosed_cthickening hdisj
  have hzero : ∀ x, x ∉ thickening (2 * (δ / 4)) K → χ x = 0 := fun x hx => (h0 x).1 hx
  have hts : tsupport χ ⊆ cthickening (2 * (δ / 4)) K :=
    closure_minimal (fun x hx => by_contra fun h => hx (hzero x fun h' =>
      h (thickening_subset_cthickening _ _ h'))) isClosed_cthickening
  refine ⟨χ, contMDiff_iff_contDiff.1 hχ, HasCompactSupport.intro hK.cthickening fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx (hts h),
    hts.trans ((cthickening_subset_thickening' hδ (by linarith) K).trans hsub),
    thickening (δ / 4) K, isOpen_thickening, self_subset_thickening ha K,
    fun x hx => (h1 x).1 (thickening_subset_cthickening _ _ hx)⟩

/-- FILL: a function `C^∞` on the open `W` times a `C^∞` function `χ` with `tsupport χ ⊆ W` is `C^∞` on all of `ℝ^d` (it
vanishes near every point outside `W`). -/
theorem contDiff_mul_cutoff {W : Set (EucSpace d)} (hW : IsOpen W) {g χ : EucSpace d → ℝ}
    (hg : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g W) (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ)
    (hχW : tsupport χ ⊆ W) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => g x * χ x) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ W
  · exact (hg.contDiffAt (hW.mem_nhds hx)).mul hχ.contDiffAt
  · have hxs : x ∉ tsupport χ := fun h => hx (hχW h)
    have hev : (fun y => g y * χ y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hxs] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Lines 1336-1337 (FILL for the regularity): with the data of `exists_mollification`, one cut-off `χ` (independent of
`ε`), `C^∞` with compact support in `W` and equal to `1` on an open `O ⊇ closure V`, makes every `f_ε χ`, `0 < ε ≤ ε₀`,
a `C^∞` function with compact support (so in `C_c²`) that equals `f_ε` on `O`. -/
theorem exists_cutoff_mollification {V W U : Set (EucSpace d)} (hU : IsOpen U) (hW : IsOpen W)
    (hV : IsCompact (closure V)) (hVW : closure V ⊆ W) {f : EucSpace d → ℝ} (hf : ContinuousOn f U)
    {ε₀ : ℝ} (hΩ : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → W ⊆ Ωr U ε) :
    ∃ χ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
      ∃ O : Set (EucSpace d), IsOpen O ∧ closure V ⊆ O ∧ EqOn χ 1 O ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => uEps f ε x * χ x) ∧
            HasCompactSupport (fun x => uEps f ε x * χ x) ∧ EqOn (fun x => uEps f ε x * χ x) (uEps f ε) O := by
  obtain ⟨χ, hχ, hχc, hχW, O, hO, hVO, hχ1⟩ := exists_cutoff hV hW hVW
  refine ⟨χ, hχ, hχc, hχW, O, hO, hVO, hχ1, fun ε hε hεε₀ => ⟨?_, hχc.mul_left, fun x hx => ?_⟩⟩
  · exact contDiff_mul_cutoff hW ((contDiffOn_uEps hU hf hε).mono (hΩ ε hε hεε₀)) hχ hχW
  · simp [hχ1 hx]

/-- Lines 1313-1316 and 1336-1337 together: `exists_mollification` with, in addition, `W ⊆ Ω_ε` for `0 < ε ≤ ε₀` and the
cut-off `χ` of `exists_cutoff_mollification`. -/
theorem exists_mollification_cutoff (hd : 1 ≤ d) {D U : Set (EucSpace d)} (hDb : Bornology.IsBounded D)
    (hU : IsOpen U) (hDU : closure D ⊆ U) {f : EucSpace d → ℝ} (hf : ContinuousOn f U)
    (hsup : IsSuperharmonicOn U (fun y => (f y : EReal))) :
    ∃ V W : Set (EucSpace d), ∃ ε₀ > (0 : ℝ), IsOpen V ∧ IsOpen W ∧ closure D ⊆ V ∧ closure V ⊆ W ∧
      IsCompact (closure V) ∧ IsCompact (closure W) ∧ closure W ⊆ U ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → W ⊆ Ωr U ε) ∧
      (∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (uEps f ε) W ∧
          IsSuperharmonicOn W (fun y => (uEps f ε y : EReal)) ∧ ∀ x ∈ W, euclLaplacian d (uEps f ε) x ≤ 0) ∧
      TendstoUniformlyOn (fun ε => uEps f ε) f (𝓝[>] (0 : ℝ)) W ∧
      ∃ χ : EucSpace d → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ W ∧
        ∃ O : Set (EucSpace d), IsOpen O ∧ closure V ⊆ O ∧ EqOn χ 1 O ∧
          ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
            ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x => uEps f ε x * χ x) ∧
              HasCompactSupport (fun x => uEps f ε x * χ x) ∧
              EqOn (fun x => uEps f ε x * χ x) (uEps f ε) O := by
  obtain ⟨δ, hδ, hVo, hWo, hDV, hVW, hVc, hWc, hWU, hΩ⟩ := exists_nhds_closure hDb hU hDU
  exact ⟨_, _, δ / 4, by positivity, hVo, hWo, hDV, hVW, hVc, hWc, hWU, hΩ,
    fun ε hε hεδ => uEps_smooth_superharmonic hd hU hWo hf hsup hε (hΩ ε hε hεδ),
    tendstoUniformlyOn_uEps hU hf hWc hWU, exists_cutoff_mollification hU hWo hVc hVW hf hΩ⟩

end LaplacianGrowth.Continuum.BrownianD.Mollify
