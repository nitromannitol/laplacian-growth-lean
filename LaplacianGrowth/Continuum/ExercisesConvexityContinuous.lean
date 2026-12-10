import LaplacianGrowth.Continuum.ExercisesConvexityRadius
import LaplacianGrowth.Continuum.ExercisesAveragesSmooth

/-!
# Convexity of spherical averages, continuous case: mollification

Exercise `x.convexity` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter line 2505; solution in
`chapter-solutions.tex`, lines 819-865), the first sentence of the second paragraph of the solution (lines 855-858):
"if `u` is continuous, then by mollifying we can write `u` on each compact subannulus as a uniform limit of smooth
subharmonic functions, whose spherical averages converge uniformly, so convexity passes to the limit". In order:

* `closedBall_subset_annulus`, `contDiffOn_mollify_annulus`, `laplacian_nonneg_neg_mollify` (lines 855-857, "by
  mollifying ... smooth subharmonic functions"): the mollifications `u_n = u * φ_{ε_n}`, `ε_n = 1/(n + 1)`, are smooth
  and subharmonic on the annulus `𝔹(0, R₁ - ε_n) ∖ 𝔹̄(0, R₀ + ε_n)`; they are the library's mollifications of the
  superharmonic function `-u` (`ExercisesAverages.mollify`, `isSuperharmonicAt_mollify`), with the sign changed, and
  `Δu_n ≥ 0` there by `l.equivalentdefs` (`laplacian_nonpos_of_isSuperharmonicOn`);
* `subannulus`, `isCompact_subannulus`, `tendstoUniformlyOn_neg_mollify` (lines 855-857, "on each compact subannulus
  as a uniform limit"): `u_n → u` uniformly on the compact subannulus `K = {ρ₁ ≤ |x| ≤ ρ₂}`, `R₀ < ρ₁`, `ρ₂ < R₁`
  (`ExercisesAverages.tendstoUniformlyOn_mollify`);
* `abs_sphereAvg_sub_le`, `tendstoUniformlyOn_sphereAvg`, `tendstoUniformlyOn_sphereAvg_neg_mollify` (lines 857-858,
  "whose spherical averages converge uniformly"): `|avg_ρ u_n(0) - avg_ρ u(0)| ≤ sup_K |u_n - u|` for
  `ρ ∈ [ρ₁, ρ₂]`, so `avg_ρ u_n(0) → avg_ρ u(0)` uniformly in `ρ ∈ [ρ₁, ρ₂]`;
* `convexOn_sphereAvg_of_continuous` (line 858, "so convexity passes to the limit"), with the smooth case
  `convexOn_sphereAvg_of_smooth` for each `u_n` and the uniform convergence read at the three radii.

FILL: the parameters of a given `t` lie in the interval of the smaller annulus for all large `n`
(`eventually_mem_paramSet`); the estimate of the spherical averages by the supremum (`abs_sphereAvg_sub_le`).
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesConvexity

open ExercisesAverages

variable {d : ℕ}

/-- FILL: the closed ball `𝔹̄(x, ε)` around a point of the smaller annulus lies in the annulus. -/
theorem closedBall_subset_annulus {R₀ R₁ ε : ℝ} {x : EucSpace d} (hx : x ∈ annulus d (R₀ + ε) (R₁ - ε)) :
    closedBall x ε ⊆ annulus d R₀ R₁ := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hx' := mem_annulus.1 hx
  have h1 := norm_sub_norm_le z x
  have h2 := norm_sub_norm_le x z
  rw [norm_sub_rev] at h2
  exact mem_annulus.2 ⟨by linarith, by linarith⟩

/-- FILL: a parameter `t` of the annulus `(R₀, R₁)` is a parameter of `(R₀ + ε_n, R₁ - ε_n)` for all large `n`. -/
theorem eventually_mem_paramSet {R₀ R₁ t : ℝ} (ht : t ∈ paramSet d R₀ R₁) :
    ∀ᶠ n : ℕ in atTop, t ∈ paramSet d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min (sub_pos.2 ht.2.1) (sub_pos.2 ht.2.2)))
  filter_upwards [h] with n hn
  have h1 := min_le_left (radius d t - R₀) (R₁ - radius d t)
  have h2 := min_le_right (radius d t - R₀) (R₁ - radius d t)
  exact ⟨ht.1, by linarith, by linarith⟩

/-- FILL (solution lines 857-858, "whose spherical averages converge uniformly"): the estimate
`|avg_ρ f(0) - avg_ρ g(0)| ≤ ε` when `|f - g| ≤ ε` on the sphere `∂𝔹(0, ρ)`. -/
theorem abs_sphereAvg_sub_le (hd : 1 ≤ d) {f g : EucSpace d → ℝ} {ρ ε : ℝ}
    (hf : Integrable (fun y : sphere (0 : EucSpace d) 1 => f ((0 : EucSpace d) + ρ • (y : EucSpace d)))
      (unitSphereMeasure d))
    (hg : Integrable (fun y : sphere (0 : EucSpace d) 1 => g ((0 : EucSpace d) + ρ • (y : EucSpace d)))
      (unitSphereMeasure d))
    (hfg : ∀ y : sphere (0 : EucSpace d) 1,
      |f ((0 : EucSpace d) + ρ • (y : EucSpace d)) - g ((0 : EucSpace d) + ρ • (y : EucSpace d))| ≤ ε) :
    |sphereAvg f 0 ρ - sphereAvg g 0 ρ| ≤ ε := by
  have hpos := unitSphereMeasure_real_univ_pos hd
  have h := norm_integral_le_of_norm_le_const (μ := unitSphereMeasure d)
    (f := fun y : sphere (0 : EucSpace d) 1 =>
      f ((0 : EucSpace d) + ρ • (y : EucSpace d)) - g ((0 : EucSpace d) + ρ • (y : EucSpace d)))
    (Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hfg y)
  rw [Real.norm_eq_abs, integral_sub hf hg] at h
  unfold sphereAvg
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hpos,
    inv_mul_le_iff₀ hpos]
  linarith [mul_comm ε ((unitSphereMeasure d).real univ)]

/-- Solution lines 857-858, "whose spherical averages converge uniformly": if `f_n → g` uniformly on a set `K`, the
functions continuous on `K`, and the spheres `∂𝔹(0, ρ)`, `ρ ∈ I`, lie in `K`, then `avg_ρ f_n(0) → avg_ρ g(0)`
uniformly in `ρ ∈ I` (by `abs_sphereAvg_sub_le`). -/
theorem tendstoUniformlyOn_sphereAvg (hd : 1 ≤ d) {f : ℕ → EucSpace d → ℝ} {g : EucSpace d → ℝ}
    {K : Set (EucSpace d)} {I : Set ℝ} (hI : ∀ ρ ∈ I, 0 ≤ ρ ∧ sphere (0 : EucSpace d) ρ ⊆ K)
    (hg : ContinuousOn g K) (hf : ∀ᶠ n in atTop, ContinuousOn (f n) K) (hfg : TendstoUniformlyOn f g atTop K) :
    TendstoUniformlyOn (fun n ρ => sphereAvg (f n) 0 ρ) (fun ρ => sphereAvg g 0 ρ) atTop I := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hf, Metric.tendstoUniformlyOn_iff.1 hfg (ε / 2) (half_pos hε)] with n hn hn' ρ hρ
  have hmem : ∀ y : sphere (0 : EucSpace d) 1, (0 : EucSpace d) + ρ • (y : EucSpace d) ∈ K := fun y =>
    (hI ρ hρ).2 (by rw [mem_sphere_zero_iff_norm, norm_zero_add_smul (hI ρ hρ).1 y])
  have hint : ∀ h : EucSpace d → ℝ, ContinuousOn h K →
      Integrable (fun y : sphere (0 : EucSpace d) 1 => h ((0 : EucSpace d) + ρ • (y : EucSpace d)))
        (unitSphereMeasure d) := fun h hh =>
    (hh.comp_continuous (by fun_prop) hmem).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := abs_sphereAvg_sub_le hd (ε := ε / 2) (hint g hg) (hint (f n) hn) fun y => by
    have h1 := hn' _ (hmem y)
    rw [Real.dist_eq] at h1
    exact h1.le
  rw [Real.dist_eq]
  linarith

variable {R₀ R₁ : ℝ} {u : EucSpace d → ℝ}

/-- The superharmonic function `-u` (as a function with values in `[-∞, +∞]`) of a continuous subharmonic `u`. -/
theorem isSuperharmonicOn_neg (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal)) :
    IsSuperharmonicOn (annulus d R₀ R₁) (fun x => ((-u x : ℝ) : EReal)) := by
  have h : (fun x => ((-u x : ℝ) : EReal)) = fun x => -((u x : ℝ) : EReal) := funext fun x => EReal.coe_neg _
  rw [h]
  exact hsub

/-- Solution lines 855-857, "by mollifying ... smooth": `u_n = -(-u) * φ_{ε_n}` is of class `C²` (indeed `C^∞`, library
`contDiffAt_mollify_zeroExt`) on the smaller annulus. -/
theorem contDiffOn_mollify_annulus (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal)) (n : ℕ) :
    ContDiffOn ℝ 2 (mollify d (1 / ((n : ℝ) + 1)) (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)))
      (annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1))) := fun _ hx =>
  ((contDiffAt_mollify_zeroExt (isOpen_annulus R₀ R₁) (isSuperharmonicOn_neg hsub) Nat.one_div_pos_of_nat
    (closedBall_subset_annulus hx)).of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt

/-- Solution lines 855-857, "smooth subharmonic functions": `Δu_n ≥ 0` on the smaller annulus, since the mollification
of the superharmonic function `-u` is superharmonic (library `isSuperharmonicAt_mollify`) and `l.equivalentdefs`
(`laplacian_nonpos_of_isSuperharmonicOn`). -/
theorem laplacian_nonneg_neg_mollify (hd : 1 ≤ d) (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal))
    (n : ℕ) : ∀ x ∈ annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)),
      0 ≤ euclLaplacian d
        (fun y => -mollify d (1 / ((n : ℝ) + 1)) (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) x := by
  intro x hx
  have hsup : IsSuperharmonicOn (annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)))
      (fun y => ((mollify d (1 / ((n : ℝ) + 1)) (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y : ℝ) :
        EReal)) :=
    ⟨fun _ _ => EReal.coe_ne_bot _, fun y hy => isSuperharmonicAt_mollify hd (isOpen_annulus R₀ R₁)
      (isSuperharmonicOn_neg hsub) Nat.one_div_pos_of_nat (closedBall_subset_annulus hy)⟩
  have h := laplacian_nonpos_of_isSuperharmonicOn hd (isOpen_annulus _ _) (contDiffOn_mollify_annulus hsub n) hsup
    x hx
  rw [euclLaplacian_neg]
  linarith

/-- The compact subannulus `{ρ₁ ≤ |x| ≤ ρ₂}` (solution line 856). -/
def subannulus (d : ℕ) (ρ₁ ρ₂ : ℝ) : Set (EucSpace d) := {x | ρ₁ ≤ ‖x‖ ∧ ‖x‖ ≤ ρ₂}

theorem isCompact_subannulus (ρ₁ ρ₂ : ℝ) : IsCompact (subannulus d ρ₁ ρ₂) :=
  (isCompact_closedBall (0 : EucSpace d) ρ₂).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun _ hx => mem_closedBall_zero_iff.2 hx.2

/-- FILL: the compact subannulus `{ρ₁ ≤ |x| ≤ ρ₂}` lies in the annulus `𝔹(0, R₁) ∖ 𝔹̄(0, R₀)` when `R₀ < ρ₁`,
`ρ₂ < R₁`. -/
theorem subannulus_subset {ρ₁ ρ₂ : ℝ} (h₁ : R₀ < ρ₁) (h₂ : ρ₂ < R₁) : subannulus d ρ₁ ρ₂ ⊆ annulus d R₀ R₁ :=
  fun _ hx => mem_annulus.2 ⟨h₁.trans_le hx.1, hx.2.trans_lt h₂⟩

/-- Solution lines 855-857, "on each compact subannulus as a uniform limit": `u_n → u` uniformly on
`{ρ₁ ≤ |x| ≤ ρ₂}` (library `tendstoUniformlyOn_mollify` for `-u`, with the sign changed). -/
theorem tendstoUniformlyOn_neg_mollify (hu : ContinuousOn u (annulus d R₀ R₁))
    (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal)) {ρ₁ ρ₂ : ℝ} (h₁ : R₀ < ρ₁) (h₂ : ρ₂ < R₁) :
    TendstoUniformlyOn (fun (n : ℕ) y => -mollify d (1 / ((n : ℝ) + 1))
      (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) u atTop (subannulus d ρ₁ ρ₂) := by
  have hunif := tendstoUniformlyOn_mollify (isOpen_annulus R₀ R₁) (isSuperharmonicOn_neg hsub)
    (w := fun x => -u x) (fun _ _ => rfl) hu.neg (subannulus_subset h₁ h₂) (isCompact_subannulus ρ₁ ρ₂)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn x hx
  rw [← dist_neg_neg, neg_neg]
  exact hn x hx

/-- Solution lines 857-858, "whose spherical averages converge uniformly": `avg_ρ u_n(0) → avg_ρ u(0)` uniformly in
`ρ ∈ [ρ₁, ρ₂]`, `R₀ < ρ₁`, `ρ₂ < R₁` (`tendstoUniformlyOn_sphereAvg` on the compact subannulus `{ρ₁ ≤ |x| ≤ ρ₂}`; the
`u_n` are continuous there for all large `n`). -/
theorem tendstoUniformlyOn_sphereAvg_neg_mollify (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hu : ContinuousOn u (annulus d R₀ R₁))
    (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal)) {ρ₁ ρ₂ : ℝ} (h₁ : R₀ < ρ₁) (h₂ : ρ₂ < R₁) :
    TendstoUniformlyOn (fun (n : ℕ) ρ => sphereAvg (fun y => -mollify d (1 / ((n : ℝ) + 1))
      (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) 0 ρ) (fun ρ => sphereAvg u 0 ρ) atTop
      (Icc ρ₁ ρ₂) := by
  have hI : ∀ ρ ∈ Icc ρ₁ ρ₂, 0 ≤ ρ ∧ sphere (0 : EucSpace d) ρ ⊆ subannulus d ρ₁ ρ₂ := fun ρ hρ =>
    ⟨hR₀.trans (h₁.le.trans hρ.1), fun x hx => by
      show ρ₁ ≤ ‖x‖ ∧ ‖x‖ ≤ ρ₂
      rw [mem_sphere_zero_iff_norm.1 hx]
      exact hρ⟩
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂)))
  have hcont : ∀ᶠ n : ℕ in atTop, ContinuousOn (fun y => -mollify d (1 / ((n : ℝ) + 1))
      (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) (subannulus d ρ₁ ρ₂) := by
    filter_upwards [hsmall] with n hn
    have e1 := min_le_left (ρ₁ - R₀) (R₁ - ρ₂)
    have e2 := min_le_right (ρ₁ - R₀) (R₁ - ρ₂)
    exact (contDiffOn_mollify_annulus hsub n).neg.continuousOn.mono
      (subannulus_subset (by linarith) (by linarith))
  exact tendstoUniformlyOn_sphereAvg hd hI (hu.mono (subannulus_subset h₁ h₂)) hcont
    (tendstoUniformlyOn_neg_mollify hu hsub h₁ h₂)

/-- Solution lines 855-858: for `u` continuous and subharmonic on the annulus `𝔹(0, R₁) ∖ 𝔹̄(0, R₀)`, `0 ≤ R₀`, the
function `t ↦ avg_{r(t)} u(0)` is convex on the interval of parameters: each `u_n` gives a convex function on the
interval of the smaller annulus (`convexOn_sphereAvg_of_smooth`), the spherical averages converge uniformly on the
radii `[ρ₁, ρ₂]` between the least and the largest of the three radii `r(s)`, `r(t)`, `r(a s + b t)`
(`tendstoUniformlyOn_sphereAvg_neg_mollify`), and "convexity passes to the limit". -/
theorem convexOn_sphereAvg_of_continuous (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hu : ContinuousOn u (annulus d R₀ R₁))
    (hsub : IsSubharmonicOn (annulus d R₀ R₁) fun x => (u x : EReal)) :
    ConvexOn ℝ (paramSet d R₀ R₁) (fun t => sphereAvg u 0 (radius d t)) := by
  refine ⟨convex_paramSet hd R₀ R₁, fun s hs t ht a b ha hb hab => ?_⟩
  have hτ := convex_paramSet hd R₀ R₁ hs ht ha hb hab
  have hconv : ∀ n : ℕ, ConvexOn ℝ (paramSet d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)))
      (fun t => sphereAvg (fun y => -mollify d (1 / ((n : ℝ) + 1))
        (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) 0 (radius d t)) := fun n =>
    convexOn_sphereAvg_of_smooth hd (add_nonneg hR₀ Nat.one_div_pos_of_nat.le)
      (contDiffOn_mollify_annulus hsub n).neg (laplacian_nonneg_neg_mollify hd hsub n)
  have hle : ∀ᶠ n : ℕ in atTop,
      sphereAvg (fun y => -mollify d (1 / ((n : ℝ) + 1))
        (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) 0 (radius d (a • s + b • t)) ≤
      a • sphereAvg (fun y => -mollify d (1 / ((n : ℝ) + 1))
        (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) 0 (radius d s) +
      b • sphereAvg (fun y => -mollify d (1 / ((n : ℝ) + 1))
        (zeroExt (annulus d R₀ R₁) fun x => ((-u x : ℝ) : EReal)) y) 0 (radius d t) := by
    filter_upwards [eventually_mem_paramSet hs, eventually_mem_paramSet ht] with n hns hnt
    exact (hconv n).2 hns hnt ha hb hab
  -- the compact subannulus between the least and the largest of the three radii
  have hU := tendstoUniformlyOn_sphereAvg_neg_mollify hd hR₀ hu hsub
    (ρ₁ := min (radius d s) (min (radius d t) (radius d (a • s + b • t))))
    (ρ₂ := max (radius d s) (max (radius d t) (radius d (a • s + b • t))))
    (lt_min hs.2.1 (lt_min ht.2.1 hτ.2.1)) (max_lt hs.2.2 (max_lt ht.2.2 hτ.2.2))
  have hS := hU.tendsto_at (x := radius d s) ⟨min_le_left _ _, le_max_left _ _⟩
  have hT := hU.tendsto_at (x := radius d t) ⟨(min_le_right _ _).trans (min_le_left _ _),
    (le_max_left _ _).trans (le_max_right _ _)⟩
  have hM := hU.tendsto_at (x := radius d (a • s + b • t)) ⟨(min_le_right _ _).trans (min_le_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩
  exact le_of_tendsto_of_tendsto hM ((hS.const_smul a).add (hT.const_smul b)) hle

end LaplacianGrowth.Continuum.ExercisesConvexity
