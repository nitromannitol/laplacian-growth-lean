import LaplacianGrowth.Potential.GreenZd
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# `l.taylor234`: the discrete Laplacian against the Laplacian (`chapter-discrete-potential-theory.tex`, lines 1098-1185)

The book's proof: Taylor's theorem for `t ↦ f(x + t 𝐞_i)` at `t = ±δ`, adding the two expansions (odd terms cancel), dividing by `δ²` and summing over `i`.
-/

open Filter Topology

namespace LaplacianGrowth.Taylor

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `j`th derivative of `t ↦ f (x + t e)` is the `j`th derivative of `f` in the direction `e` (book line 1139: "apply Taylor's theorem to `t ↦ f(x + t 𝐞_i)`"). -/
theorem iteratedDeriv_line {f : E → ℝ} {Ω : Set E} (hΩ : IsOpen Ω) {k : ℕ} (hf : ContDiffOn ℝ k f Ω) (x e : E) :
    ∀ j ≤ k, ∀ t : ℝ, x + t • e ∈ Ω →
      iteratedDeriv j (fun s : ℝ => f (x + s • e)) t = iteratedFDeriv ℝ j f (x + t • e) (fun _ => e) := by
  have hS : IsOpen {t : ℝ | x + t • e ∈ Ω} := hΩ.preimage (by fun_prop)
  intro j
  induction j with
  | zero => intro _ t _; simp [iteratedFDeriv_zero_apply]
  | succ j ih =>
    intro hj t ht
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv j (fun s : ℝ => f (x + s • e)) =ᶠ[𝓝 t]
        fun s => iteratedFDeriv ℝ j f (x + s • e) (fun _ => e) :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds ht) fun s hs => ih (by omega) s hs
    rw [heq.deriv_eq]
    have hcd : ContDiffAt ℝ k f (x + t • e) := hf.contDiffAt (hΩ.mem_nhds ht)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ j f) (x + t • e) :=
      hcd.differentiableAt_iteratedFDeriv (by exact_mod_cast (show j < k by omega))
    have hpath : HasDerivAt (fun s : ℝ => x + s • e) e t := by
      simpa using ((hasDerivAt_id t).smul_const e).const_add x
    have h1 := hdiff.hasFDerivAt.comp_hasDerivAt t hpath
    have h2 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) ℝ (fun _ => e)).hasFDerivAt).comp_hasDerivAt t h1
    refine h2.deriv.trans ?_
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Taylor's theorem with Lagrange remainder for a function of one variable that is `C^{n+1}` on an open set containing the segment `[0, a]`. -/
theorem taylor_one {g : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) {n : ℕ} (hg : ContDiffOn ℝ (n + 1) g S) {a : ℝ} (ha : a ≠ 0)
    (hseg : Set.uIcc 0 a ⊆ S) :
    ∃ ξ ∈ Set.uIoo 0 a, g a = ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * a ^ j) * iteratedDeriv j g 0 +
      iteratedDeriv (n + 1) g ξ * a ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have h0 : (0 : ℝ) ∈ S := hseg Set.left_mem_uIcc
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := 0) (x := a) (n := n) (Ne.symm ha)
    (hg.mono hseg)
  refine ⟨ξ, hξ, ?_⟩
  rw [taylor_within_apply] at h
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 a) := by
    rcases le_total 0 a with h' | h'
    · rw [Set.uIcc_of_le h']; exact uniqueDiffOn_Icc (lt_of_le_of_ne h' (Ne.symm ha))
    · rw [Set.uIcc_of_ge h']; exact uniqueDiffOn_Icc (lt_of_le_of_ne h' ha)
  have hsum : ∑ j ∈ Finset.range (n + 1), (((j.factorial : ℝ)⁻¹ * (a - 0) ^ j) • iteratedDerivWithin j g (Set.uIcc 0 a) 0) =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * a ^ j) * iteratedDeriv j g 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j ≤ n + 1 := by have := Finset.mem_range.1 hj; omega
    have hcd : ContDiffAt ℝ j g 0 := ((hg.contDiffAt (hS.mem_nhds h0)).of_le (by exact_mod_cast hj'))
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hcd Set.left_mem_uIcc, sub_zero, smul_eq_mul]
  rw [hsum, sub_zero] at h
  linarith

end Line

section Even

variable {d : ℕ}

/-- Adding the Taylor expansions of `t ↦ f(x + t 𝐞_i)` at `t = δ` and `t = -δ` (book `eq:even-taylor`, lines 1139-1152): the terms of odd order cancel
(this is the factor `δ^j + (-δ)^j` below). -/
theorem even_taylor {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} {n : ℕ} (hf : ContDiffOn ℝ (n + 1) f Ω)
    (x : EucSpace d) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) (hseg : ∀ t ∈ Set.Icc (-δ) δ, x + t • eucBasis d i ∈ Ω) :
    ∃ ξ₁ ∈ Set.Icc (-δ) δ, ∃ ξ₂ ∈ Set.Icc (-δ) δ,
      f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) =
        ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * (δ ^ j + (-δ) ^ j)) * purePartial d j f i x +
          (purePartial d (n + 1) f i (x + ξ₁ • eucBasis d i) * δ ^ (n + 1) +
            purePartial d (n + 1) f i (x + ξ₂ • eucBasis d i) * (-δ) ^ (n + 1)) / ((n + 1).factorial : ℝ) := by
  set e := eucBasis d i with he
  set g : ℝ → ℝ := fun s => f (x + s • e) with hg
  set S : Set ℝ := {t | x + t • e ∈ Ω} with hSdef
  have hS : IsOpen S := hΩ.preimage (by fun_prop)
  have hIcc : Set.Icc (-δ) δ ⊆ S := fun t ht => hseg t ht
  have hgS : ContDiffOn ℝ (n + 1) g S := by
    refine hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn (fun t ht => ht)
  have hder : ∀ j ≤ n + 1, ∀ t ∈ S, iteratedDeriv j g t = purePartial d j f i (x + t • e) := fun j hj t ht =>
    iteratedDeriv_line hΩ hf x e j hj t ht
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hu1 : Set.uIcc 0 δ ⊆ Set.Icc (-δ) δ := by
    rw [Set.uIcc_of_le hδ.le]; exact fun t ht => ⟨by linarith [ht.1], ht.2⟩
  have hu2 : Set.uIcc 0 (-δ) ⊆ Set.Icc (-δ) δ := by
    rw [Set.uIcc_of_ge (by linarith)]; exact fun t ht => ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨ξ₁, hξ₁, h1⟩ := taylor_one hS hgS hδ0 (hu1.trans hIcc)
  obtain ⟨ξ₂, hξ₂, h2⟩ := taylor_one hS hgS (neg_ne_zero.2 hδ0) (hu2.trans hIcc)
  have hξ₁' : ξ₁ ∈ Set.Icc (-δ) δ := by
    rw [Set.uIoo_of_le hδ.le] at hξ₁
    exact ⟨by linarith [hξ₁.1], hξ₁.2.le⟩
  have hξ₂' : ξ₂ ∈ Set.Icc (-δ) δ := by
    rw [Set.uIoo_of_ge (by linarith)] at hξ₂
    exact ⟨hξ₂.1.le, by linarith [hξ₂.2]⟩
  refine ⟨ξ₁, hξ₁', ξ₂, hξ₂', ?_⟩
  have h00 : (0 : ℝ) ∈ S := by
    show x + (0 : ℝ) • e ∈ Ω
    simpa using hseg 0 ⟨by linarith, hδ.le⟩
  have hd0 : ∀ j ≤ n + 1, iteratedDeriv j g 0 = purePartial d j f i x := fun j hj => by
    rw [hder j hj 0 h00]; simp
  have e1 : f (x + δ • e) = g δ := rfl
  have e2 : f (x - δ • e) = g (-δ) := by simp [hg, sub_eq_add_neg]
  have hs : ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * δ ^ j) * iteratedDeriv j g 0 +
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * (-δ) ^ j) * iteratedDeriv j g 0 =
      ∑ j ∈ Finset.range (n + 1), ((j.factorial : ℝ)⁻¹ * (δ ^ j + (-δ) ^ j)) * purePartial d j f i x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd0 j (by have := Finset.mem_range.1 hj; omega)]
    ring
  have hr1 : iteratedDeriv (n + 1) g ξ₁ = purePartial d (n + 1) f i (x + ξ₁ • e) := hder _ le_rfl ξ₁ (hIcc hξ₁')
  have hr2 : iteratedDeriv (n + 1) g ξ₂ = purePartial d (n + 1) f i (x + ξ₂ • e) := hder _ le_rfl ξ₂ (hIcc hξ₂')
  rw [e1, e2, h1, h2, hr1, hr2, ← hs]
  ring

theorem purePartial_zero (f : EucSpace d → ℝ) (i : Fin d) (x : EucSpace d) : purePartial d 0 f i x = f x := by
  simp [purePartial, iteratedFDeriv_zero_apply]

/-- `eq:even-taylor` for `k = 2` (book line 1155: the sum is empty). -/
theorem even_taylor_two {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (x : EucSpace d) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) (hseg : ∀ t ∈ Set.Icc (-δ) δ, x + t • eucBasis d i ∈ Ω) :
    ∃ ξ₁ ∈ Set.Icc (-δ) δ, ∃ ξ₂ ∈ Set.Icc (-δ) δ,
      f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x =
        δ ^ 2 / 2 * (purePartial d 2 f i (x + ξ₁ • eucBasis d i) + purePartial d 2 f i (x + ξ₂ • eucBasis d i)) := by
  obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor hΩ (n := 1) hf x i hδ hseg
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, purePartial_zero]
  norm_num [Nat.factorial]
  ring

/-- `eq:even-taylor` for `k = 4` (book line 1160: the sum is `δ² ∂_i² f(x)`). -/
theorem even_taylor_four {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 4 f Ω)
    (x : EucSpace d) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) (hseg : ∀ t ∈ Set.Icc (-δ) δ, x + t • eucBasis d i ∈ Ω) :
    ∃ ξ₁ ∈ Set.Icc (-δ) δ, ∃ ξ₂ ∈ Set.Icc (-δ) δ,
      f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x - δ ^ 2 * purePartial d 2 f i x =
        δ ^ 4 / 24 * (purePartial d 4 f i (x + ξ₁ • eucBasis d i) + purePartial d 4 f i (x + ξ₂ • eucBasis d i)) := by
  obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor hΩ (n := 3) hf x i hδ hseg
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, purePartial_zero]
  norm_num [Nat.factorial]
  ring

/-- `eq:even-taylor` for `k = 6` (book line 1164: the sum is `δ² ∂_i² f(x) + (δ⁴/12) ∂_i⁴ f(x)`). -/
theorem even_taylor_six {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 6 f Ω)
    (x : EucSpace d) (i : Fin d) {δ : ℝ} (hδ : 0 < δ) (hseg : ∀ t ∈ Set.Icc (-δ) δ, x + t • eucBasis d i ∈ Ω) :
    ∃ ξ₁ ∈ Set.Icc (-δ) δ, ∃ ξ₂ ∈ Set.Icc (-δ) δ,
      f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x - δ ^ 2 * purePartial d 2 f i x
          - δ ^ 4 / 12 * purePartial d 4 f i x =
        δ ^ 6 / 720 * (purePartial d 6 f i (x + ξ₁ • eucBasis d i) + purePartial d 6 f i (x + ξ₂ • eucBasis d i)) := by
  obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor hΩ (n := 5) hf x i hδ hseg
  refine ⟨ξ₁, h1, ξ₂, h2, ?_⟩
  rw [h]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, purePartial_zero]
  norm_num [Nat.factorial]
  ring

/-! ### Dividing by `δ²` and summing over `i` (book lines 1152-1185) -/

theorem euclLaplacian_eq (f : EucSpace d → ℝ) (x : EucSpace d) :
    euclLaplacian d f x = ∑ i, purePartial d 2 f i x := by
  unfold euclLaplacian purePartial
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  funext j
  fin_cases j <;> rfl

/-- `Δ_δ^∙ f(x) - Δ f(x) = ∑_i (δ^{-2} (f(x + δ 𝐞_i) - 2 f(x) + f(x - δ 𝐞_i)) - ∂_i² f(x))`. -/
theorem discreteLap_sub_eucl (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) :
    discreteLapDelta d δ f x - euclLaplacian d f x =
      ∑ i, ((δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x) := by
  unfold discreteLapDelta
  rw [euclLaplacian_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem abs_purePartial_le {f : EucSpace d → ℝ} (k : ℕ) (i : Fin d) {y : EucSpace d} {M : ℝ}
    (h : ‖iteratedFDeriv ℝ k f y‖ ≤ M) : |purePartial d k f i y| ≤ M := by
  unfold purePartial
  refine (Real.norm_eq_abs _ ▸ (iteratedFDeriv ℝ k f y).le_opNorm _).trans ?_
  simp only [Continuum.GaussHeat.norm_eucBasis', Finset.prod_const_one, mul_one]
  exact h

theorem abs_purePartial_le_iSup {Ω : Set (EucSpace d)} {f : EucSpace d → ℝ} (k : ℕ) (i : Fin d) {M : ℝ}
    (hM : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ k f y‖ ≤ M) {y : EucSpace d} (hy : y ∈ Ω) :
    |purePartial d k f i y| ≤ ⨆ z : Ω, |purePartial d k f i z| :=
  le_ciSup (f := fun z : Ω => |purePartial d k f i z|) ⟨M, by
    rintro _ ⟨z, rfl⟩
    exact abs_purePartial_le k i (hM z z.2)⟩ ⟨y, hy⟩

theorem abs_purePartial_sub_le {f : EucSpace d → ℝ} (k : ℕ) (i : Fin d) (y z : EucSpace d) :
    |purePartial d k f i y - purePartial d k f i z| ≤ ‖iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z‖ := by
  have : purePartial d k f i y - purePartial d k f i z =
      (iteratedFDeriv ℝ k f y - iteratedFDeriv ℝ k f z) (fun _ => eucBasis d i) := by
    simp [purePartial]
  rw [this]
  refine (Real.norm_eq_abs _ ▸ ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simp [Continuum.GaussHeat.norm_eucBasis']

/-- `l.taylor234` (a) (`chapter-discrete-potential-theory.tex` lines 1165-1175 at `65beea4`), the printed limit in its
`ε`-`δ` form: for every `ε > 0` there is `δ₀ > 0` with `|Δ_δ^∙ f(x) - Δ f(x)| ≤ ε` for all `0 < δ < δ₀` and all
`x ∈ Ω_δ^+`. The printed bound `|Δ_δ^∙ f(x) - Δ f(x)| ≤ d ω(δ)` is used in unfolded form, and `ω` is not defined here:
by `eq:even-taylor` with `k = 2` (`even_taylor_two`), the `i`th term of `Δ_δ^∙ f(x) - Δ f(x)` is the average of
`∂_i²f(ξ_±) - ∂_i²f(x)` with `|ξ_± - x| ≤ δ`. Uniform continuity of the second derivatives makes each such difference
at most `ε/d` once `δ < δ₀`, which is the statement `ω(δ) ≤ ε/d`, and the sum over the `d` directions is at most `ε`. -/
theorem part_a {Ω : Set (EucSpace d)} (hd : 1 ≤ d) (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 2 f Ω)
    (huc : UniformContinuousOn (fun x => iteratedFDeriv ℝ 2 f x) Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ → ∀ x ∈ interiorLatticePoints d δ Ω,
      |discreteLapDelta d δ f x - euclLaplacian d f x| ≤ ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuousOn_iff.1 huc (ε / d) (by positivity)
  refine ⟨δ', hδ', fun δ hδ hδδ' x hx => ?_⟩
  rw [discreteLap_sub_eucl]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i : Fin d, |(δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) -
      purePartial d 2 f i x| ≤ ε / d := by
    intro i
    obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor_two hΩ hf x i hδ (hx.2.2 i)
    have hk : (δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x =
        ((purePartial d 2 f i (x + ξ₁ • eucBasis d i) - purePartial d 2 f i x) +
          (purePartial d 2 f i (x + ξ₂ • eucBasis d i) - purePartial d 2 f i x)) / 2 := by
      rw [h]; field_simp; ring
    have hclose : ∀ ξ ∈ Set.Icc (-δ) δ, |purePartial d 2 f i (x + ξ • eucBasis d i) - purePartial d 2 f i x| ≤ ε / d := by
      intro ξ hξ
      have hdist : dist (x + ξ • eucBasis d i) x < δ' := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Continuum.GaussHeat.norm_eucBasis', mul_one, Real.norm_eq_abs]
        exact lt_of_le_of_lt (abs_le.2 ⟨hξ.1, hξ.2⟩) hδδ'
      have := hu _ (hx.2.2 i ξ hξ) x hx.1 hdist
      rw [dist_eq_norm] at this
      exact (abs_purePartial_sub_le 2 i _ _).trans this.le
    rw [hk, abs_div, abs_two]
    have := (abs_add_le _ _).trans (add_le_add (hclose ξ₁ h1) (hclose ξ₂ h2))
    linarith
  calc ∑ i, |(δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x|
      ≤ ∑ _i : Fin d, ε / d := Finset.sum_le_sum fun i _ => hterm i
    _ = ε := by simp; field_simp

/-- `l.taylor234` (b) (book lines 1166-1169). -/
theorem part_b {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 4 f Ω)
    {M : ℝ} (hM : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 4 f x‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) {x : EucSpace d}
    (hx : x ∈ interiorLatticePoints d δ Ω) :
    |discreteLapDelta d δ f x - euclLaplacian d f x| ≤ δ ^ 2 / 12 * ∑ i, ⨆ y : Ω, |purePartial d 4 f i y| := by
  rw [discreteLap_sub_eucl, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor_four hΩ hf x i hδ (hx.2.2 i)
  have hk : (δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x =
      δ ^ 2 / 24 * (purePartial d 4 f i (x + ξ₁ • eucBasis d i) + purePartial d 4 f i (x + ξ₂ • eucBasis d i)) := by
    have : f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x = δ ^ 2 * purePartial d 2 f i x +
        δ ^ 4 / 24 * (purePartial d 4 f i (x + ξ₁ • eucBasis d i) + purePartial d 4 f i (x + ξ₂ • eucBasis d i)) := by
      linarith [h]
    rw [this]; field_simp; ring
  have hQ1 := abs_purePartial_le_iSup 4 i hM (hx.2.2 i ξ₁ h1)
  have hQ2 := abs_purePartial_le_iSup 4 i hM (hx.2.2 i ξ₂ h2)
  rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 2 / 24)]
  have := (abs_add_le _ _).trans (add_le_add hQ1 hQ2)
  nlinarith [sq_nonneg δ]

/-- `l.taylor234` (c) (book lines 1171-1175). -/
theorem part_c {Ω : Set (EucSpace d)} (hΩ : IsOpen Ω) {f : EucSpace d → ℝ} (hf : ContDiffOn ℝ 6 f Ω)
    {M : ℝ} (hM : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 6 f x‖ ≤ M) {δ : ℝ} (hδ : 0 < δ) {x : EucSpace d}
    (hx : x ∈ interiorLatticePoints d δ Ω) :
    |discreteLapDelta d δ f x - euclLaplacian d f x - δ ^ 2 / 12 * ∑ i, purePartial d 4 f i x| ≤
      2 * δ ^ 4 / (Nat.factorial 6 : ℝ) * ∑ i, ⨆ y : Ω, |purePartial d 6 f i y| := by
  have e : discreteLapDelta d δ f x - euclLaplacian d f x - δ ^ 2 / 12 * ∑ i, purePartial d 4 f i x =
      ∑ i, ((δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x -
        δ ^ 2 / 12 * purePartial d 4 f i x) := by
    rw [discreteLap_sub_eucl, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [e, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨ξ₁, h1, ξ₂, h2, h⟩ := even_taylor_six hΩ hf x i hδ (hx.2.2 i)
  have hk : (δ ^ 2)⁻¹ * (f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x) - purePartial d 2 f i x -
      δ ^ 2 / 12 * purePartial d 4 f i x =
      δ ^ 4 / 720 * (purePartial d 6 f i (x + ξ₁ • eucBasis d i) + purePartial d 6 f i (x + ξ₂ • eucBasis d i)) := by
    have : f (x + δ • eucBasis d i) + f (x - δ • eucBasis d i) - 2 * f x = δ ^ 2 * purePartial d 2 f i x +
        δ ^ 4 / 12 * purePartial d 4 f i x +
        δ ^ 6 / 720 * (purePartial d 6 f i (x + ξ₁ • eucBasis d i) + purePartial d 6 f i (x + ξ₂ • eucBasis d i)) := by
      linarith [h]
    rw [this]; field_simp; ring
  have hQ1 := abs_purePartial_le_iSup 6 i hM (hx.2.2 i ξ₁ h1)
  have hQ2 := abs_purePartial_le_iSup 6 i hM (hx.2.2 i ξ₂ h2)
  rw [hk, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < δ ^ 4 / 720)]
  have := (abs_add_le _ _).trans (add_le_add hQ1 hQ2)
  have h720 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
  rw [h720]
  nlinarith [pow_nonneg hδ.le 4]

end Even

end LaplacianGrowth.Taylor
