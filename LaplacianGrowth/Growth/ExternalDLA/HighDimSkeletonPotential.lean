import LaplacianGrowth.Growth.ExternalDLA.HighDimSkeletonPotentialLaw

/-!
# The skeleton potential in dimension `d ≥ 4` (`p.hd-skeleton-potential`)

`chapter-external-dla.tex`, book pin `65beea4`: statement lines 946-957, proof lines 963-1019. The main theorem is
`ExternalDLA.hd_skeleton_potential`, whose statement is the body of the frozen `Book.Statement.p_hd_skeleton_potential`
(the hypothesis `hpot` of `hd_kesten`). The proof follows the book:

* the increments `ξ_m` of `Ψ` (lines 964-973): `skeletonIncrement`, `skeletonPotential_succ`, `skeletonIncrement_nonneg`,
  `skeletonIncrement_le`; the conditional mean is computed inside `condExp_skeletonY_succ_le`;
* the count `N_m` of a path (lines 979-983): `orderedCount`;
* the two displays and `uv ≤ u + v - 1` (lines 983-998): `sum_countFactor_mul_exp_le_one`;
* the supermartingale `Y_m` (lines 998-1002): `skeletonY`, `condExp_skeletonY_succ_le`;
* `E[Y_{T_{2r}} | 𝓕_{T_r}] ≤ 1` (lines 1002-1005): `condExp_skeletonY_stopped_le`;
* Markov's inequality (lines 1007-1015): `condProb_orderedCount_eq_and_lt_le`;
* the sum over the paths of `l.hd-ancestral` (lines 1015-1017): `condProb_skeletonPotential_lt_le`;
* the small values of `r` (lines 975-977) and the Borel-Cantelli lemma (lines 1017-1018): in `hd_skeleton_potential`.

FILL (steps the book leaves out): the facts on conditional expectations (`condExp_le_const_of_setIntegral_le`,
`setIntegral_stoppedValue_le`, `condExp_comp_Z_succ`, `condProb_le_one`), and measurability
(`measurable_growthSigma_of_agree` and the lemmas `*_eq_of_agree`, `measurable_comp_nat`).
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory ENNReal
universe u

namespace LaplacianGrowth.ExternalDLA
variable {d : ℕ}

namespace HighDimSkeletonPotential
open HighDimAncestral

section Growth
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-! ### The two displays and the supermartingale `Y_m` (lines 983-1002) -/

/-- Line 989: `e^{-t} ≤ 1 - (1 - e^{-1}) t` for `0 ≤ t ≤ 1` (FILL: the exponential is convex). -/
theorem exp_neg_le_of_le_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    Real.exp (-t) ≤ 1 - (1 - Real.exp (-1)) * t := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ)) (sub_nonneg.2 h1) h0
    (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at h
  linarith

/-- Lines 983-1001, for one outcome: the conditional law of the new site is a probability vector `p` on a finite set
of sites with `p ≤ a = 1/cap(𝒳̄_m)` (`eq:hd-one-step`), `u_w = e^{λ(N_{m+1} - N_m)}` equals `1` except at one site, and
the increment `ξ` has `0 ≤ θ ξ ≤ 1` and mean `ρ = (r + 1)/cap(𝒳̄_m)` with `(1 - e^{-1}) θ ρ = (e^λ - 1) a`. Then
`∑ u e^{-θξ} p ≤ 1`: the first display (lines 983-987) is `∑ u p ≤ 1 + (e^λ - 1) a`, the second (lines 989-995) is
`∑ e^{-θξ} p ≤ 1 - (e^λ - 1) a`, and `uv ≤ u + v - 1` for `u ≥ 1`, `0 < v ≤ 1` (lines 997-998). -/
theorem sum_countFactor_mul_exp_le_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (p u ξ : ι → ℝ)
    {a lam θ ρ : ℝ} (hp0 : ∀ w, 0 ≤ p w) (hp1 : ∑ w ∈ s, p w = 1) (hpa : ∀ w, p w ≤ a) (hlam : 0 ≤ lam)
    (hu1 : ∀ w, 1 ≤ u w) (hue : ∀ w, u w ≤ Real.exp lam) (w₀ : ι) (hu : ∀ w, w ≠ w₀ → u w = 1)
    (hξ0 : ∀ w, 0 ≤ θ * ξ w) (hξ1 : ∀ w, θ * ξ w ≤ 1) (hρ : ∑ w ∈ s, ξ w * p w = ρ)
    (hθ : (1 - Real.exp (-1)) * (θ * ρ) = (Real.exp lam - 1) * a) :
    ∑ w ∈ s, u w * Real.exp (-(θ * ξ w)) * p w ≤ 1 := by
  have ha : 0 ≤ a := (hp0 w₀).trans (hpa w₀)
  have he : 0 ≤ Real.exp lam - 1 := by linarith [Real.one_le_exp hlam]
  have h1 : ∀ w ∈ s, u w * Real.exp (-(θ * ξ w)) * p w ≤
      (if w = w₀ then (Real.exp lam - 1) * a else 0) + (p w - (1 - Real.exp (-1)) * θ * (ξ w * p w)) := by
    intro w _
    have hv := exp_neg_le_of_le_one (hξ0 w) (hξ1 w)
    have hv1 : Real.exp (-(θ * ξ w)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hξ0 w])
    -- `uv ≤ u + v - 1`, since `(u - 1)(v - 1) ≤ 0` (lines 997-998)
    have huv : u w * Real.exp (-(θ * ξ w)) ≤ u w + Real.exp (-(θ * ξ w)) - 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 (hu1 w)) (sub_nonneg.2 hv1)]
    have hup : (u w - 1) * p w ≤ if w = w₀ then (Real.exp lam - 1) * a else 0 := by
      split_ifs with hw
      · exact mul_le_mul (by linarith [hue w]) (hpa w) (hp0 w) he
      · rw [hu w hw, sub_self, zero_mul]
    have hvp := mul_le_mul_of_nonneg_right hv (hp0 w)
    have huvp := mul_le_mul_of_nonneg_right huv (hp0 w)
    have e1 : (u w + Real.exp (-(θ * ξ w)) - 1) * p w = (u w - 1) * p w + Real.exp (-(θ * ξ w)) * p w := by ring
    have e2 : (1 - (1 - Real.exp (-1)) * (θ * ξ w)) * p w = p w - (1 - Real.exp (-1)) * θ * (ξ w * p w) := by ring
    linarith
  calc ∑ w ∈ s, u w * Real.exp (-(θ * ξ w)) * p w
      ≤ ∑ w ∈ s, ((if w = w₀ then (Real.exp lam - 1) * a else 0) +
          (p w - (1 - Real.exp (-1)) * θ * (ξ w * p w))) := Finset.sum_le_sum h1
    _ = (if w₀ ∈ s then (Real.exp lam - 1) * a else 0) + (1 - (1 - Real.exp (-1)) * θ * ρ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp1, hρ, Finset.sum_ite_eq']
    _ ≤ 1 := by
        have h2 : (if w₀ ∈ s then (Real.exp lam - 1) * a else 0) ≤ (Real.exp lam - 1) * a := by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg he ha
        have e3 : (1 - Real.exp (-1)) * θ * ρ = (1 - Real.exp (-1)) * (θ * ρ) := by ring
        linarith

section Bounds

variable {r : ℕ} {v : Fin (r + 1) → Fin d → ℤ} {lam θ : ℝ} {A : ℕ → Finset (Fin d → ℤ)} {z : ℕ → Fin d → ℤ}

/-- `Y_m > 0`. -/
theorem skeletonY_pos (m : ℕ) : 0 < skeletonY r v lam θ A z m := Real.exp_pos _

/-- Line 1002, `Y_m ≤ e^{λ r}`: `N_m ≤ r` and `Ψ_m ≥ 0`. -/
theorem skeletonY_le (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (m : ℕ) :
    skeletonY r v lam θ A z m ≤ Real.exp (lam * r) := by
  unfold skeletonY
  refine Real.exp_le_exp.2 ?_
  have h1 : (orderedCount r v (maxNormTime A r) z m : ℝ) ≤ r := by exact_mod_cast orderedCount_le m
  have h2 := mul_nonneg hθ (skeletonPotential_nonneg hG A r m)
  have h3 := mul_le_mul_of_nonneg_left h1 hlam
  linarith

/-- `e^{λ(N_{m+1} - N_m)} ≥ 1` (line 997, `u ≥ 1`). -/
theorem one_le_countFactor (hlam : 0 ≤ lam) (m : ℕ) (w : Fin d → ℤ) : 1 ≤ countFactor r v lam A z m w := by
  unfold countFactor
  split_ifs
  · exact Real.one_le_exp hlam
  · exact le_rfl

/-- `e^{λ(N_{m+1} - N_m)} ≤ e^λ`. -/
theorem countFactor_le (hlam : 0 ≤ lam) (m : ℕ) (w : Fin d → ℤ) :
    countFactor r v lam A z m w ≤ Real.exp lam := by
  unfold countFactor
  split_ifs
  · exact le_rfl
  · exact Real.one_le_exp hlam

end Bounds

/-- Lines 964-965, 985 and 1001: `Y_{m+1} = Y_m e^{λ(N_{m+1} - N_m)} e^{-θ ξ_m}`. -/
theorem skeletonY_succ (h : IsGrowthProcess μ X Z) (ω : Ω) (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ) (lam θ : ℝ)
    (m : ℕ) :
    skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) (m + 1) =
      skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
        (countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m (Z (m + 1) ω) *
          Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m (Z (m + 1) ω)))) := by
  have e1 := exp_orderedCount_succ (r := r) (v := v) (z := fun n => Z n ω) lam (fun n => X n ω) m
  have e2 := skeletonPotential_succ h ω r m
  unfold skeletonY
  rw [Real.exp_sub, Real.exp_sub, e1, e2, mul_add, Real.exp_add, Real.exp_neg]
  field_simp

/-- Line 970: for `m ≥ T_r`, `E[ξ_m | 𝓕_m] = (r + 1)/cap(𝒳̄_m)`. Pathwise form: if the conditional expectations `E x` of
`𝒢(x - Z_{m+1})` are the sums against the conditional law `P` of `Z_{m+1}`, and `2d E x_i = κ` at the sites `x_0, …, x_r`
of the skeleton (the equality of `eq:hd-one-step`), then `∑_w ξ_m(w) P(w) = (r + 1) κ`. -/
theorem sum_skeletonIncrement_mul_eq {r m : ℕ} (A : ℕ → Finset (Fin d → ℤ)) (hT : maxNormTime A r ≤ m)
    {S : Finset (Fin d → ℤ)} {P : (Fin d → ℤ) → ℝ} (E : (Fin d → ℤ) → ℝ) {κ : ℝ}
    (hS : ∀ x, E x = ∑ w ∈ S, zdGreen d (x - w) * P w)
    (hstep : ∀ i ∈ Finset.range (r + 1), κ = 2 * d * E (zdSkeleton (A (maxNormTime A r).toNat : Set (Fin d → ℤ)) r i)) :
    ∑ w ∈ S, skeletonIncrement r A m w * P w = (r + 1) * κ := by
  calc ∑ w ∈ S, skeletonIncrement r A m w * P w
      = ∑ w ∈ S, ∑ i ∈ Finset.range (r + 1), 2 * d *
          (zdGreen d (zdSkeleton (A (maxNormTime A r).toNat : Set (Fin d → ℤ)) r i - w) * P w) := by
        refine Finset.sum_congr rfl fun w _ => ?_
        unfold skeletonIncrement
        rw [if_pos hT, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Finset.range (r + 1), 2 * d * ∑ w ∈ S,
          zdGreen d (zdSkeleton (A (maxNormTime A r).toNat : Set (Fin d → ℤ)) r i - w) * P w := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (r + 1), κ :=
        Finset.sum_congr rfl fun i hi => by rw [← hS, ← hstep _ hi]
    _ = (r + 1) * κ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

/-- Lines 998-1001: `Y_m = exp(λ N_m - θ Ψ_m)` satisfies the supermartingale inequality `E[Y_{m+1} | 𝓕_m] ≤ Y_m`
almost surely (adaptedness and integrability are not part of this statement). By
`condExp_comp_Z_succ`, `E[Y_{m+1} | 𝓕_m] = Y_m ∑_w u_w e^{-θ ξ_m(w)} P{Z_{m+1} = w | 𝓕_m}`, and the sum is at most `1`
by `sum_countFactor_mul_exp_le_one`: the conditional law of `Z_{m+1}` is at most `1/cap(𝒳̄_m)` at each site and
`E[ξ_m | 𝓕_m] = (r + 1)/cap(𝒳̄_m)` for `m ≥ T_r` (line 970, `sum_skeletonIncrement_mul_eq`), both by `eq:hd-one-step` (`hd_one_step`, the equality at the
sites `x_0, …, x_r` of `𝒳_{T_r} ⊂ 𝒳_m`), and `0 ≤ θ ξ_m ≤ θ C_1 ≤ 1` (lines 968, 975-976). For `m < T_r` both factors
equal `1` (the convention of lines 999-1000). The hypothesis `hθ` is the choice of `θ` (line 975). -/
theorem condExp_skeletonY_succ_le (hd : 4 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z)
    (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁)
    {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → Fin d → ℤ) {lam θ : ℝ} (hlam : 0 ≤ lam) (hθ0 : 0 ≤ θ)
    (hθC : θ * C₁ ≤ 1) (hθ : (1 - Real.exp (-1)) * (θ * (r + 1)) = Real.exp lam - 1) (m : ℕ) :
    μ[fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) (m + 1) | growthSigma X m] ≤ᵐ[μ]
      fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m := by
  haveI := h.isProbabilityMeasure
  have hg := h.toIsGrowthProcess
  have hfun : (fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) (m + 1)) = fun ω =>
      (fun ω w => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
        (countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
          Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w)))) ω (Z (m + 1) ω) :=
    funext fun ω => skeletonY_succ hg ω r v lam θ m
  have hFm : ∀ w, Measurable[growthSigma X m] fun ω =>
      skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
        (countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
          Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w))) := fun w =>
    measurable_growthSigma_of_agree X fun ω ω' hag => by
      rw [skeletonY_eq_of_agree hg hag r v lam θ, countFactor_eq_of_agree hg hag r v lam w,
        skeletonIncrement_eq_of_agree hag r w]
  have hFB : ∀ w, ∃ B : ℝ, ∀ ω, |skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
      (countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
        Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w)))| ≤ B := fun w =>
    ⟨Real.exp (lam * r) * (Real.exp lam * 1), fun ω => by
      have hcf := one_le_countFactor (r := r) (v := v) (A := fun n => X n ω) (z := fun n => Z n ω) hlam m w
      rw [abs_of_nonneg (mul_nonneg (skeletonY_pos m).le (mul_nonneg (by linarith) (Real.exp_pos _).le))]
      exact mul_le_mul (skeletonY_le hG hlam hθ0 m)
        (mul_le_mul (countFactor_le hlam m w)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hθ0 (skeletonIncrement_nonneg hG r _ m w))))
          (Real.exp_pos _).le (Real.exp_pos _).le)
        (mul_nonneg (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le⟩
  have hone : ∀ᵐ ω ∂μ, ∑ w ∈ zdCube d 0 (m + 1), (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω = 1 := by
    have h1 := condExp_comp_Z_succ hg m (F := fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
      (fun _ => ⟨1, fun _ => by simp⟩)
    rw [condExp_const (growthSigma_le hg.measurable_X m)] at h1
    filter_upwards [h1] with ω hω
    simpa using hω.symm
  have hS : ∀ᵐ ω ∂μ, ∀ x : Fin d → ℤ, (μ[fun ω' => zdGreen d (x - Z (m + 1) ω') | growthSigma X m]) ω =
      ∑ w ∈ zdCube d 0 (m + 1), zdGreen d (x - w) * (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω :=
    ae_all_iff.2 fun x => condExp_comp_Z_succ hg m (F := fun _ w => zdGreen d (x - w))
      (fun _ => measurable_const) (fun w => ⟨|zdGreen d (x - w)|, fun _ => le_rfl⟩)
  rw [hfun]
  filter_upwards [condExp_comp_Z_succ hg m hFm hFB, hd_one_step hd_harmonic (by omega) h m,
    condProb_eq_esc_div_cap hd_harmonic (by omega) h m, hone, hS] with ω hω hstep hP hone' hS'
  rw [hω]
  have hkey : ∑ w ∈ zdCube d 0 (m + 1), countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
      Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w)) *
        (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω ≤ 1 := by
    by_cases hT : maxNormTime (fun n => X n ω) r ≤ m
    · have hTm : (maxNormTime (fun n => X n ω) r).toNat ≤ m := by
        have h1 := hT
        rw [← ENat.coe_toNat (maxNormTime_ne_top hg ω r)] at h1
        exact_mod_cast h1
      have hx : ∀ i ∈ Finset.range (r + 1),
          zdSkeleton (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin d → ℤ)) r i ∈ X m ω := fun i hi =>
        hg.monotone_X ω hTm (Finset.mem_coe.1
          ((isZdSkeleton_zdSkeleton hg ω hr).1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))))
      refine sum_countFactor_mul_exp_le_one (zdCube d 0 (m + 1)) _ _
        (fun w => skeletonIncrement r (fun n => X n ω) m w)
        (a := 1 / zdCap d ((X m ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X m ω : Set (Fin d → ℤ))))
        (ρ := (r + 1) * (1 / zdCap d ((X m ω : Set (Fin d → ℤ)) ∪
          (zd d).outerBoundary (X m ω : Set (Fin d → ℤ)))))
        (fun w => ?_) hone' (fun w => hstep.1 w) hlam (fun w => one_le_countFactor hlam m w)
        (fun w => countFactor_le hlam m w)
        (v (Fin.ofNat (r + 1) (orderedCount r v (maxNormTime (fun n => X n ω) r) (fun n => Z n ω) m + 1)))
        (fun w hw => ?_) (fun w => mul_nonneg hθ0 (skeletonIncrement_nonneg hG r _ m w))
        (fun w => (mul_le_mul_of_nonneg_left (skeletonIncrement_le hC₁ hsum hg ω hr m w) hθ0).trans hθC) ?_ ?_
      · rw [hP w]
        exact div_nonneg (zdEsc_nonneg _ _) (zdCap_nonneg _)
      · unfold countFactor
        rw [if_neg fun hc => hw hc.2.2]
      · -- `E[ξ_m | 𝓕_m] = (r + 1)/cap(𝒳̄_m)` (line 970), by the equality of `eq:hd-one-step` at `x_0, …, x_r`
        exact sum_skeletonIncrement_mul_eq (fun n => X n ω) hT
          (fun x => (μ[fun ω' => zdGreen d (x - Z (m + 1) ω') | growthSigma X m]) ω) hS'
          fun i hi => hstep.2 _ (hx i hi)
      · rw [← hθ]
        ring
    · have hterm : ∀ w ∈ zdCube d 0 (m + 1), countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
          Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w)) *
            (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω = (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω := by
        intro w _
        unfold countFactor skeletonIncrement
        rw [if_neg fun hc => hT hc.1, if_neg hT, mul_zero, neg_zero, Real.exp_zero, one_mul, one_mul]
      rw [Finset.sum_congr rfl hterm, hone']
  calc ∑ w ∈ zdCube d 0 (m + 1), skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
        (countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
          Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w))) *
            (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω
      = skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m *
          ∑ w ∈ zdCube d 0 (m + 1), countFactor r v lam (fun n => X n ω) (fun n => Z n ω) m w *
            Real.exp (-(θ * skeletonIncrement r (fun n => X n ω) m w)) *
              (μ⟦Z (m + 1) ⁻¹' {w} | growthSigma X m⟧) ω := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m * 1 :=
        mul_le_mul_of_nonneg_left hkey (skeletonY_pos m).le
    _ = skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m := mul_one _

end Growth

/-! ### `E[Y_{T_{2r}} | 𝓕_{T_r}] ≤ 1` (lines 1002-1005) -/

section Stopped

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- FILL: `T_s`, read as a natural number, is a random variable. -/
theorem measurable_maxNormTime_toNat (h : IsGrowthProcess μ X Z) (s : ℕ) :
    Measurable fun ω => (maxNormTime (fun n => X n ω) s).toNat :=
  (measurable_of_countable ENat.toNat).comp
    ((Digraph.measurable_hitTime {A : Finset (Fin d → ℤ) | ∃ x ∈ A, Digraph.supNormZ x = s}).comp
      (measurable_pi_lambda _ h.measurable_X))

/-- FILL: for random variables `F_0, F_1, …` and a random time `T`, `F_T` is a random variable. -/
theorem measurable_comp_nat {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {F : ℕ → Ω → β}
    (hF : ∀ m, Measurable (F m)) {T : Ω → ℕ} (hT : Measurable T) : Measurable fun ω => F (T ω) ω :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => F p.2 p.1) fun m => hF m).comp
    (measurable_id.prodMk hT)

/-- FILL: `Y_m` is a random variable. -/
theorem measurable_skeletonY (h : IsGrowthProcess μ X Z) (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ) (lam θ : ℝ)
    (m : ℕ) : Measurable fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m :=
  (measurable_growthSigma_of_agree X fun _ _ hag => skeletonY_eq_of_agree h hag r v lam θ).mono
    (growthSigma_le h.measurable_X m) le_rfl

/-- FILL: `Y_{T_s}` is a random variable. -/
theorem measurable_skeletonY_stopped (h : IsGrowthProcess μ X Z) (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ)
    (lam θ : ℝ) (s : ℕ) :
    Measurable fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω)
      (maxNormTime (fun n => X n ω) s).toNat :=
  measurable_comp_nat (F := fun m ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m)
    (fun m => measurable_skeletonY h r v lam θ m) (measurable_maxNormTime_toNat h s)

/-- FILL: `N_{T_s}` is a random variable. -/
theorem measurable_orderedCount_stopped (h : IsGrowthProcess μ X Z) (r : ℕ) (v : Fin (r + 1) → Fin d → ℤ)
    (s : ℕ) :
    Measurable fun ω => orderedCount r v (maxNormTime (fun n => X n ω) r) (fun n => Z n ω)
      (maxNormTime (fun n => X n ω) s).toNat :=
  measurable_comp_nat (F := fun m ω => orderedCount r v (maxNormTime (fun n => X n ω) r) (fun n => Z n ω) m)
    (fun m => (measurable_growthSigma_of_agree X fun _ _ hag => orderedCount_eq_of_agree h hag r v le_rfl).mono
      (growthSigma_le h.measurable_X m) le_rfl) (measurable_maxNormTime_toNat h s)

/-- FILL: `Y_m` is integrable, being a bounded random variable (`0 < Y_m ≤ e^{λ r}`, line 1002). -/
theorem integrable_of_skeletonY_bound [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) {B : ℝ}
    (h0 : ∀ ω, 0 ≤ f ω) (hB : ∀ ω, f ω ≤ B) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (h0 ω)]; exact hB ω)

/-- Lines 1002-1005: "Since `Y_m ≤ e^{λ r}` and `T_{2r}` is bounded, we may sum the increments `Y_{m+1} - Y_m` over
`T_r ≤ m < T_{2r}`, each of which has conditional mean at most zero given `𝓕_m`, to get
`E[Y_{T_{2r}} | 𝓕_{T_r}] ≤ 1`." The sum is `setIntegral_stoppedValue_le`, with the supermartingale property
`condExp_skeletonY_succ_le`, `Y_m = 1` for `m ≤ T_r` (lines 1001-1002) and `T_{2r} ≤ (4r - 1)^d`
(`HighDimAncestral.maxNormTime_le_cube`, lines 876-878). -/
theorem condExp_skeletonY_stopped_le (hd : 4 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z)
    (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁)
    {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → Fin d → ℤ) {lam θ : ℝ} (hlam : 0 ≤ lam) (hθ0 : 0 ≤ θ)
    (hθC : θ * C₁ ≤ 1) (hθ : (1 - Real.exp (-1)) * (θ * (r + 1)) = Real.exp lam - 1) :
    μ[fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) (maxNormTime (fun n => X n ω) (2 * r)).toNat |
        (h.isStoppingTime_maxNormTime r).measurableSpace] ≤ᵐ[μ] fun _ => 1 := by
  haveI := h.isProbabilityMeasure
  have hg := h.toIsGrowthProcess
  have hYi : ∀ m, Integrable (fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m) μ := fun m =>
    integrable_of_skeletonY_bound (measurable_skeletonY hg r v lam θ m) (fun _ => (skeletonY_pos m).le)
      fun _ => skeletonY_le hG hlam hθ0 m
  have hint : Integrable (fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω)
      (maxNormTime (fun n => X n ω) (2 * r)).toNat) μ :=
    integrable_of_skeletonY_bound (measurable_skeletonY_stopped hg r v lam θ (2 * r))
      (fun _ => (skeletonY_pos _).le) fun _ => skeletonY_le hG hlam hθ0 _
  have h1 : ∀ (m : ℕ) (ω : Ω), (m : ℕ∞) ≤ maxNormTime (fun n => X n ω) r →
      skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m = 1 := by
    intro m ω hm
    have hm' : m ≤ (maxNormTime (fun n => X n ω) r).toNat := by
      have h2 := ENat.toNat_le_toNat hm (maxNormTime_ne_top hg ω r)
      rwa [ENat.toNat_coe] at h2
    unfold skeletonY
    rw [orderedCount_eq_zero hm, skeletonPotential_eq_zero (hg.monotone_X ω) hm']
    simp
  refine condExp_le_const_of_setIntegral_le (hg.isStoppingTime_maxNormTime r).measurableSpace_le hint 1
    fun s hs => ?_
  rw [one_mul]
  exact setIntegral_stoppedValue_le (ℱ := hg.filtration) (hg.isStoppingTime_maxNormTime r)
    (hg.isStoppingTime_maxNormTime (2 * r))
    (Y := fun m ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) m) hYi
    (fun m => condExp_skeletonY_succ_le hd h hG hC₁ hsum hr v hlam hθ0 hθC hθ m) h1
    (M := (2 * (2 * r) - 1) ^ d) (fun ω => maxNormTime_le_cube hg ω (by omega)) hs

/-! ### Markov's inequality and the sum over the paths (lines 1007-1017) -/

/-- Lines 1007-1015: with `θ c_0 (r + 1) = 1`, on the event that `N_{T_{2r}} = r` and `Ψ_{T_{2r}} < c_0 r (r + 1)`,
`Y_{T_{2r}} ≥ e^{λ r - θ c_0 r (r + 1)} = e^{(λ - 1) r}`, "so by Markov's inequality the conditional probability of this
event is at most" `e^{-(λ - 1) r}` (which is `(2d)^{-r} e^{-r}` for `λ = log(2d) + 2`). Markov's inequality: the
indicator of the event is at most `e^{-(λ - 1) r} Y_{T_{2r}}`, and `E[Y_{T_{2r}} | 𝓕_{T_r}] ≤ 1`
(`condExp_skeletonY_stopped_le`). -/
theorem condProb_orderedCount_eq_and_lt_le (hd : 4 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z)
    (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁)
    {r : ℕ} (hr : 1 ≤ r) (v : Fin (r + 1) → Fin d → ℤ) {lam θ : ℝ} (hlam : 0 ≤ lam) (hθ0 : 0 ≤ θ)
    (hθC : θ * C₁ ≤ 1) (hθ : (1 - Real.exp (-1)) * (θ * (r + 1)) = Real.exp lam - 1) {c₀ : ℝ}
    (hc₀ : θ * (c₀ * (r + 1)) = 1) :
    ∀ᵐ ω ∂μ, (μ⟦{ω' | orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω')
          (maxNormTime (fun n => X n ω') (2 * r)).toNat = r ∧
        skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat < c₀ * r * (r + 1)} |
        (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤ Real.exp (-((lam - 1) * r)) := by
  haveI := h.isProbabilityMeasure
  have hg := h.toIsGrowthProcess
  have hE : MeasurableSet {ω' | orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω')
        (maxNormTime (fun n => X n ω') (2 * r)).toNat = r ∧
      skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat < c₀ * r * (r + 1)} :=
    (measurable_orderedCount_stopped hg r v (2 * r) (measurableSet_singleton r)).inter
      (hg.measurableSet_skeletonPotential_lt r (c₀ * r * (r + 1)))
  have hYint : Integrable (fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω)
      (maxNormTime (fun n => X n ω) (2 * r)).toNat) μ :=
    integrable_of_skeletonY_bound (measurable_skeletonY_stopped hg r v lam θ (2 * r))
      (fun _ => (skeletonY_pos _).le) fun _ => skeletonY_le hG hlam hθ0 _
  have hle : ∀ ω, ({ω' | orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω')
        (maxNormTime (fun n => X n ω') (2 * r)).toNat = r ∧
      skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
        c₀ * r * (r + 1)}.indicator (fun _ => (1 : ℝ))) ω ≤
      (Real.exp (-((lam - 1) * r)) • fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω)
        (maxNormTime (fun n => X n ω) (2 * r)).toNat) ω := by
    intro ω
    rw [Pi.smul_apply, smul_eq_mul]
    by_cases hω : ω ∈ {ω' | orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω')
        (maxNormTime (fun n => X n ω') (2 * r)).toNat = r ∧
      skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat < c₀ * r * (r + 1)}
    · rw [Set.indicator_of_mem hω]
      obtain ⟨hN, hΨ⟩ := hω
      -- `Y_{T_{2r}} ≥ e^{(λ - 1) r}` (line 1011)
      have hY : Real.exp ((lam - 1) * r) ≤ skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω)
          (maxNormTime (fun n => X n ω) (2 * r)).toNat := by
        unfold skeletonY
        rw [hN]
        refine Real.exp_le_exp.2 ?_
        have h2 := mul_le_mul_of_nonneg_left hΨ.le hθ0
        have h3 : θ * (c₀ * r * (r + 1)) = r * (θ * (c₀ * (r + 1))) := by ring
        rw [h3, hc₀, mul_one] at h2
        linarith
      calc (1 : ℝ) = Real.exp (-((lam - 1) * r)) * Real.exp ((lam - 1) * r) := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        _ ≤ _ := mul_le_mul_of_nonneg_left hY (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hω]
      exact mul_nonneg (Real.exp_pos _).le (skeletonY_pos _).le
  filter_upwards [condExp_mono (m := (h.isStoppingTime_maxNormTime r).measurableSpace)
      ((integrable_const (1 : ℝ)).indicator hE) (hYint.smul (Real.exp (-((lam - 1) * r))))
      (Eventually.of_forall hle),
    condExp_smul (μ := μ) (Real.exp (-((lam - 1) * r)))
      (fun ω => skeletonY r v lam θ (fun n => X n ω) (fun n => Z n ω) (maxNormTime (fun n => X n ω) (2 * r)).toNat)
      (h.isStoppingTime_maxNormTime r).measurableSpace,
    condExp_skeletonY_stopped_le hd h hG hC₁ hsum hr v hlam hθ0 hθC hθ] with ω h1 h2 h3
  rw [h2, Pi.smul_apply, smul_eq_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ Real.exp (-((lam - 1) * r)) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := mul_one _

/-- Lines 1015-1017: "By `l.hd-ancestral`, `N_{T_{2r}} = r` for at least one of" the paths `(v_0, …, v_r)` with
`|v_0|_∞ = r` (`hd_ancestral` and `orderedCount_eq_of_times`). "Summing over these paths, we obtain the estimate": the
conditional probability of `{Ψ_{T_{2r}} < c_0 r (r + 1)}` is at most the number of paths times `e^{-(λ - 1) r}`. -/
theorem condProb_skeletonPotential_lt_le (hd : 4 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z)
    (hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x) {C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁)
    {r : ℕ} (hr : 1 ≤ r) {lam θ : ℝ} (hlam : 0 ≤ lam) (hθ0 : 0 ≤ θ)
    (hθC : θ * C₁ ≤ 1) (hθ : (1 - Real.exp (-1)) * (θ * (r + 1)) = Real.exp lam - 1) {c₀ : ℝ}
    (hc₀ : θ * (c₀ * (r + 1)) = 1)
    (hpath : ∀ ω : Ω, ∃ v : Fin (r + 1) → Fin d → ℤ, (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧
      Digraph.supNormZ (v 0) = r ∧ (∀ i : Fin r, r < Digraph.supNormZ (v i.succ)) ∧
      ∃ t : Fin r → ℕ, StrictMono t ∧
        (∀ i, maxNormTime (fun n => X n ω) r < t i ∧ (t i : ℕ∞) ≤ maxNormTime (fun n => X n ω) (2 * r)) ∧
        ∀ i, Z (t i) ω = v i.succ)
    (hfin : {v : Fin (r + 1) → Fin d → ℤ |
      (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.Finite) :
    ∀ᵐ ω ∂μ, (μ⟦{ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
          c₀ * r * (r + 1)} | (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤
      ({v : Fin (r + 1) → Fin d → ℤ |
        (∀ i : Fin r, (zd d).Adj (v i.castSucc) (v i.succ)) ∧ Digraph.supNormZ (v 0) = r}.ncard : ℝ) *
        Real.exp (-((lam - 1) * r)) := by
  haveI := h.isProbabilityMeasure
  have hg := h.toIsGrowthProcess
  set E : (Fin (r + 1) → Fin d → ℤ) → Set Ω := fun v =>
    {ω' | orderedCount r v (maxNormTime (fun n => X n ω') r) (fun n => Z n ω')
        (maxNormTime (fun n => X n ω') (2 * r)).toNat = r ∧
      skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat < c₀ * r * (r + 1)}
    with hEdef
  have hE : ∀ v, MeasurableSet (E v) := fun v =>
    (measurable_orderedCount_stopped hg r v (2 * r) (measurableSet_singleton r)).inter
      (hg.measurableSet_skeletonPotential_lt r (c₀ * r * (r + 1)))
  have hE0 := hg.measurableSet_skeletonPotential_lt r (c₀ * r * (r + 1))
  have hint : ∀ v ∈ hfin.toFinset, Integrable ((E v).indicator fun _ => (1 : ℝ)) μ := fun v _ =>
    (integrable_const (1 : ℝ)).indicator (hE v)
  have hle : ∀ ω, ({ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
        c₀ * r * (r + 1)}.indicator (fun _ => (1 : ℝ))) ω ≤
      (∑ v ∈ hfin.toFinset, (E v).indicator fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [Finset.sum_apply]
    have hnn : ∀ v ∈ hfin.toFinset, 0 ≤ ((E v).indicator fun _ => (1 : ℝ)) ω := fun v _ =>
      Set.indicator_nonneg (fun _ _ => zero_le_one) ω
    by_cases hω : ω ∈ {ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
        c₀ * r * (r + 1)}
    · rw [Set.indicator_of_mem hω]
      obtain ⟨v, hadj, hv0, -, t, ht, htT, hZ⟩ := hpath ω
      have hT2 := maxNormTime_ne_top hg ω (2 * r)
      have hN : orderedCount r v (maxNormTime (fun n => X n ω) r) (fun n => Z n ω)
          (maxNormTime (fun n => X n ω) (2 * r)).toNat = r :=
        orderedCount_eq_of_times hr ht (fun i => (htT i).1) hZ fun i => by
          have h2 := ENat.toNat_le_toNat (htT i).2 hT2
          rwa [ENat.toNat_coe] at h2
      have hvE : ω ∈ E v := ⟨hN, hω⟩
      calc (1 : ℝ) = ((E v).indicator fun _ => (1 : ℝ)) ω := (Set.indicator_of_mem hvE fun _ => (1 : ℝ)).symm
        _ ≤ _ := Finset.single_le_sum hnn (hfin.mem_toFinset.2 ⟨hadj, hv0⟩)
    · rw [Set.indicator_of_notMem hω]
      exact Finset.sum_nonneg hnn
  filter_upwards [condExp_mono (m := (h.isStoppingTime_maxNormTime r).measurableSpace)
      ((integrable_const (1 : ℝ)).indicator hE0) (integrable_finsetSum' _ hint) (Eventually.of_forall hle),
    condExp_finsetSum hint (h.isStoppingTime_maxNormTime r).measurableSpace,
    ae_all_iff.2 fun v => condProb_orderedCount_eq_and_lt_le hd h hG hC₁ hsum hr v hlam hθ0 hθC hθ hc₀]
    with ω h1 h2 h3
  rw [h2, Finset.sum_apply] at h1
  calc _ ≤ _ := h1
    _ ≤ ∑ _v ∈ hfin.toFinset, Real.exp (-((lam - 1) * r)) := Finset.sum_le_sum fun v _ => h3 v
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card _ hfin]

/-- FILL (lines 976-977, "the finitely many other values of `r` only enlarge `C`"): a conditional probability is at
most `1`. -/
theorem condProb_le_one {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ m0)
    {E : Set Ω} (hE : MeasurableSet E) : ∀ᵐ ω ∂μ, (μ⟦E | m⟧) ω ≤ 1 := by
  have h := condExp_mono (μ := μ) (m := m) ((integrable_const (1 : ℝ)).indicator hE) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun ω => by
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
      · rw [Set.indicator_of_notMem hω]
        exact zero_le_one)
  rw [condExp_const hm] at h
  exact h

/-- FILL (lines 976-977, "the finitely many other values of `r` only enlarge `C`"): if `r + 1 ≤ K C_1`, then
`1 ≤ e^{K C_1} e^{-r} ≤ max(C_a, e^{K C_1}) r^{d-1} e^{-r}`. -/
theorem one_le_max_mul_pow_mul_exp {Ca KC : ℝ} {r d : ℕ} (hr1 : (1 : ℝ) ≤ r) (hbig : (r : ℝ) + 1 ≤ KC) :
    1 ≤ max Ca (Real.exp KC) * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ)) := by
  have hpow : (1 : ℝ) ≤ (r : ℝ) ^ (d - 1) := one_le_pow₀ hr1
  have hC0 : 0 ≤ max Ca (Real.exp KC) := (Real.exp_pos _).le.trans (le_max_right _ _)
  calc (1 : ℝ) ≤ Real.exp (KC - r) := Real.one_le_exp (by linarith)
    _ = Real.exp KC * Real.exp (-(r : ℝ)) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ max Ca (Real.exp KC) * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        calc Real.exp KC ≤ max Ca (Real.exp KC) * 1 := by
              rw [mul_one]
              exact le_max_right _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left hpow hC0

/-- The Borel-Cantelli step of lines 1017-1018: if the conditional probabilities of the events `A_r` are at most `f(r)` for
`r ≥ 1`, with `∑_r f(r) < ∞`, then almost surely `A_r` fails for all large `r` (the probabilities `P(A_r)`, the means of
the conditional probabilities, are summable). -/
theorem ae_eventually_notMem_of_condProb_le {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {mS : ℕ → MeasurableSpace Ω} {A : ℕ → Set Ω} (hmS : ∀ r, mS r ≤ m0)
    (hA : ∀ r, MeasurableSet (A r)) {f : ℕ → ℝ} (hf : Summable f)
    (hmain : ∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂μ, (μ⟦A r | mS r⟧) ω ≤ f r) :
    ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop, ω ∉ A r := by
  have hprob : ∀ r : ℕ, 1 ≤ r → μ.real (A r) ≤ f r := by
    intro r hr
    have h1 : ∫ ω, (μ⟦A r | mS r⟧) ω ∂μ = μ.real (A r) := by
      rw [integral_condExp (hmS r), integral_indicator (hA r), setIntegral_const, smul_eq_mul, mul_one]
    have h2 := integral_mono_ae integrable_condExp (integrable_const _) (hmain r hr)
    rw [h1, integral_const, probReal_univ, one_smul] at h2
    exact h2
  have hs : (∑' r : ℕ, μ {ω | 1 ≤ r ∧ ω ∈ A r}) ≠ ∞ := by
    refine ne_top_of_le_ne_top hf.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun r => ?_)
    by_cases hr : 1 ≤ r
    · rw [← ofReal_measureReal]
      exact (ENNReal.ofReal_le_ofReal (hprob r hr)).trans' (ENNReal.ofReal_le_ofReal
        (measureReal_mono fun ω hω => hω.2))
    · have hempty : {ω | 1 ≤ r ∧ ω ∈ A r} = ∅ := by
        ext ω
        simp [hr]
      rw [hempty, measure_empty]
      exact bot_le
  filter_upwards [ae_eventually_notMem hs] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with r hr1 hr2
  exact fun hA' => hr1 ⟨hr2, hA'⟩

end Stopped

end HighDimSkeletonPotential

open HighDimSkeletonPotential HighDimAncestral in
/-- `p.hd-skeleton-potential` (statement lines 946-957, proof lines 963-1019): the body of the frozen statement
`Book.Statement.p_hd_skeleton_potential`, which is also the hypothesis `hpot` of `hd_kesten`.

`C_1` is the constant of `eq:hd-skeleton-sum` (`hd_skeleton_sum`, with `hd_green_bounds`), `λ = log(2d) + 2`,
`θ = (e^λ - 1)/((1 - e^{-1})(r + 1))` and `c_0 = (1 - e^{-1})/(e^λ - 1)` (lines 974-975, 1007). For `θ C_1 ≤ 1` the
bound is `condProb_skeletonPotential_lt_le` with the path count of `l.hd-ancestral` (`hd_ancestral`), since
`e^{-(λ - 1) r} = (2d)^{-r} e^{-r}` (lines 1011-1017); for the finitely many other `r` the conditional probability is at
most `1 ≤ e^{K C_1} r^{d-1} e^{-r}`, `K = (e^λ - 1)/(1 - e^{-1})` (lines 976-977, `condProb_le_one` and
`one_le_max_mul_pow_mul_exp`). The last assertion is the
Borel-Cantelli lemma (`ae_eventually_notMem_of_condProb_le`), since `∑_r r^{d-1} e^{-r} < ∞` (lines 1017-1018). -/
theorem hd_skeleton_potential : ∀ d : ℕ, 4 ≤ d → ∃ c₀ C : ℝ, 0 < c₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ)
      (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z),
      (∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂μ,
        (μ⟦{ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
              c₀ * r * (r + 1)} | (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤
          C * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ))) ∧
      ∀ᵐ ω ∂μ, ∀ᶠ r : ℕ in atTop,
        c₀ * r * (r + 1) ≤ skeletonPotential (fun n => X n ω) r (maxNormTime (fun n => X n ω) (2 * r)).toNat := by
  intro d hd
  have hd3 : 3 ≤ d := by omega
  obtain ⟨cg, _, hcg, hbounds, -⟩ := hd_green_bounds d hd3
  have hG : ∀ x : Fin d → ℤ, 0 ≤ zdGreen d x := fun x =>
    (mul_nonneg hcg.le (Real.rpow_nonneg (add_nonneg zero_le_one (Real.sqrt_nonneg _)) _)).trans (hbounds x).1
  obtain ⟨C₁, hC₁, hsum'⟩ := hd_skeleton_sum hd3 (hd_green_bounds d hd3)
  have hsum : ∀ (r : ℕ) (x : ℕ → Fin d → ℤ) (k : Fin d) (a s : ℤ), (s = 1 ∨ s = -1) →
      (∀ i ≤ r, x i k = a + s * i) → ∀ z : Fin d → ℤ,
        2 * d * ∑ i ∈ Finset.range (r + 1), zdGreen d (x i - z) ≤ C₁ :=
    fun r x k a s hs hx z => (hsum' r x k a s hs hx z).2 hd
  obtain ⟨hpath, Ca, hcount⟩ := hd_ancestral.{u} d hd3
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    linarith
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ, lam = Real.log (2 * d) + 2 := ⟨_, rfl⟩
  have hlog : 0 ≤ Real.log (2 * d) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith)
  have hlam : 0 ≤ lam := by rw [hlamdef]; linarith
  have hlam1 : 0 < lam := by rw [hlamdef]; linarith
  have he : 0 < Real.exp lam - 1 := by linarith [Real.add_one_lt_exp hlam1.ne']
  have he1 : 0 < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (Real.exp lam - 1) / (1 - Real.exp (-1)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [hKdef]; exact div_pos he he1
  have hexp : ∀ r : ℕ, Real.exp (-((lam - 1) * r)) = ((2 * d : ℝ) ^ r)⁻¹ * Real.exp (-(r : ℝ)) := by
    intro r
    rw [show -((lam - 1) * (r : ℝ)) = -((r : ℝ) * Real.log (2 * d)) + -(r : ℝ) by rw [hlamdef]; ring,
      Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hdpos]
  refine ⟨1 / K, max Ca (Real.exp (K * C₁)), by positivity, fun Ω _ μ X Z h => ?_⟩
  haveI := h.isProbabilityMeasure
  have hg := h.toIsGrowthProcess
  have hm := (hg.isStoppingTime_maxNormTime (1 : ℕ)).measurableSpace_le
  -- the estimate (lines 950-954)
  have hmain : ∀ r : ℕ, 1 ≤ r → ∀ᵐ ω ∂μ,
      (μ⟦{ω' | skeletonPotential (fun n => X n ω') r (maxNormTime (fun n => X n ω') (2 * r)).toNat <
            1 / K * r * (r + 1)} | (h.isStoppingTime_maxNormTime r).measurableSpace⟧) ω ≤
        max Ca (Real.exp (K * C₁)) * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ)) := by
    intro r hr
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hrpos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
    by_cases hbig : K * C₁ ≤ r + 1
    · -- `θ C_1 ≤ 1` (lines 975-976)
      have hθ0 : 0 ≤ K / ((r : ℝ) + 1) := (div_pos hK hrpos).le
      have hθC : K / ((r : ℝ) + 1) * C₁ ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hrpos]
        exact hbig
      have hθ : (1 - Real.exp (-1)) * (K / ((r : ℝ) + 1) * (r + 1)) = Real.exp lam - 1 := by
        rw [div_mul_cancel₀ _ hrpos.ne', hKdef, mul_div_cancel₀ _ he1.ne']
      have hc₀ : K / ((r : ℝ) + 1) * (1 / K * (r + 1)) = 1 := by
        field_simp
      obtain ⟨hfin, hcard⟩ := hcount r hr
      filter_upwards [condProb_skeletonPotential_lt_le hd h hG hC₁.le hsum hr hlam hθ0 hθC hθ hc₀
        (hpath Ω μ X Z h r hr) hfin] with ω hω
      refine hω.trans ?_
      rw [hexp r]
      have hpp : (0 : ℝ) < (2 * d : ℝ) ^ r := pow_pos hdpos r
      calc _ ≤ Ca * (r : ℝ) ^ (d - 1) * (2 * d : ℝ) ^ r * (((2 * d : ℝ) ^ r)⁻¹ * Real.exp (-(r : ℝ))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = Ca * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ)) := by
            field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (Real.exp_pos _).le
    · -- the finitely many other values of `r` (lines 976-977)
      rw [not_le] at hbig
      filter_upwards [condProb_le_one (μ := μ) (hg.isStoppingTime_maxNormTime r).measurableSpace_le
        (hg.measurableSet_skeletonPotential_lt r (1 / K * r * (r + 1)))] with ω hω
      exact hω.trans (one_le_max_mul_pow_mul_exp hr1 hbig.le)
  refine ⟨hmain, ?_⟩
  -- the Borel-Cantelli lemma (lines 1017-1018), since `∑_r r^{d-1} e^{-r} < ∞`
  have hsummable : Summable fun r : ℕ =>
      max Ca (Real.exp (K * C₁)) * (r : ℝ) ^ (d - 1) * Real.exp (-(r : ℝ)) := by
    have h1 := (Real.summable_pow_mul_exp_neg_nat_mul (d - 1) zero_lt_one).mul_left (max Ca (Real.exp (K * C₁)))
    refine h1.congr fun r => ?_
    rw [neg_one_mul, mul_assoc]
  filter_upwards [ae_eventually_notMem_of_condProb_le
    (A := fun r => {ω | skeletonPotential (fun n => X n ω) r (maxNormTime (fun n => X n ω) (2 * r)).toNat <
      1 / K * r * (r + 1)})
    (fun r => (h.isStoppingTime_maxNormTime r).measurableSpace_le)
    (fun r => hg.measurableSet_skeletonPotential_lt r _) hsummable hmain] with ω hω
  filter_upwards [hω] with r hr
  exact not_lt.1 hr

end LaplacianGrowth.ExternalDLA
