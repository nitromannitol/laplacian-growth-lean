import LaplacianGrowth.Continuum.NonnegTwoDim

/-!
# The maximum principle in the plane for functions of growth `o(log|x|)`

`chapter-continuous-potential-theory.tex` (book pin `65beea4`), Exercise `x.two-dimensional-maximum-principle`
(line 2296): let `Ω ⊂ ℝ²` be a domain, not necessarily bounded, not equal to `ℝ²`; if `h` is subharmonic on `Ω`, upper
semicontinuous on `Ω̄`, and `h(x) = o(log|x|)` as `x → ∞`, then `sup_Ω h ≤ sup_{∂Ω} h`. The proof is the solution
(lines 409-439 of `chapter-solutions.tex`), in its order. Only the upper half `h(x) ≤ ε log|x|` of the growth
condition is used, and neither the connectedness of `Ω` nor `h ≠ +∞` on `Ω̄`. Map of the Lean names to the solution:

* Line 410, "If `sup_{∂Ω} h = +∞` there is nothing to prove": the first case of `iSup_le_iSup_frontier`.
* Lines 410-412, "let `A` be a real number with `A > sup_{∂Ω} h`, and let `x ∈ Ω` and `y ∈ ∂Ω`": the hypotheses of
  `le_of_frontier_lt` (`h < A` on `∂Ω`); FILL: `∂Ω ≠ ∅` because `Ω` is nonempty and not `ℝ²`.
* Lines 412-417, "By upper semicontinuity at `y` there is `δ ∈ (0, |x - y|)` such that `h ≤ A` on `Ω̄ ∩ 𝔹̄(y, δ)`":
  `exists_closedBall_le`.
* Lines 419-424, "For `ε > 0` the function `z ↦ h(z) - A - ε log(|z - y|/δ)` is subharmonic":
  `isSubharmonicOn_sub_add_mul_log`, with `isMVHarmonicOn_add_mul_log` (FILL: `A + ε log(|z - y|/δ)` is harmonic off
  `y`, an affine function of the Green function of the plane, as for `h_R` in `NonnegTwoDim`).
* Lines 424-425, "It is negative on `∂Ω ∖ 𝔹(y, δ)`": `sub_add_mul_log_neg`.
* Lines 425-426, "nonpositive on `∂𝔹(y, δ)` by the choice of `δ`": the step `hbd` of `le_add_mul_log`.
* Lines 426-427, "and nonpositive on `∂𝔹(y, R)` for large `R`, since `h(z) = o(log|z|)`": `exists_radius` (FILL: the
  choice of `R`; for `|z - y| = R` large, `|z| ≤ 2R`, and `(ε/2) log(2R) ≤ A + ε log(R/δ)`).
* Lines 428-435, "By the maximum principle on the component of `Ω ∩ {δ < |z - y| < R}` containing `x` (which is
  bounded), `h(x) ≤ A + ε log(|x - y|/δ)`": `le_add_mul_log`, by `minimumPrinciple_attained` (`l.minimumprinciple` (a))
  for the negative of `h - A - ε log(|z - y|/δ)` on the component `D`. FILLs: `D` is open and bounded,
  `∂D ⊂ ∂(Ω ∩ {δ < |z - y| < R})` (`l.boundaryofcomponent`), a point of this boundary is on `∂Ω` or on one of the two
  circles, and the function is upper semicontinuous on `D̄`, where `|z - y| ≥ δ`.
* Line 436, "Letting `ε ↓ 0` gives `h(x) ≤ A`": the end of `le_of_frontier_lt` (`ge_of_tendsto`).
* Lines 436-438, "taking the infimum over all real `A > sup_{∂Ω} h` proves the claim, including the case when the
  boundary supremum is `-∞`": the end of `iSup_le_iSup_frontier`, with `iInf_real_gt_le`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.ExercisesLaplacian

/-- Solution of `x.two-dimensional-maximum-principle`, lines 419-424: the comparison function
`z ↦ A + ε log(|z - y|/δ)` is harmonic in an open set `D ⊂ ℝ²` that does not contain `y`. FILL: it is the affine function
`(A - ε log δ) - 2πε 𝒢(y - z)` of the Green function of the plane (`isMVHarmonicOn_contGreen_sub`,
`NonnegTwoDim.isMVHarmonicOn_of_eq_affine`). -/
theorem isMVHarmonicOn_add_mul_log {y : EucSpace 2} {D : Set (EucSpace 2)} (hD : IsOpen D) (hy : y ∉ D)
    (A ε : ℝ) {δ : ℝ} (hδ : 0 < δ) : IsMVHarmonicOn D (fun z => A + ε * Real.log (‖z - y‖ / δ)) := by
  have hG : IsMVHarmonicOn D (fun w => contGreen 2 (y - w)) := fun x hx =>
    NewtonShell.isMVHarmonicOn_contGreen_sub (le_refl 2) y x
      (fun h => hy (by rwa [mem_singleton_iff.1 h] at hx))
  refine NonnegTwoDim.isMVHarmonicOn_of_eq_affine hD hG (A - ε * Real.log δ) (-(2 * Real.pi * ε))
    fun z hz => ?_
  have hn : ‖z - y‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hy (by rwa [h] at hz))
  have hGz : contGreen 2 (y - z) = -(1 / (2 * Real.pi)) * Real.log ‖z - y‖ := by
    simp [contGreen, norm_sub_rev]
  have h1 : 2 * Real.pi * (1 / (2 * Real.pi)) = 1 := mul_one_div_cancel (by positivity)
  rw [hGz, Real.log_div hn hδ.ne']
  linear_combination (-(ε * Real.log ‖z - y‖)) * h1

/-- Solution of `x.two-dimensional-maximum-principle`, lines 412-417: "By upper semicontinuity at `y` there is
`δ ∈ (0, |x - y|)` such that `h ≤ A` on `Ω̄ ∩ 𝔹̄(y, δ)`", for `y ∈ Ω̄` with `h(y) < A` (`ρ` is `|x - y|`). -/
theorem exists_closedBall_le {Ω : Set (EucSpace 2)} {h : EucSpace 2 → EReal}
    (husc : UpperSemicontinuousOn h (closure Ω)) {y : EucSpace 2} (hy : y ∈ closure Ω) {A : ℝ}
    (hA : h y < A) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < ρ ∧ ∀ z ∈ closure Ω, ‖z - y‖ ≤ δ → h z ≤ A := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (husc y hy (A : EReal) hA)
  refine ⟨min (η / 2) (ρ / 2), lt_min (half_pos hη) (half_pos hρ),
    (min_le_right _ _).trans_lt (half_lt_self hρ), fun z hz hzy => ?_⟩
  have hzη : z ∈ ball y η := by
    rw [mem_ball, dist_eq_norm]
    exact (hzy.trans (min_le_left _ _)).trans_lt (half_lt_self hη)
  exact le_of_lt (hsub ⟨hzη, hz⟩)

/-- Solution of `x.two-dimensional-maximum-principle`, lines 426-427: the function `h(z) - A - ε log(|z - y|/δ)` is
"nonpositive on `∂𝔹(y, R)` for large `R`, since `h(z) = o(log|z|)`"; written: there is `R`, larger than a given `ρ` and
than `δ`, with `h(z) ≤ A + ε log(|z - y|/δ)` for all `z ∈ Ω̄` with `|z - y| = R`. FILL: the growth condition with `ε/2`
gives `h(z) ≤ (ε/2) log|z|` for `|z| ≥ R₀`; for `|z - y| = R ≥ |y| + max(R₀, 1)` one has `max(R₀, 1) ≤ |z| ≤ 2R`, and
`(ε/2) log(2R) ≤ A + ε log(R/δ)` as soon as `log R ≥ T`, `T = ((ε/2) log 2 + ε log δ - A)/(ε/2)`. -/
theorem exists_radius {Ω : Set (EucSpace 2)} {h : EucSpace 2 → EReal}
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ closure Ω, R ≤ ‖x‖ → h x ≤ ((ε * Real.log ‖x‖ : ℝ) : EReal))
    (y : EucSpace 2) (A : ℝ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (ρ : ℝ) :
    ∃ R : ℝ, ρ < R ∧ δ < R ∧
      ∀ z ∈ closure Ω, ‖z - y‖ = R → h z ≤ ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) := by
  obtain ⟨R₀, hR₀⟩ := hgrow (ε / 2) (half_pos hε)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = (ε / 2 * Real.log 2 + ε * Real.log δ - A) / (ε / 2) := ⟨_, rfl⟩
  have hTε : T * (ε / 2) = ε / 2 * Real.log 2 + ε * Real.log δ - A := by
    rw [hT]
    exact div_mul_cancel₀ _ (half_pos hε).ne'
  obtain ⟨R, hRdef⟩ :
      ∃ R : ℝ, R = max (max (‖y‖ + max R₀ 1) (Real.exp T)) (max (ρ + 1) (δ + 1)) := ⟨_, rfl⟩
  have hR1 : ‖y‖ + max R₀ 1 ≤ R := by rw [hRdef]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hR2 : Real.exp T ≤ R := by rw [hRdef]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hR3 : ρ + 1 ≤ R := by rw [hRdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hR4 : δ + 1 ≤ R := by rw [hRdef]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hm0 : R₀ ≤ max R₀ 1 := le_max_left _ _
  have hm1 : (1 : ℝ) ≤ max R₀ 1 := le_max_right _ _
  have hy0 : 0 ≤ ‖y‖ := norm_nonneg y
  have hRpos : 0 < R := by linarith
  refine ⟨R, by linarith, by linarith, fun z hz hzR => ?_⟩
  have hz1 : ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
  have hz2 : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
    have h3 := norm_add_le (z - y) y
    rwa [sub_add_cancel] at h3
  have hzlow : max R₀ 1 ≤ ‖z‖ := by linarith
  have hzpos : 0 < ‖z‖ := by linarith
  have hzup : ‖z‖ ≤ 2 * R := by linarith
  have hlog : Real.log ‖z‖ ≤ Real.log 2 + Real.log R := by
    rw [← Real.log_mul two_ne_zero hRpos.ne']
    exact Real.log_le_log hzpos hzup
  have hTR : T ≤ Real.log R := (Real.le_log_iff_exp_le hRpos).2 hR2
  refine (hR₀ z hz (hm0.trans hzlow)).trans (EReal.coe_le_coe_iff.2 ?_)
  rw [hzR, Real.log_div hRpos.ne' hδ.ne']
  have h1 : ε / 2 * Real.log ‖z‖ ≤ ε / 2 * (Real.log 2 + Real.log R) :=
    mul_le_mul_of_nonneg_left hlog (half_pos hε).le
  have h2 : T * (ε / 2) ≤ Real.log R * (ε / 2) := mul_le_mul_of_nonneg_right hTR (half_pos hε).le
  linarith

/-- Solution of `x.two-dimensional-maximum-principle`, lines 419-424: "For `ε > 0` the function
`z ↦ h(z) - A - ε log(|z - y|/δ)` is subharmonic", on an open set `D ∌ y` where `h` is subharmonic: its negative
`-h(z) + (A + ε log(|z - y|/δ))` is the sum of the superharmonic `-h` and the harmonic function
`A + ε log(|z - y|/δ)` (`isMVHarmonicOn_add_mul_log`). -/
theorem isSubharmonicOn_sub_add_mul_log {D : Set (EucSpace 2)} (hD : IsOpen D) {y : EucSpace 2} (hy : y ∉ D)
    {h : EucSpace 2 → EReal} (hsub : IsSubharmonicOn D h) (A ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IsSubharmonicOn D (fun z => h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal)) := by
  have hharm := (isMVHarmonicOn_add_mul_log hD hy A ε hδ).isSuperharmonicOn
  have e : (fun z => -(h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal))) =
      fun z => -h z + ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) := by
    funext z
    exact EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  unfold IsSubharmonicOn
  rw [e]
  exact IsSuperharmonicOn.add hsub hharm

/-- Solution of `x.two-dimensional-maximum-principle`, lines 424-425: the function `h(z) - A - ε log(|z - y|/δ)` "is
negative on `∂Ω ∖ 𝔹(y, δ)`": there `h(z) < A` (`A > sup_{∂Ω} h`) and `log(|z - y|/δ) ≥ 0`. -/
theorem sub_add_mul_log_neg {h : EucSpace 2 → EReal} {A ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) {y z : EucSpace 2}
    (hzδ : δ ≤ ‖z - y‖) (hz : h z < A) : h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) < 0 := by
  have hlog : 0 ≤ Real.log (‖z - y‖ / δ) := Real.log_nonneg ((one_le_div hδ).2 hzδ)
  have hAle : (A : EReal) ≤ ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (mul_nonneg hε hlog))
  have h1 := EReal.add_lt_add_right_coe (hz.trans_le hAle) (-(A + ε * Real.log (‖z - y‖ / δ)))
  rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero, EReal.coe_neg, ← sub_eq_add_neg] at h1

/-- Solution of `x.two-dimensional-maximum-principle`, lines 419-435: with `g(z) = h(z) - A - ε log(|z - y|/δ)`
subharmonic (`isSubharmonicOn_sub_add_mul_log`), negative on `∂Ω ∖ 𝔹(y, δ)` (`sub_add_mul_log_neg`), nonpositive on
`∂𝔹(y, δ)` (hypothesis `hin`, the choice of `δ`) and on `∂𝔹(y, R)` (hypothesis `hout`), "by the maximum principle on
the component of `Ω ∩ {δ < |z - y| < R}` containing `x` (which is bounded), `h(x) ≤ A + ε log(|x - y|/δ)`". The maximum
principle is `minimumPrinciple_attained` (`l.minimumprinciple` (a)) for `-g` on the component `D`; FILLs: `D` is open
and bounded, `∂D ⊂ ∂(Ω ∩ {δ < |z - y| < R})` (`l.boundaryofcomponent`), a point of this boundary is on `∂Ω` or on one
of the two circles, and `-g` is lower semicontinuous on `D̄`, where `|z - y| ≥ δ`. -/
theorem le_add_mul_log {Ω : Set (EucSpace 2)} (hΩ : IsOpen Ω) {h : EucSpace 2 → EReal}
    (hsub : IsSubharmonicOn Ω h) (husc : UpperSemicontinuousOn h (closure Ω)) {A : ℝ}
    (hA : ∀ z ∈ frontier Ω, h z < A) {y : EucSpace 2}
    {δ R ε : ℝ} (hδ : 0 < δ) (hε : 0 ≤ ε) (hin : ∀ z ∈ closure Ω, ‖z - y‖ = δ → h z ≤ A)
    (hout : ∀ z ∈ closure Ω, ‖z - y‖ = R → h z ≤ ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal))
    {x : EucSpace 2} (hx : x ∈ Ω) (hxδ : δ < ‖x - y‖) (hxR : ‖x - y‖ < R) :
    h x ≤ ((A + ε * Real.log (‖x - y‖ / δ) : ℝ) : EReal) := by
  -- the open set `U = Ω ∩ {δ < |z - y| < R}` and the component `D` of `x`
  obtain ⟨U, hUdef⟩ : ∃ U : Set (EucSpace 2), U = Ω ∩ {z | δ < ‖z - y‖ ∧ ‖z - y‖ < R} := ⟨_, rfl⟩
  have hUo : IsOpen U := by
    rw [hUdef, Set.setOf_and]
    exact hΩ.inter ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const))
  have hUmem : ∀ z, z ∈ U ↔ z ∈ Ω ∧ δ < ‖z - y‖ ∧ ‖z - y‖ < R := fun z => by
    subst hUdef
    exact Iff.rfl
  have hxU : x ∈ U := (hUmem x).2 ⟨hx, hxδ, hxR⟩
  have hclU : ∀ z ∈ closure U, z ∈ closure Ω ∧ δ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ R := by
    intro z hz
    have hcl : IsClosed {z : EucSpace 2 | δ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ R} := by
      rw [Set.setOf_and]
      exact (isClosed_le continuous_const (by fun_prop)).inter (isClosed_le (by fun_prop) continuous_const)
    have h1 : closure U ⊆ closure Ω := closure_mono fun w hw => ((hUmem w).1 hw).1
    have h2 : closure U ⊆ {z : EucSpace 2 | δ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ R} :=
      closure_minimal (fun w hw => ⟨((hUmem w).1 hw).2.1.le, ((hUmem w).1 hw).2.2.le⟩) hcl
    exact ⟨h1 hz, h2 hz⟩
  obtain ⟨D, hDdef⟩ : ∃ D : Set (EucSpace 2), D = connectedComponentIn U x := ⟨_, rfl⟩
  have hDU : D ⊆ U := by rw [hDdef]; exact connectedComponentIn_subset U x
  have hDo : IsOpen D := by rw [hDdef]; exact hUo.connectedComponentIn
  have hxD : x ∈ D := by rw [hDdef]; exact mem_connectedComponentIn hxU
  have hDfr : frontier D ⊆ frontier U := by
    rw [hDdef]
    exact frontier_connectedComponentIn_subset hUo x
  have hDcl : closure D ⊆ closure U := closure_mono hDU
  have hDb : Bornology.IsBounded D := (Metric.isBounded_ball (x := y) (r := R)).subset fun z hz => by
    rw [mem_ball, dist_eq_norm]
    exact ((hUmem z).1 (hDU hz)).2.2
  have hyD : ∀ z ∈ closure D, δ ≤ ‖z - y‖ := fun z hz => (hclU z (hDcl hz)).2.1
  have hynot : y ∉ D := fun hyD' => by
    have h0 := hyD y (subset_closure hyD')
    rw [sub_self, norm_zero] at h0
    linarith
  -- lines 419-424: `g = h - A - ε log(|z - y|/δ)` is subharmonic on `D`
  have hg : IsSubharmonicOn D (fun z => h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal)) :=
    isSubharmonicOn_sub_add_mul_log hDo hynot
      (IsSuperharmonicOn.mono hsub fun z hz => ((hUmem z).1 (hDU hz)).1) A ε hδ
  -- lines 424-427: `g ≤ 0` on the boundary of `D`
  have hbd : ∀ z ∈ frontier D, h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) ≤ 0 := by
    intro z hz
    have hzU := hDfr hz
    rw [hUo.frontier_eq] at hzU
    obtain ⟨hzcl, hzδ, hzR⟩ := hclU z hzU.1
    have hlog : 0 ≤ Real.log (‖z - y‖ / δ) := Real.log_nonneg ((one_le_div hδ).2 hzδ)
    have hAle : (A : EReal) ≤ ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right (mul_nonneg hε hlog))
    by_cases hzΩ : z ∈ Ω
    · have hnot : ¬ (δ < ‖z - y‖ ∧ ‖z - y‖ < R) := fun hc => hzU.2 ((hUmem z).2 ⟨hzΩ, hc⟩)
      by_cases hlt : δ < ‖z - y‖
      · -- line 426-427: on `∂𝔹(y, R)`
        exact EReal.sub_nonpos.2 (hout z hzcl (le_antisymm hzR (not_lt.1 fun h' => hnot ⟨hlt, h'⟩)))
      · -- lines 425-426: on `∂𝔹(y, δ)`
        exact EReal.sub_nonpos.2 ((hin z hzcl (le_antisymm (not_lt.1 hlt) hzδ)).trans hAle)
    · -- lines 424-425: on `∂Ω ∖ 𝔹(y, δ)`, negative
      have hzfr : z ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hzcl, hzΩ⟩
      exact (sub_add_mul_log_neg hε hδ hzδ (hA z hzfr)).le
  -- lines 428-435: the maximum principle for `g` on `D`
  have hcont : ContinuousOn (fun z : EucSpace 2 => A + ε * Real.log (‖z - y‖ / δ)) (closure D) := by
    have hn : ContinuousOn (fun z : EucSpace 2 => ‖z - y‖ / δ) (closure D) :=
      (by fun_prop : Continuous fun z : EucSpace 2 => ‖z - y‖ / δ).continuousOn
    exact continuousOn_const.add (continuousOn_const.mul (hn.log fun z hz =>
      (div_pos (hδ.trans_le (hyD z hz)) hδ).ne'))
  have e : (fun z => -(h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal))) =
      fun z => -h z + ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal) := by
    funext z
    exact EReal.neg_sub (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  have hlsc : LowerSemicontinuousOn (fun z => -(h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal)))
      (closure D) := by
    rw [e]
    exact (UpperSemicontinuousOn.neg_lowerSemicontinuousOn
      (husc.mono fun z hz => (hclU z (hDcl hz)).1)).add'
      (continuous_coe_real_ereal.comp_continuousOn hcont).lowerSemicontinuousOn
      fun z _ => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
  -- `-g ≠ -∞` on `D̄`: on `D` since `g` is subharmonic there, on `∂D` since `g ≤ 0` there
  have hbot : ∀ z ∈ closure D, -(h z - ((A + ε * Real.log (‖z - y‖ / δ) : ℝ) : EReal)) ≠ ⊥ := fun z hz => by
    by_cases hzD : z ∈ D
    · exact hg.1 z hzD
    · exact fun e => ne_top_of_le_ne_top EReal.zero_ne_top (hbd z ⟨hz, by rwa [hDo.interior_eq]⟩)
        (EReal.neg_eq_bot_iff.1 e)
  obtain ⟨p, hp, hpmax⟩ :=
    minimumPrinciple_attained (by norm_num : 1 ≤ 2) hDb hDo hbot hlsc hg ⟨x, subset_closure hxD⟩
  have hgx : h x - ((A + ε * Real.log (‖x - y‖ / δ) : ℝ) : EReal) ≤ 0 :=
    (EReal.neg_le_neg_iff.1 (hpmax x (subset_closure hxD))).trans (hbd p hp)
  exact EReal.sub_nonpos.1 hgx

/-- Solution of `x.two-dimensional-maximum-principle`, lines 410-436: for a real `A > sup_{∂Ω} h` (here: `h < A` on
`∂Ω`), `x ∈ Ω` and `y ∈ ∂Ω`: `δ` by upper semicontinuity at `y` (`exists_closedBall_le`), for every `ε > 0` a radius
`R` (`exists_radius`) and the maximum principle (`le_add_mul_log`), so `h(x) ≤ A + ε log(|x - y|/δ)`; "letting
`ε ↓ 0` gives `h(x) ≤ A`" (`ge_of_tendsto`, the right side tends to `A` as `ε ↓ 0`). -/
theorem le_of_frontier_lt {Ω : Set (EucSpace 2)} (hΩ : IsOpen Ω) {h : EucSpace 2 → EReal}
    (hsub : IsSubharmonicOn Ω h) (husc : UpperSemicontinuousOn h (closure Ω))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ closure Ω, R ≤ ‖x‖ → h x ≤ ((ε * Real.log ‖x‖ : ℝ) : EReal))
    {A : ℝ} (hA : ∀ z ∈ frontier Ω, h z < A) {x y : EucSpace 2} (hx : x ∈ Ω) (hy : y ∈ frontier Ω) :
    h x ≤ A := by
  have hyΩ : y ∉ Ω := by
    rw [hΩ.frontier_eq] at hy
    exact hy.2
  have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 fun hxy => hyΩ (hxy ▸ hx))
  obtain ⟨δ, hδ, hδx, hin⟩ := exists_closedBall_le husc (frontier_subset_closure hy) (hA y hy) hxy
  have hstep : ∀ ε : ℝ, 0 < ε → h x ≤ ((A + ε * Real.log (‖x - y‖ / δ) : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨R, hxR, -, hout⟩ := exists_radius hgrow y A hε hδ ‖x - y‖
    exact le_add_mul_log hΩ hsub husc hA hδ hε.le (fun z hz hzδ => hin z hz hzδ.le) hout hx hδx hxR
  -- line 436: letting `ε ↓ 0`
  have hlim : Tendsto (fun ε : ℝ => ((A + ε * Real.log (‖x - y‖ / δ) : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 (A : EReal)) :=
    ((continuous_coe_real_ereal.comp (continuous_const.add (continuous_id.mul continuous_const))).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall hstep)

/-- Solution of `x.two-dimensional-maximum-principle`, lines 436-438, "taking the infimum over all real
`A > sup_{∂Ω} h`": in `[-∞, +∞]` the infimum of the reals `A > s` is at most `s` (FILL: between `s` and any `t > s`
there is a real number), also for `s = -∞`. -/
theorem iInf_real_gt_le (s : EReal) : ⨅ (A : ℝ) (_ : s < (A : EReal)), (A : EReal) ≤ s := by
  refine le_of_forall_gt fun t hst => ?_
  obtain ⟨A, hA1, hA2⟩ := EReal.lt_iff_exists_real_btwn.1 hst
  exact (iInf₂_le A hA1).trans_lt hA2

/-- Exercise `x.two-dimensional-maximum-principle` (line 2296; solution lines 409-439): let `Ω ⊂ ℝ²` be open and not
equal to `ℝ²`, and `h` subharmonic on `Ω` and upper semicontinuous on `Ω̄`, with `h(x) ≤ ε log|x|` for `x ∈ Ω̄`,
`|x| ≥ R(ε)`, for every `ε > 0`. Then `sup_Ω h ≤ sup_{∂Ω} h`. Line 410: "If `sup_{∂Ω} h = +∞` there is nothing to
prove"; otherwise, for `x ∈ Ω` and `y ∈ ∂Ω` (FILL: `∂Ω ≠ ∅` since `Ω` is nonempty and not `ℝ²`), `h(x) ≤ A` for every
real `A > sup_{∂Ω} h` (`le_of_frontier_lt`), and lines 436-438, "taking the infimum over all real `A > sup_{∂Ω} h`
proves the claim, including the case when the boundary supremum is `-∞`" (`iInf_real_gt_le`). -/
theorem iSup_le_iSup_frontier {Ω : Set (EucSpace 2)} (hΩ : IsOpen Ω) (hne : Ω ≠ univ) {h : EucSpace 2 → EReal}
    (hsub : IsSubharmonicOn Ω h) (husc : UpperSemicontinuousOn h (closure Ω))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ x ∈ closure Ω, R ≤ ‖x‖ → h x ≤ ((ε * Real.log ‖x‖ : ℝ) : EReal)) :
    ⨆ x ∈ Ω, h x ≤ ⨆ y ∈ frontier Ω, h y := by
  -- line 410: the case `sup_{∂Ω} h = +∞`
  by_cases hs : ⨆ y ∈ frontier Ω, h y = ⊤
  · rw [hs]
    exact le_top
  -- lines 410-436: every real `A > sup_{∂Ω} h` bounds `h` on `Ω`
  refine iSup₂_le fun x hx => ?_
  obtain ⟨y, hy⟩ := nonempty_frontier_iff.2 ⟨⟨x, hx⟩, hne⟩
  have hle : ∀ A : ℝ, (⨆ y ∈ frontier Ω, h y) < (A : EReal) → h x ≤ A := fun A hA =>
    le_of_frontier_lt hΩ hsub husc hgrow
      (fun z hz => lt_of_le_of_lt (le_iSup₂ (f := fun z (_ : z ∈ frontier Ω) => h z) z hz) hA) hx hy
  -- lines 436-438: the infimum over all real `A > sup_{∂Ω} h`
  exact (le_iInf₂ hle).trans (iInf_real_gt_le _)

end LaplacianGrowth.Continuum.ExercisesLaplacian
