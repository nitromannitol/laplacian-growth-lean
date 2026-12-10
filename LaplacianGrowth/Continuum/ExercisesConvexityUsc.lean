import LaplacianGrowth.Continuum.ExercisesConvexityContinuous

/-!
# Convexity of spherical averages, upper semicontinuous case

Exercise `x.convexity` of `chapter-continuous-potential-theory.tex` (book pin `65beea4`, chapter lines 2505-2533;
solution in `chapter-solutions.tex`, lines 819-865), the last sentences of the solution (lines 858-864): "If `u` is
upper semicontinuous, then by Lemma `l.approximationbylocalaverages` and the approximation after it (applied to
`-u`), on each compact subannulus `u` is a decreasing limit of continuous subharmonic functions. These are bounded
above by a common constant, so by the monotone convergence theorem their spherical averages decrease to those of
`u`, and convexity passes to the limit." Here `u` has values in `[-∞, +∞)` and its spherical average is `sphereAvgE`
(the positive part minus the negative part, each averaged in `[0, +∞]`). In the order of the solution:

* `negAvg`, `continuousAt_negAvg`, `isSubharmonicOn_negAvg`, `negAvg_antitone`, `tendsto_negAvg` (lines 858-862):
  `u_n = -Avg_{ε_n}(-u)`, `ε_n = 1/(n + 1)`, the ball averages of the lower semicontinuous superharmonic function `-u`
  with the sign changed ("the approximation after" `l.approximationbylocalaverages`, chapter line 781): continuous
  (library `continuousAt_eBallAvg_of_superharmonic`) and subharmonic (library `isSuperharmonicAt_eBallAvg`) on the
  annulus `𝔹(0, R₁ - ε_n) ∖ 𝔹̄(0, R₀ + ε_n)`, decreasing in `n` (`t.lscrepresentative` (a), library
  `eBallAvg_antitone`), with limit `u` (`l.approximationbylocalaverages`, library `approximation_by_local_averages`);
* `tendsto_sphereAvgE_of_antitone` (lines 862-864, "bounded above by a common constant, so by the monotone
  convergence theorem their spherical averages decrease to those of `u`"): the spherical averages decrease (the
  `f_n` decrease); Mathlib's monotone convergence theorems for the positive parts (decreasing, bounded by the first)
  and the negative parts (increasing) give the limit;
* `convexity_sphereAvgE` (line 864, "and convexity passes to the limit"), with the continuous case
  `convexOn_sphereAvg_of_continuous` for each `u_n`.

FILL: `sphereAvgE_coe` (for a real integrable function `sphereAvgE` is the spherical average `sphereAvg`), and
`lowerSemicontinuousOn_neg` (`-u` is lower semicontinuous).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.Continuum.ExercisesConvexity

variable {d : ℕ}

/-- The spherical average `avg_r u(x)` (chapter line 321) of a function with values in `[-∞, +∞]`: the average over the
unit sphere of the positive part of `y ↦ u(x + r y)` minus the average of its negative part, both in `[0, +∞]`. -/
noncomputable def sphereAvgE (u : EucSpace d → EReal) (x : EucSpace d) (r : ℝ) : EReal :=
  (((∫⁻ y, (u (x + r • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) / unitSphereMeasure d Set.univ : ℝ≥0∞) :
      EReal) -
    (((∫⁻ y, (-u (x + r • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) / unitSphereMeasure d Set.univ :
      ℝ≥0∞) : EReal)

theorem unitSphereMeasure_univ_ne_zero (hd : 1 ≤ d) : unitSphereMeasure d univ ≠ 0 := by
  intro h
  have hpos := unitSphereMeasure_real_univ_pos hd
  rw [measureReal_def, h, ENNReal.toReal_zero] at hpos
  exact lt_irrefl _ hpos

/-- FILL: for a real function integrable on the sphere `∂𝔹(0, ρ)`, `sphereAvgE` is the spherical average. -/
theorem sphereAvgE_coe (hd : 1 ≤ d) {f : EucSpace d → ℝ} {ρ : ℝ}
    (hf : Integrable (fun y : sphere (0 : EucSpace d) 1 => f ((0 : EucSpace d) + ρ • (y : EucSpace d)))
      (unitSphereMeasure d)) :
    sphereAvgE (fun x => (f x : EReal)) 0 ρ = (sphereAvg f 0 ρ : EReal) := by
  have hM0 := unitSphereMeasure_univ_ne_zero hd
  have hP : ∫⁻ y, ENNReal.ofReal (f ((0 : EucSpace d) + ρ • (y : EucSpace d))) ∂unitSphereMeasure d ≠ ⊤ :=
    hf.lintegral_lt_top.ne
  have hN : ∫⁻ y, ENNReal.ofReal (-f ((0 : EucSpace d) + ρ • (y : EucSpace d))) ∂unitSphereMeasure d ≠ ⊤ :=
    hf.neg.lintegral_lt_top.ne
  have e : ∀ y : sphere (0 : EucSpace d) 1,
      (-((f ((0 : EucSpace d) + ρ • (y : EucSpace d)) : ℝ) : EReal)).toENNReal =
        ENNReal.ofReal (-f ((0 : EucSpace d) + ρ • (y : EucSpace d))) := fun y => by
    rw [← EReal.coe_neg, EReal.real_coe_toENNReal]
  simp only [sphereAvgE, EReal.real_coe_toENNReal, e]
  rw [← EReal.coe_ennreal_toReal (ENNReal.div_ne_top hP hM0), ← EReal.coe_ennreal_toReal (ENNReal.div_ne_top hN hM0),
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, ENNReal.toReal_div, ENNReal.toReal_div, sphereAvg, average_eq,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, measureReal_def, smul_eq_mul]
  ring

/-- Solution lines 862-864, "bounded above by a common constant, so by the monotone convergence theorem their spherical
averages decrease to those of `u`": if real functions `f_n`, continuous on the sphere `∂𝔹(0, ρ)`, decrease there to `g`
(with values in `[-∞, +∞]`), and `f_0 ≤ C`, then `avg_ρ f_n(0)` decreases, `avg_ρ f_n(0) → avg_ρ g(0)`, and the limit
is `< +∞`. -/
theorem tendsto_sphereAvgE_of_antitone (hd : 1 ≤ d) {f : ℕ → EucSpace d → ℝ} {g : EucSpace d → EReal} {ρ C : ℝ}
    (hcont : ∀ n, Continuous fun y : sphere (0 : EucSpace d) 1 => f n ((0 : EucSpace d) + ρ • (y : EucSpace d)))
    (hanti : ∀ y : sphere (0 : EucSpace d) 1, Antitone fun n => f n ((0 : EucSpace d) + ρ • (y : EucSpace d)))
    (hC : ∀ y : sphere (0 : EucSpace d) 1, f 0 ((0 : EucSpace d) + ρ • (y : EucSpace d)) ≤ C)
    (hlim : ∀ y : sphere (0 : EucSpace d) 1, Tendsto (fun n => (f n ((0 : EucSpace d) + ρ • (y : EucSpace d)) : EReal))
      atTop (𝓝 (g ((0 : EucSpace d) + ρ • (y : EucSpace d))))) :
    Antitone (fun n => sphereAvg (f n) 0 ρ) ∧
      Tendsto (fun n => (sphereAvg (f n) 0 ρ : EReal)) atTop (𝓝 (sphereAvgE g 0 ρ)) ∧ sphereAvgE g 0 ρ ≠ ⊤ := by
  have hM0 := unitSphereMeasure_univ_ne_zero hd
  have hint : ∀ n, Integrable (fun y : sphere (0 : EucSpace d) 1 => f n ((0 : EucSpace d) + ρ • (y : EucSpace d)))
      (unitSphereMeasure d) := fun n =>
    integrableOn_univ.1 ((hcont n).continuousOn.integrableOn_compact isCompact_univ)
  -- the spherical averages decrease, since the `f_n` decrease
  have hdecr : Antitone (fun n => sphereAvg (f n) 0 ρ) := fun m n hmn => by
    show sphereAvg (f n) 0 ρ ≤ sphereAvg (f m) 0 ρ
    unfold sphereAvg
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono (hint n) (hint m) fun y => hanti y hmn)
      (inv_nonneg.2 measureReal_nonneg)
  have hbound : ∫⁻ _y, ((C : ℝ) : EReal).toENNReal ∂unitSphereMeasure d ≠ ⊤ := by
    rw [lintegral_const, EReal.real_coe_toENNReal]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  -- the limit lies below `f_0`
  have hg : ∀ y : sphere (0 : EucSpace d) 1, g ((0 : EucSpace d) + ρ • (y : EucSpace d)) ≤ ((C : ℝ) : EReal) :=
    fun y => (le_of_tendsto' (hlim y) fun n => EReal.coe_le_coe_iff.2 (hanti y (Nat.zero_le n))).trans
      (EReal.coe_le_coe_iff.2 (hC y))
  have hPfin : ∫⁻ y, (g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d ≠ ⊤ :=
    ne_top_of_le_ne_top hbound (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (hg y))
  have hfinE : (((∫⁻ y, (g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) /
      unitSphereMeasure d univ : ℝ≥0∞) : EReal) ≠ ⊤ := by
    rw [Ne, EReal.coe_ennreal_eq_top_iff]
    exact ENNReal.div_ne_top hPfin hM0
  -- the positive parts decrease (monotone convergence, bounded by the first)
  have hPlim : Tendsto (fun n => ∫⁻ y, ((f n ((0 : EucSpace d) + ρ • (y : EucSpace d)) : ℝ) : EReal).toENNReal
      ∂unitSphereMeasure d) atTop
      (𝓝 (∫⁻ y, (g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d)) := by
    refine lintegral_tendsto_of_tendsto_of_antitone (fun n => ?_) (Eventually.of_forall fun y => ?_) ?_
      (Eventually.of_forall fun y => ?_)
    · exact (EReal.continuous_toENNReal.comp (continuous_coe_real_ereal.comp (hcont n))).measurable.aemeasurable
    · intro m n hmn
      exact EReal.toENNReal_le_toENNReal (EReal.coe_le_coe_iff.2 (hanti y hmn))
    · exact ne_top_of_le_ne_top hbound
        (lintegral_mono fun y => EReal.toENNReal_le_toENNReal (EReal.coe_le_coe_iff.2 (hC y)))
    · exact (EReal.continuous_toENNReal.tendsto _).comp (hlim y)
  -- the negative parts increase (monotone convergence)
  have hNlim : Tendsto (fun n => ∫⁻ y, (-((f n ((0 : EucSpace d) + ρ • (y : EucSpace d)) : ℝ) : EReal)).toENNReal
      ∂unitSphereMeasure d) atTop
      (𝓝 (∫⁻ y, (-g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone (fun n => ?_) (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · exact (EReal.continuous_toENNReal.comp (continuous_neg.comp
        (continuous_coe_real_ereal.comp (hcont n)))).measurable.aemeasurable
    · intro m n hmn
      exact EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 (EReal.coe_le_coe_iff.2 (hanti y hmn)))
    · exact (EReal.continuous_toENNReal.tendsto _).comp ((continuous_neg.tendsto _).comp (hlim y))
  refine ⟨hdecr, ?_, ?_⟩
  · have e : (fun n => (sphereAvg (f n) 0 ρ : EReal)) = fun n => sphereAvgE (fun x => (f n x : EReal)) 0 ρ :=
      funext fun n => (sphereAvgE_coe hd (hint n)).symm
    rw [e]
    simp only [sphereAvgE, sub_eq_add_neg]
    have hA := (continuous_coe_ennreal_ereal.tendsto _).comp (ENNReal.Tendsto.div_const hPlim (Or.inr hM0))
    have hB := (continuous_coe_ennreal_ereal.tendsto _).comp (ENNReal.Tendsto.div_const hNlim (Or.inr hM0))
    exact (EReal.continuousAt_add
      (p := ((((∫⁻ y, (g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) /
          unitSphereMeasure d univ : ℝ≥0∞) : EReal),
        -(((∫⁻ y, (-g ((0 : EucSpace d) + ρ • (y : EucSpace d))).toENNReal ∂unitSphereMeasure d) /
          unitSphereMeasure d univ : ℝ≥0∞) : EReal)))
      (Or.inl hfinE) (Or.inl (EReal.coe_ennreal_ne_bot _))).tendsto.comp
      (hA.prodMk_nhds ((continuous_neg.tendsto _).comp hB))
  · simp only [sphereAvgE, sub_eq_add_neg]
    refine ne_top_of_le_ne_top hfinE (add_le_of_nonpos_right ?_)
    rw [EReal.neg_le, neg_zero]
    exact EReal.coe_ennreal_nonneg _

/-- FILL: `-u` is lower semicontinuous where `u` is upper semicontinuous. -/
theorem lowerSemicontinuousOn_neg {s : Set (EucSpace d)} {u : EucSpace d → EReal} (h : UpperSemicontinuousOn u s) :
    LowerSemicontinuousOn (fun x => -u x) s := fun x hx y hy =>
  (h x hx (-y) (EReal.lt_neg_comm.1 hy)).mono fun _ hx' => EReal.lt_neg_comm.1 hx'

/-- Solution lines 858-862: `u_n = -Avg_{ε_n}(-u)`, `ε_n = 1/(n + 1)`, the ball averages of the superharmonic function
`-u` with the sign changed (chapter line 781 applied to `-u`). -/
noncomputable def negAvg (u : EucSpace d → EReal) (n : ℕ) (x : EucSpace d) : ℝ :=
  -eBallAvg (fun y => -u y) x (1 / ((n : ℝ) + 1))

variable {R₀ R₁ : ℝ} {u : EucSpace d → EReal}

/-- Solution lines 858-862: `u_n` is continuous on the smaller annulus (`Avg_ε(-u)` is continuous on `Ω_ε`, library
`continuousAt_eBallAvg_of_superharmonic`). -/
theorem continuousAt_negAvg (hd : 1 ≤ d) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u) (n : ℕ) {x : EucSpace d}
    (hx : x ∈ annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1))) : ContinuousAt (negAvg u n) x :=
  (LscRepresentative.continuousAt_eBallAvg_of_superharmonic hd (isOpen_annulus R₀ R₁) hsub Nat.one_div_pos_of_nat
    (closedBall_subset_annulus hx)).neg

/-- Solution lines 858-862: `u_n` is subharmonic on the smaller annulus (`l.averagesaresuperharmonic`, library
`isSuperharmonicAt_eBallAvg`, for `-u`). -/
theorem isSubharmonicOn_negAvg (hd : 1 ≤ d) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u) (n : ℕ) :
    IsSubharmonicOn (annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1))) fun x => (negAvg u n x : EReal) := by
  have h : (fun x => -((negAvg u n x : ℝ) : EReal)) =
      fun x => (eBallAvg (fun y => -u y) x (1 / ((n : ℝ) + 1)) : EReal) :=
    funext fun x => by rw [negAvg, EReal.coe_neg, neg_neg]
  show IsSuperharmonicOn _ (fun x => -((negAvg u n x : ℝ) : EReal))
  rw [h]
  exact ⟨fun _ _ => EReal.coe_ne_bot _, fun x hx => SmallBalls.isSuperharmonicAt_eBallAvg hd (isOpen_annulus R₀ R₁)
    Nat.one_div_pos_of_nat (closedBall_subset_annulus hx) hsub⟩

/-- Solution lines 858-862 and 864: the continuous case for each `u_n`: `t ↦ avg_{r(t)} u_n(0)` is convex on the
interval of parameters of the smaller annulus. -/
theorem convexOn_sphereAvg_negAvg (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u)
    (n : ℕ) : ConvexOn ℝ (paramSet d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)))
      (fun t => sphereAvg (negAvg u n) 0 (radius d t)) :=
  convexOn_sphereAvg_of_continuous hd (add_nonneg hR₀ Nat.one_div_pos_of_nat.le)
    (fun _ hx => (continuousAt_negAvg hd hsub n hx).continuousWithinAt) (isSubharmonicOn_negAvg hd hsub n)

/-- Solution lines 858-862, "decreasing": `u_n` decreases in `n` at the points `x` with `𝔹̄(x, ε_N) ⊂ Ω`, `n ≥ N`
(`t.lscrepresentative` (a), library `eBallAvg_antitone`, for `-u`). -/
theorem negAvg_antitone (hd : 1 ≤ d) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u) {N : ℕ} {x : EucSpace d}
    (hx : ∀ n ≥ N, closedBall x (1 / ((n : ℝ) + 1)) ⊆ annulus d R₀ R₁) :
    Antitone fun k => negAvg u (k + N) x := by
  intro k k' hkk'
  rcases hkk'.eq_or_lt with h | h
  · rw [h]
  have hlt : 1 / (((k' + N : ℕ) : ℝ) + 1) < 1 / (((k + N : ℕ) : ℝ) + 1) := by
    have h1 : ((k + N : ℕ) : ℝ) < ((k' + N : ℕ) : ℝ) := Nat.cast_lt.2 (by omega)
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
  simp only [negAvg, neg_le_neg_iff]
  exact LscRepresentativeThm.eBallAvg_antitone hd (isOpen_annulus R₀ R₁) hsub Nat.one_div_pos_of_nat hlt
    (hx (k + N) (by omega))

/-- Solution lines 858-862, "a decreasing limit": `u_n(x) → u(x)` (`l.approximationbylocalaverages`, library
`approximation_by_local_averages`, for the lower semicontinuous superharmonic function `-u`). -/
theorem tendsto_negAvg (hsub : IsSubharmonicOn (annulus d R₀ R₁) u)
    (husc : UpperSemicontinuousOn u (annulus d R₀ R₁)) (N : ℕ) {x : EucSpace d} (hx : x ∈ annulus d R₀ R₁) :
    Tendsto (fun k => (negAvg u (k + N) x : EReal)) atTop (𝓝 (u x)) := by
  have h := LscRepresentative.approximation_by_local_averages (isOpen_annulus R₀ R₁) (lowerSemicontinuousOn_neg husc)
    hsub hx
  have hε : Tendsto (fun k : ℕ => 1 / (((k + N : ℕ) : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_add_atTop_iff_nat (f := fun n : ℕ => 1 / ((n : ℝ) + 1)) N).2
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun _ => mem_Ioi.2 Nat.one_div_pos_of_nat⟩
  have h2 := (continuous_neg.tendsto _).comp (h.comp hε)
  rw [neg_neg] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, negAvg, EReal.coe_neg]

/-- Solution lines 858-864 at one parameter `t`: the spherical averages `avg_{r(t)} u_n(0)` decrease (for `n ≥ N`) to
`avg_{r(t)} u(0)` (with `sphereAvgE`), by the monotone convergence theorem (`tendsto_sphereAvgE_of_antitone`) applied
to `u_{k + N}` on the sphere `∂𝔹(0, r(t))`, `N` such that the sphere lies in the annulus of `u_N`; and
`avg_{r(t)} u(0) < +∞`. -/
theorem tendsto_sphereAvg_negAvg (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u)
    (husc : UpperSemicontinuousOn u (annulus d R₀ R₁)) {t : ℝ} (ht : t ∈ paramSet d R₀ R₁) :
    (∃ N : ℕ, Antitone fun k => sphereAvg (negAvg u (k + N)) 0 (radius d t)) ∧
      Tendsto (fun n => (sphereAvg (negAvg u n) 0 (radius d t) : EReal)) atTop (𝓝 (sphereAvgE u 0 (radius d t))) ∧
      sphereAvgE u 0 (radius d t) ≠ ⊤ := by
  obtain ⟨N, hN⟩ := (eventually_mem_paramSet ht).exists_forall_of_atTop
  have hρ0 : 0 ≤ radius d t := hR₀.trans ht.2.1.le
  have hsphn : ∀ n ≥ N, ∀ y : sphere (0 : EucSpace d) 1, (0 : EucSpace d) + radius d t • (y : EucSpace d) ∈
      annulus d (R₀ + 1 / ((n : ℝ) + 1)) (R₁ - 1 / ((n : ℝ) + 1)) := fun n hn y =>
    mem_annulus.2 (by rw [norm_zero_add_smul hρ0 y]; exact ⟨(hN n hn).2.1, (hN n hn).2.2⟩)
  have hmem : ∀ y : sphere (0 : EucSpace d) 1, (0 : EucSpace d) + radius d t • (y : EucSpace d) ∈ annulus d R₀ R₁ :=
    fun y => closedBall_subset_annulus (hsphn N le_rfl y) (mem_closedBall_self Nat.one_div_pos_of_nat.le)
  have hcont : ∀ k, Continuous fun y : sphere (0 : EucSpace d) 1 =>
      negAvg u (k + N) ((0 : EucSpace d) + radius d t • (y : EucSpace d)) := fun k =>
    continuous_iff_continuousAt.2 fun y => (continuousAt_negAvg hd hsub (k + N) (hsphn (k + N) (by omega) y)).comp
      (f := fun y : sphere (0 : EucSpace d) 1 => (0 : EucSpace d) + radius d t • (y : EucSpace d))
      (by fun_prop : Continuous fun y : sphere (0 : EucSpace d) 1 =>
        (0 : EucSpace d) + radius d t • (y : EucSpace d)).continuousAt
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (hcont 0).continuousOn
  have key := tendsto_sphereAvgE_of_antitone hd (f := fun k => negAvg u (k + N)) (g := u) (C := C) hcont
    (fun y => negAvg_antitone hd hsub fun n hn => closedBall_subset_annulus (hsphn n hn y))
    (fun y => (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC y (mem_univ y)))
    (fun y => tendsto_negAvg hsub husc N (hmem y))
  exact ⟨⟨N, key.1⟩,
    (tendsto_add_atTop_iff_nat (f := fun n => (sphereAvg (negAvg u n) 0 (radius d t) : EReal)) N).1 key.2.1, key.2.2⟩

/-- FILL: `c m < +∞` for real `c ≥ 0` and `m < +∞` in `[-∞, +∞]`. -/
theorem coe_mul_ne_top {c : ℝ} {m : EReal} (hc : 0 ≤ c) (hm : m ≠ ⊤) : (c : EReal) * m ≠ ⊤ := by
  intro h
  rcases (EReal.mul_eq_top _ _).1 h with h | h | h | h
  · exact EReal.coe_ne_bot _ h.1
  · exact (not_lt.2 (EReal.coe_nonneg.2 hc)) h.1
  · exact EReal.coe_ne_top _ h.1
  · exact hm h.2

/-- `x.convexity` (b), and (a) for `R₀ = 0` (solution lines 819-865): for `u` subharmonic and upper semicontinuous on
the annulus `𝔹(0, R₁) ∖ 𝔹̄(0, R₀)`, `0 ≤ R₀`, the spherical average `t ↦ avg_{r(t)} u(0)` (`sphereAvgE`, with values
in `[-∞, +∞)`) is convex on the interval of the parameters `t` with `R₀ < r(t) < R₁`. The inequality for `u_n`
(`convexOn_sphereAvg_negAvg`) passes to the limit (line 864) by `tendsto_sphereAvg_negAvg` at the three parameters. -/
theorem convexity_sphereAvgE (hd : 1 ≤ d) (hR₀ : 0 ≤ R₀) (hsub : IsSubharmonicOn (annulus d R₀ R₁) u)
    (husc : UpperSemicontinuousOn u (annulus d R₀ R₁)) :
    ∀ s ∈ paramSet d R₀ R₁, ∀ t ∈ paramSet d R₀ R₁, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      sphereAvgE u 0 (radius d (a * s + b * t)) ≤
        (a : EReal) * sphereAvgE u 0 (radius d s) + (b : EReal) * sphereAvgE u 0 (radius d t) := by
  intro s hs t ht a b ha hb hab
  have hτ : a * s + b * t ∈ paramSet d R₀ R₁ := convex_paramSet hd R₀ R₁ hs ht ha hb hab
  have hls := tendsto_sphereAvg_negAvg hd hR₀ hsub husc hs
  have hlt := tendsto_sphereAvg_negAvg hd hR₀ hsub husc ht
  have hle : ∀ᶠ n : ℕ in atTop, (sphereAvg (negAvg u n) 0 (radius d (a * s + b * t)) : EReal) ≤
      (a : EReal) * (sphereAvg (negAvg u n) 0 (radius d s) : EReal) +
        (b : EReal) * (sphereAvg (negAvg u n) 0 (radius d t) : EReal) := by
    filter_upwards [eventually_mem_paramSet hs, eventually_mem_paramSet ht] with n hns hnt
    have h := (convexOn_sphereAvg_negAvg hd hR₀ hsub n).2 hns hnt ha hb hab
    simp only [smul_eq_mul] at h
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 h
  have h1 := EReal.Tendsto.const_mul hls.2.1 (a := (a : EReal)) (Or.inl (EReal.coe_ne_bot a))
    (Or.inl (EReal.coe_ne_top a))
  have h2 := EReal.Tendsto.const_mul hlt.2.1 (a := (b : EReal)) (Or.inl (EReal.coe_ne_bot b))
    (Or.inl (EReal.coe_ne_top b))
  exact le_of_tendsto_of_tendsto (tendsto_sphereAvg_negAvg hd hR₀ hsub husc hτ).2.1
    ((EReal.continuousAt_add
      (p := ((a : EReal) * sphereAvgE u 0 (radius d s), (b : EReal) * sphereAvgE u 0 (radius d t)))
      (Or.inl (coe_mul_ne_top ha hls.2.2)) (Or.inr (coe_mul_ne_top hb hlt.2.2))).tendsto.comp
      (h1.prodMk_nhds h2)) hle

end LaplacianGrowth.Continuum.ExercisesConvexity
