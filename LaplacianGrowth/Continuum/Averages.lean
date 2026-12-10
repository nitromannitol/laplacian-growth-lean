import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.PoissonBall
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.SphereAverage

/-!
# Monotonicity of the averages and limits of superharmonic functions (`chapter-continuous-potential-theory.tex`, 65beea4)

`l.monotonicityofaverages` (statement lines 615-623, proof lines 625-632) and `l.limitsuperharmonic` (statement lines
636-641, proof lines 643-647). Map of the Lean names to the book (FILL = a step the book leaves to the reader):

* `exists_harmonic_minorant` (line 626, "By Corollary `c.poisson-ball` there is a continuous function `h` on `B̄` that is
  harmonic on `B`, agrees with `u` on `∂B`, and satisfies `h(x) = avg_R u(x)`. By Lemma `l.minimumprinciple`(b) we have
  `h ≤ u` on `B̄`"): `PoissonBall.exists_dirichlet_ball` and `minimumPrinciple_majorize`, for the ball `B = 𝔹(x, ρ)`.
  FILL: the hypotheses of `l.minimumprinciple`(b) on `B`: `u` is lower semicontinuous on `B̄` (it is continuous on `Ω ⊃ B̄`),
  superharmonic in `B` (`IsSuperharmonicOn.mono`), and the boundary of the open ball lies in the sphere `∂𝔹(x, ρ)` where `h = u`.
* `sphereAvg_le_center` (line 629, "The same argument applied to the harmonic extension of `u|_{∂𝔹(x,r)}` shows that
  `avg_r u(x) ≤ u(x)`": `avg_ρ u(x) = h(x) ≤ u(x)`, `h` of `exists_harmonic_minorant`) and `ballAvg_le_center`
  (line 631, the second inequality for `Avg`, through the mixture of spheres `ballAvg_le_of_sphereAvg_le`, line 631).
* `sphereAvg_le_sphereAvg` (line 627, "Hence by the mean value property for spheres, Lemma `l.allballsmeanvalue`, applied in
  `B`, we have `avg_R u(x) = h(x) = avg_r h(x) ≤ avg_r u(x)`": `AllBalls.sphereAvg_eq_of_isMVHarmonicOn` in `B`, then
  `h ≤ u` on the sphere `∂𝔹(x, r)`, `sphereAvg_mono`). The sphere average of a pointwise smaller function is smaller
  (`sphereAvg_mono`, FILL).
* `ballAvg_le_ballAvg` (line 631, "By `eq:mixtureofspheres` the inequalities for `Avg` follow from the inequalities for
  `avg`"). FILL, the book gives no detail: by `ballAvg_eq_mixtureOfSpheres` and the substitution `ρ = t s`
  (`ballAvg_eq_integral_scaled`), `Avg_t u(x) = d ∫_0^1 s^{d-1} avg_{ts} u(x) ds`, and `avg_{Rs} u(x) ≤ avg_{rs} u(x)` for
  `r < R` and `0 < s < 1` is the first inequality (`intervalIntegral.integral_mono_on_of_le_Ioo`).
* `limit_superharmonic` (lines 643-647). Continuity of the limit on `Ω` (line 644, "Since `u` is a uniform limit of
  continuous functions on compact subsets of `Ω`, we see that `u` is continuous"): `TendstoUniformlyOn.continuousOn` on the
  compact ball `𝔹̄(x, ε) ⊂ Ω`, which lies in `Ω_n` for all large `n` (`exists_subset_of_isCompact`, FILL: the compactness
  argument "for all sufficiently large `n`", line 644). The mean value inequality (lines 644-646): `y ∈ Ω`, `ρ > 0` with
  `𝔹̄(y, ρ) ⊂ Ω`; `𝔹̄(y, ρ) ⊂ Ω_n` for large `n`; `Avg_ρ u_n(y) ≤ u_n(y)` (`ballAvg_le_center`); "integration can be
  interchanged with uniform limits" is `tendsto_setAverage_ball` (FILL: the dominated convergence theorem with the bound
  `|v| + 1`, eventually valid by uniform convergence); the inequality passes to the limit (`le_of_tendsto_of_tendsto`).
  FILL: the definition `IsSuperharmonicAt` asks the inequality for the balls inside a neighbourhood `W` of the point only,
  so `W = 𝔹(x, ε)` with `𝔹̄(x, ε) ⊂ Ω`: every ball `𝔹(y, ρ) ⊂ W` has `𝔹̄(y, ρ) ⊂ 𝔹̄(x, ε) ⊂ Ω`; and `u ∈ L¹(W)` because `u`
  is continuous on the compact `𝔹̄(x, ε)`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.Averages

variable {d : ℕ}

/-! ### The spherical average of a pointwise smaller function -/

/-- FILL (line 627, "`avg_r h(x) ≤ avg_r u(x)`" from `h ≤ u`): the spherical average is monotone in the function, for
functions continuous on a closed ball `𝔹̄(x, R)` and `|r| ≤ R`. -/
theorem sphereAvg_mono {u v : EucSpace d → ℝ} {x : EucSpace d} {R r : ℝ} (hu : ContinuousOn u (closedBall x R))
    (hv : ContinuousOn v (closedBall x R)) (hr : |r| ≤ R) (huv : ∀ y ∈ closedBall x R, u y ≤ v y) :
    sphereAvg u x r ≤ sphereAvg v x r := by
  unfold sphereAvg
  rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono (integrable_comp_sphere hu hr) (integrable_comp_sphere hv hr)
    fun y => huv _ ?_) (inv_nonneg.2 measureReal_nonneg)
  rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere y, mul_one, Real.norm_eq_abs]
  exact hr

/-! ### The harmonic function with the boundary values of `u` on a ball -/

/-- Line 626, "By Corollary `c.poisson-ball` there is a continuous function `h` on `B̄` that is harmonic on `B`, agrees
with `u` on `∂B`, and satisfies `h(x) = avg_R u(x)`. By Lemma `l.minimumprinciple`(b) we have `h ≤ u` on `B̄`", for
`B = 𝔹(x, ρ)` with `𝔹̄(x, ρ) ⊂ Ω`, `u` superharmonic and continuous on `Ω`. -/
theorem exists_harmonic_minorant (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) (hcont : ContinuousOn u Ω) {x : EucSpace d} {ρ : ℝ}
    (hρ : 0 < ρ) (hxρ : closedBall x ρ ⊆ Ω) :
    ∃ h : EucSpace d → ℝ, ContinuousOn h (closedBall x ρ) ∧ IsMVHarmonicOn (ball x ρ) h ∧
      (∀ y ∈ sphere x ρ, h y = u y) ∧ h x = sphereAvg u x ρ ∧ ∀ y ∈ closedBall x ρ, h y ≤ u y := by
  obtain ⟨h, hhc, hhh, hhb, hhx, -⟩ :=
    PoissonBall.exists_dirichlet_ball hd x hρ (F := u) (hcont.mono (sphere_subset_closedBall.trans hxρ))
  refine ⟨h, hhc, hhh, hhb, hhx, ?_⟩
  have hcl : closure (ball x ρ) ⊆ closedBall x ρ := closure_ball_subset_closedBall
  have hlsc : LowerSemicontinuousOn (fun y => (u y : EReal)) (closure (ball x ρ)) :=
    (continuous_coe_real_ereal.comp_continuousOn (hcont.mono (hcl.trans hxρ))).lowerSemicontinuousOn
  have key := minimumPrinciple_majorize hd isBounded_ball isOpen_ball (u := fun y => (u y : EReal))
    (fun _ _ => EReal.coe_ne_bot _) hlsc (hsup.mono (ball_subset_closedBall.trans hxρ)) hhh (hhc.mono hcl)
    (fun y hy => EReal.coe_le_coe_iff.2 (hhb y (frontier_ball_subset_sphere hy)).le)
  intro y hy
  rw [← closure_ball x hρ.ne'] at hy
  exact EReal.coe_le_coe_iff.1 (key y hy)

/-! ### The second inequality `avg_r u(x) ≤ u(x)` and the first, `avg_R u(x) ≤ avg_r u(x)` -/

/-- Line 629, "The same argument applied to the harmonic extension of `u|_{∂𝔹(x,r)}` shows that `avg_r u(x) ≤ u(x)`": for
`u` superharmonic and continuous on `Ω` and `𝔹̄(x, ρ) ⊂ Ω`, `avg_ρ u(x) ≤ u(x)`. -/
theorem sphereAvg_le_center (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) (hcont : ContinuousOn u Ω) {x : EucSpace d} {ρ : ℝ}
    (hρ : 0 < ρ) (hxρ : closedBall x ρ ⊆ Ω) : sphereAvg u x ρ ≤ u x := by
  obtain ⟨h, -, -, -, hhx, hle⟩ := exists_harmonic_minorant hd hsup hcont hρ hxρ
  rw [← hhx]
  exact hle x (mem_closedBall_self hρ.le)

/-- Line 627, "`avg_R u(x) = h(x) = avg_r h(x) ≤ avg_r u(x)`", the first inequality of the lemma, for `0 < r < R` with
`𝔹̄(x, R) ⊂ Ω`. -/
theorem sphereAvg_le_sphereAvg (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) (hcont : ContinuousOn u Ω) {x : EucSpace d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hxR : closedBall x R ⊆ Ω) : sphereAvg u x R ≤ sphereAvg u x r := by
  obtain ⟨h, hhc, hhh, -, hhx, hle⟩ := exists_harmonic_minorant hd hsup hcont (hr.trans hrR) hxR
  have hmean : sphereAvg h x r = h x :=
    AllBalls.sphereAvg_eq_of_isMVHarmonicOn hd isOpen_ball hhh (closedBall_subset_ball hrR) hr le_rfl
  have hxr : closedBall x R ⊆ Ω := hxR
  calc sphereAvg u x R = h x := hhx.symm
    _ = sphereAvg h x r := hmean.symm
    _ ≤ sphereAvg u x r := sphereAvg_mono hhc (hcont.mono hxr) (by rw [abs_of_pos hr]; exact hrR.le) hle

/-! ### The inequalities for the ball averages -/

/-- Line 631, the second inequality for `Avg`, `Avg_ρ u(x) ≤ u(x)`, from `avg_s u(x) ≤ u(x)` for `0 < s < ρ` and the mixture
of spheres `eq:mixtureofspheres` (`ballAvg_le_of_sphereAvg_le`). -/
theorem ballAvg_le_center (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) (hcont : ContinuousOn u Ω) {x : EucSpace d} {ρ : ℝ}
    (hρ : 0 < ρ) (hxρ : closedBall x ρ ⊆ Ω) : ⨍ y in ball x ρ, u y ≤ u x :=
  ballAvg_le_of_sphereAvg_le hd hρ (hcont.mono hxρ) fun _ hs =>
    sphereAvg_le_center hd hsup hcont hs.1 ((closedBall_subset_closedBall hs.2.le).trans hxρ)

/-- FILL for line 631, "By `eq:mixtureofspheres`": the substitution `ρ = t s` in the mixture of spheres,
`Avg_t u(x) = d ∫_0^1 s^{d-1} avg_{ts} u(x) ds`. -/
theorem ballAvg_eq_integral_scaled (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {t : ℝ} (ht : 0 < t)
    (hu : ContinuousOn u (closedBall x t)) :
    ⨍ y in ball x t, u y = d * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * sphereAvg u x (t * s) := by
  have hd0 : d ≠ 0 := by omega
  rw [ballAvg_eq_mixtureOfSpheres hd ht hu, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.le]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun ρ : ℝ => ρ ^ (d - 1) * sphereAvg u x ρ) (a := 0) (b := 1) ht.ne'
  simp only [mul_zero, mul_one, smul_eq_mul] at hsub
  have hsc : ∀ s : ℝ, (t * s) ^ (d - 1) * sphereAvg u x (t * s) = t ^ (d - 1) * (s ^ (d - 1) * sphereAvg u x (t * s)) :=
    fun s => by rw [mul_pow, mul_assoc]
  simp only [hsc, intervalIntegral.integral_const_mul] at hsub
  have hint : ∫ ρ in (0 : ℝ)..t, ρ ^ (d - 1) * sphereAvg u x ρ =
      t ^ d * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * sphereAvg u x (t * s) := by
    have h1 : ∫ ρ in (0 : ℝ)..t, ρ ^ (d - 1) * sphereAvg u x ρ =
        t * (t ^ (d - 1) * ∫ s in (0 : ℝ)..1, s ^ (d - 1) * sphereAvg u x (t * s)) := by
      rw [hsub]; field_simp
    rw [h1, ← mul_assoc, mul_pow_sub_one hd0]
  rw [hint]
  have htd : t ^ d ≠ 0 := (pow_pos ht d).ne'
  field_simp

/-- FILL for line 631: the integrand `s ↦ s^{d-1} avg_{ts} u(x)` of `ballAvg_eq_integral_scaled` is integrable on `(0, 1)`,
by the substitution from the integrability on `(0, t)` of the mixture of spheres (`setIntegral_ball_polar`). -/
theorem intervalIntegrable_scaled (hd : 1 ≤ d) {u : EucSpace d → ℝ} {x : EucSpace d} {t : ℝ} (ht : 0 < t)
    (hu : ContinuousOn u (closedBall x t)) :
    IntervalIntegrable (fun s : ℝ => s ^ (d - 1) * sphereAvg u x (t * s)) volume 0 1 := by
  have h0 : IntervalIntegrable (fun ρ : ℝ => ρ ^ (d - 1) * sphereAvg u x ρ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).2 (setIntegral_ball_polar hd hu).1
  have h1 := h0.comp_mul_left (c := t)
  rw [zero_div, div_self ht.ne'] at h1
  have hsc : ∀ s : ℝ, s ^ (d - 1) * sphereAvg u x (t * s) =
      (t ^ (d - 1))⁻¹ * ((t * s) ^ (d - 1) * sphereAvg u x (t * s)) := fun s => by
    have : t ^ (d - 1) ≠ 0 := (pow_pos ht _).ne'
    rw [mul_pow]; field_simp
  simp only [hsc]
  exact h1.const_mul _

/-- Line 631, the first inequality for `Avg`, `Avg_R u(x) ≤ Avg_r u(x)` for `0 < r < R` with `𝔹̄(x, R) ⊂ Ω`: by
`ballAvg_eq_integral_scaled`, `Avg_t u(x) = d ∫_0^1 s^{d-1} avg_{ts} u(x) ds`, and `avg_{Rs} u(x) ≤ avg_{rs} u(x)`. -/
theorem ballAvg_le_ballAvg (hd : 1 ≤ d) {Ω : Set (EucSpace d)} {u : EucSpace d → ℝ}
    (hsup : IsSuperharmonicOn Ω (fun y => (u y : EReal))) (hcont : ContinuousOn u Ω) {x : EucSpace d} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hxR : closedBall x R ⊆ Ω) : ⨍ y in ball x R, u y ≤ ⨍ y in ball x r, u y := by
  have hR : 0 < R := hr.trans hrR
  have hxr : closedBall x r ⊆ Ω := (closedBall_subset_closedBall hrR.le).trans hxR
  rw [ballAvg_eq_integral_scaled hd hR (hcont.mono hxR), ballAvg_eq_integral_scaled hd hr (hcont.mono hxr)]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (intervalIntegrable_scaled hd hR (hcont.mono hxR)) (intervalIntegrable_scaled hd hr (hcont.mono hxr))
    fun s hs => ?_) (Nat.cast_nonneg d)
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hs.1.le _)
  have hrs : 0 < r * s := mul_pos hr hs.1
  have hrsRs : r * s < R * s := mul_lt_mul_of_pos_right hrR hs.1
  have hRs : closedBall x (R * s) ⊆ Ω :=
    (closedBall_subset_closedBall (by nlinarith [hs.2, hR])).trans hxR
  exact sphereAvg_le_sphereAvg hd hsup hcont hrs hrsRs hRs

/-! ### Limits of superharmonic functions -/

/-- FILL (line 644, "`𝔹̄(y, ρ) ⊂ Ω_n` for all sufficiently large `n`"): a compact subset of `Ω = ⋃ Ω_n`, `Ω_n ↑`, open, lies
in `Ω_n` for all large `n`. -/
theorem exists_subset_of_isCompact {Ωn : ℕ → Set (EucSpace d)} (hopen : ∀ n, IsOpen (Ωn n)) (hmono : Monotone Ωn)
    {K : Set (EucSpace d)} (hK : IsCompact K) (hKsub : K ⊆ ⋃ n, Ωn n) : ∃ N, ∀ n, N ≤ n → K ⊆ Ωn n := by
  obtain ⟨N, hN⟩ := hK.elim_directed_cover Ωn hopen hKsub hmono.directed_le
  exact ⟨N, fun n hn => hN.trans (hmono hn)⟩

/-- FILL (line 644, "integration can be interchanged with uniform limits"): if `u_n → v` uniformly on a compact set `K`, the
`u_n` are eventually continuous on `K` and `v` is continuous on `K`, then `⨍_{𝔹(y, ρ)} u_n → ⨍_{𝔹(y, ρ)} v` for every ball
`𝔹(y, ρ) ⊂ K`: dominated convergence with the bound `|v| + 1`. -/
theorem tendsto_setAverage_ball {u : ℕ → EucSpace d → ℝ} {v : EucSpace d → ℝ} {K : Set (EucSpace d)}
    (hK : IsCompact K) (hconv : TendstoUniformlyOn u v atTop K) (hucont : ∀ᶠ n in atTop, ContinuousOn (u n) K)
    {y : EucSpace d} {ρ : ℝ} (hball : ball y ρ ⊆ K) :
    Tendsto (fun n => ⨍ z in ball y ρ, u n z) atTop (𝓝 (⨍ z in ball y ρ, v z)) := by
  have hvcont : ContinuousOn v K := hconv.continuousOn hucont.frequently
  simp only [setAverage_eq]
  refine Tendsto.const_smul ?_ _
  have hbound : IntegrableOn (fun z => ‖v z‖ + 1) (ball y ρ) :=
    ((hvcont.norm.add continuousOn_const).integrableOn_compact hK).mono_set hball
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖v z‖ + 1) ?_ ?_ hbound ?_
  · filter_upwards [hucont] with n hn
    exact (hn.mono hball).aestronglyMeasurable measurableSet_ball
  · have h1 : ∀ᶠ n in atTop, ∀ z ∈ K, dist (v z) (u n z) < 1 :=
      (Metric.tendstoUniformlyOn_iff.1 hconv) 1 one_pos
    filter_upwards [h1] with n hn
    refine (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => ?_)
    have := hn z (hball hz)
    rw [dist_eq_norm] at this
    calc ‖u n z‖ = ‖v z - (v z - u n z)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v z‖ + ‖v z - u n z‖ := norm_sub_le _ _
      _ ≤ ‖v z‖ + 1 := by linarith
  · exact (ae_restrict_iff' measurableSet_ball).2 (.of_forall fun z hz => hconv.tendsto_at (hball hz))

/-- `l.limitsuperharmonic` (lines 636-647): let `Ω_n ↑ Ω` be open sets, `u_n` superharmonic and continuous in `Ω_n`, and
`u_n → v` uniformly on compact subsets of `Ω`; then `v` is superharmonic and continuous in `Ω`. -/
theorem limit_superharmonic (hd : 1 ≤ d) {Ωn : ℕ → Set (EucSpace d)} {Ω : Set (EucSpace d)}
    (hopen : ∀ n, IsOpen (Ωn n)) (hmono : Monotone Ωn) (hunion : (⋃ n, Ωn n) = Ω) {u : ℕ → EucSpace d → ℝ}
    {v : EucSpace d → ℝ}
    (hu : ∀ n, IsSuperharmonicOn (Ωn n) (fun y => (u n y : EReal)) ∧ ContinuousOn (u n) (Ωn n))
    (hconv : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u v atTop K) :
    IsSuperharmonicOn Ω (fun y => (v y : EReal)) ∧ ContinuousOn v Ω := by
  have hΩ : IsOpen Ω := hunion ▸ isOpen_iUnion hopen
  -- on a compact `K ⊂ Ω`, the `u_n` are eventually continuous
  have hucont : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in atTop, ContinuousOn (u n) K := by
    intro K hKΩ hK
    obtain ⟨N, hN⟩ := exists_subset_of_isCompact hopen hmono hK (hunion ▸ hKΩ)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (hu n).2.mono (hN n hn)
  -- a small closed ball around each point of `Ω`
  have hsmall : ∀ x ∈ Ω, ∃ ε : ℝ, 0 < ε ∧ closedBall x ε ⊆ Ω := by
    intro x hx
    obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
    exact ⟨ε / 2, half_pos hε, (closedBall_subset_ball (half_lt_self hε)).trans hεΩ⟩
  -- `v` is continuous on `Ω`
  have hvcont : ContinuousOn v Ω := by
    intro x hx
    obtain ⟨ε, hε, hεΩ⟩ := hsmall x hx
    have hK := isCompact_closedBall x ε
    have hvK : ContinuousOn v (closedBall x ε) := (hconv _ hεΩ hK).continuousOn (hucont _ hεΩ hK).frequently
    exact (hvK.continuousAt (closedBall_mem_nhds x hε)).continuousWithinAt
  refine ⟨⟨fun _ _ => EReal.coe_ne_bot _, fun x hx => ?_⟩, hvcont⟩
  obtain ⟨ε, hε, hεΩ⟩ := hsmall x hx
  refine ⟨ball x ε, ball_mem_nhds x hε, ⟨.of_forall fun _ => ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, ?_⟩, ?_⟩
  · simp only [EReal.toReal_coe]
    exact ((hvcont.mono hεΩ).integrableOn_compact (isCompact_closedBall x ε)).mono_set ball_subset_closedBall
  · intro y ρ hρ hsub
    -- `𝔹̄(y, ρ) ⊂ 𝔹̄(x, ε) ⊂ Ω`
    have hyρ : closedBall y ρ ⊆ Ω := by
      rw [← closure_ball y hρ.ne']
      exact (closure_mono hsub).trans (closure_ball_subset_closedBall.trans hεΩ)
    have hK := isCompact_closedBall y ρ
    obtain ⟨N, hN⟩ := exists_subset_of_isCompact hopen hmono hK (hunion ▸ hyρ)
    have hconvK := hconv _ hyρ hK
    have hlim := tendsto_setAverage_ball hK hconvK (hucont _ hyρ hK) (ball_subset_closedBall (x := y) (ε := ρ))
    have hlimy : Tendsto (fun n => u n y) atTop (𝓝 (v y)) := hconvK.tendsto_at (mem_closedBall_self hρ.le)
    have hle : ⨍ z in ball y ρ, v z ≤ v y :=
      le_of_tendsto_of_tendsto hlim hlimy (eventually_atTop.2 ⟨N, fun n hn =>
        ballAvg_le_center hd (hu n).1 (hu n).2 hρ (hN n hn)⟩)
    simp only [eBallAvg, EReal.toReal_coe]
    exact EReal.coe_le_coe_iff.2 hle

end LaplacianGrowth.Continuum.Averages
