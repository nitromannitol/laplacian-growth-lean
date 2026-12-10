import LaplacianGrowth.Continuum.AllBalls
import LaplacianGrowth.Continuum.MinimumPrinciple

/-!
# `t.harnackprinciple`: the Harnack principle (`chapter-continuous-potential-theory.tex`, book pin `65beea4`)

Theorem `t.harnackprinciple` (statement line 654, proof lines 657-675): let `(u_n)` be uniformly bounded harmonic functions
that converge pointwise in an open set `Ω ⊂ ℝ^d`; then the convergence is uniform on compact subsets of `Ω`, and the limit
is harmonic in `Ω`. The proof is the book's, in the book's order. Map of the Lean names to the book (FILL = a step the book
leaves to the reader; the limit `u` of the book is written `v`):

* Lines 658-659, "`|u_n| ≤ M` for all `n`, and `u = lim u_n`, which is Borel with `|u| ≤ M`": `abs_le_of_tendsto`
  (`|v| ≤ M` on `Ω`) and `aestronglyMeasurable_limit` (a limit of functions continuous on `Ω` is measurable on every
  measurable subset of `Ω`; FILL: the continuity of the harmonic `u_n`, `IsMVHarmonicOn.contDiffOn`, is
  `t.harmonicsmooth`; the measurability is only needed on the sets where the averages are taken).
* Lines 659-662, "If `𝔹̄(y, ρ) ⊂ Ω`, then `u_n(y) = Avg_ρ u_n(y)` by Lemma `l.allballsmeanvalue`, and
  `Avg_ρ u_n(y) → Avg_ρ u(y)` by the dominated convergence theorem, so `u(y) = Avg_ρ u(y)`": `tendsto_ballAvg` (dominated
  convergence on `𝔹(y, ρ)` with the constant bound `M`) and `eq_ballAvg_limit` (`AllBalls.ballAvg_eq_of_isMVHarmonicOn`,
  uniqueness of the limit).
* Line 662, "Thus `u` is harmonic in `Ω`": `isMVHarmonicOn_limit`. FILL: `IsMVHarmonicAt` asks a neighbourhood `U` of `x` with
  `u ∈ L¹(U)` and the mean value property for the balls `𝔹(y, r) ⊂ U`; `U = 𝔹(x, ε)` with `𝔹̄(x, ε) ⊂ Ω`, `u ∈ L¹(U)`
  because `u` is measurable and bounded by `M` on the ball (`integrableOn_of_abs_le`), and `𝔹̄(y, r) ⊂ 𝔹̄(x, ε) ⊂ Ω` for
  `𝔹(y, r) ⊂ 𝔹(x, ε)`.
* Lines 664-674, the uniform convergence on a compact `K ⊂ Ω`: `tendstoUniformlyOn_of_isCompact`. The radius `ρ` with
  `K_ρ ⊂ Ω` is `IsCompact.exists_cthickening_subset_open` (`K_ρ` is `cthickening ρ K`, FILL: `K_ρ` is compact,
  `IsCompact.cthickening`, which is the book's "bounded set `K_ρ`" and makes `K_ρ` closed and of finite measure);
  `u_n(y) - u(y) = Avg_ρ(u_n - u)(y)` for `y ∈ K` (line 666) is `l.allballsmeanvalue` for `u_n` and `eq_ballAvg_limit` for `u`;
  the bound by `(ω_d ρ^d)⁻¹ ∫_{K_ρ} |u_n - u|` (line 669) uses `volume.real 𝔹(y, ρ) = ω_d ρ^d` (`volume_real_ball`) and
  `𝔹(y, ρ) ⊂ K_ρ`; the convergence to `0` (lines 670, 673-674) is dominated convergence with the bound `2M` on `K_ρ`. FILL:
  from the bound to `TendstoUniformlyOn`, `Metric.tendstoUniformlyOn_iff`.
-/

open MeasureTheory Filter Topology Set Metric

namespace LaplacianGrowth.Continuum.HarnackPrinciple

variable {d : ℕ} {Ω : Set (EucSpace d)} {u : ℕ → EucSpace d → ℝ} {v : EucSpace d → ℝ} {M : ℝ}

/-- Line 659, "`|u| ≤ M`": the pointwise limit of functions bounded by `M` on `Ω` is bounded by `M` on `Ω`. -/
theorem abs_le_of_tendsto (hM : ∀ n, ∀ x ∈ Ω, |u n x| ≤ M)
    (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) {x : EucSpace d} (hx : x ∈ Ω) : |v x| ≤ M :=
  le_of_tendsto (hlim x hx).abs (Eventually.of_forall fun n => hM n x hx)

/-- Line 659, "`u` is Borel": the pointwise limit on `Ω` of functions continuous on `Ω` is almost everywhere strongly
measurable on every measurable subset `S` of `Ω`. -/
theorem aestronglyMeasurable_limit (hcont : ∀ n, ContinuousOn (u n) Ω)
    (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) {S : Set (EucSpace d)} (hS : MeasurableSet S)
    (hSΩ : S ⊆ Ω) : AEStronglyMeasurable v (volume.restrict S) :=
  aestronglyMeasurable_of_tendsto_ae atTop (fun n => ((hcont n).mono hSΩ).aestronglyMeasurable hS)
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => hlim x (hSΩ hx)))

/-- FILL (a measurable function bounded by `M` is integrable on a measurable set of finite measure; used for `u_n`, `u` and
`u_n - u` on the balls and on `K_ρ`). -/
theorem integrableOn_of_abs_le {f : EucSpace d → ℝ} {S : Set (EucSpace d)} (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) (hf : AEStronglyMeasurable f (volume.restrict S)) (hb : ∀ x ∈ S, |f x| ≤ M) :
    IntegrableOn f S :=
  Integrable.mono' (integrableOn_const hfin) hf
    ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx))

/-- Line 661, "`Avg_ρ u_n(y) → Avg_ρ u(y)` by the dominated convergence theorem": if the `u_n` are continuous on `Ω`, bounded
by `M` and converge pointwise to `v` on `Ω`, and `𝔹̄(y, ρ) ⊂ Ω`, then `⨍_{𝔹(y, ρ)} u_n → ⨍_{𝔹(y, ρ)} v`. -/
theorem tendsto_ballAvg (hcont : ∀ n, ContinuousOn (u n) Ω) (hM : ∀ n, ∀ x ∈ Ω, |u n x| ≤ M)
    (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) {y : EucSpace d} {ρ : ℝ} (hyρ : closedBall y ρ ⊆ Ω) :
    Tendsto (fun n => ⨍ z in ball y ρ, u n z) atTop (𝓝 (⨍ z in ball y ρ, v z)) := by
  have hsub : ball y ρ ⊆ Ω := ball_subset_closedBall.trans hyρ
  simp only [setAverage_eq]
  refine Tendsto.const_smul ?_ _
  refine tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((hcont n).mono hsub).aestronglyMeasurable measurableSet_ball) (integrableOn_const measure_ball_lt_top.ne)
    (fun n => ?_) ?_
  · refine (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => ?_)
    rw [Real.norm_eq_abs]
    exact hM n z (hsub hz)
  · exact (ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => hlim z (hsub hz))

/-- Lines 659-662, "If `𝔹̄(y, ρ) ⊂ Ω`, then `u_n(y) = Avg_ρ u_n(y)` by Lemma `l.allballsmeanvalue`, and
`Avg_ρ u_n(y) → Avg_ρ u(y)` by the dominated convergence theorem, so `u(y) = Avg_ρ u(y)`". -/
theorem eq_ballAvg_limit (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ∀ n, IsMVHarmonicOn Ω (u n))
    (hM : ∀ n, ∀ x ∈ Ω, |u n x| ≤ M) (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {y : EucSpace d} {ρ : ℝ} (hρ : 0 < ρ) (hyρ : closedBall y ρ ⊆ Ω) : v y = ⨍ z in ball y ρ, v z := by
  have hcont : ∀ n, ContinuousOn (u n) Ω := fun n => ((hu n).contDiffOn hd).continuousOn
  have h1 := tendsto_ballAvg hcont hM hlim hyρ
  have h2 : (fun n => ⨍ z in ball y ρ, u n z) = fun n => u n y :=
    funext fun n => AllBalls.ballAvg_eq_of_isMVHarmonicOn hd hΩ (hu n) hyρ hρ le_rfl
  rw [h2] at h1
  exact tendsto_nhds_unique (hlim y (hyρ (mem_closedBall_self hρ.le))) h1

/-- Line 662, "Thus `u` is harmonic in `Ω`": the pointwise limit of uniformly bounded harmonic functions is harmonic. -/
theorem isMVHarmonicOn_limit (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ∀ n, IsMVHarmonicOn Ω (u n))
    (hM : ∀ n, ∀ x ∈ Ω, |u n x| ≤ M) (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    IsMVHarmonicOn Ω v := by
  have hcont : ∀ n, ContinuousOn (u n) Ω := fun n => ((hu n).contDiffOn hd).continuousOn
  intro x hx
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ x hx
  have hcl : closedBall x (ε / 2) ⊆ Ω := (closedBall_subset_ball (half_lt_self hε)).trans hεΩ
  have hball : ball x (ε / 2) ⊆ Ω := ball_subset_closedBall.trans hcl
  refine ⟨ball x (ε / 2), ball_mem_nhds x (half_pos hε), ?_, ?_⟩
  · exact integrableOn_of_abs_le measurableSet_ball measure_ball_lt_top.ne
      (aestronglyMeasurable_limit hcont hlim measurableSet_ball hball)
      (fun z hz => abs_le_of_tendsto hM hlim (hball hz))
  · intro y r hr hsub
    have hyr : closedBall y r ⊆ Ω := by
      rw [← closure_ball y hr.ne']
      exact (closure_mono hsub).trans (closure_ball_subset_closedBall.trans hcl)
    exact eq_ballAvg_limit hd hΩ hu hM hlim hr hyr

/-- Lines 664-674, the uniform convergence on a compact set `K ⊂ Ω`. -/
theorem tendstoUniformlyOn_of_isCompact (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ∀ n, IsMVHarmonicOn Ω (u n))
    (hM : ∀ n, ∀ x ∈ Ω, |u n x| ≤ M) (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    {K : Set (EucSpace d)} (hKΩ : K ⊆ Ω) (hK : IsCompact K) : TendstoUniformlyOn u v atTop K := by
  have hcont : ∀ n, ContinuousOn (u n) Ω := fun n => ((hu n).contDiffOn hd).continuousOn
  have hv : ∀ x ∈ Ω, |v x| ≤ M := fun x hx => abs_le_of_tendsto hM hlim hx
  -- line 664-665, `ρ > 0` with `K_ρ ⊂ Ω`
  obtain ⟨ρ, hρ, hKρ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  have hKρc : IsCompact (cthickening ρ K) := hK.cthickening
  have hKρm : MeasurableSet (cthickening ρ K) := hKρc.isClosed.measurableSet
  have hKρfin : volume (cthickening ρ K) ≠ ⊤ := hKρc.measure_lt_top.ne
  have hKun : ∀ n, IntegrableOn (u n) (cthickening ρ K) := fun n =>
    integrableOn_of_abs_le hKρm hKρfin (((hcont n).mono hKρ).aestronglyMeasurable hKρm) (fun z hz => hM n z (hKρ hz))
  have hKv : IntegrableOn v (cthickening ρ K) :=
    integrableOn_of_abs_le hKρm hKρfin (aestronglyMeasurable_limit hcont hlim hKρm hKρ) (fun z hz => hv z (hKρ hz))
  -- lines 670, 673-674: `∫_{K_ρ} |u_n - u| → 0`, dominated convergence with the bound `2M`
  have hint : Tendsto (fun n => ∫ z in cthickening ρ K, ‖u n z - v z‖) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict (cthickening ρ K))
      (F := fun n z => ‖u n z - v z‖) (f := fun _ => (0 : ℝ)) (fun _ => 2 * M)
      (fun n => ((hKun n).sub hKv).norm.aestronglyMeasurable) (integrableOn_const hKρfin) (fun n => ?_) ?_
    · simpa using h
    · refine (ae_restrict_iff' hKρm).2 (Eventually.of_forall fun z hz => ?_)
      rw [norm_norm]
      calc ‖u n z - v z‖ ≤ ‖u n z‖ + ‖v z‖ := norm_sub_le _ _
        _ ≤ M + M := by
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          exact add_le_add (hM n z (hKρ hz)) (hv z (hKρ hz))
        _ = 2 * M := by ring
    · refine (ae_restrict_iff' hKρm).2 (Eventually.of_forall fun z hz => ?_)
      simpa using ((hlim z (hKρ hz)).sub_const (v z)).norm
  -- line 669, the bound `(ω_d ρ^d)⁻¹ ∫_{K_ρ} |u_n - u|`
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hc : 0 < (unitBallVolume d * ρ ^ d)⁻¹ := inv_pos.2 (mul_pos (GreenContinuum.unitBallVolume_pos d) (pow_pos hρ d))
  have hev : ∀ᶠ n in atTop, (unitBallVolume d * ρ ^ d)⁻¹ * ∫ z in cthickening ρ K, ‖u n z - v z‖ < ε := by
    have h := hint.const_mul (unitBallVolume d * ρ ^ d)⁻¹
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds hε)
  filter_upwards [hev] with n hn y hy
  refine lt_of_le_of_lt ?_ hn
  have hyρ : closedBall y ρ ⊆ Ω := (closedBall_subset_cthickening hy ρ).trans hKρ
  have hBΩ : ball y ρ ⊆ Ω := ball_subset_closedBall.trans hyρ
  have hBu : IntegrableOn (u n) (ball y ρ) := (hKun n).mono_set (ball_subset_closedBall.trans (closedBall_subset_cthickening hy ρ))
  have hBv : IntegrableOn v (ball y ρ) := hKv.mono_set (ball_subset_closedBall.trans (closedBall_subset_cthickening hy ρ))
  -- line 666, `u_n(y) - u(y) = Avg_ρ (u_n - u)(y)`
  have hdiff : u n y - v y = (unitBallVolume d * ρ ^ d)⁻¹ * ∫ z in ball y ρ, (u n z - v z) := by
    have e1 := AllBalls.ballAvg_eq_of_isMVHarmonicOn hd hΩ (hu n) hyρ hρ le_rfl
    have e2 := eq_ballAvg_limit hd hΩ hu hM hlim hρ hyρ
    rw [← e1, e2, setAverage_eq, setAverage_eq, volume_real_ball hd y hρ.le, integral_sub hBu hBv, smul_eq_mul,
      smul_eq_mul, mul_sub]
  calc dist (v y) (u n y) = ‖u n y - v y‖ := by rw [dist_comm, dist_eq_norm]
    _ = (unitBallVolume d * ρ ^ d)⁻¹ * ‖∫ z in ball y ρ, (u n z - v z)‖ := by
      rw [hdiff, norm_mul, Real.norm_of_nonneg hc.le]
    _ ≤ (unitBallVolume d * ρ ^ d)⁻¹ * ∫ z in ball y ρ, ‖u n z - v z‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc.le
    _ ≤ (unitBallVolume d * ρ ^ d)⁻¹ * ∫ z in cthickening ρ K, ‖u n z - v z‖ := by
      refine mul_le_mul_of_nonneg_left (setIntegral_mono_set ((hKun n).sub hKv).norm
        (Eventually.of_forall fun _ => norm_nonneg _) (LE.le.eventuallyLE ?_)) hc.le
      exact ball_subset_closedBall.trans (closedBall_subset_cthickening hy ρ)

/-- `t.harnackprinciple` (statement line 654, proof lines 657-675), the Harnack principle: uniformly bounded harmonic
functions `u_n` converging pointwise on an open set `Ω ⊂ ℝ^d` to `v` converge uniformly on compact subsets of `Ω`, and `v`
is harmonic in `Ω`. -/
theorem harnackPrinciple (hd : 1 ≤ d) (hΩ : IsOpen Ω) (hu : ∀ n, IsMVHarmonicOn Ω (u n))
    (hM : ∃ M : ℝ, ∀ n, ∀ x ∈ Ω, |u n x| ≤ M) (hlim : ∀ x ∈ Ω, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
    (∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn u v atTop K) ∧ IsMVHarmonicOn Ω v := by
  obtain ⟨M, hM⟩ := hM
  exact ⟨fun K hKΩ hK => tendstoUniformlyOn_of_isCompact hd hΩ hu hM hlim hKΩ hK,
    isMVHarmonicOn_limit hd hΩ hu hM hlim⟩

end LaplacianGrowth.Continuum.HarnackPrinciple
