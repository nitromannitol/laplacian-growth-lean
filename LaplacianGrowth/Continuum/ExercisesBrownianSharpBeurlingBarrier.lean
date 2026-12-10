import LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurlingDisks
import LaplacianGrowth.Continuum.ExercisesBrownianInfinityLimit

/-!
# Exercise `x.sharp-continuum-beurling`: Step 2, the boundary values of `h_n`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.sharp-continuum-beurling`, lines 1524-1558. Here
`F_n = diskUnion cs δ` (`δ = 1/n`), `Ω_n = omegaSet s F_n` and `h_n = hitFirst s F_n`
(`ExercisesBrownianSharpBeurlingDisks.lean`).

* `frontier_omegaSet_subset` (lines 1524-1525): the boundary of `Ω_n` lies on `𝔠_s` and on the boundary circles of
  the disks of `F_n`; `finite_sphere_inter_sphere`, `finite_sphere_inter_iUnion` (lines 1525-1526): `𝔠_s` meets each
  of these circles in at most two points (FILL: the computation), so the exceptional points are finitely many.
* `norm_sub_lt_of_tangent` (lines 1533-1535): the closed disk `𝔹̄(v, ρ)` with `v = c + (q - c)/2`, `ρ = R/2`, inside the
  open disk `𝔹(c, R)` and tangent to its boundary at `q`, meets the complement of `𝔹(c, R)` only at `q`.
* `barrier v ρ`: the function `b(w) = log(|w - v|/ρ)` (line 1536), written `log |w - v| - log ρ`;
  `isMVHarmonicOn_barrier` (line 1536, "harmonic away from `v`"; FILL: `log |w - v|` is `-2π` times the library's
  `𝒢(v - w)`, harmonic off `v`, `NewtonShell.isMVHarmonicOn_contGreen_sub`, carried to `ℂ` by `Planar.planarEquiv`);
  `barrier_eq_zero`, `barrier_nonneg` (lines 1536-1537).
* `exists_barrier_ge` (lines 1538-1539): by compactness there is `m > 0` with `b ≥ m` on the closure of `Ω_n` on the
  circle `|w - q| = η`.
* `abs_hitFirst_sub_le` (lines 1539-1555): with `U = Ω_n ∩ 𝔹(q, η)`, Lemma `l.harmonic-exit` (the library's
  `harmonic_exit`) gives `b(w) = E_w b(Z_{τ_{∂U}}) ≥ m P_w{|Z_{τ_{∂U}} - q| = η}`, and by the strong Markov property at
  `τ_{∂U}` (the library's `integral_exitVal_strongMarkov`) `|h_n(w) - 1_{𝔠_s}(q)| ≤ P_w{|Z_{τ_{∂U}} - q| = η} ≤ b(w)/m`.
  FILL: `τ_{∂U}` is almost surely finite (`U` is bounded: the path meets `∂U` before the circle `𝔠_{|q| + η}`,
  `pathHit_frontier_le`, which is hit almost surely); the path meets `∂U` before `𝔠_s ∪ F_n`.
* `tendsto_hitFirst_of_barrier`, `tendsto_hitFirst` (lines 1526-1558): `h_n(w) → 1_{𝔠_s}(q)` as `w → q` within `Ω_n`,
  for every `q ∈ ∂Ω_n` other than the finitely many points of `𝔠_s` on the circles of `F_n`; the two cases of the
  printed proof (`q ∈ 𝔠_s`: `𝔹(q, η)` does not meet `F_n`, the disk is `{|w| < s}`; otherwise `𝔹(q, η)` does not meet
  `𝔠_s`, the disk is the interior of a disk of `F_n`).
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling

open LaplacianGrowth.Continuum.Brownian LaplacianGrowth.Continuum.ExercisesBrownianInfinity

/-! ### The boundary of `Ω_n` (lines 1524-1526) -/

/-- A point of the closure of `Ω_n` is in no open disk of `F_n` (the open disk lies in `F_n`, disjoint from `Ω_n`). -/
theorem notMem_ball_of_mem_closure {s δ : ℝ} {cs : Finset ℂ} {y : ℂ}
    (hy : y ∈ closure (omegaSet s (diskUnion cs δ))) {c : ℂ} (hc : c ∈ cs) : y ∉ ball c δ := by
  intro hyb
  obtain ⟨x, hxb, hxΩ⟩ := mem_closure_iff.1 hy (ball c δ) isOpen_ball hyb
  exact (mem_omegaSet.1 hxΩ).2 (mem_diskUnion.2 ⟨c, hc, (mem_ball.1 hxb).le⟩)

/-- The closure of `Ω_n` lies in `{|w| ≥ s}`. -/
theorem le_norm_of_mem_closure {s : ℝ} {F : Set ℂ} {y : ℂ} (hy : y ∈ closure (omegaSet s F)) : s ≤ ‖y‖ :=
  closure_lt_subset_le continuous_const continuous_norm (closure_mono Set.sdiff_subset hy)

/-- Lines 1524-1525: "The boundary of `Ω_n` lies on `𝔠_s` and on the boundary circles of the disks of `F_n`". -/
theorem frontier_omegaSet_subset {s δ : ℝ} {cs : Finset ℂ} :
    frontier (omegaSet s (diskUnion cs δ)) ⊆ sphere 0 s ∪ ⋃ c ∈ cs, sphere c δ := by
  intro q hq
  rw [(isOpen_omegaSet (isClosed_diskUnion cs δ)).frontier_eq] at hq
  obtain ⟨hqc, hqΩ⟩ := hq
  rcases (le_norm_of_mem_closure hqc).lt_or_eq with hlt | heq
  · right
    have hqF : q ∈ diskUnion cs δ := by
      by_contra h
      exact hqΩ (mem_omegaSet.2 ⟨hlt, h⟩)
    obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hqF
    exact mem_iUnion₂.2 ⟨c, hc, mem_sphere.2 (le_antisymm hd
      (not_lt.1 fun h => notMem_ball_of_mem_closure hqc hc (mem_ball.2 h)))⟩
  · left
    exact mem_sphere_zero_iff_norm.2 heq.symm

/-- FILL (lines 1525-1526, "`𝔠_s` meets each of these circles in at most two points"): for `c ≠ 0` the circles
`𝔠_s` and `∂𝔹(c, δ)` meet in a finite set. For `y` on both, `z = y c̄` has `Re z = (s² + |c|² - δ²)/2` and
`|z| = s|c|`, so `z` is one of two points, and `y = z / c̄`. -/
theorem finite_sphere_inter_sphere {s δ : ℝ} {c : ℂ} (hc : c ≠ 0) : (sphere (0 : ℂ) s ∩ sphere c δ).Finite := by
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = (s ^ 2 + ‖c‖ ^ 2 - δ ^ 2) / 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = Real.sqrt ((s * ‖c‖) ^ 2 - k ^ 2) := ⟨_, rfl⟩
  have hcc : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).2 hc
  refine (((Set.finite_singleton (⟨k, -t⟩ : ℂ)).insert (⟨k, t⟩ : ℂ)).image
    fun z => z / (starRingEnd ℂ) c).subset ?_
  rintro y ⟨hy0, hyc⟩
  rw [mem_sphere_zero_iff_norm] at hy0
  rw [mem_sphere, dist_eq_norm] at hyc
  have h1 : Complex.normSq (y - c) = Complex.normSq y + Complex.normSq c - 2 * (y * (starRingEnd ℂ) c).re :=
    Complex.normSq_sub y c
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hyc, hy0] at h1
  have hre : (y * (starRingEnd ℂ) c).re = k := by
    rw [hk]
    linarith
  have h2 : (y * (starRingEnd ℂ) c).re ^ 2 + (y * (starRingEnd ℂ) c).im ^ 2 = (s * ‖c‖) ^ 2 := by
    have h3 := Complex.normSq_apply (y * (starRingEnd ℂ) c)
    rw [Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hy0] at h3
    nlinarith [h3]
  rw [hre] at h2
  have him : (y * (starRingEnd ℂ) c).im ^ 2 = t ^ 2 := by
    rw [ht, Real.sq_sqrt (by nlinarith [sq_nonneg (y * (starRingEnd ℂ) c).im])]
    linarith
  refine ⟨y * (starRingEnd ℂ) c, ?_, mul_div_cancel_right₀ y hcc⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 him with h | h
  · exact Set.mem_insert_iff.2 (Or.inl (Complex.ext hre h))
  · exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 (Complex.ext hre h)))

/-- Lines 1525-1527: the points of `𝔠_s` on the boundary circles of the disks of `F_n` (centres `≠ 0`) are finitely
many. -/
theorem finite_sphere_inter_iUnion {s δ : ℝ} {cs : Finset ℂ} (hc0 : ∀ c ∈ cs, c ≠ 0) :
    (sphere (0 : ℂ) s ∩ ⋃ c ∈ cs, sphere c δ).Finite := by
  refine (cs.finite_toSet.biUnion fun c hc =>
    finite_sphere_inter_sphere (s := s) (δ := δ) (hc0 c hc)).subset ?_
  rintro y ⟨hy0, hy⟩
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion₂.2 ⟨c, hc, hy0, hyc⟩

/-! ### The tangent disk and the barrier (lines 1531-1539) -/

theorem norm_half (z : ℂ) : ‖z / 2‖ = ‖z‖ / 2 := by
  rw [norm_div]
  norm_num

/-- Lines 1533-1535: "Inside this disk we take a smaller closed disk `𝔹̄(v, ρ)` tangent to its boundary at `q`": for
`|q - c| = R`, `v = c + (q - c)/2` and `ρ = R/2`, every point `y ≠ q` of `𝔹̄(v, ρ)` lies in the open disk `𝔹(c, R)`
(parallelogram law: `|y - c|² + |y - q|² = 2|y - v|² + R²/2 ≤ R²`). -/
theorem norm_sub_lt_of_tangent {c q y : ℂ} {R : ℝ} (hq : ‖q - c‖ = R)
    (hy : ‖y - (c + (q - c) / 2)‖ ≤ R / 2) (hyq : y ≠ q) : ‖y - c‖ < R := by
  have hyc : y - c = (y - (c + (q - c) / 2)) + (q - c) / 2 := by ring
  have hyq' : y - q = (y - (c + (q - c) / 2)) - (q - c) / 2 := by ring
  have ha : ‖(q - c) / 2‖ = R / 2 := by rw [norm_half, hq]
  have hpar := parallelogram_law_with_norm ℝ (y - (c + (q - c) / 2)) ((q - c) / 2)
  rw [← hyc, ← hyq', ha] at hpar
  have hpos : 0 < ‖y - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hyq)
  have hR : 0 ≤ R := by
    rw [← hq]
    exact norm_nonneg _
  by_contra hge
  have hge' : R ≤ ‖y - c‖ := not_lt.1 hge
  nlinarith [mul_le_mul hge' hge' hR (norm_nonneg _), mul_pos hpos hpos,
    mul_le_mul hy hy (norm_nonneg _) (by linarith : (0 : ℝ) ≤ R / 2), norm_nonneg (y - (c + (q - c) / 2))]

/-- Line 1536: the barrier `b(w) = log(|w - v|/ρ)`, written `log |w - v| - log ρ` (the two agree for `w ≠ v`, the only
points where `b` is used). -/
noncomputable def barrier (v : ℂ) (ρ : ℝ) (w : ℂ) : ℝ := Real.log ‖w - v‖ - Real.log ρ

theorem measurable_barrier (v : ℂ) (ρ : ℝ) : Measurable (barrier v ρ) :=
  ((continuous_sub_right v).norm.measurable.log).sub measurable_const

theorem continuousAt_barrier {v : ℂ} {ρ : ℝ} {y : ℂ} (h : y ≠ v) : ContinuousAt (barrier v ρ) y :=
  ((continuous_sub_right v).norm.continuousAt.log (norm_ne_zero_iff.2 (sub_ne_zero.2 h))).sub continuousAt_const

/-- Line 1537: `b` vanishes at `q` (`|q - v| = ρ`). -/
theorem barrier_eq_zero {v q : ℂ} {ρ : ℝ} (h : ‖q - v‖ = ρ) : barrier v ρ q = 0 := by
  unfold barrier
  rw [h, sub_self]

/-- Line 1537: `b ≥ 0` where `|w - v| ≥ ρ`. -/
theorem barrier_nonneg {v y : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ‖y - v‖) : 0 ≤ barrier v ρ y := by
  unfold barrier
  linarith [Real.log_le_log hρ h]

theorem barrier_le {v y : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (h : ρ ≤ ‖y - v‖) (h' : ‖y - v‖ ≤ ρ + η) :
    barrier v ρ y ≤ Real.log (ρ + η) - Real.log ρ := by
  unfold barrier
  linarith [Real.log_le_log (hρ.trans_le h) h']

theorem integrableOn_const_ball (d : ℝ) (z : EucSpace 2) (R : ℝ) :
    IntegrableOn (fun _ : EucSpace 2 => d) (ball z R) := by
  have hfin : volume (ball z R) ≠ ⊤ := measure_ball_lt_top.ne
  exact integrableOn_const hfin

/-- FILL: harmonicity at a point is kept by `u ↦ c u + d` (the neighbourhood is cut down to a bounded one, on which the
constant is integrable). -/
theorem isMVHarmonicAt_mul_add {u : EucSpace 2 → ℝ} {x : EucSpace 2} (h : IsMVHarmonicAt u x) (c d : ℝ) :
    IsMVHarmonicAt (fun y => c * u y + d) x := by
  obtain ⟨U, hU, hint, hmv⟩ := h
  refine ⟨U ∩ ball x 1, inter_mem hU (ball_mem_nhds x one_pos), ?_, fun y r hr hsub => ?_⟩
  · exact Integrable.add (Integrable.const_mul (hint.mono_set inter_subset_left) c)
      ((integrableOn_const_ball d x 1).mono_set inter_subset_right)
  · have hsubU : ball y r ⊆ U := hsub.trans inter_subset_left
    have hiy : IntegrableOn u (ball y r) := hint.mono_set hsubU
    have hconst : IntegrableOn (fun _ : EucSpace 2 => d) (ball y r) := integrableOn_const_ball d y r
    have hpos : 0 < volume.real (ball y r) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (measure_ball_pos volume y hr).ne' measure_ball_lt_top.ne
    show c * u y + d = ⨍ z in ball y r, (c * u z + d)
    rw [hmv y r hr hsubU, setAverage_eq, setAverage_eq, integral_add (Integrable.const_mul hiy c) hconst,
      integral_const_mul, setIntegral_const]
    simp only [smul_eq_mul]
    rw [mul_add, inv_mul_cancel_left₀ hpos.ne']
    ring

/-- Line 1536, "`b` is harmonic away from `v`" (FILL): `log |w - v| = -2π 𝒢(v - w)` with the library's `𝒢`
(`contGreen 2`), which is harmonic off `v` (`NewtonShell.isMVHarmonicOn_contGreen_sub`), carried from `ℝ²` to `ℂ` by
`Planar.planarEquiv`. -/
theorem isMVHarmonicOn_barrier (v : ℂ) (ρ : ℝ) : IsMVHarmonicOn {v}ᶜ (barrier v ρ) := by
  rw [← Planar.isMVHarmonicOn_planarEquiv_image_iff]
  rintro _ ⟨z, hz, rfl⟩
  have hne : Planar.planarEquiv z ∈ ({Planar.planarEquiv v}ᶜ : Set (EucSpace 2)) := fun h =>
    hz (Planar.planarEquiv.injective h)
  have hg := NewtonShell.isMVHarmonicOn_contGreen_sub (d := 2) le_rfl (Planar.planarEquiv v) _ hne
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have key : ∀ y : EucSpace 2,
      -(2 * Real.pi) * contGreen 2 (Planar.planarEquiv v - y) = Real.log ‖y - Planar.planarEquiv v‖ := by
    intro y
    rw [contGreen, if_pos rfl, norm_sub_rev]
    field_simp
  have hn : ∀ y : EucSpace 2, ‖Planar.planarEquiv.symm y - v‖ = ‖y - Planar.planarEquiv v‖ := by
    intro y
    rw [← LinearIsometryEquiv.norm_map Planar.planarEquiv, map_sub, LinearIsometryEquiv.apply_symm_apply]
  have e1 : barrier v ρ ∘ Planar.planarEquiv.symm =
      fun y => -(2 * Real.pi) * contGreen 2 (Planar.planarEquiv v - y) + -Real.log ρ := by
    funext y
    show Real.log ‖Planar.planarEquiv.symm y - v‖ - Real.log ρ = _
    rw [key y, hn y]
    ring
  rw [e1]
  exact isMVHarmonicAt_mul_add hg _ _

/-- Lines 1538-1539: "By compactness there is `m > 0` with `b ≥ m` at every point of the closure of `Ω_n` on the
circle `|w - q| = η`" (`b > 0` there, since the closure meets `𝔹̄(v, ρ)` only at `q`). -/
theorem exists_barrier_ge {s : ℝ} {F : Set ℂ} {q v : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖) :
    ∃ m : ℝ, 0 < m ∧ ∀ y ∈ closure (omegaSet s F), ‖y - q‖ = η → m ≤ barrier v ρ y := by
  by_cases hne : (closure (omegaSet s F) ∩ sphere q η).Nonempty
  · obtain ⟨y₀, hy₀, hmin⟩ := ((isCompact_sphere q η).inter_left isClosed_closure).exists_isMinOn hne
      (continuous_sub_right v).norm.continuousOn
    have hy₀q : y₀ ≠ q := fun h => by
      have h' := hy₀.2
      rw [h, mem_sphere, dist_self] at h'
      linarith
    have hlt := hpos y₀ hy₀.1 hy₀q
    refine ⟨Real.log ‖y₀ - v‖ - Real.log ρ, by linarith [Real.log_lt_log hρ hlt], fun y hy hyη => ?_⟩
    have hmy : ‖y₀ - v‖ ≤ ‖y - v‖ :=
      isMinOn_iff.1 hmin y ⟨hy, by rw [mem_sphere, dist_eq_norm]; exact hyη⟩
    unfold barrier
    linarith [Real.log_le_log (hρ.trans hlt) hmy]
  · exact ⟨1, one_pos, fun y hy hyη => absurd ⟨y, hy, by rw [mem_sphere, dist_eq_norm]; exact hyη⟩ hne⟩

/-! ### The boundary limits (lines 1539-1558) -/

/-- FILL (lines 1540-1541, `τ_{∂U}`): a continuous path that starts in the open set `U` meets `∂U` no later than it
meets a closed set `K` disjoint from `U` (the image of `[0, t]` is connected). -/
theorem pathHit_frontier_le {U K : Set ℂ} (hU : IsOpen U) (hK : IsClosed K) (hKU : ∀ y ∈ K, y ∉ U)
    {u : ℝ≥0 → ℂ} (hu : Continuous u) (h0 : u 0 ∈ U) : pathHit (frontier U) u ≤ pathHit K u := by
  by_cases htop : pathHit K u = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hK hu htop
  rw [e]
  by_contra hlt
  have hno : ∀ x ∈ Set.Icc (0 : ℝ≥0) t, u x ∉ frontier U := fun x hx hfx =>
    hlt ((pathHit_le_of_mem isClosed_frontier hu hfx).trans (ENNReal.coe_le_coe.2 hx.2))
  have hsub : u '' Set.Icc 0 t ⊆ U := by
    refine IsPreconnected.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (Set.disjoint_compl_right_iff_subset.2 subset_closure) ?_
      ⟨u 0, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, h0⟩ (isPreconnected_Icc.image u hu.continuousOn)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxU : u x ∈ U
    · exact Or.inl hxU
    · refine Or.inr fun hxc => hno x hx ?_
      rw [hU.frontier_eq]
      exact ⟨hxc, hxU⟩
  exact hKU _ ht (hsub ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩)

/-- FILL (lines 1533-1535, "a smaller closed disk `cl 𝔹(v, ρ)` ... meets the closure of `Ω_n` only at `q`"): if
`|q - v| = ρ` and `|y - v| > ρ` at every other point `y` of the closure of `Ω_n`, then `ρ ≤ |y - v|` on the closure. -/
theorem le_norm_sub_of_mem_closure {s : ℝ} {F : Set ℂ} {q v : ℂ} {ρ : ℝ} (hqv : ‖q - v‖ = ρ)
    (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖) :
    ∀ y ∈ closure (omegaSet s F), ρ ≤ ‖y - v‖ := fun y hy => by
  by_cases hyq : y = q
  · rw [hyq, hqv]
  · exact (hpos y hy hyq).le

/-- FILL (line 1540, `U = Ω_n ∩ 𝔹(q, η)`): a point of the closure of `U` is in the closure of `Ω_n` and within `η`
of `q`. -/
theorem mem_closure_and_norm_le {s : ℝ} {F : Set ℂ} {q y : ℂ} {η : ℝ} (hy : y ∈ closure (omegaSet s F ∩ ball q η)) :
    y ∈ closure (omegaSet s F) ∧ ‖y - q‖ ≤ η :=
  ⟨closure_mono inter_subset_left hy, by
    have h1 := closure_ball_subset_closedBall (closure_mono inter_subset_right hy)
    rw [mem_closedBall, dist_eq_norm] at h1
    exact h1⟩

/-- FILL (lines 1536-1537, "`b` ... is positive at every other point of the closure of `Ω_n`", and the bound that makes
`b(Z_{τ_{∂U}})` integrable in line 1543): on the closure of `U = Ω_n ∩ 𝔹(q, η)`,
`0 ≤ b ≤ log(ρ + η) - log ρ`. -/
theorem barrier_nonneg_and_le {s : ℝ} {F : Set ℂ} {q v : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (hqv : ‖q - v‖ = ρ)
    (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖) {y : ℂ}
    (hy : y ∈ closure (omegaSet s F ∩ ball q η)) :
    0 ≤ barrier v ρ y ∧ barrier v ρ y ≤ Real.log (ρ + η) - Real.log ρ := by
  obtain ⟨hy1, hy2⟩ := mem_closure_and_norm_le hy
  have h1 := le_norm_sub_of_mem_closure hqv hpos y hy1
  have h2 : ‖y - v‖ ≤ ρ + η := by
    have h3 := dist_triangle y q v
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm] at h3
    linarith
  exact ⟨barrier_nonneg hρ h1, barrier_le hρ h1 h2⟩

/-- Lines 1548-1549, the bound at the exit point `y = Z_{τ_{∂U}} ∈ ∂U`: "If `|Z_{τ_{∂U}} - q| < η`, then `Z_{τ_{∂U}}`
lies on `𝔠_s` if `q ∈ 𝔠_s` and on `F_n` otherwise", where `h_n = a`; otherwise `|y - q| = η` and `b(y) ≥ m`
(lines 1538-1539), while `|h_n(y) - a| ≤ 1`. In both cases `|h_n(y) - a| ≤ b(y)/m`. -/
theorem abs_hitFirst_sub_le_of_mem_frontier {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {q v : ℂ} {ρ η a m : ℝ}
    (hρ : 0 < ρ) (hm : 0 < m) (hqv : ‖q - v‖ = ρ)
    (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖)
    (hmη : ∀ y ∈ closure (omegaSet s F), ‖y - q‖ = η → m ≤ barrier v ρ y)
    (hval : ∀ y ∈ frontier (omegaSet s F), ‖y - q‖ < η → hitFirst s F y = a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {y : ℂ} (hy : y ∈ frontier (omegaSet s F ∩ ball q η)) :
    |hitFirst s F y - a| ≤ barrier v ρ y / m := by
  have hUo : IsOpen (omegaSet s F ∩ ball q η) := (isOpen_omegaSet hF).inter isOpen_ball
  have hyc : y ∈ closure (omegaSet s F ∩ ball q η) := frontier_subset_closure hy
  obtain ⟨hy1, hy2⟩ := mem_closure_and_norm_le hyc
  have hb0 := (barrier_nonneg_and_le hρ hqv hpos hyc).1
  rcases hy2.lt_or_eq with hlt | heq
  · have hyΩ : y ∈ frontier (omegaSet s F) := by
      rw [(isOpen_omegaSet hF).frontier_eq]
      refine ⟨hy1, fun hyO => ?_⟩
      have hyU : y ∈ omegaSet s F ∩ ball q η := ⟨hyO, mem_ball.2 (by rw [dist_eq_norm]; exact hlt)⟩
      rw [hUo.frontier_eq] at hy
      exact hy.2 hyU
    rw [hval y hyΩ hlt, sub_self, abs_zero]
    exact div_nonneg hb0 hm.le
  · have h1 : |hitFirst s F y - a| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [hitFirst_le_one s F y], by linarith [hitFirst_nonneg s F y]⟩
    have h2 : 1 ≤ barrier v ρ y / m := by
      rw [le_div_iff₀ hm, one_mul]
      exact hmη y hy1 heq
    linarith

/-- FILL (lines 1541-1543, `τ_{∂U} < ∞`): `U ⊆ 𝔹(q, η)` does not meet the circle `|y| = |q| + η`, which the path
reaches almost surely. -/
theorem notMem_ball_of_mem_sphere {q y : ℂ} {η : ℝ} (hy : y ∈ sphere (0 : ℂ) (‖q‖ + η)) :
    y ∉ ball q η := fun hyU => by
  have h1 : ‖y - q‖ < η := by
    rw [mem_ball, dist_eq_norm] at hyU
    exact hyU
  have h2 := norm_sub_norm_le y q
  rw [mem_sphere_zero_iff_norm] at hy
  linarith

/-- FILL (lines 1549-1552, the strong Markov property at `τ_{∂U}`: the expectation `E_w h_n(Z_{τ_{∂U}})` exists):
`h_n` is measurable with `0 ≤ h_n ≤ 1`, so `h_n(X)` is integrable for every measurable `X` under a probability
measure. -/
theorem integrable_hitFirst_comp {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℂ} (hX : Measurable X) :
    Integrable (fun ω => hitFirst s F (X ω)) P :=
  (integrable_const (1 : ℝ)).mono' ((measurable_hitFirst hF).comp hX).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hitFirst_nonneg _ _ _)]
      exact hitFirst_le_one _ _ _)

/-- Lines 1539-1555: for `w ∈ U = Ω_n ∩ 𝔹(q, η)`, `|h_n(w) - a| ≤ b(w)/m`, where `a` is the value of `h_n` at the points
of `∂Ω_n` within `η` of `q` (`a = 1_{𝔠_s}(q)`). Lemma `l.harmonic-exit` applied to `b` on `U` (`harmonic_exit`) gives
`b(w) = E_w b(Z_{τ_{∂U}})`; by the strong Markov property at `τ_{∂U}` (`integral_exitVal_strongMarkov`),
`h_n(w) = E_w h_n(Z_{τ_{∂U}})`. At `Z_{τ_{∂U}}`, either `|Z_{τ_{∂U}} - q| < η` and then `Z_{τ_{∂U}} ∈ ∂Ω_n` and
`h_n(Z_{τ_{∂U}}) = a`, or `|Z_{τ_{∂U}} - q| = η` and then `b(Z_{τ_{∂U}}) ≥ m`
(`abs_hitFirst_sub_le_of_mem_frontier`); so `|h_n(w) - a| ≤ P_w{|Z_{τ_{∂U}} - q| = η} ≤ b(w)/m`, written as one
integral inequality. -/
theorem abs_hitFirst_sub_le {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {q v : ℂ} {ρ η a m : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (hm : 0 < m) (hqv : ‖q - v‖ = ρ)
    (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖)
    (hmη : ∀ y ∈ closure (omegaSet s F), ‖y - q‖ = η → m ≤ barrier v ρ y)
    (hval : ∀ y ∈ frontier (omegaSet s F), ‖y - q‖ < η → hitFirst s F y = a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {w : ℂ} (hw : w ∈ omegaSet s F ∩ ball q η) :
    |hitFirst s F w - a| ≤ barrier v ρ w / m := by
  set U := omegaSet s F ∩ ball q η
  have hUo : IsOpen U := (isOpen_omegaSet hF).inter isOpen_ball
  have hK : IsClosed (sphere (0 : ℂ) s ∪ F) := isClosed_sphere.union hF
  have hρle := le_norm_sub_of_mem_closure hqv hpos
  have hnev : ∀ y ∈ closure (omegaSet s F), y ≠ v := fun y hy hyv => by
    have h1 := hρle y hy
    rw [hyv, sub_self, norm_zero] at h1
    linarith
  have hclU : ∀ y ∈ closure U, y ∈ closure (omegaSet s F) ∧ ‖y - q‖ ≤ η := fun y hy =>
    mem_closure_and_norm_le hy
  have hbB : ∀ y ∈ closure U, 0 ≤ barrier v ρ y ∧ barrier v ρ y ≤ Real.log (ρ + η) - Real.log ρ := fun y hy =>
    barrier_nonneg_and_le hρ hqv hpos hy
  have habs : ∀ y ∈ closure U, |barrier v ρ y| ≤ Real.log (ρ + η) - Real.log ρ := fun y hy => by
    rw [abs_of_nonneg (hbB y hy).1]
    exact (hbB y hy).2
  -- planar Brownian motion from `w`
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hmeas, hcont⟩ := BrownianBridge.exists_isPlanarBrownian w
  haveI := hP
  have hτ := isStoppingTime_hittingAfter (fun t => (hmeas t).stronglyMeasurable) hcont (isClosed_frontier (s := U))
  have hpath : ∀ ω, Z 0 ω = w → ∀ {K : Set ℂ}, IsClosed K → (∀ y ∈ K, y ∉ U) →
      pathHit (frontier U) (fun t => Z t ω) ≤ pathHit K (fun t => Z t ω) := fun ω h0 _ hK' hKU =>
    pathHit_frontier_le hUo hK' hKU (hcont ω) (by show Z 0 ω ∈ U; rw [h0]; exact hw)
  have hR : 0 < ‖q‖ + η := add_pos_of_nonneg_of_pos (norm_nonneg q) hη
  have hfin : ∀ᵐ ω ∂P, hittingAfter Z (frontier U) 0 ω < ⊤ := by
    filter_upwards [hZ.ae_eval_zero, ae_hittingAfter_sphere_lt_top hZ hcont hR] with ω h0 hS
    have hSU : ∀ y ∈ sphere (0 : ℂ) (‖q‖ + η), y ∉ U := fun y hy hyU => notMem_ball_of_mem_sphere hy hyU.2
    rw [hittingAfter_eq_pathHit hcont isClosed_sphere ω] at hS
    rw [hittingAfter_eq_pathHit hcont isClosed_frontier ω]
    exact lt_of_le_of_lt (hpath ω h0 isClosed_sphere hSU) hS
  have hbefore : ∀ᵐ ω ∂P, hittingAfter Z (frontier U) 0 ω ≤ pathHit (sphere 0 s ∪ F) (fun t => Z t ω) := by
    filter_upwards [hZ.ae_eval_zero] with ω h0
    rw [hittingAfter_eq_pathHit hcont isClosed_frontier ω]
    exact hpath ω h0 hK fun y hy hyU => omegaSet_subset_compl hyU.1 hy
  -- strong Markov property at `τ_{∂U}`: `h_n(w) = E_w h_n(Z_{τ_{∂U}})`
  have hH : hitFirst s F w =
      ∫ ω, hitFirst s F (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) ∂P := by
    have key := integral_exitVal_strongMarkov hZ hmeas hcont hτ hfin hK (measurable_indicator_sphere_diff hF)
      (abs_indicator_sphere_diff_le s F) hbefore
    rw [integral_path_eq_brownianLaw hZ hmeas (measurable_exitVal (measurable_indicator_sphere_diff hF) _)] at key
    exact key
  -- Lemma `l.harmonic-exit` for `b` on `U`: `b(w) = E_w b(Z_{τ_{∂U}})`
  have hfin1 : P {ω | hittingAfter Z (frontier U) 0 ω < ⊤} = 1 :=
    (mem_ae_iff_prob_eq_one (measurableSet_hittingAfter_lt_top hmeas hcont isClosed_frontier)).1 hfin
  have hharm : IsMVHarmonicOn U (barrier v ρ) := fun x hx =>
    isMVHarmonicOn_barrier v ρ x (fun hxv => hnev x (subset_closure hx.1) (Set.mem_singleton_iff.1 hxv))
  have hb := harmonic_exit (f := barrier v ρ) (h := barrier v ρ) hUo hw hZ hmeas hcont hfin1 Set.finite_empty
    (empty_subset _) ((measurable_barrier v ρ).comp measurable_subtype_coe)
    ⟨_, fun y hy => habs y (frontier_subset_closure hy)⟩ hharm ⟨_, fun y hy => habs y (subset_closure hy)⟩
    (fun y hy => (continuousAt_barrier (hnev y (hclU y (frontier_subset_closure hy.1)).1)).tendsto.mono_left
      nhdsWithin_le_nhds)
  have hbint : barrier v ρ w =
      ∫ ω, barrier v ρ (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) ∂P := by
    have hfin' : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (frontier U) 0 ω < ⊤} := hfin
    rw [hb, Measure.restrict_eq_self_of_ae_mem hfin']
    refine integral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    have hω' : (hittingAfter Z (frontier U) 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt hω
    show barrier v ρ (Z (WithTop.untopA (hittingAfter Z (frontier U) 0 ω)) ω) = _
    rw [untopA_eq_toNNReal hω']
  -- the place `Z_{τ_{∂U}}` is on `∂U`
  have hfront : ∀ᵐ ω ∂P, Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω ∈ frontier U := by
    filter_upwards [hfin] with ω hω
    rw [hittingAfter_eq_pathHit hcont isClosed_frontier ω] at hω ⊢
    exact pathHit_mem isClosed_frontier (hcont ω) hω
  -- the bound at a point of `∂U`
  have hpoint : ∀ y ∈ frontier U, |hitFirst s F y - a| ≤ barrier v ρ y / m := fun y hy =>
    abs_hitFirst_sub_le_of_mem_frontier hF hρ hm hqv hpos hmη hval ha0 ha1 hy
  -- integrability
  have hZτ : Measurable fun ω => Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω :=
    measurable_eval_toNNReal hmeas hcont (measurable_hittingAfter_ennreal hmeas hcont isClosed_frontier)
  have hint1 : Integrable (fun ω => hitFirst s F (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω)) P :=
    integrable_hitFirst_comp hF hZτ
  have hint2 : Integrable
      (fun ω => barrier v ρ (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) / m) P :=
    (integrable_const ((Real.log (ρ + η) - Real.log ρ) / m)).mono'
      (((measurable_barrier v ρ).comp hZτ).div_const m).aestronglyMeasurable
      (hfront.mono fun ω hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hbB _ (frontier_subset_closure hy)).1 hm.le)]
        exact (div_le_div_iff_of_pos_right hm).2 (hbB _ (frontier_subset_closure hy)).2)
  calc |hitFirst s F w - a|
      = |∫ ω, (hitFirst s F (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) - a) ∂P| := by
        rw [integral_sub hint1 (integrable_const a), integral_const, probReal_univ, one_smul, ← hH]
    _ ≤ ∫ ω, |hitFirst s F (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) - a| ∂P :=
        abs_integral_le_integral_abs
    _ ≤ ∫ ω, barrier v ρ (Z (ENNReal.toNNReal (hittingAfter Z (frontier U) 0 ω)) ω) / m ∂P :=
        integral_mono_of_nonneg (Eventually.of_forall fun ω => abs_nonneg _) hint2
          (hfront.mono fun ω hy => hpoint _ hy)
    _ = barrier v ρ w / m := by rw [integral_div, ← hbint]

/-- Lines 1552-1556: "`|h_n(w) - 1_{𝔠_s}(q)| ≤ b(w)/m`, which tends to zero as `w → q`", for a point `q` and an
`η > 0` such that `h_n = a` at the points of `∂Ω_n` within `η` of `q`, and a closed disk `𝔹̄(v, ρ)` with
`|q - v| = ρ` that meets the closure of `Ω_n` only at `q`. -/
theorem tendsto_hitFirst_of_barrier {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {q v : ℂ} {ρ η a : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (hqv : ‖q - v‖ = ρ) (hpos : ∀ y ∈ closure (omegaSet s F), y ≠ q → ρ < ‖y - v‖)
    (hval : ∀ y ∈ frontier (omegaSet s F), ‖y - q‖ < η → hitFirst s F y = a) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Tendsto (hitFirst s F) (𝓝[omegaSet s F] q) (𝓝 a) := by
  obtain ⟨m, hm, hmη⟩ := exists_barrier_ge hρ hη hpos
  have hqv' : q ≠ v := fun h => by
    rw [h, sub_self, norm_zero] at hqv
    linarith
  have hb : Tendsto (fun y => barrier v ρ y / m) (𝓝 q) (𝓝 0) := by
    have h1 := (continuousAt_barrier (ρ := ρ) hqv').tendsto.div_const m
    rwa [barrier_eq_zero hqv, zero_div] at h1
  have hev : ∀ᶠ y in 𝓝[omegaSet s F] q, |hitFirst s F y - a| ≤ barrier v ρ y / m := by
    filter_upwards [inter_mem_nhdsWithin (omegaSet s F) (ball_mem_nhds q hη)] with y hy
    exact abs_hitFirst_sub_le hF hρ hη hm hqv hpos hmη hval ha0 ha1 hy
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun y => norm_nonneg _)
    (hev.mono fun y h => by rwa [Real.norm_eq_abs]) (hb.mono_left nhdsWithin_le_nhds)

/-- Lines 1524-1558: for `q ∈ ∂Ω_n` other than the points of `𝔠_s` on the boundary circles of the disks of `F_n`,
`h_n(w) → 1_{𝔠_s}(q)` as `w → q` within `Ω_n`. If `q ∈ 𝔠_s`, then `q ∉ F_n` and `η` is chosen with `𝔹(q, η) ∩ F_n = ∅`;
the disk disjoint from `Ω_n` is `{|w| < s}`. Otherwise `q` lies on the boundary circle of a disk of `F_n`, `η` is chosen
with `𝔹(q, η) ∩ 𝔠_s = ∅`, and the disk is the interior of that disk of `F_n`. In both cases the tangent disk is
`𝔹̄(v, ρ)` with `v` the midpoint of the centre and `q` (`norm_sub_lt_of_tangent`). -/
theorem tendsto_hitFirst {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) {cs : Finset ℂ} {q : ℂ}
    (hq : q ∈ frontier (omegaSet s (diskUnion cs δ)))
    (hqE : q ∉ sphere (0 : ℂ) s ∩ ⋃ c ∈ cs, sphere c δ) :
    Tendsto (hitFirst s (diskUnion cs δ)) (𝓝[omegaSet s (diskUnion cs δ)] q)
      (𝓝 ((sphere (0 : ℂ) s).indicator 1 q)) := by
  have hF := isClosed_diskUnion cs δ
  have hq' := hq
  rw [(isOpen_omegaSet hF).frontier_eq] at hq'
  obtain ⟨hqc, hqΩ⟩ := hq'
  rcases (le_norm_of_mem_closure hqc).lt_or_eq with hlt | heq
  · -- `q ∉ 𝔠_s`: `q` is on the boundary circle of a disk of `F_n`
    have hqS : q ∉ sphere (0 : ℂ) s := fun h => by
      rw [mem_sphere_zero_iff_norm] at h
      linarith
    rw [Set.indicator_of_notMem hqS]
    have hqF : q ∈ diskUnion cs δ := by
      by_contra h
      exact hqΩ (mem_omegaSet.2 ⟨hlt, h⟩)
    obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hqF
    have hdc : ‖q - c‖ = δ := by
      rw [← dist_eq_norm]
      exact le_antisymm hd (not_lt.1 fun h => notMem_ball_of_mem_closure hqc hc (mem_ball.2 h))
    refine tendsto_hitFirst_of_barrier hF (v := c + (q - c) / 2) (half_pos hδ) (sub_pos.2 hlt) ?_ ?_ ?_
      le_rfl zero_le_one
    · rw [show q - (c + (q - c) / 2) = (q - c) / 2 by ring, norm_half, hdc]
    · intro y hy hyq
      by_contra hle
      exact notMem_ball_of_mem_closure hy hc
        (mem_ball.2 (by rw [dist_eq_norm]; exact norm_sub_lt_of_tangent hdc (not_lt.1 hle) hyq))
    · intro y hy hyη
      rw [(isOpen_omegaSet hF).frontier_eq] at hy
      have hyF : y ∈ diskUnion cs δ := by
        by_contra h
        refine hy.2 (mem_omegaSet.2 ⟨?_, h⟩)
        have h2 := norm_sub_norm_le q y
        rw [norm_sub_rev] at h2
        linarith
      rw [hitFirst_of_mem hF (Or.inr hyF)]
      exact Set.indicator_of_notMem (fun h => h.2 hyF) _
  · -- `q ∈ 𝔠_s`
    have hqS : q ∈ sphere (0 : ℂ) s := mem_sphere_zero_iff_norm.2 heq.symm
    rw [Set.indicator_of_mem hqS, Pi.one_apply]
    have hqF : q ∉ diskUnion cs δ := fun hqF => by
      obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hqF
      rcases hd.lt_or_eq with h | h
      · exact notMem_ball_of_mem_closure hqc hc (mem_ball.2 h)
      · exact hqE ⟨hqS, mem_iUnion₂.2 ⟨c, hc, mem_sphere.2 h⟩⟩
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 hF.isOpen_compl q hqF
    refine tendsto_hitFirst_of_barrier hF (v := (0 : ℂ) + (q - 0) / 2) (half_pos hs) hη ?_ ?_ ?_
      zero_le_one le_rfl
    · rw [show q - ((0 : ℂ) + (q - 0) / 2) = q / 2 by ring, norm_half, ← heq]
    · intro y hy hyq
      by_contra hle
      have h1 := norm_sub_lt_of_tangent (c := 0) (by rw [sub_zero]; exact heq.symm) (not_lt.1 hle) hyq
      rw [sub_zero] at h1
      linarith [le_norm_of_mem_closure hy]
    · intro y hy hyη
      rw [(isOpen_omegaSet hF).frontier_eq] at hy
      have hyF : y ∉ diskUnion cs δ := hball (mem_ball.2 (by rw [dist_eq_norm]; exact hyη))
      have hyS : y ∈ sphere (0 : ℂ) s := by
        rw [mem_sphere_zero_iff_norm]
        rcases (le_norm_of_mem_closure hy.1).lt_or_eq with h | h
        · exact (hy.2 (mem_omegaSet.2 ⟨h, hyF⟩)).elim
        · exact h.symm
      rw [hitFirst_of_mem hF (Or.inl hyS)]
      rw [Set.indicator_of_mem (show y ∈ sphere (0 : ℂ) s \ diskUnion cs δ from ⟨hyS, hyF⟩), Pi.one_apply]

end LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling
