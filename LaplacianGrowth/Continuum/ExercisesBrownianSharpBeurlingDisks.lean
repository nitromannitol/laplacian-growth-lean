import LaplacianGrowth.Continuum.ExercisesBrownianInfinityHarmonic

/-!
# Exercise `x.sharp-continuum-beurling`: Steps 1 and 2 (the disks `F_n` and the harmonic function `h_n`)

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.sharp-continuum-beurling`, lines 1502-1522. Here
`0 < s`, `K₁ ⊂ {s ≤ |w| ≤ 1}` is compact, `I(w) = r/w`, and `K₀` is the set with `I(K₀) = K₁`.

Step 1 (lines 1502-1512):
* `diskUnion cs δ`: the union `F_n` of the closed disks of radius `δ = 1/n` about the finitely many centres `cs`;
  `exists_cover` (lines 1503-1504): for `δ > 0` finitely many open disks of radius `δ` centred at points of `K₁` cover
  `K₁`;
* `subset_interior_diskUnion`, `exists_dist_le_of_mem_diskUnion`, `half_lt_norm_of_mem_diskUnion` (lines 1505-1506):
  `K₁ ⊂ interior F_n`, every point of `F_n` is within `δ` of `K₁`, and `F_n ⊂ {|w| > s/2}` for `δ < s/2`
  (`one_div_lt_half`: `1/n < s/2` for `n > 2/s`);
* `subset_image_diskUnion` (line 1507): `K₀ ⊂ I(F_n)`;
* `dist_div_le`, `exists_dist_lt` (lines 1507-1509): `I` is uniformly continuous on `{|w| ≥ s/2}` (FILL: the bound
  `|I(y) - I(c)| ≤ |r| |y - c| / (s/2)²`), so the largest distance from a point of `I(F_n)` to `K₀` tends to `0`;
  `exists_notMem_image` (lines 1511-1512): for a point `a ∉ K₀` (the point `-r`), `a ∉ I(F_n)` for all large `n`.

Step 2, first paragraph (lines 1514-1522):
* `omegaSet s F`: the set `Ω_n = {|w| > s} ∖ F_n` (line 1516);
* `hitFirst s F`: the function `h_n(w) = P_w{τ_s < τ_{F_n}}` (line 1517), written through the library's
  `E_w[f(Z_{τ_K})]` (`ExercisesBrownianInfinity.exitFun`) with `K = 𝔠_s ∪ F_n` and `f` the indicator of `𝔠_s ∖ F_n`:
  a continuous path reaches `𝔠_s` strictly before `F_n` exactly when its first point in `K` lies on `𝔠_s ∖ F_n`
  (`exitVal_eq_indicator`); `toReal_measure_lt_eq_hitFirst`: for every planar Brownian motion from `w`,
  `P{τ_s < τ_{F_n}} = h_n(w)`;
* `hitFirst_eq_circleAverage` (lines 1517-1520): mean value over circles, by the strong Markov property at the exit
  time of the disk and rotation invariance (the library's `exitFun_eq_circleAverage`);
* `isMVHarmonicOn_hitFirst` (lines 1521-1522): averaging over the radius gives the mean value property over disks, so
  `h_n` is harmonic in `Ω_n` (the library's `isMVHarmonicOn_exitFun`);
* `hitFirst_of_mem` (FILL, used in Step 2, lines 1548-1553): at a point of `K` the value of `h_n` is the value of `f`.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

namespace LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling

open LaplacianGrowth.Continuum.Brownian LaplacianGrowth.Continuum.ExercisesBrownianInfinity

/-! ### Step 1: the sets `F_n` (lines 1502-1512) -/

/-- Line 1504: `F_n`, the union of the closures of the open disks of radius `δ` (`δ = 1/n`) about the centres `cs`. -/
def diskUnion (cs : Finset ℂ) (δ : ℝ) : Set ℂ := ⋃ c ∈ cs, closedBall c δ

theorem mem_diskUnion {cs : Finset ℂ} {δ : ℝ} {y : ℂ} : y ∈ diskUnion cs δ ↔ ∃ c ∈ cs, dist y c ≤ δ := by
  unfold diskUnion
  simp only [mem_iUnion, mem_closedBall, exists_prop]

/-- `F_n` is closed: a finite union of closed disks. -/
theorem isClosed_diskUnion (cs : Finset ℂ) (δ : ℝ) : IsClosed (diskUnion cs δ) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closedBall

/-- Lines 1503-1504: "cover `K₁` by finitely many open disks of radius `1/n` centered at points of `K₁`". -/
theorem exists_cover {K₁ : Set ℂ} (hK : IsCompact K₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ cs : Finset ℂ, (∀ c ∈ cs, c ∈ K₁) ∧ K₁ ⊆ ⋃ c ∈ cs, ball c δ := by
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls hδ
  refine ⟨htf.toFinset, fun c hc => htK ((Set.Finite.mem_toFinset htf).1 hc), fun x hx => ?_⟩
  obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hcov hx)
  exact mem_iUnion₂.2 ⟨c, (Set.Finite.mem_toFinset htf).2 hc, hxc⟩

/-- Line 1505: "`K₁` lies in the interior of `F_n`". -/
theorem subset_interior_diskUnion {K₁ : Set ℂ} {cs : Finset ℂ} {δ : ℝ} (hcov : K₁ ⊆ ⋃ c ∈ cs, ball c δ) :
    K₁ ⊆ interior (diskUnion cs δ) :=
  hcov.trans (interior_maximal (iUnion₂_mono fun _ _ => ball_subset_closedBall)
    (isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball))

/-- Lines 1505-1506: "every point of `F_n` is within distance `1/n` of `K₁`". -/
theorem exists_dist_le_of_mem_diskUnion {K₁ : Set ℂ} {cs : Finset ℂ} (hcs : ∀ c ∈ cs, c ∈ K₁) {δ : ℝ} {y : ℂ}
    (hy : y ∈ diskUnion cs δ) : ∃ c ∈ K₁, dist y c ≤ δ := by
  obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hy
  exact ⟨c, hcs c hc, hd⟩

/-- Line 1503 (`n > 2/s`): `1/n < s/2`. -/
theorem one_div_lt_half {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 2 / s < n) : 1 / (n : ℝ) < s / 2 := by
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos two_pos hs) hn
  rw [div_lt_div_iff₀ hn0 two_pos]
  rw [div_lt_iff₀ hs] at hn
  linarith

/-- Line 1506: "`F_n ⊂ {|w| > s/2}`", for centres in `K₁ ⊂ {|w| ≥ s}` and `δ < s/2`. -/
theorem half_lt_norm_of_mem_diskUnion {K₁ : Set ℂ} {s : ℝ} (hK₁ : ∀ x ∈ K₁, s ≤ ‖x‖) {cs : Finset ℂ}
    (hcs : ∀ c ∈ cs, c ∈ K₁) {δ : ℝ} (hδ : δ < s / 2) {y : ℂ} (hy : y ∈ diskUnion cs δ) : s / 2 < ‖y‖ := by
  obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hy
  have h1 := hK₁ c (hcs c hc)
  have h2 := norm_sub_norm_le c y
  rw [norm_sub_rev, ← dist_eq_norm] at h2
  linarith

/-- Line 1507: "Hence `K₀ ⊂ I(F_n)`", for `I(w) = r/w`, `r ≠ 0` and `I(K₀) ⊂ K₁ ⊂ F_n` (`I(I(x)) = x`). -/
theorem subset_image_diskUnion {r : ℝ} (hr : r ≠ 0) {K₀ K₁ F : Set ℂ}
    (hI : MapsTo (fun w => (r : ℂ) / w) K₀ K₁) (hF : K₁ ⊆ F) : K₀ ⊆ (fun w => (r : ℂ) / w) '' F := by
  intro x hx
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  refine ⟨(r : ℂ) / x, hF (hI hx), ?_⟩
  show (r : ℂ) / ((r : ℂ) / x) = x
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ x hr']

/-- FILL (line 1508, "`I` is uniformly continuous on `{|w| ≥ s/2}`"): `|r/y - r/c| ≤ |r| |y - c| / (s/2)²` for
`|y|, |c| ≥ s/2`. -/
theorem dist_div_le {r s : ℝ} (hs : 0 < s) {y c : ℂ} (hy : s / 2 ≤ ‖y‖) (hc : s / 2 ≤ ‖c‖) :
    dist ((r : ℂ) / y) ((r : ℂ) / c) ≤ |r| * dist y c / (s / 2) ^ 2 := by
  have hs2 : 0 < s / 2 := half_pos hs
  have hy0 : y ≠ 0 := norm_pos_iff.1 (hs2.trans_le hy)
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hs2.trans_le hc)
  have hrn : ‖(r : ℂ)‖ = |r| := by simp
  have e : (r : ℂ) * c - y * r = r * (c - y) := by ring
  rw [dist_eq_norm, dist_eq_norm, div_sub_div _ _ hy0 hc0, e, norm_div, norm_mul, norm_mul, hrn, norm_sub_rev c y]
  have hB : (s / 2) ^ 2 ≤ ‖y‖ * ‖c‖ := by
    rw [sq]
    exact mul_le_mul hy hc hs2.le (norm_nonneg _)
  rw [div_le_div_iff₀ (mul_pos (norm_pos_iff.2 hy0) (norm_pos_iff.2 hc0)) (pow_pos hs2 2)]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- Lines 1507-1509: "the largest distance from a point of `I(F_n)` to `K₀` tends to zero as `n → ∞`": for every
`ε > 0` there is `N` such that for `n ≥ N`, `n > 2/s`, and every choice of centres in `K₁`, each point of `I(F_n)` is
within `ε` of a point of `K₀` (`K₁ ⊂ {|w| ≥ s}`, `I(K₁) ⊂ K₀`). -/
theorem exists_dist_lt {K₀ K₁ : Set ℂ} {r s : ℝ} (hs : 0 < s) (hK₁ : ∀ x ∈ K₁, s ≤ ‖x‖)
    (hI : MapsTo (fun w => (r : ℂ) / w) K₁ K₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 / s < n → ∀ cs : Finset ℂ, (∀ c ∈ cs, c ∈ K₁) →
      ∀ y ∈ (fun w => (r : ℂ) / w) '' diskUnion cs (1 / n), ∃ x ∈ K₀, dist y x < ε := by
  have hs2 : 0 < s / 2 := half_pos hs
  obtain ⟨N, hN⟩ := exists_nat_gt (|r| / ((s / 2) ^ 2 * ε))
  refine ⟨N, fun n hnN hn cs hcs y hy => ?_⟩
  obtain ⟨w, hw, rfl⟩ := hy
  have hn0 : (0 : ℝ) < n := lt_trans (div_pos two_pos hs) hn
  have hδ := one_div_lt_half hs hn
  obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hw
  refine ⟨(r : ℂ) / c, hI (hcs c hc), ?_⟩
  have hw' : s / 2 ≤ ‖w‖ := (half_lt_norm_of_mem_diskUnion hK₁ hcs hδ hw).le
  have hc' : s / 2 ≤ ‖c‖ := by linarith [hK₁ c (hcs c hc)]
  have hA : |r| / ((s / 2) ^ 2 * ε) < n := lt_of_lt_of_le hN (by exact_mod_cast hnN)
  rw [div_lt_iff₀ (mul_pos (pow_pos hs2 2) hε)] at hA
  calc dist ((r : ℂ) / w) ((r : ℂ) / c) ≤ |r| * dist w c / (s / 2) ^ 2 := dist_div_le hs hw' hc'
    _ ≤ |r| * (1 / n) / (s / 2) ^ 2 := by gcongr
    _ < ε := by
        rw [div_lt_iff₀ (pow_pos hs2 2), mul_one_div, div_lt_iff₀ hn0]
        have e : ε * (s / 2) ^ 2 * n = n * ((s / 2) ^ 2 * ε) := by ring
        linarith

/-- Lines 1511-1512 ("for every `n` so large that `-r ∉ I(F_n)`"): a point `a` outside the closed set `K₀` is outside
`I(F_n)` for all large `n` and every choice of centres in `K₁`. From `exists_dist_lt`. -/
theorem exists_notMem_image {K₀ K₁ : Set ℂ} {r s : ℝ} (hs : 0 < s) (hK₁ : ∀ x ∈ K₁, s ≤ ‖x‖)
    (hI : MapsTo (fun w => (r : ℂ) / w) K₁ K₀) (hK₀ : IsClosed K₀) {a : ℂ} (ha : a ∉ K₀) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 / s < n → ∀ cs : Finset ℂ, (∀ c ∈ cs, c ∈ K₁) →
      a ∉ (fun w => (r : ℂ) / w) '' diskUnion cs (1 / n) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hK₀.isOpen_compl a ha
  obtain ⟨N, hN⟩ := exists_dist_lt hs hK₁ hI hε
  refine ⟨N, fun n hnN hn cs hcs haI => ?_⟩
  obtain ⟨x, hx, hd⟩ := hN n hnN hn cs hcs a haI
  exact hball (mem_ball.2 (by rw [dist_comm]; exact hd)) hx

/-! ### Step 2: the function `h_n` (lines 1514-1522) -/

/-- Line 1516: `Ω_n = {|w| > s} ∖ F_n`. -/
def omegaSet (s : ℝ) (F : Set ℂ) : Set ℂ := {w | s < ‖w‖} \ F

theorem mem_omegaSet {s : ℝ} {F : Set ℂ} {y : ℂ} : y ∈ omegaSet s F ↔ s < ‖y‖ ∧ y ∉ F := Iff.rfl

theorem isOpen_omegaSet {s : ℝ} {F : Set ℂ} (hF : IsClosed F) : IsOpen (omegaSet s F) :=
  (isOpen_lt continuous_const continuous_norm).sdiff hF

/-- `Ω_n` does not meet `𝔠_s ∪ F_n`. -/
theorem omegaSet_subset_compl {s : ℝ} {F : Set ℂ} : omegaSet s F ⊆ (sphere (0 : ℂ) s ∪ F)ᶜ := by
  rintro y ⟨hy, hyF⟩ (h | h)
  · have hy' : s < ‖y‖ := hy
    rw [mem_sphere_zero_iff_norm.1 h] at hy'
    exact lt_irrefl s hy'
  · exact hyF h

/-- Line 1517: `h_n(w) = P_w{τ_s < τ_{F_n}}`, written as `E_w[f(Z_{τ_K})]` (the library's `exitFun`) with
`K = 𝔠_s ∪ F_n` and `f` the indicator of `𝔠_s ∖ F_n`; `toReal_measure_lt_eq_hitFirst` identifies it with
`P{τ_s < τ_{F_n}}` for every planar Brownian motion from `w`. -/
noncomputable def hitFirst (s : ℝ) (F : Set ℂ) (w : ℂ) : ℝ :=
  exitFun ((sphere (0 : ℂ) s \ F).indicator 1) (sphere 0 s ∪ F) w

theorem measurable_indicator_sphere_diff {s : ℝ} {F : Set ℂ} (hF : IsClosed F) :
    Measurable ((sphere (0 : ℂ) s \ F).indicator (1 : ℂ → ℝ)) :=
  measurable_const.indicator (isClosed_sphere.measurableSet.diff hF.measurableSet)

theorem abs_indicator_sphere_diff_le (s : ℝ) (F : Set ℂ) (y : ℂ) :
    |(sphere (0 : ℂ) s \ F).indicator (1 : ℂ → ℝ) y| ≤ 1 := by
  by_cases h : y ∈ sphere (0 : ℂ) s \ F
  · rw [Set.indicator_of_mem h, Pi.one_apply, abs_one]
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

/-- FILL (line 1517): for a continuous path, the integrand `f(w(τ_K))` (on `τ_K < ∞`) is the indicator of
`{τ_s < τ_{F}}`: the first point of the path in `𝔠_s ∪ F` lies on `𝔠_s ∖ F` exactly when the path reaches `𝔠_s`
strictly before `F`. -/
theorem exitVal_eq_indicator {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {u : ℝ≥0 → ℂ} (hu : Continuous u) :
    exitVal ((sphere (0 : ℂ) s \ F).indicator 1) (sphere 0 s ∪ F) u =
      {u : ℝ≥0 → ℂ | pathHit (sphere 0 s) u < pathHit F u}.indicator 1 u := by
  have hS : IsClosed (sphere (0 : ℂ) s) := isClosed_sphere
  unfold exitVal
  rw [pathHit_union hS hF hu]
  by_cases h : pathHit (sphere 0 s) u < pathHit F u
  · have hS' : pathHit (sphere (0 : ℂ) s) u < ⊤ := h.trans_le le_top
    have hlt : min (pathHit (sphere (0 : ℂ) s) u) (pathHit F u) < ⊤ := (min_le_left _ _).trans_lt hS'
    have hmem := pathHit_mem hS hu hS'
    have hnot : u (pathHit (sphere (0 : ℂ) s) u).toNNReal ∉ F :=
      notMem_of_lt_pathHit hF hu (by rw [ENNReal.coe_toNNReal hS'.ne]; exact h)
    rw [if_pos hlt, hitPos_eq hu, pathHit_union hS hF hu, min_eq_left h.le,
      Set.indicator_of_mem (show u ∈ {u : ℝ≥0 → ℂ | pathHit (sphere 0 s) u < pathHit F u} from h),
      Set.indicator_of_mem (show _ ∈ sphere (0 : ℂ) s \ F from ⟨hmem, hnot⟩)]
    all_goals simp
  · rw [Set.indicator_of_notMem (show u ∉ {u : ℝ≥0 → ℂ | pathHit (sphere 0 s) u < pathHit F u} from h)]
    split_ifs with hlt
    · have hle : pathHit F u ≤ pathHit (sphere (0 : ℂ) s) u := not_lt.1 h
      rw [hitPos_eq hu, pathHit_union hS hF hu, min_eq_right hle]
      have hF' : pathHit F u < ⊤ := by rwa [min_eq_right hle] at hlt
      exact Set.indicator_of_notMem (fun hm => hm.2 (pathHit_mem hF hu hF')) _
    · rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {w : ℂ}

/-- Line 1517, "`h_n(w) = P_w{τ_s < τ_{F_n}}`": for every planar Brownian motion `Z` from `w` with measurable values
and continuous paths and every closed `F`, `P{τ_s < τ_F} = hitFirst s F w`. -/
theorem toReal_measure_lt_eq_hitFirst (hZ : IsPlanarBrownian P Z w) (hm : ∀ t, Measurable (Z t))
    (hc : ∀ ω, Continuous fun t => Z t ω) {s : ℝ} {F : Set ℂ} (hF : IsClosed F) :
    (P {ω | hittingAfter Z (sphere 0 s) 0 ω < hittingAfter Z F 0 ω}).toReal = hitFirst s F w := by
  have hB := measurableSet_hittingAfter_lt hm hc (isClosed_sphere (x := (0 : ℂ)) (ε := s)) hF
  unfold hitFirst exitFun
  rw [← integral_path_eq_brownianLaw hZ hm (measurable_exitVal (measurable_indicator_sphere_diff hF) _)]
  have e : (fun ω => exitVal ((sphere (0 : ℂ) s \ F).indicator 1) (sphere 0 s ∪ F) (fun t => Z t ω)) =
      {ω | hittingAfter Z (sphere 0 s) 0 ω < hittingAfter Z F 0 ω}.indicator 1 := by
    funext ω
    rw [exitVal_eq_indicator hF (hc ω)]
    simp only [Set.indicator_apply, Set.mem_setOf_eq, Pi.one_apply,
      hittingAfter_eq_pathHit hc isClosed_sphere, hittingAfter_eq_pathHit hc hF]
    exact if_congr Iff.rfl rfl rfl
  rw [e, integral_indicator_one hB, measureReal_def]

/-- Lines 1517-1520: "If a closed disk centered at `w` lies in `Ω_n`, then by the strong Markov property at the exit
time from this disk and rotation invariance, `h_n(w)` is the average of `h_n` over the boundary circle." The library's
`exitFun_eq_circleAverage` (strong Markov property at the first visit to the circle, before which the path does not
meet `K = 𝔠_s ∪ F_n`, and the uniform law of the exit place). -/
theorem hitFirst_eq_circleAverage {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {r : ℝ} (hr : 0 < r)
    (hsub : closedBall w r ⊆ omegaSet s F) : hitFirst s F w = Real.circleAverage (hitFirst s F) w r :=
  exitFun_eq_circleAverage (isClosed_sphere.union hF) (measurable_indicator_sphere_diff hF)
    (abs_indicator_sphere_diff_le s F) hr (hsub.trans omegaSet_subset_compl)

/-- Lines 1521-1522: "Averaging over the radius gives the mean value property over disks, so `h_n` is harmonic in
`Ω_n`." The library's `isMVHarmonicOn_exitFun` (the circle averages of `exitFun_eq_circleAverage` integrated in the
radius), on `Ω_n ⊂ (𝔠_s ∪ F_n)ᶜ`. -/
theorem isMVHarmonicOn_hitFirst {s : ℝ} {F : Set ℂ} (hF : IsClosed F) :
    IsMVHarmonicOn (omegaSet s F) (hitFirst s F) := fun x hx =>
  isMVHarmonicOn_exitFun (isClosed_sphere.union hF) (measurable_indicator_sphere_diff hF)
    (abs_indicator_sphere_diff_le s F) x (omegaSet_subset_compl hx)

/-- `h_n` is measurable. -/
theorem measurable_hitFirst {s : ℝ} {F : Set ℂ} (hF : IsClosed F) : Measurable (hitFirst s F) :=
  measurable_exitFun (measurable_indicator_sphere_diff hF) _

/-- `0 ≤ h_n ≤ 1`. -/
theorem hitFirst_nonneg (s : ℝ) (F : Set ℂ) (y : ℂ) : 0 ≤ hitFirst s F y := by
  unfold hitFirst exitFun
  refine integral_nonneg fun u => ?_
  unfold exitVal
  split_ifs
  · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · exact le_rfl

theorem hitFirst_le_one (s : ℝ) (F : Set ℂ) (y : ℂ) : hitFirst s F y ≤ 1 :=
  (le_abs_self _).trans (abs_exitFun_le (abs_indicator_sphere_diff_le s F) zero_le_one _ y)

/-- FILL (for lines 1548-1553, "lies on `𝔠_s` ... and on `F_n` otherwise"): from a point `y` of the closed set `K`,
`E_y[f(Z_{τ_K})] = f(y)`: the path starts in `K`, so `τ_K = 0`. -/
theorem exitFun_of_mem {f : ℂ → ℝ} (hf : Measurable f) {K : Set ℂ} (hK : IsClosed K) {y : ℂ} (hy : y ∈ K) :
    exitFun f K y = f y := by
  have hmeas : MeasurableSet {u : ℝ≥0 → ℂ | exitVal f K (fun t => y + u t) = f y} :=
    measurableSet_eq_fun ((measurable_exitVal hf K).comp (measurable_add_path y)) measurable_const
  have hae := ae_brownianLaw_of_continuous hmeas fun u hu h0 => by
    have hu' : Continuous fun t => y + u t := continuous_const.add hu
    have h0' : (fun t => y + u t) 0 ∈ K := by
      show y + u 0 ∈ K
      rw [h0, add_zero]
      exact hy
    have hz := pathHit_eq_zero hK hu' h0'
    show exitVal f K (fun t => y + u t) = f y
    rw [exitVal, if_pos (by rw [hz]; exact ENNReal.zero_lt_top), hitPos_eq hu', hz]
    simp [h0]
  unfold exitFun
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- FILL (lines 1548-1553): `h_n = 1` on `𝔠_s ∖ F_n` and `h_n = 0` on `F_n`. -/
theorem hitFirst_of_mem {s : ℝ} {F : Set ℂ} (hF : IsClosed F) {y : ℂ} (hy : y ∈ sphere (0 : ℂ) s ∪ F) :
    hitFirst s F y = (sphere (0 : ℂ) s \ F).indicator 1 y :=
  exitFun_of_mem (measurable_indicator_sphere_diff hF) (isClosed_sphere.union hF) hy

end LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling
