import LaplacianGrowth.MultipleSources.DivisibleLimitAbove

/-!
# The divisible sandpile from two sources (`t.multiple-sources` (i))

Theorem `t.multiple-sources` (i) of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 79-81 and 83-88,
setting lines 65-71, proof lines 560-609), as the library statement `DivisibleLimitShape` and the theorem
`divisibleLimitShape`. Part (i) is a library theorem until the whole label is frozen.
Theorem `t.ms-oval` is the one hypothesis `hoval`, the body of the frozen `Statement.t_ms_oval`; the lemmas
below take the conjuncts they use (`hvol`, `hsign` or its first half `hW`, `hext`), as `Comparison.ms_comparison` and
`DomainContinuity` do.

## Book-line map

The setting (lines 65-71): `σ_n = n δ₀ + n δ_{b_n}` (`twoSources_apply`, `twoSources_nonneg`,
`twoSources_support_finite`); "By Lemma `l.odom-support`, `S_n` is finite and `ξ_n = 1` on `S_n`, and `0 ≤ ξ_n ≤ 1`
since the final configuration is stable and `σ_n ≥ 0`": `stabilizes`, `odometer_lt_top`, `divFinal_eq_one`,
`divFinal_le_one` (`t.LAP` (ii), `l.odom-support`), `divFinal_nonneg` (FILL).

Step 1 (lines 561-579):
* lines 561-564, `u_n ≤ F_n + C√n` by `t.LAP`: `odometer_le_comparisonFun` (`F_n + C√n ∈ 𝓕_{σ_n}`, from
  `l.ms-comparison` (iii) and `ΔF_n = μ_n - σ_n ≤ 1 - σ_n`, `laplacian_comparisonFun_eq`);
* lines 565-568, `u_n ≤ C√n` outside `√n Ω(p_n)`: `exists_odometer_le_outside` (`l.ms-domain-continuity` (ii) via
  `le_zdNorm_of_not_mem`, `U_{p_n} = 0` there by `t.ms-oval`, `eq:ms-comparison` with `η = r₀`);
* lines 569-574, `l.ms-growth` on `𝔹^∙(x, r/2)` with `e = λ = 0`: `sq_lt_of_odometer_pos`;
* lines 574-579, `eq:ms-toppled-outer`: `exists_toppled_outer`.

Step 2 (lines 581-600):
* line 582, `E_n` finite: `finite_cellArea_eq_one`;
* lines 582-589, the minimum principle for `u_n - F_n` on `E_n` (`zd_discreteMP`; `E_n` may be empty):
  `comparisonFun_sub_le_odometer`;
* lines 583-587, a site of `∂E_n` is within `2` of `∂(√n Ω(p_n))`, and `|F_n| ≤ C√n` there by `eq:ms-quadratic` and
  `eq:ms-comparison`: `exists_frontier_near` (with `exists_mem_segment_frontier`, FILL),
  `exists_abs_comparisonFun_le_bdry`;
* lines 591-594, `√n K ∩ ℤ² ⊂ E_n` for large `n`: `eventually_cellArea_eq_one` (with `mem_innerNbhd_of_thickening`
  and `isOpen_limitShape`, FILL for line 45, "These are open sets");
* lines 594-600, the neighborhoods of the sources, the uniform convergence to the strictly positive `U_p`, and
  `eq:ms-odometer-inner`: `potentialU_pos`, `exists_odometer_inner`.

Step 3 (lines 602-608): `closure_innerNbhd_subset`, `MultipleSources.RotorLimit.isCompact_closure_innerNbhd` (`K = closure Ω(p)_ε`),
`odometer_pos_of_le` (the sources topple), `odometer_pos_or_nbr` (positive final mass only on `S_n` and its outer
boundary), and the assembly in `divisibleLimitShape`.

Distances: the book's `dist(x, √n Ω(p_n))` is `√n · dist(x/√n, Ω(p_n))`, written with `scaledSite n x = x/√n` and
`Metric.infDist`; a site `x` lies in `√n A` iff `x/√n ∈ A`.

FILL (steps the book leaves to the reader, marked in the docstrings): `0 ≤ ξ_n` (`divFinal_nonneg`); `Ω(q)` open
(`isOpen_oval`, `isOpen_limitShape`); the case `r ≤ 4` and the second inclusion of `eq:ms-toppled-outer`; the point of
`∂Ω(p_n)` between the two cells (`exists_mem_segment_frontier`, `exists_frontier_near`); the cells of `√n K` inside
`√n Ω(p_n)` (`eventually_cellArea_eq_one`); why the sources topple (`odometer_pos_of_le`); that a site with `u_n = 0`
and `ξ_n > 0` has a toppled neighbor (`odometer_pos_or_nbr`); `closure Ω(p)_ε ⊂ Ω(p)` compact.
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Pointwise

namespace LaplacianGrowth.MultipleSources
open LaplacianGrowth Digraph
namespace DivisibleLimit

/-! ### Step 2: the odometer from below (lines 581-600) -/

/-- Line 582: `E_n = {μ_n = 1}` is finite (it lies in the support of `μ_n`, `cellArea_support_finite`). -/
theorem finite_cellArea_eq_one (n : ℕ) (b : Fin 2 → ℤ) : {x | cellArea n b x = 1}.Finite :=
  (cellArea_support_finite n b).subset fun x hx => by
    rw [Function.mem_support, show cellArea n b x = 1 from hx]
    exact one_ne_zero

/-- FILL (lines 584-585, the boundary point between the two cells): a segment from a point of an open set `Ω` to a point
outside `Ω` meets `∂Ω`, as the segment is connected. -/
theorem exists_mem_segment_frontier {Ω : Set ℂ} (hΩ : IsOpen Ω) {c a : ℂ} (hc : c ∈ Ω) (ha : a ∉ Ω) :
    ∃ w ∈ segment ℝ c a, w ∈ frontier Ω := by
  by_contra hcon
  push Not at hcon
  have hfr : ∀ w ∈ segment ℝ c a, w ∈ closure Ω → w ∈ Ω := fun w hw h => by
    by_contra hw'
    exact hcon w hw ⟨h, by rwa [hΩ.interior_eq]⟩
  obtain ⟨w, -, hwΩ, hwc⟩ := (convex_segment c a).isPreconnected Ω (closure Ω)ᶜ hΩ isClosed_closure.isOpen_compl
    (fun w hw => by
      by_cases h : w ∈ closure Ω
      · exact Or.inl (hfr w hw h)
      · exact Or.inr h)
    ⟨c, left_mem_segment ℝ c a, hc⟩
    ⟨a, right_mem_segment ℝ c a, fun h => ha (hfr a (right_mem_segment ℝ c a) h)⟩
  exact hwc (subset_closure hwΩ)

/-- Lines 583-585: "A site on `∂E_n` lies within distance `2` of `∂(√n Ω(p_n))`, since its cell has positive area
outside and a neighboring cell has full area inside", in the scaled picture: some `w ∈ ∂Ω(p_n)` has
`|y/√n - w| ≤ 2/√n`. FILL: a point `a` of `Q_y` outside `√n Ω(p_n)` and a point `c` of `Q_x` inside, `x ∼ y`; the
segment from `c/√n` to `a/√n` meets `∂Ω(p_n)` (`exists_mem_segment_frontier`, `Ω(p_n)` open) and lies in the closed
disk of radius `2/√n` about `y/√n` (`|y - a| ≤ 1`, `|y - c| ≤ |y - x| + |x - c| ≤ 2`). -/
theorem exists_frontier_near {n : ℕ} (hn : 1 ≤ n) {b y : Fin 2 → ℤ}
    (hy : y ∈ (zd 2).outerBoundary {x | cellArea n b x = 1}) :
    ∃ w ∈ frontier (limitShape (pn n b)), dist (scaledSite n y) w ≤ 2 / Real.sqrt n := by
  obtain ⟨hyE, x, hxE, hxy⟩ := hy
  have hyE' : cellArea n b y ≠ 1 := hyE
  have hxE' : cellArea n b x = 1 := hxE
  have hs := sqrt_pos_of_one_le hn
  -- a point of the cell of `y` outside `√n Ω(p_n)`
  obtain ⟨a, haQ, haS⟩ : ∃ a ∈ cell y, a ∉ Real.sqrt n • limitShape (pn n b) := by
    by_contra h
    push Not at h
    apply hyE'
    rw [cellArea, Set.inter_eq_left.2 h, volume_cell, ENNReal.toReal_one]
  -- a point of the cell of `x` inside `√n Ω(p_n)`
  obtain ⟨c, hcQ, hcS⟩ : (cell x ∩ Real.sqrt n • limitShape (pn n b)).Nonempty := by
    apply nonempty_of_measure_ne_zero (μ := volume)
    intro h0
    rw [cellArea, h0, ENNReal.toReal_zero] at hxE'
    exact zero_ne_one hxE'
  have hc' : c / ((Real.sqrt n : ℝ) : ℂ) ∈ limitShape (pn n b) := (mem_smul_iff hn _ c).1 hcS
  have ha' : a / ((Real.sqrt n : ℝ) : ℂ) ∉ limitShape (pn n b) := fun h => haS ((mem_smul_iff hn _ a).2 h)
  obtain ⟨w, hwseg, hwfr⟩ := exists_mem_segment_frontier (isOpen_limitShape _) hc' ha'
  refine ⟨w, hwfr, ?_⟩
  have hconv : segment ℝ (c / ((Real.sqrt n : ℝ) : ℂ)) (a / ((Real.sqrt n : ℝ) : ℂ)) ⊆
      closedBall (scaledSite n y) (2 / Real.sqrt n) := by
    apply (convex_closedBall _ _).segment_subset
    · rw [mem_closedBall, dist_comm, dist_scaledSite_div]
      have h1 : ‖c - latticeToPlane x‖ ≤ 1 := Comparison.norm_sub_le_one_of_mem_cell hcQ
      have h2 : ‖latticeToPlane y - latticeToPlane x‖ ≤ 1 := by
        rw [← Comparison.zdNorm_sub_eq]
        have := GrowthLemma.zdNorm_sub_le_of_adj hxy x
        rwa [GrowthLemma.zdNorm_sub_self, zero_add] at this
      have h3 : ‖latticeToPlane y - c‖ ≤ 2 := by
        calc ‖latticeToPlane y - c‖ = ‖(latticeToPlane y - latticeToPlane x) - (c - latticeToPlane x)‖ := by
              congr 1; ring
          _ ≤ ‖latticeToPlane y - latticeToPlane x‖ + ‖c - latticeToPlane x‖ := norm_sub_le _ _
          _ ≤ 2 := by linarith
      exact div_le_div_of_nonneg_right h3 hs.le
    · rw [mem_closedBall, dist_comm, dist_scaledSite_div]
      have h1 : ‖a - latticeToPlane y‖ ≤ 1 := Comparison.norm_sub_le_one_of_mem_cell haQ
      rw [norm_sub_rev] at h1
      exact div_le_div_of_nonneg_right (by linarith) hs.le
  have := hconv hwseg
  rwa [mem_closedBall, dist_comm] at this

/-- Lines 585-587: a site `y ∈ ∂E_n` "is at distance at least `r₀√n - 2` from both sources. By the quadratic bound
`eq:ms-quadratic` and `eq:ms-comparison`, `|F_n| ≤ C√n` there." For `r₀√n > 8`, the point `w ∈ ∂Ω(p_n)` of
`exists_frontier_near` has `|y/√n - w| ≤ 2/√n < r₀/4`, so `0 ≤ U_{p_n}(y/√n) ≤ 6 (2/√n)²` (`eq:ms-quadratic`,
`DomainContinuity.potentialU_le_of_mem_frontier`) and the sources are at distance `≥ r₀ - 2/√n ≥ r₀/2` from `y/√n`
(`DomainContinuity.le_norm_of_mem_frontier`), where `eq:ms-comparison` applies with `η = r₀/2`. -/
theorem exists_abs_comparisonFun_le_bdry (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ n : ℕ, 1 ≤ n → 8 < r₀ * Real.sqrt n →
      ∀ y ∈ (zd 2).outerBoundary {x | cellArea n (b n) x = 1}, |comparisonFun n (b n) y| ≤ C₂ * Real.sqrt n := by
  have hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z :=
    fun a ha z h1 h2 => (hsign a ha z h1 h2).1
  obtain ⟨C, hi, -, -⟩ := Comparison.ms_comparison hvol hW p b hp
  have hr := r₀_pos
  obtain ⟨Cη, hCη⟩ := hi (r₀ / 2) (half_pos hr)
  refine ⟨max Cη 0 + 24, by positivity, fun n hn hn8 y hy => ?_⟩
  have hs := sqrt_pos_of_one_le hn
  have hs1 := one_le_sqrt_of_one_le hn
  obtain ⟨w, hw, hdist⟩ := exists_frontier_near hn hy
  obtain ⟨hw0, hwq⟩ := DomainContinuity.le_norm_of_mem_frontier hw
  have h2 : 2 / Real.sqrt n < r₀ / 4 := by
    rw [div_lt_div_iff₀ hs (by norm_num)]
    linarith
  have hdlt : dist (scaledSite n y) w < r₀ / 4 := lt_of_le_of_lt hdist h2
  obtain ⟨hU0, hU6⟩ := DomainContinuity.potentialU_le_of_mem_frontier hsign hext hw hdlt
  -- the distances to the sources
  have hy0 : r₀ / 2 * Real.sqrt n ≤ zdNorm y := by
    have h3 : r₀ / 2 ≤ ‖scaledSite n y‖ := by
      have := norm_sub_norm_le w (scaledSite n y)
      rw [← dist_eq_norm, dist_comm] at this
      linarith
    rwa [norm_scaledSite, le_div_iff₀ hs] at h3
  have hyb : r₀ / 2 * Real.sqrt n ≤ zdNorm (y - b n) := by
    have h3 : r₀ / 2 ≤ ‖scaledSite n y - pn n (b n)‖ := by
      have := norm_sub_norm_le (w - pn n (b n)) (scaledSite n y - pn n (b n))
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm w (scaledSite n y), dist_comm w] at this
      linarith
    rwa [norm_scaledSite_sub_pn, le_div_iff₀ hs] at h3
  have hF := hCη n hn y hy0 hyb
  -- `n U_{p_n}(y/√n) ≤ 24`
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnU : (n : ℝ) * potentialU (pn n (b n)) (scaledSite n y) ≤ 24 := by
    have h4 : dist (scaledSite n y) w ^ 2 ≤ (2 / Real.sqrt n) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
    have h5 : (n : ℝ) * (2 / Real.sqrt n) ^ 2 = 4 := by
      rw [div_pow, Real.sq_sqrt hn0.le]
      field_simp
      ring
    nlinarith
  have hnU0 : 0 ≤ (n : ℝ) * potentialU (pn n (b n)) (scaledSite n y) := mul_nonneg hn0.le hU0
  have hmax : Cη * Real.sqrt n ≤ max Cη 0 * Real.sqrt n := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  rw [abs_le] at hF ⊢
  constructor <;> nlinarith [le_max_right Cη 0]

/-- Lines 582-589: "On this finite set, `Δ(u_n - F_n) = ξ_n - 1 ≤ 0`, since `μ_n = 1` there. ... Since `u_n ≥ 0`, the
minimum principle for the superharmonic function `u_n - F_n` gives `u_n ≥ F_n - C√n` on `E_n`" (`l.discreteMP`,
`zd_discreteMP`; for `E_n` empty there is nothing to prove). Here `hbd` is the bound `|F_n| ≤ C√n` on `∂E_n`. -/
theorem comparisonFun_sub_le_odometer {n : ℕ} {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v) {C₂ : ℝ}
    (hbd : ∀ y ∈ (zd 2).outerBoundary {x | cellArea n b x = 1}, |comparisonFun n b y| ≤ C₂ * Real.sqrt n)
    {x : Fin 2 → ℤ} (hx : cellArea n b x = 1) :
    comparisonFun n b x - C₂ * Real.sqrt n ≤
      ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x).toReal := by
  have hfin := twoSources_support_finite n b
  set g : (Fin 2 → ℤ) → ℝ := fun y =>
    ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v y).toReal - comparisonFun n b y with hg
  have hsuper : ∀ y ∈ {x | cellArea n b x = 1}, (zd 2).laplacian g y ≤ 0 := by
    intro y hy
    have hy' : cellArea n b y = 1 := hy
    have e : (zd 2).laplacian g y = (zd 2).laplacian
        (fun z => ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v z).toReal) y -
        (zd 2).laplacian (comparisonFun n b) y := KilledGreen.laplacian_sub_apply _ _ y
    rw [e, laplacian_odometer, laplacian_comparisonFun_eq, hy']
    linarith [divFinal_le_one hfin hv y]
  obtain ⟨-, hmin⟩ := zd_discreteMP 2 (by norm_num) {x | cellArea n b x = 1} (finite_cellArea_eq_one n b) ⟨x, hx⟩ g
    hsuper
  obtain ⟨y, hyB, hyle⟩ := hmin x (Or.inl hx)
  have h1 := (abs_le.1 (hbd y hyB)).2
  have h2 : 0 ≤ ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v y).toReal :=
    ENNReal.toReal_nonneg
  simp only [hg] at hyle
  linarith

/-- A point within `δ/3` of `K`, where `K^δ ⊂ Ω`, lies in `Ω_{δ/3}`: its distance to `ℝ² ∖ Ω` is at least `2δ/3`. -/
theorem mem_innerNbhd_of_thickening {K Ω : Set ℂ} {δ : ℝ} (hδ : 0 < δ) (hKΩ : thickening δ K ⊆ Ω) {k z : ℂ}
    (hk : k ∈ K) (hz : dist z k < δ / 3) : z ∈ innerNbhd Ω (δ / 3) := by
  refine ⟨hKΩ (mem_thickening_iff.2 ⟨k, hk, by linarith⟩), ?_⟩
  calc ENNReal.ofReal (δ / 3) < ENNReal.ofReal (2 * δ / 3) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
    _ ≤ infEDist z Ωᶜ := by
      rw [le_infEDist]
      intro w hw
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      have hwk : δ ≤ dist w k := by
        by_contra h
        exact hw (hKΩ (mem_thickening_iff.2 ⟨k, hk, not_le.1 h⟩))
      have := dist_triangle w z k
      rw [dist_comm w z] at this
      linarith

/-- Lines 591-594: "By the inclusions of Lemma `l.ms-domain-continuity` (i), applied to a small closed neighborhood of
`K`, the set `√n K ∩ ℤ²` lies in `E_n` for large `n`." With `K^δ ⊂ Ω(p)` (`Ω(p)` open, `isOpen_limitShape`), the
closed `δ/3`-neighborhood of `K` lies in `Ω(p)_{δ/3} ⊂ Ω(p_n)` for large `n`
(`DomainContinuityL1.eventually_inclusions`), and for `1/√n < δ/3` it contains the scaled cell `Q_x/√n` of every
`x ∈ √n K` (FILL), so `Q_x ⊂ √n Ω(p_n)` and `μ_n(x) = 1`. -/
theorem eventually_cellArea_eq_one {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ limitShape p) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin 2 → ℤ, scaledSite n x ∈ K → cellArea n (b n) x = 1 := by
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_thickening_subset_open (isOpen_limitShape p) hKΩ
  obtain ⟨N, hN⟩ := DomainContinuityL1.eventually_inclusions hp (η := δ / 3) (by positivity)
  filter_upwards [eventually_ge_atTop (max N 1), eventually_le_sqrt (4 / δ)] with n hn hsq
  intro x hx
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hs := sqrt_pos_of_one_le hn1
  have hsub : cell x ⊆ Real.sqrt n • limitShape (pn n (b n)) := by
    intro a ha
    rw [mem_smul_iff hn1]
    apply (hN n (le_of_max_le_left hn)).1
    apply mem_innerNbhd_of_thickening hδ hδK hx
    rw [dist_comm, dist_scaledSite_div]
    have h1 : ‖latticeToPlane x - a‖ ≤ 1 := by
      rw [norm_sub_rev]
      exact Comparison.norm_sub_le_one_of_mem_cell ha
    rw [div_lt_iff₀ hs]
    have : 4 ≤ δ * Real.sqrt n := by rwa [div_le_iff₀ hδ, mul_comm] at hsq
    linarith
  rw [cellArea, Set.inter_eq_left.2 hsub, volume_cell, ENNReal.toReal_one]

/-- Line 594, "the strictly positive function `U_p`": `U_q > 0` on `Ω(q)` away from the sources, by Theorem `t.ms-oval`
(`w_a` is positive exactly on `𝒪_a`, conjunct `hsign`) after rotation and translation (line 325,
`DomainContinuity.potentialU_shapeMap`); for `q = 0`, `Ω(0) = 𝒪_0` and `U_0 = w_0`. -/
theorem potentialU_pos
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (q : ℂ) {z : ℂ} (hz : z ∈ limitShape q) (hz0 : z ≠ 0) (hzq : z ≠ q) : 0 < potentialU q z := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [potentialU_zero]
    rw [limitShape_zero] at hz
    exact (hsign 0 le_rfl z (by simpa using hz0) (by simpa using hz0)).2.2 hz
  · obtain ⟨y, rfl⟩ : ∃ y, DomainContinuity.shapeMap q y = z := ⟨_, DomainContinuity.shapeMap_symm q z⟩
    rw [DomainContinuity.potentialU_shapeMap hq]
    rw [DomainContinuity.mem_limitShape_shapeMap hq] at hz
    refine (hsign _ (by positivity) y (fun h => hzq ?_) (fun h => hz0 ?_)).2.2 hz
    · rw [h, DomainContinuity.shapeMap_half hq]
    · rw [h, DomainContinuity.shapeMap_neg_half hq]

/-- Line 594, "Choose small fixed neighborhoods of `0` and `p` in which `eq:ms-source-bound` is at least one for large
`n`": with `log(1/(2η₀)) = 2π(C' + 1)` and `C ≤ C'`, if `r ≤ η₀√n` and `η₀√n ≥ 1`, then `√n/(1 + r) ≥ 1/(2η₀)`, so the
lower bound `(2π)⁻¹ log(√n/(1 + r)) - C` of `eq:ms-source-bound` for `F/n` is at least one, and `F ≥ n`. -/
theorem le_of_source_bound {C C' η₀ r F : ℝ} {n : ℕ} (hC' : C ≤ C') (hη₀pos : 0 < η₀)
    (hlog : Real.log (1 / (2 * η₀)) = 2 * Real.pi * (C' + 1)) (hr0 : 0 ≤ r) (hrη : r ≤ η₀ * Real.sqrt n)
    (hη₀s : 1 ≤ η₀ * Real.sqrt n) (hnpos : (0 : ℝ) < n)
    (hsrc : 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) - C ≤ F / n) : (n : ℝ) ≤ F := by
  have hπ := Real.pi_pos
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  -- `√n/(1 + r) ≥ 1/(2η₀)`, so the logarithm is at least `2π(C' + 1)`
  have hratio : 1 / (2 * η₀) ≤ Real.sqrt n / (1 + r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlog2 : 2 * Real.pi * (C' + 1) ≤ Real.log (Real.sqrt n / (1 + r)) := by
    rw [← hlog]
    exact Real.log_le_log (by positivity) hratio
  have h1 : 1 / (2 * Real.pi) * Real.log (Real.sqrt n / (1 + r)) ≥ C' + 1 := by
    rw [ge_iff_le, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have h2 : 1 ≤ F / n := by linarith
  rwa [le_div_iff₀ hnpos, one_mul] at h2

/-- FILL (line 594, the neighborhoods of the sources): if `x/√n` lies within `η₀/2` of `0` or of `p`, and `p_n` is
within `η₀/4` of `p`, then `r = min(|x|, |x - b_n|) ≤ η₀√n`. -/
theorem min_zdNorm_le_of_mem_nbhd {n : ℕ} (hs : 0 < Real.sqrt n) {x b : Fin 2 → ℤ} {p : ℂ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hpnn : dist (pn n b) p < η₀ / 4)
    (hnear : scaledSite n x ∈ ball (0 : ℂ) (η₀ / 2) ∪ ball p (η₀ / 2)) :
    min (zdNorm x) (zdNorm (x - b)) ≤ η₀ * Real.sqrt n := by
  rcases hnear with h | h
  · have h1 : ‖scaledSite n x‖ < η₀ / 2 := mem_ball_zero_iff.1 h
    rw [norm_scaledSite, div_lt_iff₀ hs] at h1
    have := min_le_left (zdNorm x) (zdNorm (x - b))
    nlinarith
  · have h1 : dist (scaledSite n x) p < η₀ / 2 := h
    have h2 : ‖scaledSite n x - pn n b‖ < η₀ := by
      have := dist_triangle (scaledSite n x) p (pn n b)
      rw [dist_comm p] at this
      rw [← dist_eq_norm]
      linarith
    rw [norm_scaledSite_sub_pn, div_lt_iff₀ hs] at h2
    have := min_le_right (zdNorm x) (zdNorm (x - b))
    linarith

/-- FILL (line 594, "Away from them"): if `x/√n` is at distance at least `η₀/2` from `0` and from `p`, and `p_n` is
within `η₀/4` of `p`, then `|x| ≥ (η₀/4)√n` and `|x - b_n| ≥ (η₀/4)√n`, the hypotheses of `eq:ms-comparison` with
`η = η₀/4`. -/
theorem le_zdNorm_of_notMem_nbhd {n : ℕ} (hs : 0 < Real.sqrt n) {x b : Fin 2 → ℤ} {p : ℂ} {η₀ : ℝ} (hη₀ : 0 < η₀)
    (hpnn : dist (pn n b) p < η₀ / 4)
    (hnear : scaledSite n x ∉ ball (0 : ℂ) (η₀ / 2) ∪ ball p (η₀ / 2)) :
    η₀ / 4 * Real.sqrt n ≤ zdNorm x ∧ η₀ / 4 * Real.sqrt n ≤ zdNorm (x - b) := by
  have hnb : ¬ (scaledSite n x ∈ ball (0 : ℂ) (η₀ / 2) ∨ scaledSite n x ∈ ball p (η₀ / 2)) := hnear
  push Not at hnb
  obtain ⟨h0, hp'⟩ := hnb
  have hx0 : η₀ / 4 * Real.sqrt n ≤ zdNorm x := by
    have h1 : η₀ / 4 ≤ ‖scaledSite n x‖ := by
      have := not_lt.1 (mem_ball_zero_iff.not.1 h0)
      linarith
    rwa [norm_scaledSite, le_div_iff₀ hs] at h1
  have hxb : η₀ / 4 * Real.sqrt n ≤ zdNorm (x - b) := by
    have h1 : η₀ / 4 ≤ ‖scaledSite n x - pn n b‖ := by
      have h2 : η₀ / 2 ≤ dist (scaledSite n x) p := not_lt.1 hp'
      have := dist_triangle (scaledSite n x) (pn n b) p
      rw [dist_eq_norm (scaledSite n x) (pn n b)] at this
      linarith
    rwa [norm_scaledSite_sub_pn, le_div_iff₀ hs] at h1
  exact ⟨hx0, hxb⟩

/-- `eq:ms-odometer-inner` (lines 591-600): for every compact `K ⊂ Ω(p)` there is `c_K > 0` with `u_n(x) ≥ c_K n` for
`x ∈ √n K ∩ ℤ²` and `n` sufficiently large. As printed: `√n K ∩ ℤ² ⊂ E_n` for large `n` (`eventually_cellArea_eq_one`),
where `u_n ≥ F_n - C√n` (`comparisonFun_sub_le_odometer`, `exists_abs_comparisonFun_le_bdry`); "Choose small fixed
neighborhoods of `0` and `p` in which `eq:ms-source-bound` is at least one for large `n`": the disks of radius `η₀/2`
about `0` and `p`, with `(2π)⁻¹ log(1/(2η₀)) - C ≥ 1`, where `F_n ≥ n` (`l.ms-comparison` (ii)); "Away from them, the
function `U_{p_n}` converges uniformly to the strictly positive function `U_p`" (`l.ms-domain-continuity` (i),
`DomainContinuityL1.tendstoUniformlyOn_potentialU`, on the compact rest `K₁` of `K`, where `U_p ≥ m > 0` by
`potentialU_pos` and continuity), where `F_n ≥ n U_{p_n}(x/√n) - C_η √n ≥ n m/2 - C_η √n` (`eq:ms-comparison` with
`η = η₀/4`). Then `c_K = min{1/2, m/4}`. The steps near and away from the sources are `le_of_source_bound`,
`min_zdNorm_le_of_mem_nbhd` and `le_zdNorm_of_notMem_nbhd`. -/
theorem exists_odometer_inner (hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2)
    (hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a))
    (hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z)
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ limitShape p) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℕ → (Fin 2 → ℤ), IsThorough v → ∀ x : Fin 2 → ℤ,
      scaledSite n x ∈ K →
        c * n ≤ ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x).toReal := by
  have hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z :=
    fun a ha z h1 h2 => (hsign a ha z h1 h2).1
  obtain ⟨C, hi, hii, -⟩ := Comparison.ms_comparison hvol hW p b hp
  obtain ⟨C₂, -, hbd⟩ := exists_abs_comparisonFun_le_bdry hvol hsign hext hp
  have hE := eventually_cellArea_eq_one hp hK hKΩ
  have hr := r₀_pos
  have hπ := Real.pi_pos
  -- the radius `η₀` of the neighborhoods of the sources, where `eq:ms-source-bound` is at least one
  set C' := max C 0 with hC'
  have hC'0 : 0 ≤ C' := le_max_right _ _
  set η₀ := Real.exp (-(2 * Real.pi * (C' + 1))) / 2 with hη₀
  have hη₀pos : 0 < η₀ := by positivity
  have hη₀1 : η₀ ≤ 1 / 2 := by
    have : Real.exp (-(2 * Real.pi * (C' + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    linarith
  have hlog : Real.log (1 / (2 * η₀)) = 2 * Real.pi * (C' + 1) := by
    have e : 2 * η₀ = Real.exp (-(2 * Real.pi * (C' + 1))) := by rw [hη₀]; ring
    rw [e, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  -- the compact set `K₁` of points of `K` away from the two neighborhoods
  set B := ball (0 : ℂ) (η₀ / 2) ∪ ball p (η₀ / 2) with hB
  have hK₁ : IsCompact (K \ B) := hK.diff (isOpen_ball.union isOpen_ball)
  have hK₁src : ∀ z ∈ K \ B, z ≠ 0 ∧ z ≠ p := by
    intro z hz
    refine ⟨fun h => hz.2 (Or.inl ?_), fun h => hz.2 (Or.inr ?_)⟩ <;> rw [h] <;> exact mem_ball_self (by positivity)
  have hdisj : Disjoint (K \ B) {0, p} := by
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases hz' with h | h
    · exact (hK₁src z hz).1 h
    · exact (hK₁src z hz).2 h
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ z ∈ K \ B, m ≤ potentialU p z := by
    rcases (K \ B).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun z hz => by rw [h] at hz; exact hz.elim⟩
    · obtain ⟨z₀, hz₀, hmin⟩ := hK₁.exists_isMinOn h
        ((DomainContinuity.continuousOn_potentialU p).mono fun z hz => hK₁src z hz)
      exact ⟨potentialU p z₀, potentialU_pos hsign p (hKΩ hz₀.1) (hK₁src z₀ hz₀).1 (hK₁src z₀ hz₀).2,
        fun z hz => hmin hz⟩
  have hunif := Metric.tendstoUniformlyOn_iff.1
    (DomainContinuityL1.tendstoUniformlyOn_potentialU hp hK₁ hdisj) (m / 2) (half_pos hm)
  have hpn : ∀ᶠ n : ℕ in atTop, dist (pn n (b n)) p < η₀ / 4 := (Metric.tendsto_nhds.1 hp) _ (by positivity)
  obtain ⟨Cη, hCη⟩ := hi (η₀ / 4) (by positivity)
  refine ⟨min (1 / 2) (m / 4), lt_min (by norm_num) (by positivity), ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop 1).and (hE.and (hunif.and (hpn.and
    ((eventually_le_sqrt (8 / r₀ + 1)).and (eventually_le_sqrt (max (max (2 * C₂) (4 * (Cη + C₂) / m)) (1 / η₀))))))))
  refine ⟨N, fun n hnN v hv x hx => ?_⟩
  obtain ⟨hn1, hEn, hUn, hpnn, h8, hA⟩ := hN n hnN
  have hs := sqrt_pos_of_one_le hn1
  have hnn : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hr8 : 8 < r₀ * Real.sqrt n := by
    have : r₀ * (8 / r₀ + 1) ≤ r₀ * Real.sqrt n := mul_le_mul_of_nonneg_left h8 hr.le
    rw [mul_add, mul_div_cancel₀ _ hr.ne', mul_one] at this
    linarith
  have hlow := comparisonFun_sub_le_odometer hv (hbd n hn1 hr8) (hEn x hx)
  have hA1 : 2 * C₂ ≤ Real.sqrt n := (le_max_left _ _).trans ((le_max_left _ _).trans hA)
  have hA2 : 4 * (Cη + C₂) / m ≤ Real.sqrt n := (le_max_right _ _).trans ((le_max_left _ _).trans hA)
  have hA3 : 1 / η₀ ≤ Real.sqrt n := (le_max_right _ _).trans hA
  have hc1 : min (1 / 2) (m / 4) ≤ 1 / 2 := min_le_left _ _
  have hc2 : min (1 / 2) (m / 4) ≤ m / 4 := min_le_right _ _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  by_cases hnear : scaledSite n x ∈ B
  · -- near a source: `F_n ≥ n` by `eq:ms-source-bound`
    have hη₀s : 1 ≤ η₀ * Real.sqrt n := by rwa [div_le_iff₀ hη₀pos, mul_comm] at hA3
    set r := min (zdNorm x) (zdNorm (x - b n)) with hrdef
    have hrη : r ≤ η₀ * Real.sqrt n := min_zdNorm_le_of_mem_nbhd hs hη₀pos hpnn hnear
    have hr0 : 0 ≤ r := le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hrs : r ≤ Real.sqrt n := by nlinarith
    have hsrc := hii n hn1 x r rfl hrs
    have hFn : (n : ℝ) ≤ comparisonFun n (b n) x :=
      le_of_source_bound (le_max_left C 0) hη₀pos hlog hr0 hrη hη₀s hnpos hsrc
    nlinarith [mul_le_mul_of_nonneg_right hc1 hn0, mul_le_mul_of_nonneg_left hA1 hs.le]
  · -- away from the sources: `U_{p_n} > m/2` and `eq:ms-comparison` with `η = η₀/4`
    have hx₁ : scaledSite n x ∈ K \ B := ⟨hx, hnear⟩
    have hU : m / 2 < potentialU (pn n (b n)) (scaledSite n x) := by
      have h1 := hUn (scaledSite n x) hx₁
      beta_reduce at h1
      have h2 := hmK _ hx₁
      rw [Real.dist_eq, abs_lt] at h1
      linarith
    obtain ⟨hx0, hxb⟩ := le_zdNorm_of_notMem_nbhd hs hη₀pos hpnn hnear
    have hF := (abs_le.1 (hCη n hn1 x hx0 hxb)).1
    have hmn : n * (m / 2) ≤ n * potentialU (pn n (b n)) (scaledSite n x) :=
      mul_le_mul_of_nonneg_left hU.le hn0
    have hA2' : 4 * (Cη + C₂) ≤ m * Real.sqrt n := by
      rw [div_le_iff₀ hm] at hA2
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hc2 hn0, mul_le_mul_of_nonneg_right hA2' hs.le]

/-! ### Step 3: the fixed domain `Ω(p)` (lines 602-608) -/

/-- Lines 604-605, "For `n > 1` the sources topple" (FILL: if `u_n = 0` at a site `s` with `σ_n(s) ≥ n`, then
`ξ_n(s) = σ_n(s) + ∑_{y∼s} u_n(y) ≥ n > 1`, against `ξ_n ≤ 1`). -/
theorem odometer_pos_of_le {n : ℕ} (hn : 1 < n) {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v)
    {s : Fin 2 → ℤ} (hs : (n : ℝ) ≤ (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ) : (Fin 2 → ℤ) → ℝ) s) :
    0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v s := by
  have hfin := twoSources_support_finite n b
  by_contra h
  have h1 := divFinal_of_odometer_eq_zero h
  have h2 := divFinal_le_one hfin hv s
  have h3 : 0 ≤ ∑ i : Fin ((zd 2).deg s),
      ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v ((zd 2).head s i)).toReal :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have h4 : (1 : ℝ) < n := by exact_mod_cast hn
  linarith

/-- Lines 604-606: "For `n > 1` the sources topple, so every site with positive final mass belongs to `S_n` or its
outer boundary": if `ξ_n(x) > 0`, then `u_n(x) > 0` or `u_n > 0` at a neighbor of `x` (FILL: off the sources, where
`σ_n = 0`, a site with `u_n(x) = 0` has `ξ_n(x) = ∑_{y∼x} u_n(y)`). -/
theorem odometer_pos_or_nbr {n : ℕ} (hn : 1 < n) {b : Fin 2 → ℤ} {v : ℕ → (Fin 2 → ℤ)} (hv : IsThorough v)
    {x : Fin 2 → ℤ} (hx : 0 < (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x) :
    0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x ∨
      ∃ i : Fin ((zd 2).deg x),
        0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v ((zd 2).head x i) := by
  by_cases h : 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v x
  · exact Or.inl h
  · right
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at h
      exact h (odometer_pos_of_le hn hv (le_twoSources_zero n b))
    have hxb : x ≠ b := by
      intro hb
      rw [hb] at h
      exact h (odometer_pos_of_le hn hv (le_twoSources_b n b))
    rw [divFinal_of_odometer_eq_zero h, twoSources_eq_zero hx0 hxb, zero_add] at hx
    by_contra hcon
    push Not at hcon
    have : ∑ i : Fin ((zd 2).deg x),
        ((zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single b (n : ℝ)) v ((zd 2).head x i)).toReal ≤ 0 :=
      Finset.sum_nonpos fun i _ => by rw [nonpos_iff_eq_zero.1 (hcon i), ENNReal.toReal_zero]
    linarith

/-- Line 603, `K = closure Ω(p)_ε`: a compact subset of `Ω(p)` (FILL: the closure keeps `dist(·, ℝ² ∖ Ω(p)) ≥ ε > 0`,
and `Ω(p)` is bounded). -/
theorem closure_innerNbhd_subset (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    closure (innerNbhd (limitShape p) ε) ⊆ limitShape p := by
  have hcl : closure (innerNbhd (limitShape p) ε) ⊆ {z | ENNReal.ofReal ε ≤ infEDist z (limitShape p)ᶜ} :=
    closure_minimal (fun z hz => hz.2.le) (isClosed_le continuous_const continuous_infEDist)
  intro z hz
  by_contra hzΩ
  have h := hcl hz
  rw [Set.mem_setOf_eq, infEDist_zero_of_mem (show z ∈ (limitShape p)ᶜ from hzΩ)] at h
  exact absurd h (not_le.2 (ENNReal.ofReal_pos.2 hε))

end DivisibleLimit

open DivisibleLimit in
/-- **`t.multiple-sources` (i)** (`chapter-multiple-sources.tex`, statement lines 79-88, proof lines 560-609), the
library theorem `DivisibleLimitShape`, from Theorem `t.ms-oval` as the one hypothesis `hoval`, the body of the frozen
`Statement.t_ms_oval` (its conjuncts used: the area, the sign, the vanishing outside the shape).

The setting (lines 65-71): `t.LAP` (ii) and `l.odom-support` give `u_n < ∞` and `ξ_n ≤ 1`; `0 ≤ ξ_n` is
`divFinal_nonneg`. Step 1 gives `eq:ms-toppled-outer` (`exists_toppled_outer`), Step 2 gives `eq:ms-odometer-inner`
(`exists_odometer_inner`). Step 3 (lines 602-608): with `K = closure Ω(p)_ε` (compact in `Ω(p)`), every site of
`√n K` has `u_n ≥ c_K n > 0`, hence `ξ_n = 1` (`l.odom-support`); for `n > 1` a site with `ξ_n > 0` is toppled or
next to a toppled site (`odometer_pos_or_nbr`), so by `eq:ms-toppled-outer` it is within `C n^{1/4} + 1` of
`√n Ω(p_n)`, that is, `dist(x/√n, Ω(p_n)) < ε/2` for large `n`; and `Ω(p_n) ⊂ Ω(p)^{ε/2}` for large `n`
(`l.ms-domain-continuity` (i), `DomainContinuityL1.eventually_inclusions`). -/
theorem divisibleLimitShape
    (hoval : ∀ a : ℝ, 0 ≤ a →
      volume (oval a) = 2 ∧
      ((a : ℂ) ∈ oval a ∧ -(a : ℂ) ∈ oval a) ∧
      (∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a)) ∧
      ContDiffOn ℝ 1 (potentialW a) {z : ℂ | z ≠ (a : ℂ) ∧ z ≠ -(a : ℂ)} ∧
      (∀ z : ℂ, z ∉ oval a → potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z) ∧
      (a < r₀ → frontier (oval a) =
        {z : ℂ | z ≠ 0 ∧ (z.re ^ 2 + z.im ^ 2) ^ 2 - 2 * r₀ ^ 2 * (z.re ^ 2 + z.im ^ 2) - 2 * a ^ 2 * (z.re ^ 2 - z.im ^ 2) = 0})) :
    DivisibleLimitShape := by
  have hvol : ∀ a : ℝ, 0 ≤ a → volume (oval a) = 2 := fun a ha => (hoval a ha).1
  have hsign : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) →
      0 ≤ potentialW a z ∧ (0 < potentialW a z ↔ z ∈ oval a) := fun a ha => (hoval a ha).2.2.1
  have hW : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ≠ (a : ℂ) → z ≠ -(a : ℂ) → 0 ≤ potentialW a z :=
    fun a ha z h1 h2 => (hsign a ha z h1 h2).1
  have hext : ∀ a : ℝ, 0 ≤ a → ∀ z : ℂ, z ∉ oval a →
      potentialW a z = 0 ∧ HasFDerivAt (potentialW a) (0 : ℂ →L[ℝ] ℝ) z := fun a ha => (hoval a ha).2.2.2.2.1
  intro p b hp
  refine ⟨fun n v hv x => ⟨odometer_lt_top (twoSources_support_finite n (b n)) hv x,
    divFinal_nonneg (twoSources_nonneg n (b n)) (twoSources_support_finite n (b n)) hv x,
    divFinal_le_one (twoSources_support_finite n (b n)) hv x⟩, fun ε hε => ?_⟩
  obtain ⟨c, hc, Ni, hNi⟩ := exists_odometer_inner hvol hsign hext hp (MultipleSources.RotorLimit.isCompact_closure_innerNbhd p ε)
    (closure_innerNbhd_subset p hε)
  obtain ⟨C₃, hC₃⟩ := exists_toppled_outer hvol hW hext hp
  obtain ⟨N₂, hN₂⟩ := DomainContinuityL1.eventually_inclusions hp (half_pos hε)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop (4 * (|C₃| + 1) / ε)))
  refine ⟨max (max Ni N₂) (max N₃ 2), fun n hn v hv x =>
    ⟨fun hx => ?_, fun h => by rw [h]; exact one_pos, fun hx => ?_⟩⟩
  · -- Step 3, the inner inclusion: `u_n ≥ c_K n > 0` on `√n K`, so `ξ_n = 1` there
    have hn2 : 2 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    have h1 := hNi n (le_of_max_le_left (le_of_max_le_left hn)) v hv x (subset_closure hx)
    have h2 : (0 : ℝ) < c * n := mul_pos hc (by exact_mod_cast (show 0 < n by omega))
    exact divFinal_eq_one (twoSources_support_finite n (b n)) hv
      ((toReal_pos_iff (twoSources_support_finite n (b n)) hv x).1 (lt_of_lt_of_le h2 h1))
  · -- Step 3, the outer inclusion
    have hn2 : 2 ≤ n := le_of_max_le_right (le_of_max_le_right hn)
    have hn1 : 1 ≤ n := by omega
    have hs := sqrt_pos_of_one_le hn1
    set t := (n : ℝ) ^ (1 / 4 : ℝ) with ht_def
    have ht1 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
    have hst : Real.sqrt n = t ^ 2 := sqrt_eq_rpow_sq n
    have htA : 4 * (|C₃| + 1) / ε ≤ t := hN₃ n (le_of_max_le_left (le_of_max_le_right hn))
    have htA' : 4 * (|C₃| + 1) ≤ t * ε := by rwa [div_le_iff₀ hε] at htA
    -- a toppled site `w` has `dist(w/√n, Ω(p_n)) < ε/4`, by `eq:ms-toppled-outer`
    have key : ∀ w : Fin 2 → ℤ, 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v w →
        infDist (scaledSite n w) (limitShape (pn n (b n))) < ε / 4 := by
      intro w hw
      have h1 := (hC₃ n hn1 v hv w hw).1
      rw [hst] at h1
      have hd0 : 0 ≤ infDist (scaledSite n w) (limitShape (pn n (b n))) := infDist_nonneg
      have h2 : t * (t * infDist (scaledSite n w) (limitShape (pn n (b n)))) ≤ t * C₃ := by
        have e : t * (t * infDist (scaledSite n w) (limitShape (pn n (b n)))) =
            t ^ 2 * infDist (scaledSite n w) (limitShape (pn n (b n))) := by ring
        rw [e]
        linarith
      have h3 := le_of_mul_le_mul_left h2 (by linarith)
      have h4 : t * infDist (scaledSite n w) (limitShape (pn n (b n))) < t * (ε / 4) := by
        linarith [le_abs_self C₃]
      exact lt_of_mul_lt_mul_left h4 (by linarith)
    have hd : infDist (scaledSite n x) (limitShape (pn n (b n))) < ε / 2 := by
      rcases odometer_pos_or_nbr (by omega) hv hx with h | ⟨i, h⟩
      · linarith [key x h]
      · have h1 := key _ h
        have h2 := infDist_le_infDist_add_dist (x := scaledSite n x) (y := scaledSite n ((zd 2).head x i))
          (s := limitShape (pn n (b n)))
        rw [dist_comm, dist_scaledSite] at h2
        have h3 : zdNorm ((zd 2).head x i - x) ≤ 1 := by
          have := GrowthLemma.zdNorm_sub_le_of_adj (⟨i, rfl⟩ : (zd 2).Adj x ((zd 2).head x i)) x
          rwa [GrowthLemma.zdNorm_sub_self, zero_add] at this
        have h4 : zdNorm ((zd 2).head x i - x) / Real.sqrt n ≤ ε / 4 := by
          rw [div_le_iff₀ hs]
          have : t ≤ Real.sqrt n := by rw [hst]; nlinarith
          nlinarith [abs_nonneg C₃]
        linarith
    obtain ⟨w, hwΩ, hdw⟩ := (infDist_lt_iff ⟨0, (zero_mem_limitShape_and_mem (pn n (b n))).1⟩).1 hd
    obtain ⟨w', hw', hww'⟩ :=
      mem_outerNbhd_iff.1 ((hN₂ n (le_of_max_le_right (le_of_max_le_left hn))).2 hwΩ)
    exact mem_outerNbhd_iff.2 ⟨w', hw', by linarith [dist_triangle (scaledSite n x) w w']⟩

end LaplacianGrowth.MultipleSources
