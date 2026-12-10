import LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling
import LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurlingDisks
import LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurlingBarrier

/-!
# Exercise `x.sharp-continuum-beurling`: Steps 3 and 4, the proof of `eq:sharp-beurling-inversion`

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.sharp-continuum-beurling`, lines 1560-1590. Here
`0 < r < R`, `s = r/R`, `I(w) = r/w`, `F_n = diskUnion cs δ` (`δ = 1/n`), `Ω_n = omegaSet s F_n` and
`h_n = hitFirst s F_n` (`ExercisesBrownianSharpBeurlingDisks.lean`, `ExercisesBrownianSharpBeurlingBarrier.lean`).

Step 3 (lines 1560-1578):
* `invOmega r s F`: the set `I(Ω_n)`; `invOmega_eq` (line 1564): `I(Ω_n) = {0 < |z| < R} ∖ I(F_n)`;
* `isMVHarmonicOn_comp_inv` (lines 1561-1564): `h_n ∘ I` is harmonic on `I(Ω_n)`, by Lemma
  `l.harmonic-holomorphic-composition` (the library's `Planar.isMVHarmonicOn_comp`); it is bounded by `0 ≤ h_n ≤ 1`;
* `frontier_invOmega`, `tendsto_hitFirst_comp_inv` (lines 1564-1569): `I` is a homeomorphism of `ℂ ∖ {0}` onto itself,
  so at a point `y ≠ 0` of `∂I(Ω_n)` the point `I(y)` is on `∂Ω_n`, and `h_n(I(z)) → 1_{𝔠_R}(y)` off the set
  `exceptSet` of the origin and the images of the intersection points excluded in Step 2;
* `ae_exit_lt_top` (lines 1569-1570): Brownian motion leaves `I(Ω_n)` almost surely (it reaches `𝔠_R` almost surely,
  and `𝔠_R` does not meet `I(Ω_n)`);
* `toReal_measure_lt_eq_hitFirst_neg_one` (lines 1570-1578): Lemma `l.harmonic-exit` (`harmonic_exit`) with
  `E = ∂I(Ω_n) ∩ exceptSet` and `f = 1_{𝔠_R}` gives `P_{-r}{τ_R < τ_{I(F_n)}} = h_n(I(-r)) = h_n(-1)`. FILL
  (`pathHit_lt_iff_mem`, `pathHit_sphere_lt_iff`): `f(Z_{τ_{∂I(Ω_n)}})` is the indicator of `{τ_R < τ_{I(F_n)}}` for
  the paths that do not visit `exceptSet`.

Step 4 (lines 1580-1590):
* `eventually_pathHit_lt_iff` (lines 1580-1586): for one path with `τ_A < ∞`, the two cases of the printed proof;
* `tendsto_toReal_measure_lt` (lines 1584-1590): the convergence of the indicators almost surely, and the bounded
  convergence theorem;
* `sharpBeurlingInversion` (lines 1580-1590): `eq:sharp-beurling-inversion`, with Step 1 (`exists_cover`,
  `subset_image_diskUnion`, `exists_dist_lt`, `exists_notMem_image`) and Step 3.
-/

open MeasureTheory Filter Topology ProbabilityTheory Metric Set
open scoped NNReal ENNReal

universe u

noncomputable section

namespace LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling

open LaplacianGrowth.Continuum.Brownian LaplacianGrowth.Continuum.Brownian.ExercisesSharpBeurling

/-! ### The inversion `I(w) = r/w` -/

/-- `I(I(z)) = z` (also at `z = 0`, where both sides are `0`). -/
theorem inv_inv_map {r : ℝ} (hr : r ≠ 0) (z : ℂ) : (r : ℂ) / ((r : ℂ) / z) = z := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ z hr']

/-- `z ∈ I(A)` if and only if `I(z) ∈ A`. -/
theorem mem_inv_image_iff {r : ℝ} (hr : r ≠ 0) {A : Set ℂ} {z : ℂ} :
    z ∈ (fun w : ℂ => (r : ℂ) / w) '' A ↔ (r : ℂ) / z ∈ A := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    show (r : ℂ) / ((r : ℂ) / w) ∈ A
    rw [inv_inv_map hr]
    exact hw
  · intro h
    exact ⟨(r : ℂ) / z, h, inv_inv_map hr z⟩

theorem continuousAt_inv {r : ℝ} {z : ℂ} (hz : z ≠ 0) : ContinuousAt (fun w : ℂ => (r : ℂ) / w) z :=
  continuousAt_const.div continuousAt_id hz

/-- `I(y) ∈ 𝔠_s` if and only if `y ∈ 𝔠_R`, `s = r/R` (`ExercisesSharpBeurling.inv_image_sphere`). -/
theorem inv_mem_sphere_iff {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {y : ℂ} :
    (r : ℂ) / y ∈ sphere (0 : ℂ) (r / R) ↔ y ∈ sphere (0 : ℂ) R := by
  rw [← ExercisesSharpBeurling.inv_image_sphere hr hR, mem_inv_image_iff hr.ne', inv_inv_map hr.ne']

theorem indicator_inv_sphere {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (y : ℂ) :
    (sphere (0 : ℂ) (r / R)).indicator (1 : ℂ → ℝ) ((r : ℂ) / y) = (sphere (0 : ℂ) R).indicator 1 y := by
  by_cases hy : y ∈ sphere (0 : ℂ) R
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((inv_mem_sphere_iff hr hR).2 hy)]
    rfl
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem fun h => hy ((inv_mem_sphere_iff hr hR).1 h)]

theorem isCompact_diskUnion (cs : Finset ℂ) (δ : ℝ) : IsCompact (diskUnion cs δ) :=
  cs.isCompact_biUnion fun c _ => isCompact_closedBall c δ

/-- `I(F)` is closed for a compact `F` not containing `0`. -/
theorem isClosed_inv_image {r : ℝ} {F : Set ℂ} (hF : IsCompact F) (h0 : (0 : ℂ) ∉ F) :
    IsClosed ((fun w : ℂ => (r : ℂ) / w) '' F) :=
  (hF.image_of_continuousOn fun y hy =>
    (continuousAt_inv fun h => h0 (by rw [← h]; exact hy)).continuousWithinAt).isClosed

/-! ### Step 3: the set `I(Ω_n)` and the function `h_n ∘ I` (lines 1560-1569) -/

/-- Line 1564: the set `I(Ω_n)`, the image of `Ω_n = omegaSet s F` under `I(w) = r/w`. -/
def invOmega (r s : ℝ) (F : Set ℂ) : Set ℂ := (fun w : ℂ => (r : ℂ) / w) '' omegaSet s F

theorem mem_invOmega {r s : ℝ} (hr : r ≠ 0) {F : Set ℂ} {z : ℂ} :
    z ∈ invOmega r s F ↔ (r : ℂ) / z ∈ omegaSet s F :=
  mem_inv_image_iff hr

/-- Line 1564: `I(Ω_n) = {0 < |z| < R} ∖ I(F_n)`, `s = r/R`. -/
theorem invOmega_eq {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (F : Set ℂ) :
    invOmega r (r / R) F = {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < R} \ (fun w : ℂ => (r : ℂ) / w) '' F := by
  ext z
  rw [mem_invOmega hr.ne', mem_omegaSet, Set.mem_sdiff, mem_inv_image_iff hr.ne',
    ExercisesSharpBeurling.norm_inv_map hr]
  constructor
  · rintro ⟨h1, h2⟩
    have hz : 0 < ‖z‖ := by
      by_contra h
      have h3 : ‖z‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg z)
      rw [h3, div_zero] at h1
      exact absurd h1 (not_lt.2 (div_pos hr hR).le)
    refine ⟨⟨hz, ?_⟩, h2⟩
    by_contra h
    exact absurd h1 (not_lt.2 (div_le_div_of_nonneg_left hr.le hR (not_lt.1 h)))
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨div_lt_div_of_pos_left hr h1 h2, h3⟩

theorem ne_zero_of_mem_invOmega {r s : ℝ} (hr : r ≠ 0) (hs : 0 ≤ s) {F : Set ℂ} {z : ℂ}
    (hz : z ∈ invOmega r s F) : z ≠ 0 := by
  rintro rfl
  rw [mem_invOmega hr, div_zero, mem_omegaSet, norm_zero] at hz
  linarith [hz.1]

theorem isOpen_invOmega {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {F : Set ℂ} (hF : IsClosed F) :
    IsOpen (invOmega r s F) := by
  refine isOpen_iff_mem_nhds.2 fun z hz => ?_
  have h := (continuousAt_inv (r := r) (ne_zero_of_mem_invOmega hr.ne' hs hz)).preimage_mem_nhds
    ((isOpen_omegaSet hF).mem_nhds ((mem_invOmega hr.ne').1 hz))
  exact Filter.mem_of_superset h fun w hw => (mem_invOmega hr.ne').2 hw

theorem differentiableOn_inv {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {F : Set ℂ} :
    DifferentiableOn ℂ (fun w : ℂ => (r : ℂ) / w) (invOmega r s F) := fun _ hz =>
  ((differentiableAt_const (r : ℂ)).div differentiableAt_id
    (ne_zero_of_mem_invOmega hr.ne' hs hz)).differentiableWithinAt

/-- Lines 1561-1564: "By Lemma `l.harmonic-holomorphic-composition`, the function `h_n ∘ I` is ... harmonic on
`I(Ω_n)`": the library's `Planar.isMVHarmonicOn_comp`, with `I` holomorphic on `I(Ω_n)` (which does not contain `0`)
and mapping it into `Ω_n`. -/
theorem isMVHarmonicOn_comp_inv {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {F : Set ℂ} (hF : IsClosed F) :
    IsMVHarmonicOn (invOmega r s F) (hitFirst s F ∘ fun w : ℂ => (r : ℂ) / w) :=
  Planar.isMVHarmonicOn_comp (isOpen_invOmega hr hs hF) (isOpen_omegaSet hF) (isMVHarmonicOn_hitFirst hF)
    (differentiableOn_inv hr hs) fun _ hz => (mem_invOmega hr.ne').1 hz

/-- `𝔠_R` does not meet `I(Ω_n)` (`I(𝔠_R) = 𝔠_s`). -/
theorem notMem_invOmega_of_sphere {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {F : Set ℂ} {y : ℂ}
    (hy : y ∈ sphere (0 : ℂ) R) : y ∉ invOmega r (r / R) F := fun h =>
  omegaSet_subset_compl ((mem_invOmega hr.ne').1 h) (Or.inl ((inv_mem_sphere_iff hr hR).2 hy))

/-- `I(F_n)` does not meet `I(Ω_n)`. -/
theorem notMem_invOmega_of_image {r s : ℝ} (hr : 0 < r) {F : Set ℂ} {y : ℂ}
    (hy : y ∈ (fun w : ℂ => (r : ℂ) / w) '' F) : y ∉ invOmega r s F := fun h =>
  (mem_omegaSet.1 ((mem_invOmega hr.ne').1 h)).2 ((mem_inv_image_iff hr.ne').1 hy)

/-- Line 1569: the starting point `-r` lies in `I(Ω_n)` when `-r ∉ I(F_n)` (`I(-r) = -1`, `|-1| = 1 > s`). -/
theorem neg_mem_invOmega {r R : ℝ} (hr : 0 < r) (hrR : r < R) {F : Set ℂ}
    (hneg : -(r : ℂ) ∉ (fun w : ℂ => (r : ℂ) / w) '' F) : -(r : ℂ) ∈ invOmega r (r / R) F := by
  have hR : 0 < R := hr.trans hrR
  rw [mem_invOmega hr.ne', ExercisesSharpBeurling.inv_neg_self hr, mem_omegaSet, norm_neg, norm_one]
  refine ⟨(div_lt_one hR).2 hrR, fun h => hneg ((mem_inv_image_iff hr.ne').2 ?_)⟩
  rw [ExercisesSharpBeurling.inv_neg_self hr]
  exact h

/-- Lines 1564-1566, "`I` is a homeomorphism of `ℂ ∖ {0}` onto itself": a point `y ≠ 0` of `∂I(Ω_n)` is mapped to a
point of `∂Ω_n`. -/
theorem frontier_invOmega {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) {F : Set ℂ} (hF : IsClosed F) {y : ℂ}
    (hy : y ∈ frontier (invOmega r s F)) (hy0 : y ≠ 0) : (r : ℂ) / y ∈ frontier (omegaSet s F) := by
  rw [(isOpen_invOmega hr hs hF).frontier_eq] at hy
  rw [(isOpen_omegaSet hF).frontier_eq]
  exact ⟨(continuousAt_inv hy0).continuousWithinAt.mem_closure hy.1 fun _ hz => (mem_invOmega hr.ne').1 hz,
    fun h => hy.2 ((mem_invOmega hr.ne').2 h)⟩

/-- Lines 1566-1572: the set of the origin and of the images under `I` of the intersection points of `𝔠_s` with the
boundary circles of the disks of `F_n` (the points excluded in Step 2). The set `E` of Lemma `l.harmonic-exit` is its
part on `∂I(Ω_n)`. -/
def exceptSet (r s δ : ℝ) (cs : Finset ℂ) : Set ℂ :=
  insert 0 ((fun w : ℂ => (r : ℂ) / w) '' (sphere (0 : ℂ) s ∩ ⋃ c ∈ cs, sphere c δ))

theorem zero_mem_exceptSet {r s δ : ℝ} {cs : Finset ℂ} : (0 : ℂ) ∈ exceptSet r s δ cs :=
  Set.mem_insert _ _

theorem mem_exceptSet_of_mem {r s δ : ℝ} {cs : Finset ℂ} {y : ℂ}
    (h : y ∈ (fun w : ℂ => (r : ℂ) / w) '' (sphere (0 : ℂ) s ∩ ⋃ c ∈ cs, sphere c δ)) : y ∈ exceptSet r s δ cs :=
  Set.mem_insert_of_mem _ h

/-- Lines 1525-1526 and 1568: `exceptSet` is finite (centres `≠ 0`, `finite_sphere_inter_iUnion`). -/
theorem finite_exceptSet (r : ℝ) {s δ : ℝ} {cs : Finset ℂ} (hc0 : ∀ c ∈ cs, c ≠ 0) :
    (exceptSet r s δ cs).Finite :=
  ((finite_sphere_inter_iUnion hc0).image _).insert 0

/-- The starting point `-r` is not in `exceptSet` (`I(-r) = -1` is not on `𝔠_s`, `s < 1`). -/
theorem ne_neg_of_mem_exceptSet {r R δ : ℝ} (hr : 0 < r) (hrR : r < R) {cs : Finset ℂ} {e : ℂ}
    (he : e ∈ exceptSet r (r / R) δ cs) : e ≠ -(r : ℂ) := by
  have hR : 0 < R := hr.trans hrR
  rintro rfl
  rcases Set.mem_insert_iff.1 he with h | h
  · exact hr.ne' (by exact_mod_cast neg_eq_zero.1 h)
  · have h2 := ((mem_inv_image_iff hr.ne').1 h).1
    rw [ExercisesSharpBeurling.inv_neg_self hr, mem_sphere_zero_iff_norm, norm_neg, norm_one] at h2
    linarith [(div_lt_one hR).2 hrR]

/-- Lines 1564-1569: "Since `I` is a homeomorphism of `ℂ ∖ {0}` onto itself, `h_n(I(z))` tends to `1` as `z` tends to
a point of `∂I(Ω_n)` on `𝔠_R`. It tends to `0` as `z` tends to a point of `∂I(Ω_n)` on `I(F_n)`, except at the images
of the finitely many intersection points excluded in Step 2": for `y ∈ ∂I(Ω_n)` off `exceptSet`, `I(y) ∈ ∂Ω_n` is not
an excluded point, Step 2 (`tendsto_hitFirst`) gives `h_n(w) → 1_{𝔠_s}(I(y))` as `w → I(y)` within `Ω_n`, and
`1_{𝔠_s}(I(y)) = 1_{𝔠_R}(y)`. -/
theorem tendsto_hitFirst_comp_inv {r R : ℝ} (hr : 0 < r) (hrR : r < R) {cs : Finset ℂ} {δ : ℝ} (hδ : 0 < δ)
    {y : ℂ} (hy : y ∈ frontier (invOmega r (r / R) (diskUnion cs δ)) \
      (frontier (invOmega r (r / R) (diskUnion cs δ)) ∩ exceptSet r (r / R) δ cs)) :
    Tendsto (hitFirst (r / R) (diskUnion cs δ) ∘ fun w : ℂ => (r : ℂ) / w)
      (𝓝[invOmega r (r / R) (diskUnion cs δ)] y) (𝓝 ((sphere (0 : ℂ) R).indicator 1 y)) := by
  have hR : 0 < R := hr.trans hrR
  have hs : 0 < r / R := div_pos hr hR
  obtain ⟨hy, hyE⟩ := hy
  have hyT : y ∉ exceptSet r (r / R) δ cs := fun h => hyE ⟨hy, h⟩
  have hy0 : y ≠ 0 := fun h => hyT (by rw [h]; exact zero_mem_exceptSet)
  have hq := frontier_invOmega hr hs.le (isClosed_diskUnion cs δ) hy hy0
  have hqX : (r : ℂ) / y ∉ sphere (0 : ℂ) (r / R) ∩ ⋃ c ∈ cs, sphere c δ := fun h =>
    hyT (mem_exceptSet_of_mem ((mem_inv_image_iff hr.ne').2 h))
  have h1 := tendsto_hitFirst hs hδ hq hqX
  have h2 : Tendsto (fun w : ℂ => (r : ℂ) / w) (𝓝[invOmega r (r / R) (diskUnion cs δ)] y)
      (𝓝[omegaSet (r / R) (diskUnion cs δ)] ((r : ℂ) / y)) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuousAt_inv hy0).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun _ hz => (mem_invOmega hr.ne').1 hz⟩
  rw [← indicator_inv_sphere hr hR y]
  exact h1.comp h2

/-! ### Step 3: Lemma `l.harmonic-exit` on `I(Ω_n)` (lines 1569-1578) -/

/-- FILL (lines 1574-1577, for one path): a continuous path from a point of the open set `U` that reaches `∂U` at a
point of `A ∪ B` not in `A ∩ B`, where the closed sets `A`, `B` do not meet `U`, reaches `A` strictly before `B` if and
only if its first point on `∂U` lies in `A`. -/
theorem pathHit_lt_iff_mem {U A B : Set ℂ} (hU : IsOpen U) (hA : IsClosed A) (hB : IsClosed B)
    (hAU : ∀ y ∈ A, y ∉ U) (hBU : ∀ y ∈ B, y ∉ U) {u : ℝ≥0 → ℂ} (hu : Continuous u) (h0 : u 0 ∈ U)
    (hfin : pathHit (frontier U) u < ⊤) (hAB : u (pathHit (frontier U) u).toNNReal ∈ A ∪ B)
    (hdis : u (pathHit (frontier U) u).toNNReal ∉ A ∩ B) :
    pathHit A u < pathHit B u ↔ u (pathHit (frontier U) u).toNNReal ∈ A := by
  have hA' := pathHit_frontier_le hU hA hAU hu h0
  have hB' := pathHit_frontier_le hU hB hBU hu h0
  have he : ((pathHit (frontier U) u).toNNReal : ℝ≥0∞) = pathHit (frontier U) u :=
    ENNReal.coe_toNNReal hfin.ne
  constructor
  · intro hlt
    rcases hAB with h | h
    · exact h
    · exfalso
      have h1 := pathHit_le_of_mem hB hu h
      rw [he] at h1
      exact lt_irrefl _ (hlt.trans_le (h1.trans hA'))
  · intro h
    have hAle : pathHit A u ≤ pathHit (frontier U) u := by
      have h1 := pathHit_le_of_mem hA hu h
      rwa [he] at h1
    refine (le_antisymm hAle hA').trans_lt (lt_of_le_of_ne hB' fun heq => ?_)
    have hBfin : pathHit B u < ⊤ := by
      rw [← heq]
      exact hfin
    have hmem := pathHit_mem hB hu hBfin
    rw [← heq] at hmem
    exact hdis ⟨h, hmem⟩

/-- FILL (lines 1574-1577, for one path): a continuous path from a point of `I(Ω_n)` that leaves `I(Ω_n)` and does not
visit `exceptSet` reaches `𝔠_R` strictly before `I(F_n)` if and only if its first point on `∂I(Ω_n)` lies on `𝔠_R`.
That point is not `0`, so it lies on `𝔠_R` or on `I(F_n)` (`I` maps it to `∂Ω_n`, `frontier_invOmega`); it is not on
both, since a point of `∂Ω_n` on `𝔠_s ∩ F_n` is on a boundary circle of a disk of `F_n`. -/
theorem pathHit_sphere_lt_iff {r R : ℝ} (hr : 0 < r) (hrR : r < R) {cs : Finset ℂ} {δ : ℝ}
    (h0F : (0 : ℂ) ∉ diskUnion cs δ) {u : ℝ≥0 → ℂ} (hu : Continuous u)
    (hu0 : u 0 ∈ invOmega r (r / R) (diskUnion cs δ))
    (hfin : pathHit (frontier (invOmega r (r / R) (diskUnion cs δ))) u < ⊤)
    (hT : ∀ t, u t ∉ exceptSet r (r / R) δ cs) :
    pathHit (sphere 0 R) u < pathHit ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) u ↔
      u (pathHit (frontier (invOmega r (r / R) (diskUnion cs δ))) u).toNNReal ∈ sphere (0 : ℂ) R := by
  have hR : 0 < R := hr.trans hrR
  have hs : 0 < r / R := div_pos hr hR
  have hF := isClosed_diskUnion cs δ
  have hp := pathHit_mem isClosed_frontier hu hfin
  have hp0 : u (pathHit (frontier (invOmega r (r / R) (diskUnion cs δ))) u).toNNReal ≠ 0 :=
    fun h => hT _ (by rw [h]; exact zero_mem_exceptSet)
  have hq := frontier_invOmega hr hs.le hF hp hp0
  rw [(isOpen_omegaSet hF).frontier_eq] at hq
  refine pathHit_lt_iff_mem (isOpen_invOmega hr hs.le hF) isClosed_sphere (isClosed_inv_image
    (isCompact_diskUnion cs δ) h0F) (fun y hy => notMem_invOmega_of_sphere hr hR hy)
    (fun y hy => notMem_invOmega_of_image hr hy) hu hu0 hfin ?_ ?_
  · rcases (le_norm_of_mem_closure hq.1).lt_or_eq with hlt | heq
    · right
      rw [mem_inv_image_iff hr.ne']
      by_contra h
      exact hq.2 (mem_omegaSet.2 ⟨hlt, h⟩)
    · left
      exact (inv_mem_sphere_iff hr hR).1 (mem_sphere_zero_iff_norm.2 heq.symm)
  · rintro ⟨hS, hG⟩
    refine hT _ (mem_exceptSet_of_mem ((mem_inv_image_iff hr.ne').2 ⟨(inv_mem_sphere_iff hr hR).2 hS, ?_⟩))
    rw [mem_inv_image_iff hr.ne'] at hG
    obtain ⟨c, hc, hd⟩ := mem_diskUnion.1 hG
    exact mem_iUnion₂.2 ⟨c, hc, mem_sphere.2 (le_antisymm hd
      (not_lt.1 fun h => notMem_ball_of_mem_closure hq.1 hc (mem_ball.2 h)))⟩

/-- Lines 1569-1570: "Brownian motion leaves the bounded set `I(Ω_n)` almost surely": it reaches `𝔠_R` almost surely
(`ae_hittingAfter_sphere_lt_top`), and `𝔠_R` does not meet `I(Ω_n)`, so the path meets `∂I(Ω_n)` first
(`pathHit_frontier_le`). -/
theorem ae_exit_lt_top {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {F : Set ℂ} (hF : IsClosed F) {z : ℂ}
    (hz : z ∈ invOmega r (r / R) F) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} (hZ : IsPlanarBrownian P Z z) (hc : ∀ ω, Continuous fun t => Z t ω) :
    ∀ᵐ ω ∂P, hittingAfter Z (frontier (invOmega r (r / R) F)) 0 ω < ⊤ := by
  filter_upwards [hZ.ae_eval_zero, ae_hittingAfter_sphere_lt_top hZ hc hR] with ω h0 hS
  rw [hittingAfter_eq_pathHit hc isClosed_sphere ω] at hS
  rw [hittingAfter_eq_pathHit hc isClosed_frontier ω]
  exact lt_of_le_of_lt (pathHit_frontier_le (isOpen_invOmega hr (div_pos hr hR).le hF) isClosed_sphere
    (fun y hy => notMem_invOmega_of_sphere hr hR hy) (hc ω) (by show Z 0 ω ∈ _; rw [h0]; exact hz)) hS

theorem abs_indicator_one_le {α : Type*} (S : Set α) (x : α) : |S.indicator (1 : α → ℝ) x| ≤ 1 := by
  by_cases h : x ∈ S
  · rw [Set.indicator_of_mem h, Pi.one_apply, abs_one]
  · rw [Set.indicator_of_notMem h, abs_zero]
    exact zero_le_one

theorem norm_indicator_one_le {α : Type*} (S : Set α) (x : α) : ‖S.indicator (1 : α → ℝ) x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_indicator_one_le S x

/-- Lines 1560-1578, Step 3: "`P_{-r}{τ_R < τ_{I(F_n)}} = h_n(I(-r)) = P_{-1}{τ_s < τ_{F_n}}`" (the last equality is
the definition of `h_n`, `toReal_measure_lt_eq_hitFirst`). Lemma `l.harmonic-exit` (`harmonic_exit`) on
`D = I(Ω_n)` from `-r`, with `E = ∂I(Ω_n) ∩ exceptSet` (finite), `f = 1_{𝔠_R}` and `h = h_n ∘ I`, which is bounded
and harmonic on `D` (`isMVHarmonicOn_comp_inv`, `0 ≤ h_n ≤ 1`) with the boundary limits of
`tendsto_hitFirst_comp_inv`; `D` is left almost surely (`ae_exit_lt_top`). FILL: almost surely the path does not
visit the finite set `exceptSet` (`IsPlanarBrownian.ae_forall_ne`; `-r ∉ exceptSet`), and then
`f(Z_{τ_{∂D}})` is the indicator of `{τ_R < τ_{I(F_n)}}` (`pathHit_sphere_lt_iff`). Finally `I(-r) = -1`. -/
theorem toReal_measure_lt_eq_hitFirst_neg_one {r R : ℝ} (hr : 0 < r) (hrR : r < R) {cs : Finset ℂ}
    (hc0 : ∀ c ∈ cs, c ≠ 0) {δ : ℝ} (hδ : 0 < δ) (h0F : (0 : ℂ) ∉ diskUnion cs δ)
    (hneg : -(r : ℂ) ∉ (fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℂ}
    (hZ : IsPlanarBrownian P Z (-(r : ℂ))) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    (P {ω | hittingAfter Z (sphere 0 R) 0 ω <
      hittingAfter Z ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) 0 ω}).toReal =
      hitFirst (r / R) (diskUnion cs δ) (-1) := by
  have hR : 0 < R := hr.trans hrR
  have hs : 0 < r / R := div_pos hr hR
  have hF := isClosed_diskUnion cs δ
  have hG := isClosed_inv_image (r := r) (isCompact_diskUnion cs δ) h0F
  have hDo := isOpen_invOmega hr hs.le hF
  have hzD := neg_mem_invOmega hr hrR hneg
  have hfin := ae_exit_lt_top hr hR hF hzD hZ hc
  have hfin' : ∀ᵐ ω ∂P, ω ∈ {ω | hittingAfter Z (frontier (invOmega r (r / R) (diskUnion cs δ))) 0 ω < ⊤} := hfin
  have hfin1 := (mem_ae_iff_prob_eq_one (measurableSet_hittingAfter_lt_top hm hc isClosed_frontier)).1 hfin
  have hfm : Measurable ((frontier (invOmega r (r / R) (diskUnion cs δ))).restrict
      ((sphere (0 : ℂ) R).indicator (1 : ℂ → ℝ))) :=
    (measurable_const.indicator isClosed_sphere.measurableSet).comp measurable_subtype_coe
  -- Lemma `l.harmonic-exit`
  have hex := harmonic_exit (E := frontier (invOmega r (r / R) (diskUnion cs δ)) ∩ exceptSet r (r / R) δ cs)
    (f := (sphere (0 : ℂ) R).indicator (1 : ℂ → ℝ))
    (h := hitFirst (r / R) (diskUnion cs δ) ∘ fun w : ℂ => (r : ℂ) / w) hDo hzD hZ hm hc hfin1
    ((finite_exceptSet r hc0).subset Set.inter_subset_right) Set.inter_subset_left hfm
    ⟨1, fun y _ => abs_indicator_one_le _ y⟩ (isMVHarmonicOn_comp_inv hr hs.le hF)
    ⟨1, fun w _ => abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (hitFirst_nonneg _ _ _), hitFirst_le_one _ _ _⟩⟩
    (fun y hy => tendsto_hitFirst_comp_inv hr hrR hδ hy)
  rw [Measure.restrict_eq_self_of_ae_mem hfin'] at hex
  -- almost surely the path does not visit `exceptSet`
  have hT : ∀ᵐ ω ∂P, ∀ e ∈ exceptSet r (r / R) δ cs, ∀ t, Z t ω ≠ e :=
    (ae_ball_iff (finite_exceptSet r hc0).countable).2 fun e he =>
      hZ.ae_forall_ne (ne_neg_of_mem_exceptSet hr hrR he)
  -- `f(Z_{τ_{∂D}})` is the indicator of `{τ_R < τ_{I(F_n)}}`
  have hS := measurableSet_hittingAfter_lt hm hc (isClosed_sphere (x := (0 : ℂ)) (ε := R)) hG
  have hae : (fun ω => (sphere (0 : ℂ) R).indicator (1 : ℂ → ℝ)
      (stoppedValue Z (hittingAfter Z (frontier (invOmega r (r / R) (diskUnion cs δ))) 0) ω)) =ᵐ[P]
      {ω | hittingAfter Z (sphere 0 R) 0 ω <
        hittingAfter Z ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) 0 ω}.indicator 1 := by
    filter_upwards [hZ.ae_eval_zero, hfin, hT] with ω h0 hω hTω
    have hω' : (hittingAfter Z (frontier (invOmega r (r / R) (diskUnion cs δ))) 0 ω : ℝ≥0∞) ≠ ⊤ := ne_of_lt hω
    show (sphere (0 : ℂ) R).indicator (1 : ℂ → ℝ)
      (Z (WithTop.untopA (hittingAfter Z (frontier (invOmega r (r / R) (diskUnion cs δ))) 0 ω)) ω) = _
    rw [untopA_eq_toNNReal hω']
    rw [hittingAfter_eq_pathHit hc isClosed_frontier ω] at hω ⊢
    have hiff := pathHit_sphere_lt_iff hr hrR h0F (hc ω) (by show Z 0 ω ∈ _; rw [h0]; exact hzD) hω
      (fun t ht => hTω _ ht t rfl)
    have hmem : ω ∈ {ω | hittingAfter Z (sphere 0 R) 0 ω <
        hittingAfter Z ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) 0 ω} ↔
        pathHit (sphere (0 : ℂ) R) (fun t => Z t ω) <
          pathHit ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) (fun t => Z t ω) := by
      show hittingAfter Z (sphere 0 R) 0 ω < hittingAfter Z _ 0 ω ↔ _
      rw [hittingAfter_eq_pathHit hc isClosed_sphere ω, hittingAfter_eq_pathHit hc hG ω]
      exact Iff.rfl
    by_cases hB : pathHit (sphere (0 : ℂ) R) (fun t => Z t ω) <
        pathHit ((fun w : ℂ => (r : ℂ) / w) '' diskUnion cs δ) (fun t => Z t ω)
    · rw [Set.indicator_of_mem (hiff.1 hB), Set.indicator_of_mem (hmem.2 hB), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h => hB (hiff.2 h)), Set.indicator_of_notMem (fun h => hB (hmem.1 h))]
  have hint := (integral_congr_ae hae).trans (integral_indicator_one hS)
  rw [measureReal_def] at hint
  rw [← hint, ← hex]
  show hitFirst (r / R) (diskUnion cs δ) ((r : ℂ) / -(r : ℂ)) = _
  rw [ExercisesSharpBeurling.inv_neg_self hr]

/-! ### Step 4: `n → ∞` (lines 1580-1590) -/

/-- Lines 1580-1586, for one continuous path with `τ_A < ∞`, closed sets `K ⊂ G_n` (for large `n`) and the largest
distance from a point of `G_n` to `K` tending to `0`: eventually `τ_A < τ_{G_n}` if and only if `τ_A < τ_K`. "If
`τ_R < τ_{K₀}`, then the path up to time `τ_R` is a compact set disjoint from `K₀`, so it has positive distance from
`K₀`, and by Step 1 it does not meet `I(F_n)` for large `n`. If instead `τ_{K₀} ≤ τ_R`, then `τ_{I(F_n)} ≤ τ_R` since
`K₀ ⊂ I(F_n)`." -/
theorem eventually_pathHit_lt_iff {A K : Set ℂ} {Gs : ℕ → Set ℂ} (hK : IsClosed K)
    (hG : ∀ᶠ n in atTop, IsClosed (Gs n)) (hsub : ∀ᶠ n in atTop, K ⊆ Gs n)
    (hdist : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Gs n, ∃ x ∈ K, dist y x < ε)
    {u : ℝ≥0 → ℂ} (hu : Continuous u) (hfin : pathHit A u < ⊤) :
    ∀ᶠ n in atTop, (pathHit A u < pathHit (Gs n) u ↔ pathHit A u < pathHit K u) := by
  by_cases hlt : pathHit A u < pathHit K u
  · -- the path up to time `τ_A` is a compact set disjoint from `K`
    have hC : IsCompact (u '' Set.Icc 0 (pathHit A u).toNNReal) := isCompact_Icc.image hu
    have he : ((pathHit A u).toNNReal : ℝ≥0∞) = pathHit A u := ENNReal.coe_toNNReal hfin.ne
    have hdisj : Disjoint (u '' Set.Icc 0 (pathHit A u).toNNReal) K := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ hK'
      have h1 := pathHit_le_of_mem hK hu hK'
      have h2 : (t : ℝ≥0∞) ≤ pathHit A u := by
        rw [← he]
        exact ENNReal.coe_le_coe.2 ht.2
      exact lt_irrefl _ (hlt.trans_le (h1.trans h2))
    -- so it has positive distance from `K`
    obtain ⟨ε, hε, hεd⟩ := exists_pos_forall_lt_edist hC hK hdisj
    filter_upwards [hG, hdist (ε : ℝ) (NNReal.coe_pos.2 hε)] with n hGn hn
    refine iff_of_true ?_ hlt
    by_contra hge
    have hne : pathHit (Gs n) u ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (not_lt.1 hge)
    obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hGn hu hne
    have htT : t ≤ (pathHit A u).toNNReal := by
      rw [← ENNReal.coe_le_coe, he, ← e]
      exact not_lt.1 hge
    obtain ⟨x, hx, hd⟩ := hn _ ht
    have h1 := hεd (u t) ⟨t, ⟨zero_le, htT⟩, rfl⟩ x hx
    have h2 : edist (u t) x < (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact edist_lt_ofReal.2 hd
    exact lt_asymm h1 h2
  · filter_upwards [hsub] with n hn
    exact iff_of_false (fun h => hlt (h.trans_le (pathHit_anti hn u))) hlt

/-- Lines 1584-1590: "Hence, since `τ_R < ∞` almost surely, `1{τ_R < τ_{I(F_n)}} → 1{τ_R < τ_{K₀}}` almost surely, and
in the same way `1{τ_s < τ_{F_n}} → 1{τ_s < τ_{K₁}}` almost surely ... By the bounded convergence theorem": for a
process with continuous paths that reaches the closed set `A` almost surely, and `K`, `G_n` as in
`eventually_pathHit_lt_iff`, `P{τ_A < τ_{G_n}} → P{τ_A < τ_K}`. -/
theorem tendsto_toReal_measure_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {A K : Set ℂ}
    {Gs : ℕ → Set ℂ} (hA : IsClosed A) (hK : IsClosed K) (hG : ∀ᶠ n in atTop, IsClosed (Gs n))
    (hsub : ∀ᶠ n in atTop, K ⊆ Gs n) (hdist : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y ∈ Gs n, ∃ x ∈ K, dist y x < ε)
    (hfin : ∀ᵐ ω ∂P, hittingAfter Z A 0 ω < ⊤) :
    Tendsto (fun n => (P {ω | hittingAfter Z A 0 ω < hittingAfter Z (Gs n) 0 ω}).toReal) atTop
      (𝓝 (P {ω | hittingAfter Z A 0 ω < hittingAfter Z K 0 ω}).toReal) := by
  have hK' := measurableSet_hittingAfter_lt hm hc hA hK
  have e : ∀ S : Set Ω, MeasurableSet S → (P S).toReal = ∫ ω, S.indicator (1 : Ω → ℝ) ω ∂P := fun S hS => by
    rw [integral_indicator_one hS, measureReal_def]
  -- the indicators converge almost surely
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n => {ω | hittingAfter Z A 0 ω < hittingAfter Z (Gs n) 0 ω}.indicator
      (1 : Ω → ℝ) ω) atTop (𝓝 ({ω | hittingAfter Z A 0 ω < hittingAfter Z K 0 ω}.indicator 1 ω)) := by
    filter_upwards [hfin] with ω hω
    rw [hittingAfter_eq_pathHit hc hA ω] at hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hG, eventually_pathHit_lt_iff hK hG hsub hdist (hc ω) hω] with n hGn hn
    have hiff : ω ∈ {ω | hittingAfter Z A 0 ω < hittingAfter Z K 0 ω} ↔
        ω ∈ {ω | hittingAfter Z A 0 ω < hittingAfter Z (Gs n) 0 ω} := by
      show hittingAfter Z A 0 ω < hittingAfter Z K 0 ω ↔ hittingAfter Z A 0 ω < hittingAfter Z (Gs n) 0 ω
      rw [hittingAfter_eq_pathHit hc hA ω, hittingAfter_eq_pathHit hc hK ω, hittingAfter_eq_pathHit hc hGn ω]
      exact hn.symm
    by_cases h : ω ∈ {ω | hittingAfter Z A 0 ω < hittingAfter Z K 0 ω}
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hiff.1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun h' => h (hiff.2 h')]
  -- bounded convergence
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun n ω => {ω | hittingAfter Z A 0 ω < hittingAfter Z (Gs n) 0 ω}.indicator (1 : Ω → ℝ) ω)
    (f := fun ω => {ω | hittingAfter Z A 0 ω < hittingAfter Z K 0 ω}.indicator (1 : Ω → ℝ) ω) (fun _ => 1)
    (hG.mono fun n hGn =>
      (measurable_const.indicator (measurableSet_hittingAfter_lt hm hc hA hGn)).aestronglyMeasurable)
    (Eventually.of_forall fun n => Eventually.of_forall fun ω => norm_indicator_one_le _ ω)
    (integrable_const 1) hae
  rw [e _ hK']
  refine hlim.congr' ?_
  filter_upwards [hG] with n hGn
  exact (e _ (measurableSet_hittingAfter_lt hm hc hA hGn)).symm

/-- Step 1, lines 1502-1504: for each `n > 0` finitely many open disks of radius `1/n` centred at points of `K₁` cover
`K₁` (`exists_cover`); for `n = 0` the empty set of centres. -/
theorem exists_centres {K₁ : Set ℂ} (hK : IsCompact K₁) (n : ℕ) :
    ∃ cs : Finset ℂ, (∀ c ∈ cs, c ∈ K₁) ∧ (0 < n → K₁ ⊆ ⋃ c ∈ cs, ball c (1 / (n : ℝ))) := by
  by_cases hn : 0 < n
  · obtain ⟨cs, h1, h2⟩ := exists_cover hK (δ := 1 / (n : ℝ)) (one_div_pos.2 (Nat.cast_pos.2 hn))
    exact ⟨cs, h1, fun _ => h2⟩
  · exact ⟨∅, fun c hc => absurd hc (Finset.notMem_empty c), fun h => absurd h hn⟩

/-- `eq:sharp-beurling-inversion` (solution lines 1493-1590): for `0 < r < R`, a compact `K₀ ⊂ {r ≤ |y| ≤ R}` with
`-r ∉ K₀`, `s = r/R` and `K₁ = I(K₀)`, `P_{-r}{τ_R < τ_{K₀}} = P_{-1}{τ_s < τ_{K₁}}`. Step 1: the centres of the disks
of `F_n` (`exists_centres`), `K₁ ⊂ F_n` (`subset_interior_diskUnion`), `F_n ⊂ {|w| > s/2}`
(`half_lt_norm_of_mem_diskUnion`), `K₀ ⊂ I(F_n)` (`subset_image_diskUnion`), the largest distance from a point of
`I(F_n)` to `K₀` tends to `0` (`exists_dist_lt`), and `-r ∉ I(F_n)` for large `n` (`exists_notMem_image`). Step 3
(`toReal_measure_lt_eq_hitFirst_neg_one`, `toReal_measure_lt_eq_hitFirst`) gives
`P_{-r}{τ_R < τ_{I(F_n)}} = P_{-1}{τ_s < τ_{F_n}}` for large `n`. Step 4 (`tendsto_toReal_measure_lt`, lines
1580-1590): the left side tends to `P_{-r}{τ_R < τ_{K₀}}` (`τ_R < ∞` almost surely), the right side to
`P_{-1}{τ_s < τ_{K₁}}` (Brownian motion from `-1` hits `𝔠_s` almost surely; every point of `F_n` is within `1/n` of
`K₁`, `exists_dist_le_of_mem_diskUnion`). -/
theorem sharpBeurlingInversion : SharpBeurlingInversion.{u} := by
  unfold SharpBeurlingInversion
  intro r R hr hrR K₀ hK₀ hann hneg Ω _ P _ Z hZ hm hc Ω' _ P' _ Z' hZ' hm' hc'
  have hR : 0 < R := hr.trans hrR
  have hs : 0 < r / R := div_pos hr hR
  obtain ⟨hK₁, hK₁n⟩ := ExercisesSharpBeurling.inv_image_props hr hK₀ hann
  set K₁ := (fun w : ℂ => (r : ℂ) / w) '' K₀ with hK₁def
  have hK₁s : ∀ x ∈ K₁, r / R ≤ ‖x‖ := fun x hx => (hK₁n x hx).1
  have hI₀ : MapsTo (fun w : ℂ => (r : ℂ) / w) K₀ K₁ := fun x hx => ⟨x, hx, rfl⟩
  have hI₁ : MapsTo (fun w : ℂ => (r : ℂ) / w) K₁ K₀ := fun x hx => (mem_inv_image_iff hr.ne').1 hx
  -- Step 1
  choose cs hcsK hcsc using exists_centres hK₁
  have hev2 : ∀ᶠ n : ℕ in atTop, 2 / (r / R) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have hFsub : ∀ᶠ n : ℕ in atTop, K₁ ⊆ diskUnion (cs n) (1 / (n : ℝ)) := hev2.mono fun n hn =>
    (subset_interior_diskUnion (hcsc n (by exact_mod_cast lt_trans (div_pos two_pos hs) hn))).trans
      interior_subset
  have h0F : ∀ᶠ n : ℕ in atTop, (0 : ℂ) ∉ diskUnion (cs n) (1 / (n : ℝ)) := hev2.mono fun n hn h => by
    have h1 := half_lt_norm_of_mem_diskUnion hK₁s (hcsK n) (one_div_lt_half hs hn) h
    rw [norm_zero] at h1
    linarith
  have hGc : ∀ᶠ n : ℕ in atTop, IsClosed ((fun w : ℂ => (r : ℂ) / w) '' diskUnion (cs n) (1 / (n : ℝ))) :=
    h0F.mono fun n hn => isClosed_inv_image (isCompact_diskUnion _ _) hn
  obtain ⟨N₀, hN₀⟩ := exists_notMem_image hs hK₁s hI₁ hK₀.isClosed hneg
  have hnegn : ∀ᶠ n : ℕ in atTop, -(r : ℂ) ∉ (fun w : ℂ => (r : ℂ) / w) '' diskUnion (cs n) (1 / (n : ℝ)) :=
    (hev2.and (eventually_ge_atTop N₀)).mono fun n hn => hN₀ n hn.2 hn.1 (cs n) (hcsK n)
  -- Step 4: the left side
  have hL := tendsto_toReal_measure_lt (P := P) hm hc (A := sphere 0 R) (K := K₀)
    (Gs := fun n => (fun w : ℂ => (r : ℂ) / w) '' diskUnion (cs n) (1 / (n : ℝ))) isClosed_sphere
    hK₀.isClosed hGc (hFsub.mono fun n hn => subset_image_diskUnion hr.ne' hI₀ hn)
    (fun ε hε => by
      obtain ⟨N, hN⟩ := exists_dist_lt hs hK₁s hI₁ hε
      exact (hev2.and (eventually_ge_atTop N)).mono fun n hn => hN n hn.2 hn.1 (cs n) (hcsK n))
    (ae_hittingAfter_sphere_lt_top hZ hc hR)
  -- Step 4: the right side
  have hRt := tendsto_toReal_measure_lt (P := P') hm' hc' (A := sphere 0 (r / R)) (K := K₁)
    (Gs := fun n => diskUnion (cs n) (1 / (n : ℝ))) isClosed_sphere hK₁.isClosed
    (Eventually.of_forall fun n => isClosed_diskUnion _ _) hFsub
    (fun ε hε => (tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε)).mono fun n hn y hy => by
      obtain ⟨c, hc, hd⟩ := exists_dist_le_of_mem_diskUnion (hcsK n) hy
      exact ⟨c, hc, hd.trans_lt hn⟩)
    (ae_hittingAfter_sphere_lt_top hZ' hc' hs)
  -- Step 3, for large `n`
  have heq : ∀ᶠ n : ℕ in atTop,
      (P {ω | hittingAfter Z (sphere 0 R) 0 ω <
        hittingAfter Z ((fun w : ℂ => (r : ℂ) / w) '' diskUnion (cs n) (1 / (n : ℝ))) 0 ω}).toReal =
      (P' {ω | hittingAfter Z' (sphere 0 (r / R)) 0 ω <
        hittingAfter Z' (diskUnion (cs n) (1 / (n : ℝ))) 0 ω}).toReal := by
    filter_upwards [hev2, h0F, hnegn] with n hn h0 hng
    rw [toReal_measure_lt_eq_hitFirst hZ' hm' hc' (isClosed_diskUnion _ _)]
    refine toReal_measure_lt_eq_hitFirst_neg_one hr hrR (fun c hc h => ?_)
      (one_div_pos.2 (lt_trans (div_pos two_pos hs) hn)) h0 hng hZ hm hc
    have h1 := hK₁s c (hcsK n c hc)
    rw [h, norm_zero] at h1
    linarith
  have hlim := tendsto_nhds_unique (hL.congr' heq) hRt
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 hlim

end LaplacianGrowth.Continuum.ExercisesBrownianSharpBeurling
