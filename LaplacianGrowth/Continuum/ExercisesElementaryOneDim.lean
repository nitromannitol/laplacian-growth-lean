import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Superharmonic functions on the line (exercise `x.superharmonicinonedimension`)

Library lemmas for the exercise `x.superharmonicinonedimension` of the chapter on continuous potential theory (book pin
`65beea4`, `chapter-continuous-potential-theory.tex` line 2701; solution in `chapter-solutions.tex`, lines 1250-1273).

The exercise is stated on `ℝ` itself, and the minimum principle of the library (`minimumPrinciple_majorize`,
`l.minimumprinciple` (b)) is stated on `ℝ^d = EucSpace d`. The two are joined by the coordinate map
`lineEquiv : EucSpace 1 ≃ᵐ ℝ`, which preserves distances and Lebesgue measure, so that superharmonicity passes through it
(`isSuperharmonicAt_comp_measurableEquiv`).

* `affine_le_of_le_endpoints`: `u` lies above its chords (solution lines 1251-1256).
* `ne_top_of_isSuperharmonicOn`, `concaveOn_toReal`, `continuous_of_isSuperharmonicOn`: `u` is finite everywhere, concave and
  continuous (solution lines 1256-1264).
* `concaveOn_hasDerivWithinAt_rightDeriv`, `concaveOn_hasDerivWithinAt_leftDeriv`, `concaveOn_rightDeriv_le_leftDeriv`
  (FILL: the concave forms of Mathlib's lemmas on one-sided derivatives of convex functions) and
  `countable_not_differentiableAt_toReal`: `u` is differentiable off a countable set (solution lines 1266-1270).
* `isSuperharmonicOn_neg_abs`, `not_differentiableAt_neg_abs`: the example `-|x|` (solution lines 1271-1272).
-/

open Set Filter Topology MeasureTheory Metric

namespace LaplacianGrowth.Continuum.ExercisesElementary

/-! ### Transfer of superharmonicity through a measure preserving isometry -/

section Transfer

variable {E F : Type*} [NormedAddCommGroup E] [MeasureSpace E] [NormedAddCommGroup F] [MeasureSpace F]
  [OpensMeasurableSpace F]

/-- FILL for `x.superharmonicinonedimension` (solution line 1255, where the minimum principle on `ℝ^d` is applied on the
line): if `e : E ≃ᵐ F` preserves distances and volume and `u` is superharmonic at `e x`, then `u ∘ e` is superharmonic at
`x`. The balls of `E` are the preimages of the balls of `F`, and integrals and volumes over them agree. -/
theorem isSuperharmonicAt_comp_measurableEquiv (e : E ≃ᵐ F) (hmp : MeasurePreserving e volume volume)
    (hiso : ∀ x y : E, dist (e x) (e y) = dist x y) {u : F → EReal} {x : E} (h : IsSuperharmonicAt u (e x)) :
    IsSuperharmonicAt (fun z => u (e z)) x := by
  obtain ⟨W, hW, hL, hmv⟩ := h
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hcont : Continuous e := (isometry_iff_dist_eq.2 hiso).continuous
  have hball : ∀ (y : E) (r : ℝ), e ⁻¹' ball (e y) r = ball y r := by
    intro y r
    ext z
    simp only [mem_preimage, mem_ball, hiso]
  refine ⟨e ⁻¹' W, hcont.continuousAt.preimage_mem_nhds hW, ⟨?_, ?_⟩, fun y r hr hsub => ?_⟩
  · exact (hmp.restrict_preimage_emb hemb W).quasiMeasurePreserving.ae hL.1
  · exact (hmp.integrableOn_comp_preimage hemb).2 hL.2
  · have hsub' : ball (e y) r ⊆ W := by
      intro w hw
      have hw' : e.symm w ∈ ball y r := by
        rw [← hball y r, mem_preimage, e.apply_symm_apply]
        exact hw
      have hmem := hsub hw'
      rwa [mem_preimage, e.apply_symm_apply] at hmem
    have havg : eBallAvg (fun z => u (e z)) y r = eBallAvg u (e y) r := by
      unfold eBallAvg
      rw [setAverage_eq, setAverage_eq, ← hball y r,
        hmp.setIntegral_preimage_emb hemb (fun w => (u w).toReal) (ball (e y) r),
        hmp.measureReal_preimage measurableSet_ball.nullMeasurableSet]
    show (eBallAvg (fun z => u (e z)) y r : EReal) ≤ u (e y)
    rw [havg]
    exact hmv (e y) r hr hsub'

/-- FILL for `x.superharmonicinonedimension`: `isSuperharmonicAt_comp_measurableEquiv` on the whole space. -/
theorem isSuperharmonicOn_univ_comp_measurableEquiv (e : E ≃ᵐ F) (hmp : MeasurePreserving e volume volume)
    (hiso : ∀ x y : E, dist (e x) (e y) = dist x y) {u : F → EReal} (h : IsSuperharmonicOn (univ : Set F) u) :
    IsSuperharmonicOn (univ : Set E) (fun z => u (e z)) :=
  ⟨fun x _ => h.1 (e x) (mem_univ _),
    fun x _ => isSuperharmonicAt_comp_measurableEquiv e hmp hiso (h.2 (e x) (mem_univ _))⟩

end Transfer

/-! ### The line as `ℝ^1` -/

/-- The coordinate map `ℝ^1 → ℝ`, `x ↦ x_0`, as a measurable equivalence (FILL for `x.superharmonicinonedimension`: the
exercise is on `ℝ`, the minimum principle of the library on `ℝ^d`). -/
noncomputable def lineEquiv : EucSpace 1 ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

/-- `lineEquiv x = x_0`. -/
theorem lineEquiv_apply (x : EucSpace 1) : lineEquiv x = x 0 := rfl

/-- The coordinate map `ℝ^1 → ℝ` preserves Lebesgue measure. -/
theorem measurePreserving_lineEquiv : MeasurePreserving lineEquiv volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans (volume_preserving_funUnique (Fin 1) ℝ)

/-- The coordinate map `ℝ^1 → ℝ` preserves distances. -/
theorem dist_lineEquiv (x y : EucSpace 1) : dist (lineEquiv x) (lineEquiv y) = dist x y := by
  have h0 : (0 : ℝ) ≤ dist (x 0) (y 0) := dist_nonneg
  rw [EuclideanSpace.dist_eq x y, Fin.sum_univ_one, Real.sqrt_sq h0, lineEquiv_apply, lineEquiv_apply]

/-- The inverse of the coordinate map preserves distances. -/
theorem dist_lineEquiv_symm (s t : ℝ) : dist (lineEquiv.symm s) (lineEquiv.symm t) = dist s t := by
  rw [← dist_lineEquiv, lineEquiv.apply_symm_apply, lineEquiv.apply_symm_apply]

/-- `|lineEquiv⁻¹ t| = |t|`. -/
theorem norm_lineEquiv_symm (t : ℝ) : ‖lineEquiv.symm t‖ = |t| := by
  have h := lineEquiv_apply (lineEquiv.symm t)
  rw [lineEquiv.apply_symm_apply] at h
  have h0 : (0 : ℝ) ≤ ‖(lineEquiv.symm t) 0‖ := norm_nonneg _
  rw [EuclideanSpace.norm_eq (lineEquiv.symm t), Fin.sum_univ_one, Real.sqrt_sq h0, Real.norm_eq_abs, ← h]

/-- FILL for `x.superharmonicinonedimension` (solution lines 1251-1255, "let `ℓ` be affine"): an affine function of the
coordinate is harmonic on `ℝ^1`; the ball average of the linear part is `setAverage_ball_linear`, and the average of a
constant is the constant. -/
theorem isMVHarmonicOn_affine (α β : ℝ) :
    IsMVHarmonicOn (univ : Set (EucSpace 1)) (fun x => α * x 0 + β) := by
  intro x _
  have hc : Continuous fun z : EucSpace 1 => α * z 0 + β := by fun_prop
  refine ⟨ball x 1, ball_mem_nhds x one_pos, integrableOn_ball_of_continuous hc x 1, fun y r hr _ => ?_⟩
  have h1 := setAverage_ball_linear (le_refl 1) (fun _ => α) y hr
  simp only [Fin.sum_univ_one] at h1
  have hV : 0 < volume.real (ball y r) := by
    rw [volume_real_ball (le_refl 1) y hr.le]
    exact mul_pos (GreenContinuum.unitBallVolume_pos 1) (pow_pos hr 1)
  have hi1 : IntegrableOn (fun z : EucSpace 1 => α * z 0) (ball y r) :=
    integrableOn_ball_of_continuous (by fun_prop) y r
  have hi2 : IntegrableOn (fun _ : EucSpace 1 => β) (ball y r) :=
    integrableOn_ball_of_continuous continuous_const y r
  have hsplit : ∫ z in ball y r, (α * z 0 + β) = (∫ z in ball y r, α * z 0) + ∫ _ in ball y r, β :=
    integral_add hi1 hi2
  show α * y 0 + β = ⨍ z in ball y r, (α * z 0 + β)
  rw [setAverage_eq, hsplit, setIntegral_const, smul_add, ← setAverage_eq, h1, smul_smul, inv_mul_cancel₀ hV.ne',
    one_smul]

/-! ### Chords -/

/-- Solution of `x.superharmonicinonedimension`, lines 1251-1256: let `u` be lower semicontinuous and superharmonic on `ℝ`,
`a < b`, and `ℓ(t) = α t + β` affine with `ℓ(a) ≤ u(a)` and `ℓ(b) ≤ u(b)`. Then `u ≥ ℓ` on `[a, b]`, by the minimum
principle `l.minimumprinciple` (b) (`minimumPrinciple_majorize`, applied on `ℝ^1` to `u ∘ lineEquiv` on the preimage of
`(a, b)`; FILL: its closure lies over `[a, b]` and its boundary over `{a, b}`).
DIFFERENCE OF FORM (E-056): line 1256-1257, "concave as an `ℝ ∪ {+∞}`-valued
function": kept in chord form, since `ConcaveOn` needs a codomain with a scalar action of `ℝ` and `EReal` has none. -/
theorem affine_le_of_le_endpoints {u : ℝ → EReal} (hu : IsSuperharmonicOn (univ : Set ℝ) u)
    (hlsc : LowerSemicontinuous u) {a b : ℝ} (hab : a < b) (α β : ℝ) (ha : ((α * a + β : ℝ) : EReal) ≤ u a)
    (hb : ((α * b + β : ℝ) : EReal) ≤ u b) {t : ℝ} (ht : t ∈ Icc a b) : ((α * t + β : ℝ) : EReal) ≤ u t := by
  have hcont : Continuous lineEquiv := (isometry_iff_dist_eq.2 dist_lineEquiv).continuous
  have hvsup : IsSuperharmonicOn (univ : Set (EucSpace 1)) (fun x => u (lineEquiv x)) :=
    isSuperharmonicOn_univ_comp_measurableEquiv lineEquiv measurePreserving_lineEquiv dist_lineEquiv hu
  have hvlsc : LowerSemicontinuous (fun x : EucSpace 1 => u (lineEquiv x)) := hlsc.comp hcont
  have hΩ : IsOpen (lineEquiv ⁻¹' Ioo a b) := isOpen_Ioo.preimage hcont
  have hbdd : Bornology.IsBounded (lineEquiv ⁻¹' Ioo a b) := by
    have hball : Bornology.IsBounded (ball (lineEquiv.symm a) (b - a)) := Metric.isBounded_ball
    refine hball.subset fun x hx => ?_
    have hx' : lineEquiv x ∈ Ioo a b := hx
    rw [mem_ball, ← dist_lineEquiv, lineEquiv.apply_symm_apply, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hfr : ∀ x ∈ frontier (lineEquiv ⁻¹' Ioo a b), lineEquiv x = a ∨ lineEquiv x = b := by
    intro x hx
    rw [hΩ.frontier_eq] at hx
    have h1 : lineEquiv x ∈ Icc a b := by
      have hcl := hcont.closure_preimage_subset (Ioo a b) hx.1
      rwa [mem_preimage, closure_Ioo hab.ne] at hcl
    rcases h1.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases h1.2.eq_or_lt with h' | h'
      · exact Or.inr h'
      · exact absurd (show lineEquiv x ∈ Ioo a b from ⟨h, h'⟩) hx.2
  have hfun : (fun x : EucSpace 1 => α * lineEquiv x + β) = fun x => α * x 0 + β :=
    funext fun x => by rw [lineEquiv_apply]
  have hh : IsMVHarmonicOn (lineEquiv ⁻¹' Ioo a b) (fun x : EucSpace 1 => α * lineEquiv x + β) := by
    rw [hfun]
    exact fun x _ => isMVHarmonicOn_affine α β x (mem_univ _)
  have hhc : Continuous (fun x : EucSpace 1 => α * lineEquiv x + β) :=
    (continuous_const.mul hcont).add continuous_const
  have key : ∀ x ∈ closure (lineEquiv ⁻¹' Ioo a b), ((α * lineEquiv x + β : ℝ) : EReal) ≤ u (lineEquiv x) := by
    refine minimumPrinciple_majorize (le_refl 1) hbdd hΩ (u := fun x => u (lineEquiv x))
      (h := fun x => α * lineEquiv x + β) (fun _ _ => hu.1 _ (mem_univ _)) (hvlsc.lowerSemicontinuousOn _)
      (hvsup.mono (subset_univ _)) hh hhc.continuousOn fun x hx => ?_
    show ((α * lineEquiv x + β : ℝ) : EReal) ≤ u (lineEquiv x)
    rcases hfr x hx with h | h
    · rw [h]
      exact ha
    · rw [h]
      exact hb
  rcases ht.1.eq_or_lt with h | h
  · rw [← h]
    exact ha
  rcases ht.2.eq_or_lt with h' | h'
  · rw [h']
    exact hb
  have hmem : lineEquiv.symm t ∈ lineEquiv ⁻¹' Ioo a b := by
    rw [mem_preimage, lineEquiv.apply_symm_apply]
    exact ⟨h, h'⟩
  have hkey := key _ (subset_closure hmem)
  rwa [lineEquiv.apply_symm_apply] at hkey

/-! ### Finite everywhere, concave, continuous -/

/-- Solution of `x.superharmonicinonedimension`, lines 1259-1260 ("by local integrability, `u` is finite almost
everywhere", so there are points to the right of `x₀`, as close as we like, where `u` is finite): if `u` is superharmonic
at `x₀` and `x₀ < c`, then `u(y) < +∞` for some `y ∈ (x₀, c)`. FILL: an interval `(x₀, c')` inside the neighbourhood of
the definition has positive length, so it is not contained in a null set. -/
theorem exists_mem_Ioo_ne_top {u : ℝ → EReal} {x₀ : ℝ} (h : IsSuperharmonicAt u x₀) {c : ℝ} (hc : x₀ < c) :
    ∃ y ∈ Ioo x₀ c, u y ≠ ⊤ := by
  obtain ⟨W, hW, hL, -⟩ := h
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 hW
  have hsub : Ioo x₀ (min c (x₀ + ε)) ⊆ W := fun t ht => hεW (by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2, min_le_right c (x₀ + ε)]⟩)
  have hlt : x₀ < min c (x₀ + ε) := lt_min hc (by linarith)
  haveI : (ae (volume.restrict (Ioo x₀ (min c (x₀ + ε))))).NeBot := by
    rw [ae_neBot, ne_eq, Measure.restrict_eq_zero, Real.volume_Ioo, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨y, hy, hyI⟩ :=
    ((ae_restrict_of_ae_restrict_of_subset hsub hL.1).and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨y, ⟨hyI.1, lt_of_lt_of_le hyI.2 (min_le_left _ _)⟩, hy.1⟩

/-- Solution of `x.superharmonicinonedimension`, lines 1259-1263: a lower semicontinuous superharmonic function `u` on `ℝ`
is finite everywhere. If `u(x₀) = +∞`, choose `x₀ < z < y` with `u` finite at `z` and `y`; every affine function through
`(y, u(y))` lies below `u` at `x₀` and at `y`, hence at `z` (`affine_le_of_le_endpoints`), and one of them is above
`u(z)` at `z`.
DIFFERENCE OF FORM (E-056): concavity at `z` with `u(x₀) = +∞`, in chord form
(lines 1259-1262: an affine minorant at `x₀` and `y`, of any slope, that exceeds `u(z)` at `z`). -/
theorem ne_top_of_isSuperharmonicOn {u : ℝ → EReal} (hu : IsSuperharmonicOn (univ : Set ℝ) u)
    (hlsc : LowerSemicontinuous u) (x₀ : ℝ) : u x₀ ≠ ⊤ := by
  intro htop
  obtain ⟨y, hyI, hy⟩ := exists_mem_Ioo_ne_top (hu.2 x₀ (mem_univ _)) (lt_add_one x₀)
  obtain ⟨z, hzI, hz⟩ := exists_mem_Ioo_ne_top (hu.2 x₀ (mem_univ _)) hyI.1
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, u y = (Y : EReal) := ⟨(u y).toReal, (EReal.coe_toReal hy (hu.1 y (mem_univ _))).symm⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, u z = (Z : EReal) := ⟨(u z).toReal, (EReal.coe_toReal hz (hu.1 z (mem_univ _))).symm⟩
  have hyz : 0 < y - z := sub_pos.2 hzI.2
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (y - z) = Z - Y + (y - z) :=
    ⟨(Z - Y) / (y - z) + 1, by rw [add_mul, div_mul_cancel₀ _ hyz.ne', one_mul]⟩
  have ha : ((-s * x₀ + (Y + s * y) : ℝ) : EReal) ≤ u x₀ := by
    rw [htop]
    exact le_top
  have hb : ((-s * y + (Y + s * y) : ℝ) : EReal) ≤ u y := by
    rw [hY, EReal.coe_le_coe_iff]
    linarith
  have key := affine_le_of_le_endpoints hu hlsc (hzI.1.trans hzI.2) (-s) (Y + s * y) ha hb ⟨hzI.1.le, hzI.2.le⟩
  rw [hZ, EReal.coe_le_coe_iff] at key
  linarith

/-- Solution of `x.superharmonicinonedimension`, lines 1256-1257 and 1263: `u` lies above its chords
(`affine_le_of_le_endpoints`) and is finite (`ne_top_of_isSuperharmonicOn`), so its real part is concave on `ℝ`. -/
theorem concaveOn_toReal {u : ℝ → EReal} (hu : IsSuperharmonicOn (univ : Set ℝ) u)
    (hlsc : LowerSemicontinuous u) : ConcaveOn ℝ univ (fun x => (u x).toReal) := by
  have hfin : ∀ x, u x = (((u x).toReal : ℝ) : EReal) := fun x =>
    (EReal.coe_toReal (ne_top_of_isSuperharmonicOn hu hlsc x) (hu.1 x (mem_univ _))).symm
  refine LinearOrder.concaveOn_of_lt convex_univ fun x _ y _ hxy a b ha hb hab => ?_
  have hyx : 0 < y - x := sub_pos.2 hxy
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α * (y - x) = (u y).toReal - (u x).toReal :=
    ⟨((u y).toReal - (u x).toReal) / (y - x), div_mul_cancel₀ _ hyx.ne'⟩
  have hax : ((α * x + ((u x).toReal - α * x) : ℝ) : EReal) ≤ u x := by
    rw [show α * x + ((u x).toReal - α * x) = (u x).toReal from by ring]
    exact (hfin x).ge
  have hay : ((α * y + ((u x).toReal - α * x) : ℝ) : EReal) ≤ u y := by
    rw [show α * y + ((u x).toReal - α * x) = (u y).toReal from by linarith]
    exact (hfin y).ge
  have e1 : a * x + b * y = x + b * (y - x) := by linear_combination x * hab
  have e2 : a * x + b * y = y - a * (y - x) := by linear_combination y * hab
  have ht : a * x + b * y ∈ Icc x y :=
    ⟨by rw [e1]; exact le_add_of_nonneg_right (mul_nonneg hb.le hyx.le),
      by rw [e2]; exact sub_le_self _ (mul_nonneg ha.le hyx.le)⟩
  have key := affine_le_of_le_endpoints hu hlsc hxy α ((u x).toReal - α * x) hax hay ht
  rw [hfin (a * x + b * y), EReal.coe_le_coe_iff] at key
  have e3 : a * (u x).toReal + b * (u y).toReal = α * (a * x + b * y) + ((u x).toReal - α * x) := by
    linear_combination (-b) * hα + ((u x).toReal - α * x) * hab
  show a * (u x).toReal + b * (u y).toReal ≤ (u (a * x + b * y)).toReal
  rw [e3]
  exact key

/-- Solution of `x.superharmonicinonedimension`, lines 1263-1264: `u` is finite everywhere, "hence continuous, since
every finite concave function on `ℝ` is continuous" (`ConcaveOn.continuousOn`). -/
theorem continuous_of_isSuperharmonicOn {u : ℝ → EReal} (hu : IsSuperharmonicOn (univ : Set ℝ) u)
    (hlsc : LowerSemicontinuous u) : Continuous u := by
  have hfin : ∀ x, u x = (((u x).toReal : ℝ) : EReal) := fun x =>
    (EReal.coe_toReal (ne_top_of_isSuperharmonicOn hu hlsc x) (hu.1 x (mem_univ _))).symm
  have hU : Continuous fun x => (u x).toReal :=
    continuousOn_univ.1 ((concaveOn_toReal hu hlsc).continuousOn isOpen_univ)
  have hcoe : Continuous fun x => (((u x).toReal : ℝ) : EReal) := continuous_coe_real_ereal.comp hU
  have hfun : (fun x => (((u x).toReal : ℝ) : EReal)) = u := funext fun x => (hfin x).symm
  rw [hfun] at hcoe
  exact hcoe

/-! ### Differentiability off a countable set -/

/-- FILL for the solution of `x.superharmonicinonedimension`, line 1266 ("the one-sided derivatives of a concave function
exist"), right derivative: a concave `f` on `ℝ` has the right derivative `derivWithin f (Ioi x) x` at every `x`. Mathlib's
`ConvexOn.hasDerivWithinAt_rightDeriv_of_mem_interior` for the convex `-f`. -/
theorem concaveOn_hasDerivWithinAt_rightDeriv {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f) (x : ℝ) :
    HasDerivWithinAt f (derivWithin f (Ioi x) x) (Ioi x) x := by
  have h := (hf.neg.hasDerivWithinAt_rightDeriv_of_mem_interior (x := x) (by simp)).neg
  rw [derivWithin.neg, neg_neg] at h
  simpa using h

/-- FILL for the solution of `x.superharmonicinonedimension`, line 1266, left derivative: a concave `f` on `ℝ` has the left
derivative `derivWithin f (Iio x) x` at every `x` (`ConvexOn.hasDerivWithinAt_leftDeriv_of_mem_interior` for `-f`). -/
theorem concaveOn_hasDerivWithinAt_leftDeriv {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f) (x : ℝ) :
    HasDerivWithinAt f (derivWithin f (Iio x) x) (Iio x) x := by
  have h := (hf.neg.hasDerivWithinAt_leftDeriv_of_mem_interior (x := x) (by simp)).neg
  rw [derivWithin.neg, neg_neg] at h
  simpa using h

/-- FILL for the solution of `x.superharmonicinonedimension`, lines 1266-1267 ("nonincreasing", at one point): for a
concave `f` on `ℝ`, `f'₊(x) ≤ f'₋(x)` (`ConvexOn.leftDeriv_le_rightDeriv_of_mem_interior` for `-f`). -/
theorem concaveOn_rightDeriv_le_leftDeriv {f : ℝ → ℝ} (hf : ConcaveOn ℝ univ f) (x : ℝ) :
    derivWithin f (Ioi x) x ≤ derivWithin f (Iio x) x := by
  have h := hf.neg.leftDeriv_le_rightDeriv_of_mem_interior (x := x) (by simp)
  rw [derivWithin.neg, derivWithin.neg] at h
  exact neg_le_neg_iff.1 h

/-- Solution of `x.superharmonicinonedimension`, lines 1266-1270: a lower semicontinuous superharmonic function `u` on `ℝ` is
differentiable outside a countable set. `u` is finite and concave (`concaveOn_toReal`). "The one-sided derivatives of a
concave function exist and are nonincreasing" (`concaveOn_hasDerivWithinAt_rightDeriv`,
`concaveOn_hasDerivWithinAt_leftDeriv`; `u'₋(y) ≤ slope ≤ u'₊(x)` for `x < y` by Mathlib's `ConcaveOn.leftDeriv_le_slope`,
`ConcaveOn.slope_le_rightDeriv`, and `u'₊(x) ≤ u'₋(x)` by `concaveOn_rightDeriv_le_leftDeriv`), "and at each point of
nondifferentiability the open interval between the right and left derivatives is nonempty" (`u'₊(x) < u'₋(x)`: equal
one-sided derivatives glue to a derivative). "These intervals are pairwise disjoint, so choosing a rational number from
each interval shows that there are at most countably many such points": for `x < y` both such points,
`q(y) < u'₋(y) ≤ u'₊(x) < q(x)`, so `x ↦ q(x)` is injective into `ℚ`. -/
theorem countable_not_differentiableAt_toReal {u : ℝ → EReal} (hu : IsSuperharmonicOn (univ : Set ℝ) u)
    (hlsc : LowerSemicontinuous u) : {x : ℝ | ¬ DifferentiableAt ℝ (fun y => (u y).toReal) x}.Countable := by
  have hU := concaveOn_toReal hu hlsc
  set U : ℝ → ℝ := fun y => (u y).toReal with hUdef
  -- the one-sided derivatives exist and are nonincreasing
  have hr : ∀ x, HasDerivWithinAt U (derivWithin U (Ioi x) x) (Ioi x) x := concaveOn_hasDerivWithinAt_rightDeriv hU
  have hl : ∀ x, HasDerivWithinAt U (derivWithin U (Iio x) x) (Iio x) x := concaveOn_hasDerivWithinAt_leftDeriv hU
  have hmono : ∀ x y : ℝ, x < y → derivWithin U (Iio y) y ≤ derivWithin U (Ioi x) x := fun x y hxy =>
    (hU.leftDeriv_le_slope (mem_univ x) (mem_univ y) hxy (hl y).differentiableWithinAt).trans
      (hU.slope_le_rightDeriv (mem_univ x) (mem_univ y) hxy (hr x).differentiableWithinAt)
  -- at a point of nondifferentiability the interval `(u'₊(x), u'₋(x))` is nonempty
  have hlt : ∀ x : ℝ, ¬ DifferentiableAt ℝ U x → derivWithin U (Ioi x) x < derivWithin U (Iio x) x := by
    intro x hx
    refine lt_of_le_of_ne (concaveOn_rightDeriv_le_leftDeriv hU x) fun heq => hx ?_
    have hl' := hasDerivWithinAt_Iio_iff_Iic.1 (hl x)
    have hr' := hasDerivWithinAt_Ioi_iff_Ici.1 (hr x)
    rw [heq] at hr'
    have hlr := hl'.union hr'
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hlr
    exact hlr.differentiableAt
  -- a rational number in each interval
  have hq : ∀ x : ℝ, ∃ q : ℚ, ¬ DifferentiableAt ℝ U x →
      derivWithin U (Ioi x) x < (q : ℝ) ∧ (q : ℝ) < derivWithin U (Iio x) x := by
    intro x
    by_cases hx : DifferentiableAt ℝ U x
    · exact ⟨0, fun h => absurd hx h⟩
    · obtain ⟨q, h1, h2⟩ := exists_rat_btwn (hlt x hx)
      exact ⟨q, fun _ => ⟨h1, h2⟩⟩
  choose q hq using hq
  -- the intervals are pairwise disjoint, so the rationals differ
  have hstrict : ∀ x y : ℝ, ¬ DifferentiableAt ℝ U x → ¬ DifferentiableAt ℝ U y → x < y →
      ((q y : ℚ) : ℝ) < ((q x : ℚ) : ℝ) := fun x y hx hy hxy =>
    (hq y hy).2.trans_le ((hmono x y hxy).trans (hq x hx).1.le)
  refine Set.countable_of_injective_of_countable_image (f := q) (fun x hx y hy hxy => ?_) (Set.to_countable _)
  rcases lt_trichotomy x y with h | h | h
  · have hlt' := hstrict x y hx hy h
    rw [hxy] at hlt'
    exact absurd hlt' (lt_irrefl _)
  · exact h
  · have hlt' := hstrict y x hy hx h
    rw [hxy] at hlt'
    exact absurd hlt' (lt_irrefl _)

/-! ### The example `-|x|` -/

/-- Solution of `x.superharmonicinonedimension`, lines 1271-1272: `u(x) = -|x|` is superharmonic on `ℝ`. This is
`E.distancefunction` (`distanceFunction`: `|x|` is subharmonic on `ℝ^d`) for `d = 1`, read on `ℝ` through the coordinate
map (`isSuperharmonicOn_univ_comp_measurableEquiv`). -/
theorem isSuperharmonicOn_neg_abs : IsSuperharmonicOn (univ : Set ℝ) (fun x => ((-|x| : ℝ) : EReal)) := by
  have h : IsSuperharmonicOn (univ : Set (EucSpace 1)) (fun x => -((‖x‖ : ℝ) : EReal)) :=
    distanceFunction (le_refl 1)
  have h' : IsSuperharmonicOn (univ : Set ℝ) (fun t => -((‖lineEquiv.symm t‖ : ℝ) : EReal)) :=
    isSuperharmonicOn_univ_comp_measurableEquiv lineEquiv.symm (measurePreserving_lineEquiv.symm lineEquiv)
      dist_lineEquiv_symm h
  have hfun : (fun t : ℝ => -((‖lineEquiv.symm t‖ : ℝ) : EReal)) = fun t => ((-|t| : ℝ) : EReal) :=
    funext fun t => by rw [norm_lineEquiv_symm, EReal.coe_neg]
  rw [hfun] at h'
  exact h'

/-- Solution of `x.superharmonicinonedimension`, line 1272: `-|x|` is not differentiable at the origin
(`not_differentiableAt_abs_zero`). -/
theorem not_differentiableAt_neg_abs :
    ¬ DifferentiableAt ℝ (fun y : ℝ => (((-|y| : ℝ) : EReal)).toReal) 0 := by
  intro h
  have e : (fun y : ℝ => (((-|y| : ℝ) : EReal)).toReal) = fun y => -|y| := funext fun y => EReal.toReal_coe _
  rw [e] at h
  have h2 : DifferentiableAt ℝ (fun y : ℝ => -(-|y|)) 0 := h.neg
  have e2 : (fun y : ℝ => -(-|y|)) = abs := funext fun y => neg_neg _
  rw [e2] at h2
  exact not_differentiableAt_abs_zero h2

end LaplacianGrowth.Continuum.ExercisesElementary
