import LaplacianGrowth.Continuum.Brownian.HittingProbability
import LaplacianGrowth.Continuum.Brownian.ReflectionPairs
import LaplacianGrowth.Continuum.FoldingCapture
import Mathlib.Topology.Order.IntermediateValue

/-!
# One fold does not increase the hitting probability

Chapter on continuous potential theory, book pin `65beea4`, proof of Theorem `t.beurling-projection`, lines 1929-1972:
"for every line `ℓ` through the origin other than the real axis, `h_a(𝓕_ℓ E) ≤ h_a(E)`". The line is
`ℓ = ℝ e^{iθ}` with `sin θ ≠ 0` (`foldLine θ`), the half plane `ℍ_ℓ` is `foldHalfPlane θ` and the fold `𝓕_ℓ E` is
`foldAcross θ E` (`Continuum/Basic.lean`); `h_x(E)` is `hitProb r E x` (`Continuum/Brownian/HittingProbability.lean`).

Lemma `l.reflection` (lines 1752-1761) enters as the hypothesis `hrefl` (its library form, for the fixed `r`).

* lines 1935-1937: `ofReal_mem_foldHalfPlane` (`Continuum/Basic.lean`), `notMem_foldHalfPlane_of_mem_foldAcross`,
  `pathHit_foldLine_le`;
* lines 1947-1948: the law `μ` of `Z_{τ_ℓ}` on `{τ_ℓ ≤ τ_r}`, `hitPosLaw`; a sub-probability measure
  (`hitPosLaw_univ_le`) on `ℓ ∩ {|z| ≥ r}` (`ae_hitPosLaw_mem`);
* lines 1949-1953: `hitProb_eq_setLIntegral` of `HittingProbability.lean`, with `F = ℓ`, written against `μ`;
* lines 1954-1966: `setLIntegral_hitProb_le_hitProb` of `HittingProbability.lean`, with `F = ℓ`, written against `μ`;
* lines 1967-1971: `hitProb_foldAcross_le_of_mem_foldLine`;
* lines 1971-1972: `hitProb_foldAcross_le`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal
open Complex (I)

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.FoldingCapture

/-! ### The line `ℓ`, the half plane `ℍ_ℓ` and the reflection `𝓡_ℓ` in the coordinate `z e^{-iθ}` -/

/-- The line `ℓ = ℝ e^{iθ}` through the origin (line 1850): the points `z` with `z e^{-iθ}` real. -/
def foldLine (θ : ℝ) : Set ℂ := {z : ℂ | (z * Complex.exp (-((θ : ℂ) * I))).im = 0}

/-- FILL: the line is closed. -/
theorem isClosed_foldLine (θ : ℝ) : IsClosed (foldLine θ) :=
  isClosed_eq (Complex.continuous_im.comp (continuous_id.mul continuous_const)) continuous_const

/-- FILL: the function whose positivity set is `ℍ_ℓ` is continuous. -/
theorem continuous_foldCoord (θ : ℝ) :
    Continuous fun z : ℂ => (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ :=
  (Complex.continuous_im.comp (continuous_id.mul continuous_const)).mul continuous_const

/-- FILL (line 1856): `𝓡_ℓ z = e^{2iθ} z̄` is `conj (z e^{-iθ}) e^{iθ}`. -/
theorem reflect_eq (θ : ℝ) (z : ℂ) :
    Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z =
      (starRingEnd ℂ) (z * Complex.exp (-((θ : ℂ) * I))) * Complex.exp ((θ : ℂ) * I) := by
  have h1 : (starRingEnd ℂ) (Complex.exp (-((θ : ℂ) * I))) = Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp
  have h2 : Complex.exp (2 * (θ : ℂ) * I) = Complex.exp ((θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [map_mul, h1, h2]
  ring

/-- FILL (line 1856): in the coordinate `z e^{-iθ}` the reflection `𝓡_ℓ` is the complex conjugation. -/
theorem reflect_mul_exp (θ : ℝ) (z : ℂ) :
    Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z * Complex.exp (-((θ : ℂ) * I)) =
      (starRingEnd ℂ) (z * Complex.exp (-((θ : ℂ) * I))) := by
  rw [reflect_eq, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]

/-- Lines 1935-1936: "`𝓕_ℓ E` lies in the closed half-plane `ℂ ∖ ℍ_ℓ`". -/
theorem notMem_foldHalfPlane_of_mem_foldAcross {θ : ℝ} {E : Set ℂ} {w : ℂ} (hw : w ∈ foldAcross θ E) :
    w ∉ foldHalfPlane θ := by
  rcases hw with hw | ⟨z, hz, rfl⟩
  · exact hw.2
  · intro h
    have hz' : 0 < (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := hz.2
    have h' : 0 < (Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z * Complex.exp (-((θ : ℂ) * I))).im *
        Real.sin θ := h
    rw [reflect_mul_exp, Complex.conj_im] at h'
    linarith

/-- Line 1971: "`ℓ` meets neither `ℍ_ℓ` nor its reflection": a point of `ℓ` is in `𝓕_ℓ E` exactly when it is in `E`. -/
theorem mem_foldAcross_iff_of_mem_foldLine {θ : ℝ} {E : Set ℂ} {y : ℂ} (hy : y ∈ foldLine θ) :
    y ∈ foldAcross θ E ↔ y ∈ E := by
  have hy0 : (y * Complex.exp (-((θ : ℂ) * I))).im = 0 := hy
  have hnot : y ∉ foldHalfPlane θ := fun h => by
    have h' : 0 < (y * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := h
    rw [hy0, zero_mul] at h'
    exact lt_irrefl _ h'
  constructor
  · rintro (h | ⟨z, hz, hzy⟩)
    · exact h.1
    · exfalso
      have hz' : 0 < (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := hz.2
      have h1 : (Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z * Complex.exp (-((θ : ℂ) * I))).im = 0 := by
        have hzy' : Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z = y := hzy
        rw [hzy']
        exact hy0
      rw [reflect_mul_exp, Complex.conj_im, neg_eq_zero] at h1
      rw [h1, zero_mul] at hz'
      exact lt_irrefl _ hz'
  · intro h
    exact Or.inl ⟨h, hnot⟩

/-- FILL (line 1856): a point of `ℓ` is fixed by the reflection `𝓡_ℓ`. -/
theorem reflect_eq_self_of_mem_foldLine {θ : ℝ} {z : ℂ} (hz : z ∈ foldLine θ) :
    Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z = z := by
  have hz0 : (z * Complex.exp (-((θ : ℂ) * I))).im = 0 := hz
  rw [reflect_eq, Complex.conj_eq_iff_im.2 hz0, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
    mul_one]

/-- FILL (line 1857, "maps a compact set `E` to the compact set `𝓕_ℓ E`"): a point of `E ∩ ℓ` is fixed by `𝓡_ℓ`, so
`𝓕_ℓ E` is the union of `E ∖ ℍ_ℓ` and the image under `𝓡_ℓ` of the part of `E` in the closed half plane. -/
theorem foldAcross_eq_union {θ : ℝ} (hθ : Real.sin θ ≠ 0) (E : Set ℂ) :
    foldAcross θ E = (E ∩ {z : ℂ | (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ ≤ 0}) ∪
      (fun z => Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z) ''
        (E ∩ {z : ℂ | 0 ≤ (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ}) := by
  ext w
  constructor
  · rintro (h | ⟨z, hz, rfl⟩)
    · have h2 : ¬ 0 < (w * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := h.2
      exact Or.inl ⟨h.1, by have h3 := not_lt.1 h2; exact h3⟩
    · have h2 : 0 < (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := hz.2
      exact Or.inr ⟨z, ⟨hz.1, by have h3 := h2.le; exact h3⟩, rfl⟩
  · rintro (h | ⟨z, hz, rfl⟩)
    · have h2 : (w * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ ≤ 0 := h.2
      exact Or.inl ⟨h.1, by have h3 := not_lt.2 h2; exact h3⟩
    · have hz2 : 0 ≤ (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := hz.2
      rcases lt_or_eq_of_le hz2 with hlt | heq
      · exact Or.inr ⟨z, ⟨hz.1, hlt⟩, rfl⟩
      · have hz0 : z ∈ foldLine θ := (mul_eq_zero.1 heq.symm).resolve_right hθ
        show Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z ∈ foldAcross θ E
        rw [reflect_eq_self_of_mem_foldLine hz0]
        exact (mem_foldAcross_iff_of_mem_foldLine hz0).2 hz.1

/-- Line 1857: the fold "maps a compact set `E` to the compact set `𝓕_ℓ E`". -/
theorem isCompact_foldAcross {θ : ℝ} (hθ : Real.sin θ ≠ 0) {E : Set ℂ} (hE : IsCompact E) :
    IsCompact (foldAcross θ E) := by
  rw [foldAcross_eq_union hθ]
  refine (hE.inter_right (isClosed_le (continuous_foldCoord θ) continuous_const)).union
    ((hE.inter_right (isClosed_le continuous_const (continuous_foldCoord θ))).image ?_)
  exact continuous_const.mul Complex.continuous_conj

/-- Lines 1976-1977: "folds preserve the modulus": a fold of a subset of `{|z| ≥ r}` lies in `{|z| ≥ r}`. -/
theorem le_norm_of_mem_foldAcross {θ r : ℝ} {E : Set ℂ} (hEr : ∀ z ∈ E, r ≤ ‖z‖) {w : ℂ}
    (hw : w ∈ foldAcross θ E) : r ≤ ‖w‖ := by
  rw [foldAcross_eq_image] at hw
  obtain ⟨z, hz, rfl⟩ := hw
  rw [norm_foldPt]
  exact hEr z hz

/-! ### The path meets `𝓕_ℓ E` only at or after `τ_ℓ` (lines 1935-1937) -/

/-- Lines 1936-1937: "hence the Brownian motion from `a` can meet `𝓕_ℓ E` only at or after time `τ_ℓ`": a continuous
path from a point of `ℍ_ℓ` reaches `ℓ` no later than a closed set disjoint from `ℍ_ℓ`. -/
theorem pathHit_foldLine_le {θ : ℝ} (hθ : Real.sin θ ≠ 0) {G : Set ℂ} (hG : IsClosed G)
    (hGH : ∀ w ∈ G, w ∉ foldHalfPlane θ) {u : ℝ≥0 → ℂ} (hu : Continuous u) (h0 : u 0 ∈ foldHalfPlane θ) :
    pathHit (foldLine θ) u ≤ pathHit G u := by
  by_cases htop : pathHit G u = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hG hu htop
    have hg : Continuous fun s : ℝ≥0 => (u s * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ :=
      (continuous_foldCoord θ).comp hu
    have h0' : 0 < (u 0 * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ := h0
    have ht' : (u t * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ ≤ 0 := not_lt.1 (hGH _ ht)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le hg.continuousOn ⟨ht', h0'.le⟩
    have hsl : u s ∈ foldLine θ := (mul_eq_zero.1 hs0).resolve_right hθ
    rw [e]
    exact (pathHit_le_of_mem (isClosed_foldLine θ) hu hsl).trans (ENNReal.coe_le_coe.2 hs.2)

/-! ### The inequality at a point of `ℓ` (lines 1967-1971) -/

/-- FILL (line 1967, "if we rotate coordinates so that `ℓ = ℝ` and `ℍ_ℓ` becomes the lower half-plane"): the rotation
`z ↦ c z`, `c = ± e^{-iθ}`, with the sign for which `ℍ_ℓ` goes to the lower half plane; it turns `𝓡_ℓ` into the
complex conjugation. -/
theorem exists_rotation_foldHalfPlane {θ : ℝ} (hθ : Real.sin θ ≠ 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ (∀ z : ℂ, z ∈ foldHalfPlane θ ↔ (c * z).im < 0) ∧
      (∀ z : ℂ, (c * z).im = 0 ↔ z ∈ foldLine θ) ∧
      ∀ z : ℂ, c * (Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z) = (starRingEnd ℂ) (c * z) := by
  obtain ⟨ε, hε, hεs⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * Real.sin θ < 0 := by
    rcases lt_or_gt_of_ne hθ with h | h
    · exact ⟨1, Or.inl rfl, by linarith⟩
    · exact ⟨-1, Or.inr rfl, by linarith⟩
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hεabs : |ε| = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have him : ∀ z : ℂ, ((ε : ℂ) * Complex.exp (-((θ : ℂ) * I)) * z).im =
      ε * (z * Complex.exp (-((θ : ℂ) * I))).im := fun z => by
    rw [mul_assoc, Complex.im_ofReal_mul, mul_comm z]
  have hnexp : ‖Complex.exp (-((θ : ℂ) * I))‖ = 1 := by
    have h : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by
      rw [Complex.ofReal_neg]
      ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  refine ⟨(ε : ℂ) * Complex.exp (-((θ : ℂ) * I)), ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hεabs, hnexp, mul_one]
  · rw [him]
    show 0 < (z * Complex.exp (-((θ : ℂ) * I))).im * Real.sin θ ↔ _
    constructor
    · intro h
      nlinarith [mul_pos_of_neg_of_neg hεs (neg_neg_of_pos h)]
    · intro h
      nlinarith [mul_pos_of_neg_of_neg hεs h]
  · rw [him]
    show _ ↔ (z * Complex.exp (-((θ : ℂ) * I))).im = 0
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h' | h'
      · rw [h'] at hε2
        norm_num at hε2
      · exact h'
    · intro h
      rw [h, mul_zero]
  · have h1 : (starRingEnd ℂ) (Complex.exp (-((θ : ℂ) * I))) = Complex.exp ((θ : ℂ) * I) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    have h2 : Complex.exp (-((θ : ℂ) * I)) * Complex.exp ((θ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [reflect_eq]
    simp only [map_mul, Complex.conj_ofReal, h1]
    linear_combination ((ε : ℂ) * (starRingEnd ℂ) z * Complex.exp ((θ : ℂ) * I)) * h2

/-- FILL (lines 1967-1969): under the rotation of `exists_rotation_foldHalfPlane` the fold `𝓕_ℓ E` becomes "the set
`K̃` of Lemma `l.reflection` for `K = E`" (rotated): the part of `cE` above the real axis and the reflection of the
part on or below it. -/
theorem image_foldAcross_eq {θ : ℝ} {c : ℂ} (hH : ∀ z : ℂ, z ∈ foldHalfPlane θ ↔ (c * z).im < 0)
    (hR : ∀ z : ℂ, c * (Complex.exp (2 * (θ : ℂ) * I) * (starRingEnd ℂ) z) = (starRingEnd ℂ) (c * z))
    (E : Set ℂ) :
    (fun z => c * z) '' foldAcross θ E =
      ((fun z => c * z) '' E ∩ {z : ℂ | 0 < z.im}) ∪
        (starRingEnd ℂ) '' ((fun z => c * z) '' E ∩ {z : ℂ | z.im ≤ 0}) := by
  ext w
  constructor
  · rintro ⟨v, hv | ⟨z, hz, rfl⟩, rfl⟩
    · have hvim : 0 ≤ (c * v).im := not_lt.1 (mt (hH v).2 hv.2)
      rcases lt_or_eq_of_le hvim with h | h
      · exact Or.inl ⟨⟨v, hv.1, rfl⟩, h⟩
      · refine Or.inr ⟨c * v, ⟨⟨v, hv.1, rfl⟩, h.symm.le⟩, ?_⟩
        exact Complex.conj_eq_iff_im.2 h.symm
    · refine Or.inr ⟨c * z, ⟨⟨z, hz.1, rfl⟩, le_of_lt ((hH z).1 hz.2)⟩, ?_⟩
      exact (hR z).symm
  · rintro (⟨⟨z, hz, rfl⟩, him⟩ | ⟨_, ⟨⟨z, hz, rfl⟩, him⟩, rfl⟩)
    · have him' : 0 < (c * z).im := him
      exact ⟨z, Or.inl ⟨hz, fun h => absurd ((hH z).1 h) (not_lt.2 him'.le)⟩, rfl⟩
    · have him' : (c * z).im ≤ 0 := him
      rcases lt_or_eq_of_le him' with h | h
      · exact ⟨_, Or.inr ⟨z, ⟨hz, (hH z).2 h⟩, rfl⟩, hR z⟩
      · refine ⟨z, Or.inl ⟨hz, fun h' => absurd ((hH z).1 h') (not_lt.2 h.ge)⟩, ?_⟩
        exact (Complex.conj_eq_iff_im.2 h).symm

/-- Lines 1967-1971: "For each `y ∈ ℓ` with `|y| > r`, if we rotate coordinates so that `ℓ = ℝ` and `ℍ_ℓ` becomes the
lower half-plane, then `𝓕_ℓ E` is the set `K̃` of Lemma `l.reflection` for `K = E`, so `h_y(E) ≥ h_y(𝓕_ℓ E)`. If
`|y| = r`, then `h_y(E) = 1_E(y) = 1_{𝓕_ℓ E}(y) = h_y(𝓕_ℓ E)`, because `ℓ` meets neither `ℍ_ℓ` nor its reflection."
The hypothesis `hrefl` is the library form of Lemma `l.reflection` for the radius `r`. -/
theorem hitProb_foldAcross_le_of_mem_foldLine {r : ℝ}
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) {E : Set ℂ} (hE : IsCompact E) (hEr : ∀ z ∈ E, r ≤ ‖z‖) {y : ℂ}
    (hy : y ∈ foldLine θ) (hyr : r ≤ ‖y‖) : hitProb r (foldAcross θ E) y ≤ hitProb r E y := by
  have hFc : IsClosed (foldAcross θ E) := (isCompact_foldAcross hθ hE).isClosed
  rcases eq_or_lt_of_le hyr with heq | hlt
  · rw [hitProb_of_norm_eq hFc heq.symm, hitProb_of_norm_eq hE.isClosed heq.symm]
    by_cases hyE : y ∈ E
    · rw [indicator_of_mem hyE, indicator_of_mem ((mem_foldAcross_iff_of_mem_foldLine hy).2 hyE)]
    · rw [indicator_of_notMem hyE, indicator_of_notMem (mt (mem_foldAcross_iff_of_mem_foldLine hy).1 hyE)]
  · obtain ⟨c, hc1, hH, hL, hR⟩ := exists_rotation_foldHalfPlane hθ
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc1
    have hcy : c * y = (((c * y).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [(hL y).2 hy])
    have hK : IsCompact ((fun z => c * z) '' E) := hE.image (continuous_const.mul continuous_id)
    have hKr : ∀ z ∈ (fun z => c * z) '' E, r ≤ ‖z‖ := by
      rintro _ ⟨z, hz, rfl⟩
      show r ≤ ‖c * z‖
      rw [norm_mul, hc1, one_mul]
      exact hEr z hz
    have hx : r < |(c * y).re| := by
      have h : ‖c * y‖ = |(c * y).re| := by
        conv_lhs => rw [hcy]
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← h, norm_mul, hc1, one_mul]
      exact hlt
    have h1 := hitProb_rotate hc1 hFc r y
    have h2 := hitProb_rotate hc1 hE.isClosed r y
    have h3 := hrefl _ hK hKr (c * y).re hx
    rw [← image_foldAcross_eq hH hR E, ← hcy] at h3
    rw [← h1, ← h2]
    exact h3

/-! ### The law `μ` of `Z_{τ_ℓ}` on `{τ_ℓ ≤ τ_r}` (lines 1947-1948) -/

/-- Lines 1947-1948: "Let `μ` be the law of `Z_{τ_ℓ}` on the event `{τ_ℓ ≤ τ_r}`": the image of `P` restricted to
the event `{τ_L ≤ τ_r}` under the position `ω ↦ Z_{τ_L(ω)}(ω)` at the hitting time of `L`. -/
def hitPosLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℂ) (L : Set ℂ) (r : ℝ) : Measure ℂ :=
  (P.restrict {ω | hittingAfter Z L 0 ω ≤ hittingAfter Z (sphere (0 : ℂ) r) 0 ω}).map
    fun ω => Z (ENNReal.toNNReal (hittingAfter Z L 0 ω)) ω

/-- FILL (line 1948, "a sub-probability measure"): `μ(ℂ) ≤ 1`. The position at `τ_L` is measurable
(`measurable_stoppedAt_hitting`). -/
theorem hitPosLaw_univ_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) {L : Set ℂ}
    (hL : IsClosed L) (r : ℝ) : hitPosLaw P Z L r univ ≤ 1 := by
  unfold hitPosLaw
  rw [Measure.map_apply (measurable_stoppedAt_hitting hm hc hL) MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact prob_le_one

/-- FILL (line 1948, "on `ℓ ∩ {|z| ≥ r}`"): for a process from a point `x` with `|x| ≥ r`, `μ`-almost every point
lies on `L` and has modulus at least `r`: on `{τ_L ≤ τ_r}` with `τ_r < ∞` the position at `τ_L` is on `L`
(`pathHit_mem`), and the path stays in `{|z| ≥ r}` up to `τ_r` (`le_norm_of_le_pathHit_sphere`). -/
theorem ae_hitPosLaw_mem {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : ℝ≥0 → Ω → ℂ} {x : ℂ}
    (hZ : IsPlanarBrownian P Z x) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    {L : Set ℂ} (hL : IsClosed L) {r : ℝ} (hr : 0 < r) (hx : r ≤ ‖x‖) :
    ∀ᵐ y ∂hitPosLaw P Z L r, y ∈ L ∧ r ≤ ‖y‖ := by
  have hS : IsClosed (sphere (0 : ℂ) r) := isClosed_sphere
  have hA : MeasurableSet {ω | hittingAfter Z L 0 ω ≤ hittingAfter Z (sphere (0 : ℂ) r) 0 ω} := by
    rw [setOf_hittingAfter_le hc hL hS]
    exact (measurable_pi_lambda _ hm) (measurableSet_pathHit_le _ _)
  refine (ae_map_iff (measurable_stoppedAt_hitting hm hc hL).aemeasurable (p := fun y => y ∈ L ∧ r ≤ ‖y‖)
    (hL.measurableSet.inter (measurableSet_le measurable_const measurable_norm))).2 ?_
  rw [ae_restrict_iff' hA]
  filter_upwards [hZ.ae_eval_zero, ae_hittingAfter_sphere_lt_top hZ hc hr] with ω h0 hfin hle
  have hle' : hittingAfter Z L 0 ω ≤ hittingAfter Z (sphere (0 : ℂ) r) 0 ω := hle
  rw [hittingAfter_eq_pathHit hc hS] at hfin
  rw [hittingAfter_eq_pathHit hc hL, hittingAfter_eq_pathHit hc hS] at hle'
  show Z (ENNReal.toNNReal (hittingAfter Z L 0 ω)) ω ∈ L ∧ r ≤ ‖Z (ENNReal.toNNReal (hittingAfter Z L 0 ω)) ω‖
  rw [hittingAfter_eq_pathHit hc hL]
  have hlt : pathHit L (fun t => Z t ω) < ⊤ := lt_of_le_of_lt hle' hfin
  refine ⟨pathHit_mem hL (hc ω) hlt, le_norm_of_le_pathHit_sphere (u := fun t => Z t ω) (hc ω) ?_ ?_⟩
  · show r ≤ ‖Z 0 ω‖
    rw [h0]
    exact hx
  · rw [ENNReal.coe_toNNReal hlt.ne]
    exact hle'

/-! ### The inequality `h_a(𝓕_ℓ E) ≤ h_a(E)` (lines 1929-1972) -/

/-- Lines 1929-1972: "for every line `ℓ` through the origin other than the real axis, `h_a(𝓕_ℓ E) ≤ h_a(E)`".
Lines 1947-1953: `μ = hitPosLaw P Z ℓ r`, the law of `Z_{τ_ℓ}` on `{τ_ℓ ≤ τ_r}`, and by the strong Markov property at
`τ_ℓ`, `h_a(𝓕_ℓ E) = ∫_ℓ h_y(𝓕_ℓ E) dμ(y)` (`hitProb_eq_setLIntegral`). Lines 1954-1966:
`h_a(E) ≥ ∫_ℓ h_y(E) dμ(y)` (`setLIntegral_hitProb_le_hitProb`). FILL: the law-level `hitProb` (E-061) states both
over the event against `P`;
`lintegral_map` is the change of variables to `μ`. Lines 1967-1972: for `μ`-almost every `y` (on `ℓ`, `|y| ≥ r`,
`ae_hitPosLaw_mem`), `h_y(𝓕_ℓ E) ≤ h_y(E)` (`hitProb_foldAcross_le_of_mem_foldLine`); "Integrating against `μ`" is
`lintegral_mono_ae` for `μ`. -/
theorem hitProb_foldAcross_le {r : ℝ} (hr : 0 < r)
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {θ : ℝ} (hθ : Real.sin θ ≠ 0) {E : Set ℂ} (hE : IsCompact E) (hEr : ∀ z ∈ E, r ≤ ‖z‖) {a : ℝ}
    (ha : a < -r) : hitProb r (foldAcross θ E) (a : ℂ) ≤ hitProb r E (a : ℂ) := by
  obtain ⟨Ω, mΩ, P, Z, hP, hZ, hm, hc⟩ := BrownianBridge.exists_isPlanarBrownian (a : ℂ)
  have hFc : IsClosed (foldAcross θ E) := (isCompact_foldAcross hθ hE).isClosed
  have hL := isClosed_foldLine θ
  -- lines 1935-1937: "Since `a` lies on the negative real axis, `a ∈ ℍ_ℓ`, while `𝓕_ℓ E` lies in the closed
  -- half-plane `ℂ ∖ ℍ_ℓ`; hence the Brownian motion from `a` can meet `𝓕_ℓ E` only at or after time `τ_ℓ`"
  have hFE : ∀ᵐ ω ∂P, hittingAfter Z (foldLine θ) 0 ω ≤ hittingAfter Z (foldAcross θ E) 0 ω := by
    filter_upwards [hZ.ae_eval_zero] with ω h0
    rw [hittingAfter_eq_pathHit hc hL, hittingAfter_eq_pathHit hc hFc]
    refine pathHit_foldLine_le hθ hFc (fun w hw => notMem_foldHalfPlane_of_mem_foldAcross hw) (hc ω) ?_
    show Z 0 ω ∈ foldHalfPlane θ
    rw [h0]
    exact ofReal_mem_foldHalfPlane hθ (by linarith)
  -- lines 1947-1948: `μ`, the law of `Z_{τ_ℓ}` on `{τ_ℓ ≤ τ_r}`
  set μ := hitPosLaw P Z (foldLine θ) r with hμ
  have hY := measurable_stoppedAt_hitting hm hc hL
  -- lines 1948-1953: `h_a(𝓕_ℓ E) = ∫_ℓ h_y(𝓕_ℓ E) dμ(y)`
  have h1 : hitProb r (foldAcross θ E) (a : ℂ) = ∫⁻ y, hitProb r (foldAcross θ E) y ∂μ := by
    rw [hμ, hitPosLaw, lintegral_map (measurable_hitProb r _) hY]
    exact hitProb_eq_setLIntegral hZ hm hc hL hFc hr hFE
  -- lines 1954-1966: `h_a(E) ≥ ∫_ℓ h_y(E) dμ(y)`
  have h2 : ∫⁻ y, hitProb r E y ∂μ ≤ hitProb r E (a : ℂ) := by
    rw [hμ, hitPosLaw, lintegral_map (measurable_hitProb r _) hY]
    exact setLIntegral_hitProb_le_hitProb hZ hm hc hL hE.isClosed hr
  -- lines 1967-1972: the comparison of the integrands at `μ`-almost every `y`, then "Integrating against `μ`"
  have ha' : r ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  rw [h1]
  refine le_trans (lintegral_mono_ae ?_) h2
  filter_upwards [ae_hitPosLaw_mem hZ hm hc hL hr ha'] with y hy
  exact hitProb_foldAcross_le_of_mem_foldLine hrefl hθ hE hEr hy.1 hy.2

end LaplacianGrowth.Continuum.Brownian
