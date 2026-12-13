import LaplacianGrowth.Continuum.Brownian.HittingProbability
import LaplacianGrowth.Continuum.Brownian.ExitPosition
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Order.IntermediateValue

/-!
# The reflection lemma, Step 1: reflected pairs of points

Lemma `l.reflection` of the chapter on continuous potential theory (pin 65beea4,
`chapter-continuous-potential-theory.tex`, statement lines 1752-1761, proof lines 1763-1848) compares the hitting
probabilities `h_x(E) = P_x{τ_E ≤ τ_r}` (line 1738; `hitProb r E x`, `Continuum/Brownian/HittingProbability.lean`; `h_x(E)` in the form of E-061, see
`reflection`) of a
compact set `K ⊂ {|z| ≥ r}` and of the set `K̃ = K⁺ ∪ R K⁻` obtained by reflecting its part `K⁻` in the closed lower
half-plane across the real axis. This file has the objects of the proof and its Step 1 (lines 1776-1804).

* `Ktilde K`: the set `K̃` of lines 1753-1755; `isCompact_Ktilde`; `im_nonneg_of_mem_Ktilde` (it lies in the closed
  upper half-plane, line 1785); `mem_Ktilde_iff_of_im_eq_zero` (its real points are those of `K`, line 1830).
* `realAxis`: the real axis, whose hitting time is `τ_ℝ` (line 1778).
* `pathHitPos F w`: the position of the path `w` at its hitting time of `F`, as a measurable function of the path
  (FILL, as `circlePos` of `Continuum/Brownian/ExitPosition.lean`); `map_stoppedAt_hitting_eq`: the law of `Z_{τ_F}`
  depends only on the starting point (FILL for "the law of `Z_T`", line 1835).
* `reflectionG r K z = h_z(K̃) - h_z(K)` and `reflectionM r K = max{0, sup{g(x) : x ∈ ℝ, |x| ≥ r}}` (lines 1769-1773).
* Step 1: `hitProb_Ktilde_add_conj` (display of lines 1788-1792), `le_hitProb_add_conj` (display of lines 1797-1801),
  `reflectionG_add_conj_le_setIntegral` and `reflectionG_add_conj_le` (lines 1802-1804).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.BrownianBridge

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z W : ℝ≥0 → Ω → ℂ} {r : ℝ} {K E F : Set ℂ}

/-! ### The sets `K̃`, `K ∪ R K` and the real axis -/

/-- Lines 1753-1755 of the chapter on continuous potential theory, pin 65beea4: "let `K⁺ := K ∩ {Im z > 0}` and
`K⁻ := K ∩ {Im z ≤ 0}`, and let `K̃ := K⁺ ∪ R K⁻` be the set obtained by reflecting `K⁻` across the real axis", with
`R z = z̄` (line 1737), as in the frozen statement `l_reflection`. -/
def Ktilde (K : Set ℂ) : Set ℂ :=
  (K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})

/-- Line 1741 of the chapter on continuous potential theory, pin 65beea4 ("the real axis"); `τ_ℝ` is its hitting time
(line 1778). -/
def realAxis : Set ℂ := {z | z.im = 0}

/-- A point is in the reflection `R S` of a set `S` if and only if its reflection is in `S`. -/
theorem mem_conj_image_iff {S : Set ℂ} {z : ℂ} : z ∈ (starRingEnd ℂ) '' S ↔ (starRingEnd ℂ) z ∈ S := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [Complex.conj_conj]
    exact hu
  · intro h
    exact ⟨_, h, Complex.conj_conj z⟩

/-- FILL (lines 1753-1755): `z ∈ K̃` if and only if `z ∈ K` with `Im z > 0`, or `z̄ ∈ K` with `Im z ≥ 0`. -/
theorem mem_Ktilde_iff {z : ℂ} :
    z ∈ Ktilde K ↔ (z ∈ K ∧ 0 < z.im) ∨ ((starRingEnd ℂ) z ∈ K ∧ 0 ≤ z.im) := by
  unfold Ktilde
  rw [Set.mem_union, mem_conj_image_iff]
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Complex.conj_im, neg_nonpos]

/-- FILL (line 1785, "`K̃` lies in the closed upper half-plane"). -/
theorem im_nonneg_of_mem_Ktilde {z : ℂ} (hz : z ∈ Ktilde K) : 0 ≤ z.im := by
  rcases mem_Ktilde_iff.1 hz with h | h
  · exact h.2.le
  · exact h.2

/-- FILL (line 1830, "the real points of `K ∪ RK`, of `K` and of `K̃` coincide", for `K̃`): a real point is in `K̃` if
and only if it is in `K`. -/
theorem mem_Ktilde_iff_of_im_eq_zero {z : ℂ} (hz : z.im = 0) : z ∈ Ktilde K ↔ z ∈ K := by
  rw [mem_Ktilde_iff, Complex.conj_eq_iff_im.2 hz, hz]
  simp

/-- FILL (line 1830, "the real points of `K ∪ RK`, of `K` and of `K̃` coincide", for `K ∪ RK`): a real point is in
`K ∪ RK` if and only if it is in `K`. -/
theorem mem_union_conj_iff_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    z ∈ K ∪ (starRingEnd ℂ) '' K ↔ z ∈ K := by
  rw [Set.mem_union, mem_conj_image_iff, Complex.conj_eq_iff_im.2 hz, or_self]

/-- FILL (lines 1826-1827, "both `K` and `K̃` lie in `K ∪ RK`", for `K̃`). -/
theorem Ktilde_subset (K : Set ℂ) : Ktilde K ⊆ K ∪ (starRingEnd ℂ) '' K := by
  intro z hz
  rcases mem_Ktilde_iff.1 hz with h | h
  · exact Or.inl h.1
  · exact Or.inr (mem_conj_image_iff.2 h.1)

/-- FILL (the frozen statement does not say it; the reflection lemma applies `h` to `K̃`, line 1769, and the book's
`h_x(E)` is for compact `E`, line 1738): `K̃` is compact. Its points with `Im z = 0` are points of `K⁻` fixed by `R`,
so `K̃ = (K ∩ {Im z ≥ 0}) ∪ R K⁻`, a union of two compact sets. -/
theorem isCompact_Ktilde (hK : IsCompact K) : IsCompact (Ktilde K) := by
  have e : Ktilde K = (K ∩ {z | 0 ≤ z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0}) := by
    ext z
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact Or.inl ⟨h1, (show (0 : ℝ) < z.im from h2).le⟩
      · exact Or.inr h
    · rintro (⟨h1, h2⟩ | h)
      · rcases (show (0 : ℝ) ≤ z.im from h2).lt_or_eq with h3 | h3
        · exact Or.inl ⟨h1, h3⟩
        · refine Or.inr (mem_conj_image_iff.2 ⟨?_, ?_⟩)
          · rw [Complex.conj_eq_iff_im.2 h3.symm]
            exact h1
          · show ((starRingEnd ℂ) z).im ≤ 0
            rw [Complex.conj_im, ← h3, neg_zero]
      · exact Or.inr h
  rw [e]
  exact (hK.inter_right (isClosed_le continuous_const Complex.continuous_im)).union
    ((hK.inter_right (isClosed_le Complex.continuous_im continuous_const)).image Complex.continuous_conj)

/-- FILL: the reflection `R K` of a compact set is compact. -/
theorem isCompact_conj_image (hK : IsCompact K) : IsCompact ((starRingEnd ℂ) '' K) :=
  hK.image Complex.continuous_conj

/-- FILL (line 1823, "Reflection in the real axis maps `K ∪ RK` to itself"). -/
theorem conj_image_union_conj (K : Set ℂ) :
    (starRingEnd ℂ) '' (K ∪ (starRingEnd ℂ) '' K) = K ∪ (starRingEnd ℂ) '' K := by
  ext z
  rw [mem_conj_image_iff, Set.mem_union, Set.mem_union, mem_conj_image_iff, mem_conj_image_iff,
    Complex.conj_conj]
  exact or_comm

/-- FILL (line 1781, reflection "fixes the real axis"). -/
theorem conj_image_realAxis : (starRingEnd ℂ) '' realAxis = realAxis := by
  ext z
  rw [mem_conj_image_iff]
  show ((starRingEnd ℂ) z).im = 0 ↔ z.im = 0
  rw [Complex.conj_im, neg_eq_zero]

/-- FILL: the real axis is closed. -/
theorem isClosed_realAxis : IsClosed realAxis :=
  isClosed_eq Complex.continuous_im continuous_const

/-- FILL (lines 1753 and 1738: `K ⊂ {|z| ≥ r}`, so `K ∪ RK ⊂ {|z| ≥ r}`). -/
theorem le_norm_of_mem_union_conj (hKr : ∀ z ∈ K, r ≤ ‖z‖) {z : ℂ} (hz : z ∈ K ∪ (starRingEnd ℂ) '' K) :
    r ≤ ‖z‖ := by
  rcases hz with h | h
  · exact hKr z h
  · rw [← Complex.norm_conj]
    exact hKr _ (mem_conj_image_iff.1 h)

/-- FILL (line 1784, "The point `z` lies in `K̃`, since either `z ∈ K` or `z̄ ∈ K`"): a point of `K ∪ RK` with
`Im z > 0` lies in `K̃`. -/
theorem mem_Ktilde_of_mem_union_conj {z : ℂ} (hz : z ∈ K ∪ (starRingEnd ℂ) '' K) (him : 0 < z.im) :
    z ∈ Ktilde K := by
  rcases hz with h | h
  · exact mem_Ktilde_iff.2 (Or.inl ⟨h, him⟩)
  · exact mem_Ktilde_iff.2 (Or.inr ⟨mem_conj_image_iff.1 h, him.le⟩)

/-! ### Two facts about one continuous path -/

/-- FILL (lines 1777-1778, "From `z` or `z̄` the path stays outside the disk of radius `r` until time `τ_r`"): for a
continuous path `u` with `|u 0| ≥ r` and a time `s ≤ τ_r`, `|u s| ≥ r`. Otherwise, by the intermediate value theorem,
`|u|` takes the value `r` before time `s`. -/
theorem le_norm_of_le_pathHit_sphere {u : ℝ≥0 → ℂ} (hu : Continuous u) (h0 : r ≤ ‖u 0‖) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) ≤ pathHit (Metric.sphere 0 r) u) : r ≤ ‖u s‖ := by
  by_contra hlt
  replace hlt : ‖u s‖ < r := not_le.1 hlt
  obtain ⟨t, ht, htr⟩ := intermediate_value_Icc' (f := fun t => ‖u t‖) (zero_le : (0 : ℝ≥0) ≤ s)
    hu.norm.continuousOn ⟨hlt.le, h0⟩
  have htr' : ‖u t‖ = r := htr
  have hts : t < s := lt_of_le_of_ne ht.2 fun e => by
    rw [e] at htr'
    exact absurd htr' hlt.ne
  have hle := pathHit_le_of_mem Metric.isClosed_sphere hu (t := t) (mem_sphere_zero_iff_norm.2 htr')
  exact absurd (hs.trans hle) (not_le.2 (ENNReal.coe_lt_coe.2 hts))

/-- FILL (lines 1785-1787, "Since `K̃` lies in the closed upper half-plane, a path from `z̄` can reach it only at or
after time `τ_ℝ`"): for a continuous path `u` with `Im u 0 < 0` and a closed set `E` in the closed upper half-plane,
`τ_ℝ ≤ τ_E`. By the intermediate value theorem for `Im u`. -/
theorem pathHit_realAxis_le {u : ℝ≥0 → ℂ} (hu : Continuous u) (h0 : (u 0).im < 0) (hE : IsClosed E)
    (hEim : ∀ y ∈ E, 0 ≤ y.im) : pathHit realAxis u ≤ pathHit E u := by
  by_cases htop : pathHit E u = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨t, ht, e, -⟩ := exists_pathHit_eq hE hu htop
    obtain ⟨s, hs, hsim⟩ := intermediate_value_Icc (f := fun t => (u t).im) (zero_le : (0 : ℝ≥0) ≤ t)
      (Complex.continuous_im.comp hu).continuousOn ⟨h0.le, hEim _ ht⟩
    have hmem : u s ∈ realAxis := hsim
    rw [e]
    exact (pathHit_le_of_mem isClosed_realAxis hu hmem).trans (ENNReal.coe_le_coe.2 hs.2)

/-! ### The position at a hitting time as a function of the path -/

/-- FILL (measurability, as `circleApproxPos` of `Continuum/Brownian/ExitPosition.lean`): the value of the path at the
time `⌈(m+1) σ⌉ / (m+1)`, where `σ = pathHit F w` (taken as `0` if `σ = ⊤`). These times take countably many values
and tend to `σ`. -/
def pathHitApproxPos (F : Set ℂ) (m : ℕ) (w : ℝ≥0 → ℂ) : ℂ :=
  w ((⌈((m : ℝ≥0) + 1) * (pathHit F w).toNNReal⌉₊ : ℝ≥0) / ((m : ℝ≥0) + 1))

open Classical in
/-- FILL (measurability; for "the law of `Z_T`", line 1835 of the chapter on continuous potential theory, pin 65beea4,
as `circlePos` of `Continuum/Brownian/ExitPosition.lean`): the position of the path at its hitting time of `F`, defined
for every function `w` as the limit of `pathHitApproxPos F m w` if it exists, and `0` otherwise. For a continuous path
it is `w (pathHit F w)` (`pathHitPos_eq`). -/
def pathHitPos (F : Set ℂ) (w : ℝ≥0 → ℂ) : ℂ :=
  if ∃ c, Tendsto (fun m => pathHitApproxPos F m w) atTop (𝓝 c) then
    limUnder atTop (fun m => pathHitApproxPos F m w)
  else 0

/-- FILL (measurability): `pathHitApproxPos F m` is measurable for the product σ-algebra. -/
theorem measurable_pathHitApproxPos (F : Set ℂ) (m : ℕ) : Measurable (pathHitApproxPos F m) := by
  have hG : Measurable fun p : (ℝ≥0 → ℂ) × ℕ => p.1 ((p.2 : ℝ≥0) / ((m : ℝ≥0) + 1)) :=
    measurable_from_prod_countable_left fun k =>
      show Measurable fun x : ℝ≥0 → ℂ => x ((k : ℝ≥0) / ((m : ℝ≥0) + 1)) from measurable_pi_apply _
  have hk : Measurable fun w : ℝ≥0 → ℂ => ⌈((m : ℝ≥0) + 1) * (pathHit F w).toNNReal⌉₊ :=
    (measurable_const.mul (ENNReal.measurable_toNNReal.comp (measurable_pathHit F))).nat_ceil
  exact hG.comp (measurable_id.prodMk hk)

/-- FILL (measurability): `pathHitPos F` is measurable for the product σ-algebra. -/
theorem measurable_pathHitPos (F : Set ℂ) : Measurable (pathHitPos F) := by
  have hs : ∀ m, StronglyMeasurable (pathHitApproxPos F m) :=
    fun m => (measurable_pathHitApproxPos F m).stronglyMeasurable
  unfold pathHitPos
  exact Measurable.ite (StronglyMeasurable.measurableSet_exists_tendsto hs)
    (StronglyMeasurable.limUnder hs).measurable measurable_const

/-- FILL: for a continuous path, `pathHitPos F w` is the value of the path at the time `pathHit F w` (at time `0` if
that time is `⊤`). -/
theorem pathHitPos_eq {w : ℝ≥0 → ℂ} (hw : Continuous w) : pathHitPos F w = w (pathHit F w).toNNReal := by
  have h : Tendsto (fun m => pathHitApproxPos F m w) atTop (𝓝 (w (pathHit F w).toNNReal)) :=
    (hw.tendsto _).comp (tendsto_ceil_div _)
  rw [pathHitPos, if_pos ⟨_, h⟩, h.limUnder_eq]

omit [MeasurableSpace Ω] in
/-- FILL: for a process with continuous paths and a closed set `F`, the position `Z_{τ_F}` is `pathHitPos F` of the
path. -/
theorem stoppedAt_hitting_eq (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F) (ω : Ω) :
    Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω = pathHitPos F (fun t => Z t ω) := by
  rw [pathHitPos_eq (hc ω), hittingAfter_eq_pathHit hc hF]

/-- FILL (measurability): the position `Z_{τ_F}` is measurable. -/
theorem measurable_stoppedAt_hitting (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hF : IsClosed F) : Measurable fun ω => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω := by
  have e : (fun ω => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) = fun ω => pathHitPos F (fun t => Z t ω) :=
    funext (stoppedAt_hitting_eq hc hF)
  rw [e]
  exact (measurable_pathHitPos F).comp (measurable_pi_lambda _ hm)

/-- FILL (for "the law of `Z_T`", line 1835 of the chapter on continuous potential theory, pin 65beea4: it depends only
on the starting point): for two planar Brownian motions from `z` with measurable values and continuous paths, possibly
on two probability spaces, and a closed set `F`, the positions at the hitting times of `F` have the same law. From
`IsPlanarBrownian.map_path_eq` through `pathHitPos`. -/
theorem map_stoppedAt_hitting_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {Z' : ℝ≥0 → Ω' → ℂ} {z : ℂ}
    (hZ : IsPlanarBrownian P Z z) (hZ' : IsPlanarBrownian P' Z' z) (hm : ∀ t, Measurable (Z t))
    (hm' : ∀ t, Measurable (Z' t)) (hc : ∀ ω, Continuous fun t => Z t ω)
    (hc' : ∀ ω, Continuous fun t => Z' t ω) (hF : IsClosed F) :
    P.map (fun ω => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) =
      P'.map (fun ω => Z' (ENNReal.toNNReal (hittingAfter Z' F 0 ω)) ω) := by
  have e : (fun ω => Z (ENNReal.toNNReal (hittingAfter Z F 0 ω)) ω) = pathHitPos F ∘ fun ω t => Z t ω :=
    funext (stoppedAt_hitting_eq hc hF)
  have e' : (fun ω => Z' (ENNReal.toNNReal (hittingAfter Z' F 0 ω)) ω) = pathHitPos F ∘ fun ω t => Z' t ω :=
    funext (stoppedAt_hitting_eq hc' hF)
  rw [e, e', ← Measure.map_map (measurable_pathHitPos F) (measurable_pi_lambda _ hm),
    ← Measure.map_map (measurable_pathHitPos F) (measurable_pi_lambda _ hm'), hZ.map_path_eq hZ' hm hm']

omit [MeasurableSpace Ω] in
/-- FILL (line 1780, "reflection across the real axis maps Brownian motion from `z` to Brownian motion from `z̄`",
applied to hitting times): for a set `F` with `R F = F` and a process with continuous paths, the reflected process
has the same hitting time of `F`. -/
theorem hittingAfter_conj_eq (hc : ∀ ω, Continuous fun t => Z t ω) (hF : IsClosed F)
    (hFc : (starRingEnd ℂ) '' F = F) (ω : Ω) :
    hittingAfter (fun t ω => (starRingEnd ℂ) (Z t ω)) F 0 ω = hittingAfter Z F 0 ω := by
  have h := hittingAfter_image Complex.continuous_conj (starRingEnd ℂ).injective hc hF
    (by rw [hFc]; exact hF) ω
  rwa [hFc] at h

/-! ### The function `g` and the number `M` -/

/-- Line 1769 of the chapter on continuous potential theory, pin 65beea4: "Let `g(z) := h_z(K̃) - h_z(K)` for
`|z| ≥ r`" (the book's `h` are probabilities, real numbers; here `.toReal` of `hitProb`, defined for every `z`). -/
def reflectionG (r : ℝ) (K : Set ℂ) (z : ℂ) : ℝ :=
  (hitProb r (Ktilde K) z).toReal - (hitProb r K z).toReal

/-- Lines 1769-1773 of the chapter on continuous potential theory, pin 65beea4:
"`M := max{0, sup{g(x) : x ∈ ℝ, |x| ≥ r}} ≤ 1`". -/
def reflectionM (r : ℝ) (K : Set ℂ) : ℝ :=
  max 0 (sSup ((fun x : ℝ => reflectionG r K x) '' {x | r ≤ |x|}))

/-- FILL: `0 ≤ h_x(E) ≤ 1` as real numbers (line 1802: "all the probabilities `h_w(K)` are at most `1`"). -/
theorem toReal_hitProb_le_one (r : ℝ) (E : Set ℂ) (x : ℂ) : (hitProb r E x).toReal ≤ 1 :=
  (ENNReal.toReal_mono ENNReal.one_ne_top (hitProb_le_one r E x)).trans_eq ENNReal.toReal_one

/-- FILL: `hitProb r E x` is finite. -/
theorem hitProb_ne_top (r : ℝ) (E : Set ℂ) (x : ℂ) : hitProb r E x ≠ ⊤ :=
  ((hitProb_le_one r E x).trans_lt ENNReal.one_lt_top).ne

/-- FILL: `g ≤ 1`. -/
theorem reflectionG_le_one (r : ℝ) (K : Set ℂ) (z : ℂ) : reflectionG r K z ≤ 1 := by
  unfold reflectionG
  linarith [toReal_hitProb_le_one r (Ktilde K) z, (hitProb r K z).toReal_nonneg]

/-- FILL: `|g| ≤ 1`. -/
theorem abs_reflectionG_le_one (r : ℝ) (K : Set ℂ) (z : ℂ) : |reflectionG r K z| ≤ 1 := by
  unfold reflectionG
  rw [abs_le]
  constructor
  · linarith [toReal_hitProb_le_one r K z, (hitProb r (Ktilde K) z).toReal_nonneg]
  · linarith [toReal_hitProb_le_one r (Ktilde K) z, (hitProb r K z).toReal_nonneg]

/-- FILL (measurability): `g` is measurable. -/
theorem measurable_reflectionG (r : ℝ) (K : Set ℂ) : Measurable (reflectionG r K) :=
  (measurable_hitProb r (Ktilde K)).ennreal_toReal.sub (measurable_hitProb r K).ennreal_toReal

/-- FILL (line 1771, `M` is a maximum with `0`). -/
theorem reflectionM_nonneg (r : ℝ) (K : Set ℂ) : 0 ≤ reflectionM r K :=
  le_max_left _ _

/-- FILL (line 1772, "`M ≤ 1`"). -/
theorem reflectionM_le_one (r : ℝ) (K : Set ℂ) : reflectionM r K ≤ 1 := by
  refine max_le zero_le_one (csSup_le ⟨_, ⟨r, le_abs_self r, rfl⟩⟩ ?_)
  rintro _ ⟨x, -, rfl⟩
  exact reflectionG_le_one r K x

/-- FILL (line 1771, the definition of `M` as a supremum): `g(x) ≤ M` for real `x` with `|x| ≥ r`. -/
theorem reflectionG_le_reflectionM {x : ℝ} (hx : r ≤ |x|) : reflectionG r K x ≤ reflectionM r K := by
  refine le_max_of_le_right (le_csSup ⟨1, ?_⟩ ⟨x, hx, rfl⟩)
  rintro _ ⟨y, -, rfl⟩
  exact reflectionG_le_one r K y

/-- FILL (line 1771 for a point of `ℂ` on the real axis): `g(y) ≤ M` for `y ∈ ℝ` with `|y| ≥ r`. -/
theorem reflectionG_le_reflectionM_of_im_eq_zero {y : ℂ} (hy : y.im = 0) (hn : r ≤ ‖y‖) :
    reflectionG r K y ≤ reflectionM r K := by
  have e : y = (y.re : ℂ) := Complex.ext (by simp) (by simp [hy])
  rw [e, Complex.norm_real, Real.norm_eq_abs] at hn
  rw [e]
  exact reflectionG_le_reflectionM hn

/-! ### Step 1: reflected pairs of points of `K ∪ RK` -/

/-- FILL (integrability): a bounded measurable function of the position `Y` is integrable for a finite measure;
used for `.toReal` of `h_Y(E)`. -/
theorem integrable_toReal_hitProb_comp [IsFiniteMeasure P] {Y : Ω → ℂ} (hY : Measurable Y) (r : ℝ) (E : Set ℂ) :
    Integrable (fun ω => (hitProb r E (Y ω)).toReal) P :=
  Integrable.of_bound ((measurable_hitProb r E).ennreal_toReal.comp hY).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
      exact toReal_hitProb_le_one r E (Y ω))

/-- FILL (integrability): `g(Y)` is integrable for a finite measure. -/
theorem integrable_reflectionG_comp [IsFiniteMeasure P] {Y : Ω → ℂ} (hY : Measurable Y) (r : ℝ) (K : Set ℂ) :
    Integrable (fun ω => reflectionG r K (Y ω)) P :=
  Integrable.of_bound ((measurable_reflectionG r K).comp hY).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs]
      exact abs_reflectionG_le_one r K (Y ω))

/-- FILL (for "Subtracting the two displays", line 1803): for `Y` measurable, the real integral of `g(Y)` over `A` is
the difference of the integrals of `h_Y(K̃)` and of `h_Y(K)` over `A`. -/
theorem setIntegral_reflectionG_eq [IsFiniteMeasure P] {Y : Ω → ℂ} (hY : Measurable Y) (r : ℝ) (K : Set ℂ)
    (A : Set Ω) :
    ∫ ω in A, reflectionG r K (Y ω) ∂P =
      (∫⁻ ω in A, hitProb r (Ktilde K) (Y ω) ∂P).toReal - (∫⁻ ω in A, hitProb r K (Y ω) ∂P).toReal := by
  unfold reflectionG
  rw [integral_sub (integrable_toReal_hitProb_comp hY r _) (integrable_toReal_hitProb_comp hY r _)]
  congr 1
  · exact integral_toReal ((measurable_hitProb r _).comp hY).aemeasurable
      (ae_of_all _ fun ω => (hitProb_ne_top r _ _).lt_top)
  · exact integral_toReal ((measurable_hitProb r _).comp hY).aemeasurable
      (ae_of_all _ fun ω => (hitProb_ne_top r _ _).lt_top)

section Step1

variable {z : ℂ}

/-- The hitting time `τ_ℝ` of the real axis, the position `Z_{τ_ℝ}` and the event `{τ_ℝ ≤ τ_r}` for a motion `W` from
`z̄` (lines 1778-1779). -/
abbrev realHitPos (W : ℝ≥0 → Ω → ℂ) (ω : Ω) : ℂ := W (ENNReal.toNNReal (hittingAfter W realAxis 0 ω)) ω

/-- FILL (lines 1777-1779 of the chapter on continuous potential theory, pin 65beea4: "From `z` or `z̄` the path stays
outside the disk of radius `r` until time `τ_r`, so on the event `{τ_ℝ ≤ τ_r}` ... `Z_{τ_ℝ}` is a real point with
`|Z_{τ_ℝ}| ≥ r`"): for a planar Brownian motion `W` from `y` with `|y| ≥ r > 0`, measurable values and continuous paths,
almost surely on `{τ_ℝ ≤ τ_r}` the position `W_{τ_ℝ}` is real with `|W_{τ_ℝ}| ≥ r`. -/
theorem ae_realHitPos (hr : 0 < r) {y : ℂ} (hW : IsPlanarBrownian P W y) (hc : ∀ ω, Continuous fun t => W t ω)
    (hy : r ≤ ‖y‖) :
    ∀ᵐ ω ∂P, hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω →
      (realHitPos W ω).im = 0 ∧ r ≤ ‖realHitPos W ω‖ := by
  filter_upwards [ae_hittingAfter_sphere_lt_top hW hc hr, hW.ae_eval_zero] with ω hω h0 hB
  rw [hittingAfter_eq_pathHit hc isClosed_realAxis, hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hB
  rw [hittingAfter_eq_pathHit hc Metric.isClosed_sphere] at hω
  have hlt : pathHit realAxis (fun t => W t ω) < ⊤ := lt_of_le_of_lt hB hω
  unfold realHitPos
  rw [hittingAfter_eq_pathHit hc isClosed_realAxis]
  refine ⟨pathHit_mem isClosed_realAxis (hc ω) hlt, le_norm_of_le_pathHit_sphere (hc ω) (by rw [h0]; exact hy) ?_⟩
  rw [ENNReal.coe_toNNReal hlt.ne]
  exact hB

/-- FILL (lines 1779-1783 of the chapter on continuous potential theory, pin 65beea4: "Since reflection across the
real axis maps Brownian motion from `z` to Brownian motion from `z̄` and fixes the real axis and `C_r`, the law of
`Z_{τ_ℝ}` on this event is the same from `z` and from `z̄`"). Let `W` be a planar Brownian motion from `z̄`, `|z| ≥ r > 0`,
and `V = W̄` its reflection, a planar Brownian motion from `z` on the same space. Then `V` and `W` have the same
`τ_ℝ` and `τ_r`, and for every `f ≥ 0`, the integrals of `f(V_{τ_ℝ})` and of `f(W_{τ_ℝ})` over `{τ_ℝ ≤ τ_r}` are equal:
there `V_{τ_ℝ} = conj W_{τ_ℝ} = W_{τ_ℝ}` is real. -/
theorem setLIntegral_realHitPos_conj (hr : 0 < r) (hW : IsPlanarBrownian P W ((starRingEnd ℂ) z))
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t => W t ω) (hz : r ≤ ‖z‖) (f : ℂ → ℝ≥0∞) :
    ∫⁻ ω in {ω | hittingAfter (fun t ω => (starRingEnd ℂ) (W t ω)) realAxis 0 ω ≤
        hittingAfter (fun t ω => (starRingEnd ℂ) (W t ω)) (Metric.sphere 0 r) 0 ω},
        f (realHitPos (fun t ω => (starRingEnd ℂ) (W t ω)) ω) ∂P =
      ∫⁻ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
        f (realHitPos W ω) ∂P := by
  have hR := hittingAfter_conj_eq hc isClosed_realAxis conj_image_realAxis
  have hS := hittingAfter_conj_eq hc Metric.isClosed_sphere (conj_image_sphere r)
  have hset : {ω | hittingAfter (fun t ω => (starRingEnd ℂ) (W t ω)) realAxis 0 ω ≤
      hittingAfter (fun t ω => (starRingEnd ℂ) (W t ω)) (Metric.sphere 0 r) 0 ω} =
      {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, hR, hS]
  rw [hset]
  refine setLIntegral_congr_fun_ae (measurableSet_hittingAfter_le hm hc isClosed_realAxis Metric.isClosed_sphere) ?_
  have hy : r ≤ ‖(starRingEnd ℂ) z‖ := by rw [Complex.norm_conj]; exact hz
  filter_upwards [ae_realHitPos hr hW hc hy] with ω hω hB
  have hpos : realHitPos (fun t ω => (starRingEnd ℂ) (W t ω)) ω = (starRingEnd ℂ) (realHitPos W ω) := by
    unfold realHitPos
    rw [hR]
  rw [hpos, Complex.conj_eq_iff_im.2 (hω hB).1]

/-- STEP 1, first display (lines 1784-1792 of the chapter on continuous potential theory, pin 65beea4): "The point `z`
lies in `K̃`, since either `z ∈ K` or `z̄ ∈ K`, so `h_z(K̃) = 1`. Since `K̃` lies in the closed upper half-plane, a path
from `z̄` can reach it only at or after time `τ_ℝ`, so by the strong Markov property
`h_z(K̃) + h_{z̄}(K̃) = 1 + E_{z̄}[h_{Z_{τ_ℝ}}(K̃); τ_ℝ ≤ τ_r]`". Here `W` is a planar Brownian motion from `z̄` with
measurable values and continuous paths. From `hitProb_of_mem` and `hitProb_eq_setLIntegral` at `τ_ℝ`. -/
theorem hitProb_Ktilde_add_conj (hr : 0 < r) (hK : IsCompact K) (hz : z ∈ K ∪ (starRingEnd ℂ) '' K)
    (him : 0 < z.im) (hW : IsPlanarBrownian P W ((starRingEnd ℂ) z)) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) :
    hitProb r (Ktilde K) z + hitProb r (Ktilde K) ((starRingEnd ℂ) z) =
      1 + ∫⁻ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
        hitProb r (Ktilde K) (realHitPos W ω) ∂P := by
  have hKt : IsClosed (Ktilde K) := (isCompact_Ktilde hK).isClosed
  rw [hitProb_of_mem hKt r (mem_Ktilde_of_mem_union_conj hz him)]
  congr 1
  refine hitProb_eq_setLIntegral hW hm hc isClosed_realAxis hKt hr ?_
  filter_upwards [hW.ae_eval_zero] with ω h0
  rw [hittingAfter_eq_pathHit hc isClosed_realAxis, hittingAfter_eq_pathHit hc hKt]
  refine pathHit_realAxis_le (hc ω) ?_ hKt fun y hy => im_nonneg_of_mem_Ktilde hy
  show (W 0 ω).im < 0
  rw [h0, Complex.conj_im]
  exact neg_lt_zero.2 him

/-- STEP 1, second display (lines 1793-1801 of the chapter on continuous potential theory, pin 65beea4): "at least one
of `z` and `z̄` lies in `K`, and from that point `K` is hit at time `0`; from the other point, reaching `K` after time
`τ_ℝ` but by time `τ_r` is one way to hit `K` by time `τ_r`, so by the strong Markov property and the symmetry of the
law of `Z_{τ_ℝ}`, `h_z(K) + h_{z̄}(K) ≥ 1 + E_{z̄}[h_{Z_{τ_ℝ}}(K); τ_ℝ ≤ τ_r]`" (and line 1802: "This inequality also
holds when both points lie in `K`", the case `z ∈ K` below covers it). `W` is a planar Brownian motion from `z̄`; its
reflection `W̄` is the motion from `z`. From `hitProb_of_mem`, `setLIntegral_hitProb_le_hitProb` at `τ_ℝ` and
`setLIntegral_realHitPos_conj`. -/
theorem le_hitProb_add_conj (hr : 0 < r) (hK : IsCompact K) (hKr : ∀ y ∈ K, r ≤ ‖y‖)
    (hz : z ∈ K ∪ (starRingEnd ℂ) '' K) (hW : IsPlanarBrownian P W ((starRingEnd ℂ) z))
    (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t => W t ω) :
    1 + ∫⁻ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
        hitProb r K (realHitPos W ω) ∂P ≤ hitProb r K z + hitProb r K ((starRingEnd ℂ) z) := by
  rcases hz with hzK | hzK
  · -- `z ∈ K`: `K` is hit at time `0` from `z`; from `z̄`, by the strong Markov property at `τ_ℝ`
    rw [hitProb_of_mem hK.isClosed r hzK]
    exact add_le_add le_rfl (setLIntegral_hitProb_le_hitProb hW hm hc isClosed_realAxis hK.isClosed hr)
  · -- `z̄ ∈ K`: `K` is hit at time `0` from `z̄`; from `z`, by the strong Markov property and the symmetry
    rw [hitProb_of_mem hK.isClosed r (mem_conj_image_iff.1 hzK), add_comm (1 : ℝ≥0∞)]
    refine add_le_add ?_ le_rfl
    have hV : IsPlanarBrownian P (fun t ω => (starRingEnd ℂ) (W t ω)) z := by
      have h := hW.conj
      rwa [Complex.conj_conj] at h
    have hz' : r ≤ ‖z‖ := le_norm_of_mem_union_conj hKr (Or.inr hzK)
    rw [← setLIntegral_realHitPos_conj hr hW hm hc hz' (hitProb r K)]
    exact setLIntegral_hitProb_le_hitProb hV (fun t => Complex.continuous_conj.measurable.comp (hm t))
      (fun ω => Complex.continuous_conj.comp (hc ω)) isClosed_realAxis hK.isClosed hr

/-- STEP 1, "Subtracting the two displays, we obtain `g(z) + g(z̄) ≤ E_{z̄}[g(Z_{τ_ℝ}); τ_ℝ ≤ τ_r]`" (lines 1802-1804
of the chapter on continuous potential theory, pin 65beea4), for `z ∈ K ∪ RK` with `Im z > 0` and a planar Brownian
motion `W` from `z̄`. -/
theorem reflectionG_add_conj_le_setIntegral [IsProbabilityMeasure P] (hr : 0 < r) (hK : IsCompact K)
    (hKr : ∀ y ∈ K, r ≤ ‖y‖) (hz : z ∈ K ∪ (starRingEnd ℂ) '' K) (him : 0 < z.im)
    (hW : IsPlanarBrownian P W ((starRingEnd ℂ) z)) (hm : ∀ t, Measurable (W t))
    (hc : ∀ ω, Continuous fun t => W t ω) :
    reflectionG r K z + reflectionG r K ((starRingEnd ℂ) z) ≤
      ∫ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
        reflectionG r K (realHitPos W ω) ∂P := by
  have hY : Measurable (realHitPos W) := measurable_stoppedAt_hitting hm hc isClosed_realAxis
  rw [setIntegral_reflectionG_eq hY r K]
  have h1 := hitProb_Ktilde_add_conj hr hK hz him hW hm hc
  have h2 := le_hitProb_add_conj hr hK hKr hz hW hm hc
  have hIt : ∫⁻ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
      hitProb r (Ktilde K) (realHitPos W ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (hitProb_ne_top r _ _)
      (setLIntegral_hitProb_le_hitProb hW hm hc isClosed_realAxis (isCompact_Ktilde hK).isClosed hr)
  have hIk : ∫⁻ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
      hitProb r K (realHitPos W ω) ∂P ≠ ⊤ :=
    ne_top_of_le_ne_top (hitProb_ne_top r _ _)
      (setLIntegral_hitProb_le_hitProb hW hm hc isClosed_realAxis hK.isClosed hr)
  have h1r := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add (hitProb_ne_top r _ _) (hitProb_ne_top r _ _),
    ENNReal.toReal_add ENNReal.one_ne_top hIt, ENNReal.toReal_one] at h1r
  have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hitProb_ne_top r _ _, hitProb_ne_top r _ _⟩) h2
  rw [ENNReal.toReal_add (hitProb_ne_top r _ _) (hitProb_ne_top r _ _),
    ENNReal.toReal_add ENNReal.one_ne_top hIk, ENNReal.toReal_one] at h2r
  unfold reflectionG
  linarith

/-- STEP 1, "`≤ M`" (line 1804 of the chapter on continuous potential theory, pin 65beea4): on `{τ_ℝ ≤ τ_r}` the
position `Z_{τ_ℝ}` is real with `|Z_{τ_ℝ}| ≥ r` (lines 1777-1779, `ae_realHitPos`), so `g(Z_{τ_ℝ}) ≤ M` there, and
`E_{z̄}[g(Z_{τ_ℝ}); τ_ℝ ≤ τ_r] ≤ M P{τ_ℝ ≤ τ_r} ≤ M` since `M ≥ 0`. -/
theorem setIntegral_reflectionG_le [IsProbabilityMeasure P] (hr : 0 < r) {y : ℂ}
    (hW : IsPlanarBrownian P W y) (hm : ∀ t, Measurable (W t)) (hc : ∀ ω, Continuous fun t => W t ω)
    (hy : r ≤ ‖y‖) :
    ∫ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
      reflectionG r K (realHitPos W ω) ∂P ≤ reflectionM r K := by
  have hY : Measurable (realHitPos W) := measurable_stoppedAt_hitting hm hc isClosed_realAxis
  have hA := measurableSet_hittingAfter_le hm hc isClosed_realAxis
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) r))
  calc ∫ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
        reflectionG r K (realHitPos W ω) ∂P
      ≤ ∫ ω in {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω},
          reflectionM r K ∂P := by
        refine setIntegral_mono_on_ae (integrable_reflectionG_comp hY r K).integrableOn
          (integrable_const _).integrableOn hA ?_
        filter_upwards [ae_realHitPos hr hW hc hy] with ω hω hB
        exact reflectionG_le_reflectionM_of_im_eq_zero (hω hB).1 (hω hB).2
    _ = P.real {ω | hittingAfter W realAxis 0 ω ≤ hittingAfter W (Metric.sphere 0 r) 0 ω} *
          reflectionM r K := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ 1 * reflectionM r K :=
        mul_le_mul_of_nonneg_right measureReal_le_one (reflectionM_nonneg r K)
    _ = reflectionM r K := one_mul _

/-- STEP 1 (lines 1776-1804 of the chapter on continuous potential theory, pin 65beea4): "We show that
`g(z) + g(z̄) ≤ M` for every `z ∈ K ∪ RK` with `Im z > 0` and `|z| > r`". The motion from `z̄` is the one of
`exists_isPlanarBrownian`; the proof is `reflectionG_add_conj_le_setIntegral` and `setIntegral_reflectionG_le`.
(The hypothesis `|z| > r` of the book is used as `|z| ≥ r`.) -/
theorem reflectionG_add_conj_le (hr : 0 < r) (hK : IsCompact K) (hKr : ∀ y ∈ K, r ≤ ‖y‖)
    (hz : z ∈ K ∪ (starRingEnd ℂ) '' K) (him : 0 < z.im) :
    reflectionG r K z + reflectionG r K ((starRingEnd ℂ) z) ≤ reflectionM r K := by
  obtain ⟨Ω₀, mΩ₀, P₀, W₀, hP₀, hW₀, hm₀, hc₀⟩ := exists_isPlanarBrownian ((starRingEnd ℂ) z)
  haveI := hP₀
  have hy : r ≤ ‖(starRingEnd ℂ) z‖ := by
    rw [Complex.norm_conj]
    exact le_norm_of_mem_union_conj hKr hz
  exact (reflectionG_add_conj_le_setIntegral hr hK hKr hz him hW₀ hm₀ hc₀).trans
    (setIntegral_reflectionG_le hr hW₀ hm₀ hc₀ hy)

end Step1

end LaplacianGrowth.Continuum.Brownian
