import LaplacianGrowth.Continuum.Brownian.FoldInequality
import Mathlib.Topology.Sequences

/-!
# The Beurling projection theorem, given the reflection inequality

Chapter on continuous potential theory, book pin `65beea4`, Theorem `t.beurling-projection` (lines 1710-1718) and its
proof (lines 1925-2000): for `r > 0`, `K ⊂ {|z| ≥ r}` compact and real `a < -r`,
`P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K*}}`.

Lemma `l.reflection` (lines 1752-1761) enters as the hypothesis `hrefl` (its library form, for the fixed `r`). The
inequality `h_a(𝓕_ℓ E) ≤ h_a(E)` of lines 1929-1972 is `hitProb_foldAcross_le` (`FoldInequality.lean`).

* lines 1974-1977: `isCompact_rotThicken`, `circProj_rotThicken`, `le_norm_of_mem_rotThicken`, `isCompact_foldAcross`,
  `le_norm_of_mem_foldAcross`;
* lines 1977-1984: `hitProb_foldl_foldAcross_le`;
* lines 1985-1990: `hitProb_circProj_le_rotThicken`;
* lines 1992-1998: `iInter_rotThicken`, `pathHit_le_of_forall_rotThicken`, `hitProb_circProj_le`;
* lines 1925-1927 and 1998-1999: `beurling_projection_of_reflection`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped NNReal ENNReal
open Complex (I)

noncomputable section

namespace LaplacianGrowth.Continuum.Brownian

open LaplacianGrowth.Continuum.FoldingCapture

/-! ### The set `K^δ` (lines 1974-1977) -/

/-- `K^δ = {e^{iφ} z : z ∈ K, |φ| ≤ δ}` (line 1869), written as in `FoldingCapture.folding_capture`. -/
def rotThicken (K : Set ℂ) (δ : ℝ) : Set ℂ :=
  {w | ∃ z ∈ K, ∃ φ : ℝ, |φ| ≤ δ ∧ w = Complex.exp ((φ : ℂ) * I) * z}

/-- FILL: `K ⊂ K^δ` for `δ ≥ 0`. -/
theorem subset_rotThicken (K : Set ℂ) {δ : ℝ} (hδ : 0 ≤ δ) : K ⊆ rotThicken K δ := fun z hz =>
  ⟨z, hz, 0, by rwa [abs_zero], by rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]⟩

/-- Line 1992-1993: "The compact sets `K^δ` decrease" (as `δ` decreases). -/
theorem rotThicken_mono (K : Set ℂ) {δ δ' : ℝ} (h : δ ≤ δ') : rotThicken K δ ⊆ rotThicken K δ' := by
  rintro w ⟨z, hz, φ, hφ, rfl⟩
  exact ⟨z, hz, φ, hφ.trans h, rfl⟩

/-- Lines 1974-1975: "The set `K^δ` is compact". -/
theorem isCompact_rotThicken {K : Set ℂ} (hK : IsCompact K) (δ : ℝ) : IsCompact (rotThicken K δ) := by
  have him : rotThicken K δ =
      (fun p : ℂ × ℝ => Complex.exp ((p.2 : ℂ) * I) * p.1) '' (K ×ˢ Icc (-δ) δ) := by
    ext w
    constructor
    · rintro ⟨z, hz, φ, hφ, rfl⟩
      exact ⟨(z, φ), ⟨hz, abs_le.1 hφ⟩, rfl⟩
    · rintro ⟨⟨z, φ⟩, ⟨hz, hφ⟩, rfl⟩
      exact ⟨z, hz, φ, abs_le.2 hφ, rfl⟩
  rw [him]
  refine (hK.prod isCompact_Icc).image ?_
  exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).mul
    continuous_fst

/-- Lines 1975-1977: `K^δ` "lies in `{|z| ≥ r}`, [...] since rotations [...] preserve the modulus". -/
theorem le_norm_of_mem_rotThicken {K : Set ℂ} {r δ : ℝ} (hKr : ∀ z ∈ K, r ≤ ‖z‖) {w : ℂ}
    (hw : w ∈ rotThicken K δ) : r ≤ ‖w‖ := by
  obtain ⟨z, hz, φ, -, rfl⟩ := hw
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact hKr z hz

/-- Lines 1974-1975: `K^δ` "satisfies `(K^δ)* = K*`" (rotations preserve the modulus). Not used below: the inclusion
of Lemma `l.folding-capture` is stated with `K*` directly. -/
theorem circProj_rotThicken (K : Set ℂ) {δ : ℝ} (hδ : 0 ≤ δ) : circProj (rotThicken K δ) = circProj K := by
  unfold circProj
  refine Subset.antisymm ?_ (image_mono (subset_rotThicken K hδ))
  rintro _ ⟨w, ⟨z, hz, φ, -, rfl⟩, rfl⟩
  refine ⟨z, hz, ?_⟩
  show ((‖z‖ : ℝ) : ℂ) = ((‖Complex.exp ((φ : ℂ) * I) * z‖ : ℝ) : ℂ)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Line 1993: "`⋂_{δ > 0} K^δ = K`", along `δ = 1/(n + 1)`, for `K` closed. -/
theorem iInter_rotThicken {K : Set ℂ} (hK : IsClosed K) : ⋂ n : ℕ, rotThicken K (1 / ((n : ℝ) + 1)) = K := by
  refine Subset.antisymm (fun w hw => ?_)
    (subset_iInter fun n => subset_rotThicken K (by positivity))
  rw [mem_iInter] at hw
  choose z hz φ hφ hwz using hw
  have hφ0 : Tendsto φ atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hφ n) tendsto_one_div_add_atTop_nhds_zero_nat
  have hexp : Tendsto (fun n => Complex.exp (-((φ n : ℂ) * I))) atTop (𝓝 1) := by
    have hc : Continuous fun t : ℝ => Complex.exp (-((t : ℂ) * I)) := by fun_prop
    have h := (hc.tendsto' 0 1 (by simp)).comp hφ0
    exact h
  have hzn : ∀ n, z n = Complex.exp (-((φ n : ℂ) * I)) * w := fun n => by
    rw [hwz n, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have hlim : Tendsto z atTop (𝓝 w) := by
    have h := hexp.mul_const w
    rw [one_mul] at h
    exact h.congr fun n => (hzn n).symm
  exact hK.mem_of_tendsto hlim (Eventually.of_forall hz)

/-! ### Successive folds (lines 1977-1990) -/

/-- Lines 1977-1984: "Applying the inequality `h_a(𝓕_ℓ E) ≤ h_a(E)` successively, we obtain
`h_a(K^δ) ≥ h_a(𝓕_{ℓ_{2N+1}} ∘ ⋯ ∘ 𝓕_{ℓ_1} K^δ)`", for a list of lines none of which is the real axis and a compact
set `E ⊂ {|z| ≥ r}`; the images under folds are compact and lie in `{|z| ≥ r}` (lines 1975-1977). -/
theorem hitProb_foldl_foldAcross_le {r : ℝ} (hr : 0 < r)
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {a : ℝ} (ha : a < -r) (l : List ℝ) (hl : ∀ t ∈ l, Real.sin t ≠ 0) {E : Set ℂ} (hE : IsCompact E)
    (hEr : ∀ z ∈ E, r ≤ ‖z‖) :
    hitProb r (l.foldl (fun E t => foldAcross t E) E) (a : ℂ) ≤ hitProb r E (a : ℂ) := by
  induction l generalizing E with
  | nil => exact le_rfl
  | cons t l ih =>
    have ht : Real.sin t ≠ 0 := hl t (List.mem_cons_self ..)
    rw [List.foldl_cons]
    exact (ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)) (isCompact_foldAcross ht hE)
      (fun z hz => le_norm_of_mem_foldAcross hEr hz)).trans (hitProb_foldAcross_le hr hrefl ht hE hEr ha)

/-- Lines 1977-1990: with the lines of Lemma `l.folding-capture`, "By the inclusion of Lemma `l.folding-capture` and
monotonicity of `h_a`", `h_a(K^δ) ≥ h_a(K*)`. -/
theorem hitProb_circProj_le_rotThicken {r : ℝ} (hr : 0 < r)
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {K : Set ℂ} (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {a : ℝ} (ha : a < -r) {δ : ℝ} (hδ : 0 < δ) :
    hitProb r (circProj K) (a : ℂ) ≤ hitProb r (rotThicken K δ) (a : ℂ) := by
  obtain ⟨N, θ, hθ, hsub⟩ := folding_capture K hδ
  refine (hitProb_mono hsub r (a : ℂ)).trans ?_
  refine hitProb_foldl_foldAcross_le hr hrefl ha (List.ofFn θ) (fun t ht => ?_) (isCompact_rotThicken hK δ)
    (fun z hz => le_norm_of_mem_rotThicken hKr hz)
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' θ t).1 ht
  exact hθ j

/-! ### `δ ↓ 0` (lines 1992-1999) -/

/-- Lines 1993-1997: "the path `{Z_t : 0 ≤ t ≤ τ_r}` is compact. If it meets `K^{1/n}` at a point `z_n` for every
`n ≥ 1`, then a limit point of `(z_n)` lies on the path and in every `K^δ`, hence in `K`. Thus the decreasing events
`{τ_{K^δ} ≤ τ_r}` have intersection `{τ_K ≤ τ_r}`": the statement for one continuous path. -/
theorem pathHit_le_of_forall_rotThicken {K G : Set ℂ} (hK : IsCompact K) {u : ℝ≥0 → ℂ} (hu : Continuous u)
    (h : ∀ n : ℕ, pathHit (rotThicken K (1 / ((n : ℝ) + 1))) u ≤ pathHit G u) : pathHit K u ≤ pathHit G u := by
  by_cases htop : pathHit G u = ⊤
  · rw [htop]
    exact le_top
  · obtain ⟨T, hT⟩ : ∃ T : ℝ≥0, pathHit G u = T := ⟨_, (ENNReal.coe_toNNReal htop).symm⟩
    have hcl : ∀ n : ℕ, IsClosed (rotThicken K (1 / ((n : ℝ) + 1))) := fun n =>
      (isCompact_rotThicken hK _).isClosed
    have hex : ∀ n : ℕ, ∃ s ≤ T, u s ∈ rotThicken K (1 / ((n : ℝ) + 1)) := fun n => by
      have hn := h n
      rw [hT] at hn
      exact (pathHit_le_iff (hcl n) hu T).1 hn
    choose s hsT hs using hex
    -- the path up to time `T` is compact: a limit point of the points `u (s n)`
    have hpath : IsCompact (u '' Icc 0 T) := isCompact_Icc.image hu
    obtain ⟨p, ⟨t, ht, rfl⟩, ψ, hψ, hlim⟩ :=
      hpath.tendsto_subseq (x := fun n => u (s n)) fun n => ⟨s n, ⟨zero_le, hsT n⟩, rfl⟩
    -- it lies in every `K^δ`
    have hmem : u t ∈ ⋂ n : ℕ, rotThicken K (1 / ((n : ℝ) + 1)) := by
      rw [mem_iInter]
      intro m
      refine (hcl m).mem_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop m] with n hn
      have hmn : m ≤ ψ n := hn.trans (hψ.id_le n)
      refine rotThicken_mono K ?_ (hs (ψ n))
      have hc : ((m : ℝ) + 1) ≤ ((ψ n : ℕ) : ℝ) + 1 := by
        have : (m : ℝ) ≤ ((ψ n : ℕ) : ℝ) := Nat.cast_le.2 hmn
        linarith
      exact one_div_le_one_div_of_le (by positivity) hc
    rw [iInter_rotThicken hK.isClosed] at hmem
    rw [hT]
    exact (pathHit_le_of_mem hK.isClosed hu hmem).trans (ENNReal.coe_le_coe.2 ht.2)

/-- Lines 1925-1927 and 1992-1999: `h_a(K) ≥ h_a(K*)`. "Thus the decreasing events `{τ_{K^δ} ≤ τ_r}` have
intersection `{τ_K ≤ τ_r}`, and `h_a(K^δ) ↓ h_a(K)` by continuity from above of `P_a`. Letting `δ ↓ 0` in
`h_a(K^δ) ≥ h_a(K*)`, we conclude that `h_a(K) ≥ h_a(K*)`." Along `δ = 1/(n+1)` (the book's `K^{1/n}`): the
events `A n` decrease; their intersection is `{τ_K ≤ τ_r}` almost surely (`⊆` by `pathHit_le_of_forall_rotThicken`, the
printed argument; `⊇` is `K ⊂ K^δ`, FILL); `h_a(K^{1/(n+1)})` decreases to `h_a(K)` (`tendsto_measure_iInter_atTop`);
then `ge_of_tendsto'`. -/
theorem hitProb_circProj_le {r : ℝ} (hr : 0 < r)
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {K : Set ℂ} (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {a : ℝ} (ha : a < -r) :
    hitProb r (circProj K) (a : ℂ) ≤ hitProb r K (a : ℂ) := by
  -- the events `A n = {τ_{K^{1/(n+1)}} ≤ τ_r}` for the motion from `a`
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Set (ℝ≥0 → ℂ), A = fun n : ℕ => {w : ℝ≥0 → ℂ | pathHit (rotThicken K (1 / ((n : ℝ) + 1)))
      (fun t => (a : ℂ) + w t) ≤ pathHit (sphere (0 : ℂ) r) (fun t => (a : ℂ) + w t)} := ⟨_, rfl⟩
  have hAmeas : ∀ n, MeasurableSet (A n) := fun n => by
    rw [hA]
    exact (measurable_add_path (a : ℂ)) (measurableSet_pathHit_le _ _)
  have hAanti : Antitone A := fun m n hmn w hw => by
    rw [hA] at hw ⊢
    have hsub : rotThicken K (1 / ((n : ℝ) + 1)) ⊆ rotThicken K (1 / ((m : ℝ) + 1)) :=
      rotThicken_mono K (one_div_le_one_div_of_le (by positivity)
        (by have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hmn; linarith))
    exact (pathHit_anti hsub _).trans hw
  have hAn : ∀ n : ℕ, hitProb r (rotThicken K (1 / ((n : ℝ) + 1))) (a : ℂ) = brownianLaw (A n) := fun n => by
    rw [hA]
    rfl
  -- the event `{τ_K ≤ τ_r}` for the motion from `a`
  obtain ⟨B, hB⟩ : ∃ B : Set (ℝ≥0 → ℂ), B = {w : ℝ≥0 → ℂ | pathHit K (fun t => (a : ℂ) + w t) ≤
      pathHit (sphere (0 : ℂ) r) (fun t => (a : ℂ) + w t)} := ⟨_, rfl⟩
  have hKB : hitProb r K (a : ℂ) = brownianLaw B := by
    rw [hB]
    rfl
  -- lines 1993-1997: "the decreasing events `{τ_{K^δ} ≤ τ_r}` have intersection `{τ_K ≤ τ_r}`" (almost surely: the
  -- paths that are continuous)
  have hsub : (⋂ n, A n) ≤ᵐ[brownianLaw] B := by
    have hp : MeasurableSet {w : ℝ≥0 → ℂ | w ∈ ⋂ n, A n → w ∈ B} := by
      rw [hB]
      exact ((MeasurableSet.iInter hAmeas).compl.union
        ((measurable_add_path (a : ℂ)) (measurableSet_pathHit_le K (sphere (0 : ℂ) r)))).congr (by
          ext w
          simp only [mem_union, mem_compl_iff, mem_setOf_eq]
          tauto)
    refine ae_brownianLaw_of_continuous hp fun w hw _ hmem => ?_
    have hmem' : ∀ n, w ∈ A n := mem_iInter.1 hmem
    rw [hB]
    refine pathHit_le_of_forall_rotThicken hK (continuous_const.add hw) fun n => ?_
    have h := hmem' n
    rw [hA] at h
    exact h
  -- FILL (the reverse inclusion, not printed): `K ⊂ K^δ`, so `τ_{K^δ} ≤ τ_K`
  have hsup : B ⊆ ⋂ n, A n := fun w hw => mem_iInter.2 fun n => by
    rw [hB] at hw
    rw [hA]
    exact (pathHit_anti (subset_rotThicken K (by positivity)) _).trans hw
  have hinter : (⋂ n, A n) =ᵐ[brownianLaw] B := hsub.antisymm hsup.eventuallyLE
  -- line 1998: "`h_a(K^δ) ↓ h_a(K)` by continuity from above of `P_a`"
  have hdown : Antitone (fun n : ℕ => hitProb r (rotThicken K (1 / ((n : ℝ) + 1))) (a : ℂ)) ∧
      Tendsto (fun n : ℕ => hitProb r (rotThicken K (1 / ((n : ℝ) + 1))) (a : ℂ)) atTop
        (𝓝 (hitProb r K (a : ℂ))) := by
    refine ⟨fun m n hmn => ?_, ?_⟩
    · show hitProb r (rotThicken K (1 / ((n : ℝ) + 1))) (a : ℂ) ≤ hitProb r (rotThicken K (1 / ((m : ℝ) + 1))) (a : ℂ)
      rw [hAn, hAn]
      exact measure_mono (hAanti hmn)
    · rw [funext hAn, hKB, ← measure_congr hinter]
      exact tendsto_measure_iInter_atTop (fun n => (hAmeas n).nullMeasurableSet) hAanti ⟨0, measure_ne_top _ _⟩
  -- lines 1998-1999: "Letting `δ ↓ 0` in `h_a(K^δ) ≥ h_a(K*)`, we conclude that `h_a(K) ≥ h_a(K*)`."
  exact ge_of_tendsto' hdown.2 fun n => hitProb_circProj_le_rotThicken hr hrefl hK hKr ha (by positivity)

/-! ### The theorem (lines 1710-1718) -/

/-- Theorem `t.beurling-projection` (lines 1710-1718), given the library form `hrefl` of Lemma `l.reflection` for the
radius `r`: for `r > 0`, `K ⊂ {|z| ≥ r}` compact and real `a < -r`, `P_a{τ_r < τ_K} ≤ P_a{τ_r < τ_{K*}}`. Lines
1925-1927: "since `P_a{τ_r < τ_E} = 1 - h_a(E)` we must show that `h_a(K) ≥ h_a(K*)`" (`hitProb_circProj_le`). -/
theorem beurling_projection_of_reflection {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℝ≥0 → Ω → ℂ} {r : ℝ} (hr : 0 < r)
    (hrefl : ∀ K : Set ℂ, IsCompact K → (∀ z ∈ K, r ≤ ‖z‖) → ∀ x : ℝ, r < |x| →
      hitProb r ((K ∩ {z | 0 < z.im}) ∪ (starRingEnd ℂ) '' (K ∩ {z | z.im ≤ 0})) (x : ℂ) ≤ hitProb r K (x : ℂ))
    {K : Set ℂ} (hK : IsCompact K) (hKr : ∀ z ∈ K, r ≤ ‖z‖) {a : ℝ} (ha : a < -r)
    (hZ : IsPlanarBrownian P Z (a : ℂ)) (hm : ∀ t, Measurable (Z t)) (hc : ∀ ω, Continuous fun t => Z t ω) :
    P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z K 0 ω} ≤
      P {ω | hittingAfter Z (Metric.sphere 0 r) 0 ω < hittingAfter Z (circProj K) 0 ω} := by
  have hKs : IsClosed (circProj K) :=
    (hK.image (Complex.continuous_ofReal.comp continuous_norm)).isClosed
  rw [measure_hittingAfter_sphere_lt hZ hm hc hK.isClosed r, measure_hittingAfter_sphere_lt hZ hm hc hKs r]
  exact tsub_le_tsub_left (hitProb_circProj_le hr hrefl hK hKr ha) 1

end LaplacianGrowth.Continuum.Brownian
