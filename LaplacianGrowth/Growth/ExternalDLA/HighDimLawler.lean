import LaplacianGrowth.Growth.ExternalDLA.HighDimLawlerWeight

/-!
# The radius of external DLA in dimension three (`chapter-external-dla.tex`, book pin `65beea4`)

`eq:hd-telescoping` (lines 1152-1163) and `t.hd-lawler` (statement lines 1168-1173, proof lines 1175-1222). Line
numbers are lines of `chapter-external-dla.tex` at `65beea4`; the objects are those of `HighDimDefs.lean` and
`Defs.lean`.

Library results used directly: `hd_harmonic` (`p.hd-harmonic`), `hd_green_bounds` (`eq:hd-green-bounds`), `hd_budget`
(`l.hd-budget`), `hd_capacity_diameter` (`p.hd-capacity-diameter`),
`exists_hd_ancestral_path` and `hd_ancestral_paths_count` (`l.hd-ancestral`), `HighDimAncestral.hd_dla_law`
(`eq:hd-dla-law`).

Book-line map (the main results are in `LaplacianGrowth.ExternalDLA`, the steps in
`LaplacianGrowth.ExternalDLA.HighDimLawler`):

* `attachmentProb`: `p_j = H_{𝒳_{j-1}}(Z_j)` (line 1152).
* `zdEsc_anti`: `esc_K(z) ≤ esc_B(z)` for `z ∈ B ⊂ K` (used at line 1155); FILL (stated without proof): a walk that
  never returns to `K` never returns to `B`.
* `zdHarmonicMeasureInf_outerBoundary_eq`: `H_A(v) = esc_Ā(v)/cap(Ā)` at every site `v` (`eq:hd-dla-law`, lines
  791-798; FILL off `∂A`, where both sides vanish).
* `attachmentProb_le`: `p_j ≤ ℋ_{𝒳_j}(Z_j)` (lines 1152-1156).
* `attachmentProb_sq_le`: `p_j^2 ≤ 1/cap(𝒳_{j-1}) - 1/cap(𝒳_j)` (lines 1157-1158).
* `hd_telescoping`: `eq:hd-telescoping` (lines 1159-1163).
* `le_zdDiam_maxNormTime`: the diameter of `𝒳_{T_r}` is at least `r` (lines 1178-1180).
* `sum_attachmentProb_sq_le_log`: `∑_{j > T_r} p_j^2 ≤ C log(r + 2)/r` (lines 1180-1181).
* `hd_product_budget`: `eq:hd-product-budget` (lines 1182-1189).
* `attachWeight`: the factor `𝟙_{E_i}/q_i` of `W` (lines 1196-1201), for a deterministic time; `measurableSet_Z_preimage`,
  `measurable_attachWeight`: FILL (measurability).
* `measure_inter_site`: `q = P(E ∣ 𝓕_n)` is `H_{𝒳_n}(w)` (line 1197), integrated over an event of `𝓕_n`.
* `lintegral_mul_attachWeight_le`: `E[𝟙_{E}/q ∣ 𝓕_n] ≤ 1` (lines 1197-1198), in integrated form.
* `lintegral_prod_attachWeight_le`: `E[W ∣ 𝓕_{T_r}] ≤ 1` (lines 1199-1202), on an event `T_r = k₀`.
* `measure_inter_path_le`: `P(E ∣ 𝓕_{T_r}) ≤ (C_4 √(log(r + 2))/r)^r` (lines 1202-1205), on an event `T_r = k₀`.
* `timeChoices`, `card_timeChoices_le`, `mem_timeChoices`, `of_mem_timeChoices`: the choices of `j_1 < ⋯ < j_r` (lines
  1195 and 1208).
* `measure_inter_maxNormTime_le`: the bound on `P{T_{2r} - T_r ≤ m ∣ 𝓕_{T_r}}` (lines 1191-1195 and 1207-1213),
  integrated over an event of `𝓕_{T_r}`.
* `coef_le`: the choice of `m` (lines 1207-1215).
* `hd_lawler`: `t.hd-lawler` (statement lines 1168-1173, proof lines 1175-1222).

Conditional expectations and probabilities given `𝓕_n` or `𝓕_{T_r}` are stated in integrated form (over the events of
the σ-algebra), and the stopping time `T_r` is handled on each event `T_r = k`, where the times `T_r + j_i` are
deterministic.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExternalDLA
open LaplacianGrowth
variable {d : ℕ}
open HighDimLawler

namespace HighDimLawler
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-! ### The sum over paths and times (lines 1191-1213) -/

/-- The choices of `1 ≤ j_1 < ⋯ < j_r ≤ m` (lines 1195 and 1208): the increasing enumerations of the subsets of
`{1, …, m}` with `r` elements. -/
noncomputable def timeChoices (r m : ℕ) : Finset (Fin r → ℕ) :=
  ((Finset.Icc 1 m).powersetCard r).attach.image fun s : {x // x ∈ (Finset.Icc 1 m).powersetCard r} => ⇑(s.1.orderEmbOfFin (Finset.mem_powersetCard.1 s.2).2)

/-- Line 1208: there are at most `\binom mr` choices of `j_1 < ⋯ < j_r`. -/
theorem card_timeChoices_le (r m : ℕ) : (timeChoices r m).card ≤ m.choose r := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_attach, Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]

/-- Every `1 ≤ j_1 < ⋯ < j_r ≤ m` is one of the choices. -/
theorem mem_timeChoices {r m : ℕ} {j : Fin r → ℕ} (hj : StrictMono j) (hjm : ∀ i, j i ∈ Finset.Icc 1 m) :
    j ∈ timeChoices r m := by
  classical
  have hs : Finset.univ.image j ∈ (Finset.Icc 1 m).powersetCard r := by
    rw [Finset.mem_powersetCard]
    refine ⟨fun x hx => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hjm i
    · rw [Finset.card_image_of_injective _ hj.injective, Finset.card_univ, Fintype.card_fin]
  refine Finset.mem_image.2 ⟨⟨_, hs⟩, Finset.mem_attach _ _, ?_⟩
  exact (Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem j (Finset.mem_univ i)) hj).symm

/-- A choice is increasing with values at least one. -/
theorem of_mem_timeChoices {r m : ℕ} {j : Fin r → ℕ} (hj : j ∈ timeChoices r m) :
    StrictMono j ∧ ∀ i, 1 ≤ j i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  refine ⟨(s.1.orderEmbOfFin _).strictMono, fun i => ?_⟩
  have := Finset.orderEmbOfFin_mem s.1 (Finset.mem_powersetCard.1 s.2).2 i
  exact (Finset.mem_Icc.1 ((Finset.mem_powersetCard.1 s.2).1 this)).1

section Paths

variable {c : ℝ} (hc : 0 < c)
  (hcap : ∀ K : Finset (Fin 3 → ℤ), IsZdConnected (K : Set (Fin 3 → ℤ)) → 2 ≤ K.card →
    c * zdDiam K / Real.log (zdDiam K + 2) ≤ zdCap 3 K)
  {X : ℕ → Ω → Finset (Fin 3 → ℤ)} {Z : ℕ → Ω → Fin 3 → ℤ}

include hc hcap

/-- Lines 1202-1205, on the event `T_r = k₀`, for deterministic times `k₀ < t_1 < ⋯ < t_r` and sites `u_1, …, u_r`:
on the intersection `E` of the events `E_i = {Z_{t_i} = u_i}` we have `q_i = p_{t_i}`, so by `eq:hd-product-budget`,
`𝟙_E ≤ W (C_4 √(log(r + 2))/r)^r`, and therefore `P(E ∣ 𝓕_{T_r}) ≤ (C_4 √(log(r + 2))/r)^r`; integrated over an event
`G ∈ 𝓕_{k₀}` on which `T_r = k₀`. -/
theorem measure_inter_path_le (h : IsExternalDLA (zdHarmonicMeasureInf 3) μ X Z) {r : ℕ} (hr : 1 ≤ r) {k₀ : ℕ}
    {G : Set Ω} (hG : MeasurableSet[growthSigma X k₀] G)
    (hGT : ∀ ω ∈ G, (maxNormTime (fun n => X n ω) r).toNat = k₀) (t : Fin r → ℕ) (ht : StrictMono t)
    (hk : ∀ i, k₀ < t i) (u : Fin r → Fin 3 → ℤ) :
    μ (G ∩ ⋂ i, Z (t i) ⁻¹' {u i}) ≤
      ENNReal.ofReal ((Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r) ^ r) * μ G := by
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  set B : ℝ := Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r with hB
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith)
  have hBpos : 0 < B ^ r := by positivity
  have hE : MeasurableSet (⋂ i, Z (t i) ⁻¹' {u i}) := MeasurableSet.iInter fun i => by
    obtain ⟨n, hn⟩ : ∃ n, t i = n + 1 := ⟨t i - 1, by have := hk i; omega⟩
    rw [hn]
    exact hg.measurable_Z n (measurableSet_singleton _)
  have hGm : MeasurableSet G := growthSigma_le hg.measurable_X k₀ G hG
  have hpt : ∀ ω ∈ G ∩ ⋂ i, Z (t i) ⁻¹' {u i},
      (1 : ℝ≥0∞) ≤ (∏ i, attachWeight X Z (t i) (u i) ω) * ENNReal.ofReal (B ^ r) := by
    rintro ω ⟨hωG, hωE⟩
    have hZ : ∀ i, Z (t i) ω = u i := fun i => Set.mem_iInter.1 hωE i
    have hprod := hd_product_budget hc hcap hg ω hr t ht (fun i => by rw [hGT ω hωG]; exact hk i)
    have hp0 : ∀ i, 0 ≤ attachmentProb (fun n => X n ω) (fun n => Z n ω) (t i) := by
      intro i
      obtain ⟨n, hn⟩ : ∃ n, t i = n + 1 := ⟨t i - 1, by have := hk i; omega⟩
      rw [hn]
      exact (attachmentProb_le le_rfl hg n ω).1
    have haw : ∀ i, attachWeight X Z (t i) (u i) ω =
        (ENNReal.ofReal (attachmentProb (fun n => X n ω) (fun n => Z n ω) (t i)))⁻¹ := by
      intro i
      show (Z (t i) ⁻¹' {u i}).indicator (fun ω => (ENNReal.ofReal (zdHarmonicMeasureInf 3
          ((zd 3).outerBoundary (X (t i - 1) ω : Set (Fin 3 → ℤ))) (u i)))⁻¹) ω =
        (ENNReal.ofReal (zdHarmonicMeasureInf 3 ((zd 3).outerBoundary (X (t i - 1) ω : Set (Fin 3 → ℤ)))
          (Z (t i) ω)))⁻¹
      rw [Set.indicator_of_mem (show ω ∈ Z (t i) ⁻¹' {u i} from hZ i), hZ i]
    rw [Finset.prod_congr rfl fun i _ => haw i,
      ← ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr ENNReal.ofReal_ne_top),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => hp0 i]
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal (B ^ r))⁻¹ * ENNReal.ofReal (B ^ r) :=
          (ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hBpos).ne' ENNReal.ofReal_ne_top).symm
      _ ≤ _ := mul_le_mul_left (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hprod)) _
  calc μ (G ∩ ⋂ i, Z (t i) ⁻¹' {u i}) = ∫⁻ _ in G ∩ ⋂ i, Z (t i) ⁻¹' {u i}, 1 ∂μ := by
        rw [setLIntegral_one]
    _ ≤ ∫⁻ ω in G ∩ ⋂ i, Z (t i) ⁻¹' {u i}, (∏ i, attachWeight X Z (t i) (u i) ω) * ENNReal.ofReal (B ^ r) ∂μ :=
        setLIntegral_mono' (hGm.inter hE) hpt
    _ ≤ ∫⁻ ω in G, (∏ i, attachWeight X Z (t i) (u i) ω) * ENNReal.ofReal (B ^ r) ∂μ :=
        lintegral_mono_set Set.inter_subset_left
    _ = (∫⁻ ω in G, ∏ i, attachWeight X Z (t i) (u i) ω ∂μ) * ENNReal.ofReal (B ^ r) :=
        lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
    _ ≤ μ G * ENNReal.ofReal (B ^ r) :=
        mul_le_mul_left (lintegral_prod_attachWeight_le (by norm_num) h hG r t u ht hk) _
    _ = ENNReal.ofReal (B ^ r) * μ G := mul_comm _ _

/-- Lines 1191-1195 and 1207-1213: `P{T_{2r} - T_r ≤ m ∣ 𝓕_{T_r}} ≤ C r^2 6^r \binom mr (C_4 √(log(r + 2))/r)^r`,
integrated over an event `G ∈ 𝓕_{T_r}`. If `T_{2r} ≤ T_r + m`, by `l.hd-ancestral` (`exists_hd_ancestral_path`) there is
a path `(v_0, …, v_r)` with `|v_0|_∞ = r` whose sites `v_1, …, v_r` are added at times `T_r + j_1 < ⋯ < T_r + j_r`,
`1 ≤ j_1 < ⋯ < j_r ≤ m`. For each path and each `j_1, …, j_r` the bound is `measure_inter_path_le` on each event
`T_r = k`; there are at most `6 (2r + 1)^2 6^r` paths (`hd_ancestral_paths_count`) and `\binom mr` choices of
`j_1 < ⋯ < j_r` (`card_timeChoices_le`). -/
theorem measure_inter_maxNormTime_le (h : IsExternalDLA (zdHarmonicMeasureInf 3) μ X Z) {r : ℕ} (hr : 1 ≤ r) (m : ℕ)
    {G : Set Ω} (hG : MeasurableSet[(h.toIsGrowthProcess.isStoppingTime_maxNormTime r).measurableSpace] G) :
    μ (G ∩ {ω | (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤ (maxNormTime (fun n => X n ω) r).toNat + m}) ≤
      ENNReal.ofReal (6 * (2 * r + 1) ^ 2 * 6 ^ r * m.choose r *
        (Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r) ^ r) * μ G := by
  classical
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  set B : ℝ := Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r with hB
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith)
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨hPfin, hPcard⟩ := hd_ancestral_paths_count (d := 3) hr
  set Gk : ℕ → Set Ω := fun k => G ∩ {ω | maxNormTime (fun n => X n ω) r = (k : ℕ∞)} with hGk
  have hGkm : ∀ k, MeasurableSet[growthSigma X k] (Gk k) := by
    intro k
    have h1 := hG.2 k
    have h2 := (hg.isStoppingTime_maxNormTime r).measurableSet_eq_of_countable k
    have h3 : Gk k = (G ∩ {ω | maxNormTime (fun n => X n ω) r ≤ (k : ℕ∞)}) ∩
        {ω | maxNormTime (fun n => X n ω) r = (k : ℕ∞)} := by
      ext ω
      simp only [hGk, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun ⟨a, b⟩ => ⟨⟨a, b.le⟩, b⟩, fun ⟨⟨a, _⟩, b⟩ => ⟨a, b⟩⟩
    rw [h3]
    exact h1.inter h2
  -- lines 1191-1195: the path and the times
  have hcover : G ∩ {ω | (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤
        (maxNormTime (fun n => X n ω) r).toNat + m} ⊆
      ⋃ k, ⋃ v ∈ hPfin.toFinset, ⋃ j ∈ timeChoices r m, Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ} := by
    rintro ω ⟨hωG, hωm⟩
    simp only [Set.mem_setOf_eq] at hωm
    obtain ⟨v, hadj, hv0, -, t, ht, htb, hZ⟩ := exists_hd_ancestral_path hg hr ω
    set k := (maxNormTime (fun n => X n ω) r).toNat with hk
    have hTr : maxNormTime (fun n => X n ω) r = (k : ℕ∞) := (ENat.coe_toNat (maxNormTime_ne_top hg ω r)).symm
    have hT2r := (ENat.coe_toNat (maxNormTime_ne_top hg ω (2 * r))).symm
    have hlt : ∀ i, k < t i := fun i => by
      have h1 := (htb i).1
      rw [hTr] at h1
      exact_mod_cast h1
    have hle : ∀ i, t i ≤ k + m := fun i => by
      have h1 := (htb i).2
      rw [hT2r] at h1
      have h2 : t i ≤ (maxNormTime (fun n => X n ω) (2 * r)).toNat := by exact_mod_cast h1
      omega
    refine Set.mem_iUnion.2 ⟨k, Set.mem_iUnion₂.2 ⟨v, hPfin.mem_toFinset.2 ⟨hadj, hv0⟩,
      Set.mem_iUnion₂.2 ⟨fun i => t i - k, ?_, ?_⟩⟩⟩
    · exact mem_timeChoices (fun a b hab => by have := ht hab; have := hlt a; have := hlt b; show t a - k < t b - k; omega)
        (fun i => Finset.mem_Icc.2 ⟨by have := hlt i; show 1 ≤ t i - k; omega, by have := hle i; show t i - k ≤ m; omega⟩)
    · refine ⟨⟨hωG, hTr⟩, Set.mem_iInter.2 fun i => ?_⟩
      show Z (k + (t i - k)) ω = v i.succ
      rw [Nat.add_sub_of_le (hlt i).le]
      exact hZ i
  -- lines 1196-1205 for each path and each choice of times, on the event `T_r = k`
  have hterm : ∀ k, ∀ v ∈ hPfin.toFinset, ∀ j ∈ timeChoices r m,
      μ (Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ}) ≤ ENNReal.ofReal (B ^ r) * μ (Gk k) := by
    intro k v _ j hj
    obtain ⟨hjm, hj1⟩ := of_mem_timeChoices hj
    exact measure_inter_path_le hc hcap h hr (hGkm k) (fun ω hω => by rw [hω.2, ENat.toNat_coe])
      (fun i => k + j i) (fun a b hab => by have := hjm hab; show k + j a < k + j b; omega)
      (fun i => by have := hj1 i; show k < k + j i; omega)
      (fun i => v i.succ)
  have hsumG : ∑' k, μ (Gk k) ≤ μ G := by
    rw [← measure_iUnion (fun a b hab => Set.disjoint_left.2 fun ω ha hb =>
      hab (by exact_mod_cast ha.2.symm.trans hb.2)) (fun k => growthSigma_le hg.measurable_X k _ (hGkm k))]
    exact measure_mono (Set.iUnion_subset fun k => Set.inter_subset_left)
  -- lines 1207-1208: the numbers of paths and of choices of times
  have hcoef : (hPfin.toFinset.card : ℝ≥0∞) * (timeChoices r m).card * ENNReal.ofReal (B ^ r) ≤
      ENNReal.ofReal (6 * (2 * r + 1) ^ 2 * 6 ^ r * m.choose r * B ^ r) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (hPfin.toFinset.card : ℝ) ≤ 6 * (2 * r + 1) ^ 2 * 6 ^ r := by
      have h0 := hPcard
      rw [Set.ncard_eq_toFinset_card _ hPfin] at h0
      norm_num at h0
      linarith
    have h2 : ((timeChoices r m).card : ℝ) ≤ m.choose r := by exact_mod_cast card_timeChoices_le r m
    exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) (pow_nonneg hB0 r)
  calc μ (G ∩ {ω | (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤ (maxNormTime (fun n => X n ω) r).toNat + m})
      ≤ μ (⋃ k, ⋃ v ∈ hPfin.toFinset, ⋃ j ∈ timeChoices r m, Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ}) :=
        measure_mono hcover
    _ ≤ ∑' k, μ (⋃ v ∈ hPfin.toFinset, ⋃ j ∈ timeChoices r m, Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ}) :=
        measure_iUnion_le _
    _ ≤ ∑' k, ((hPfin.toFinset.card : ℝ≥0∞) * (timeChoices r m).card * ENNReal.ofReal (B ^ r)) * μ (Gk k) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc μ (⋃ v ∈ hPfin.toFinset, ⋃ j ∈ timeChoices r m, Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ})
            ≤ ∑ v ∈ hPfin.toFinset, μ (⋃ j ∈ timeChoices r m, Gk k ∩ ⋂ i : Fin r, Z (k + j i) ⁻¹' {v i.succ}) :=
              measure_biUnion_finset_le _ _
          _ ≤ ∑ v ∈ hPfin.toFinset, ∑ j ∈ timeChoices r m, ENNReal.ofReal (B ^ r) * μ (Gk k) :=
              Finset.sum_le_sum fun v hv => (measure_biUnion_finset_le _ _).trans
                (Finset.sum_le_sum fun j hj => hterm k v hv j hj)
          _ = _ := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              ring
    _ = ((hPfin.toFinset.card : ℝ≥0∞) * (timeChoices r m).card * ENNReal.ofReal (B ^ r)) * ∑' k, μ (Gk k) :=
        ENNReal.tsum_mul_left
    _ ≤ _ := mul_le_mul' hcoef hsumG

end Paths

/-- Lines 1207-1215: with `\binom mr ≤ (em/r)^r` (line 1208) the bound of `measure_inter_maxNormTime_le` is at most
`C r^2 (C_5 m √(log(r + 2))/r^2)^r`, `C_5 = 6e C_4`, and for `m = ⌊r^2/(2 C_5 √(log(r + 2)))⌋` (line 1214) it is at
most `54 r^2 2^{-r}`. FILL: `\binom mr ≤ m^r/r!` and `r^r/r! ≤ e^r`; `6 (2r + 1)^2 ≤ 54 r^2`. -/
theorem coef_le {c : ℝ} (hc : 0 < c) {r : ℕ} (hr : 1 ≤ r) :
    6 * (2 * (r : ℝ) + 1) ^ 2 * 6 ^ r *
        (⌊(r : ℝ) ^ 2 / (2 * (6 * Real.exp 1 * Real.sqrt (1 / c)) * Real.sqrt (Real.log (r + 2)))⌋₊.choose r : ℕ) *
        (Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r) ^ r ≤ 54 * (r : ℝ) ^ 2 * (1 / 2) ^ r := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog : 0 < Real.log ((r : ℝ) + 2) := Real.log_pos (by linarith)
  set s := Real.sqrt (1 / c) with hs
  set l := Real.sqrt (Real.log ((r : ℝ) + 2)) with hl
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hl0 : 0 < l := Real.sqrt_pos.2 hlog
  set m := ⌊(r : ℝ) ^ 2 / (2 * (6 * Real.exp 1 * s) * l)⌋₊ with hm
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hmle : (m : ℝ) ≤ (r : ℝ) ^ 2 / (2 * (6 * Real.exp 1 * s) * l) := Nat.floor_le (by positivity)
  have hch : (m.choose r : ℝ) ≤ (m : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r m
  have hfac : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp 1 ^ r := by
    rw [Real.exp_one_pow]
    exact Real.pow_div_factorial_le_exp (r : ℝ) hr0.le r
  have hfp : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hch2 : (m.choose r : ℝ) ≤ ((m : ℝ) * Real.exp 1 / r) ^ r := by
    calc (m.choose r : ℝ) ≤ (m : ℝ) ^ r / r.factorial := hch
      _ = (m : ℝ) ^ r / (r : ℝ) ^ r * ((r : ℝ) ^ r / r.factorial) := by field_simp
      _ ≤ (m : ℝ) ^ r / (r : ℝ) ^ r * Real.exp 1 ^ r := by gcongr
      _ = ((m : ℝ) * Real.exp 1 / r) ^ r := by
          rw [div_pow, mul_pow]
          ring
  have hbase : 6 * ((m : ℝ) * Real.exp 1 / r) * (s * l / r) ≤ 1 / 2 := by
    have h1 : 6 * ((m : ℝ) * Real.exp 1 / r) * (s * l / r) = (m : ℝ) * ((6 * Real.exp 1 * s) * l) / (r : ℝ) ^ 2 := by
      field_simp
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (6 * Real.exp 1 * s) * l)).1 hmle
    linarith
  have hpoly : 6 * (2 * (r : ℝ) + 1) ^ 2 ≤ 54 * (r : ℝ) ^ 2 := by
    have h3 : 2 * (r : ℝ) + 1 ≤ 3 * r := by linarith
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    linarith [show (3 * (r : ℝ)) ^ 2 = 9 * (r : ℝ) ^ 2 by ring]
  calc 6 * (2 * (r : ℝ) + 1) ^ 2 * 6 ^ r * (m.choose r : ℝ) * (s * l / r) ^ r
      ≤ 6 * (2 * (r : ℝ) + 1) ^ 2 * 6 ^ r * ((m : ℝ) * Real.exp 1 / r) ^ r * (s * l / r) ^ r := by gcongr
    _ = 6 * (2 * (r : ℝ) + 1) ^ 2 * (6 * ((m : ℝ) * Real.exp 1 / r) * (s * l / r)) ^ r := by
        rw [mul_pow, mul_pow]
        ring
    _ ≤ 54 * (r : ℝ) ^ 2 * (1 / 2) ^ r :=
        mul_le_mul hpoly (pow_le_pow_left₀ (by positivity) hbase r) (by positivity) (by positivity)

/-- Lines 1214-1216: with `m = ⌊r^2/(2 C_5 √(log(r + 2)))⌋`, the event `T_{2r} > m` (here `m + 1 ≤ T`) gives
`r^2 < 2 C_5 √(log(r + 2)) T`. -/
theorem sq_lt_of_floor_lt {C₅ : ℝ} (hC₅pos : 0 < C₅) (r : ℕ) {T : ℕ}
    (h1 : ⌊(r : ℝ) ^ 2 / (2 * C₅ * Real.sqrt (Real.log (r + 2)))⌋₊ + 1 ≤ T) :
    (r : ℝ) ^ 2 < 2 * C₅ * Real.sqrt (Real.log (r + 2)) * (T : ℝ) := by
  have hlog : 0 < Real.log ((r : ℝ) + 2) :=
    Real.log_pos (by have : (0 : ℝ) ≤ r := Nat.cast_nonneg r; linarith)
  have hden : 0 < 2 * C₅ * Real.sqrt (Real.log ((r : ℝ) + 2)) := by
    have := Real.sqrt_pos.2 hlog
    positivity
  have h2 := Nat.lt_floor_add_one ((r : ℝ) ^ 2 / (2 * C₅ * Real.sqrt (Real.log (r + 2))))
  have h3 : ((⌊(r : ℝ) ^ 2 / (2 * C₅ * Real.sqrt (Real.log (r + 2)))⌋₊ : ℕ) : ℝ) + 1 ≤ (T : ℝ) := by
    exact_mod_cast h1
  have h4 : (r : ℝ) ^ 2 / (2 * C₅ * Real.sqrt (Real.log (r + 2))) < (T : ℝ) := lt_of_lt_of_le h2 h3
  rwa [div_lt_iff₀' hden] at h4

/-- Lines 1219-1221: if `r^2 < 2 C_5 √(log(r + 2)) T` with `T ≤ n`, `1 ≤ r ≤ n` and `n ≥ 2`, then
`r^2 ≤ 2 C_5 n √(log(r + 2)) ≤ 3 C_5 n √(log n)`, so `r ≤ √(3 C_5) n^{1/2} (log n)^{1/4}` (FILL: `log(r + 2) ≤ log(n^2) =
2 log n` for `n ≥ 2`, and `√2 ≤ 3/2`). -/
theorem le_sqrt_of_sq_lt {C₅ : ℝ} (hC₅pos : 0 < C₅) {r n : ℕ} {T : ℝ} (hn2 : 2 ≤ n) (hrn : r ≤ n) (hr1 : 1 ≤ r)
    (hT0 : 0 ≤ T) (hTnR : T ≤ n) (hsq : (r : ℝ) ^ 2 < 2 * C₅ * Real.sqrt (Real.log (r + 2)) * T) :
    (r : ℝ) ≤ Real.sqrt (3 * C₅) * (Real.sqrt n * Real.sqrt (Real.sqrt (Real.log n))) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hrR' : (r : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
    have : (r : ℝ) ≤ n := by exact_mod_cast hrn
    nlinarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlog : Real.log ((r : ℝ) + 2) ≤ 2 * Real.log n := by
    have h1 := Real.log_le_log (by positivity) hrR'
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hsqrtlog : Real.sqrt (Real.log ((r : ℝ) + 2)) ≤ (3 / 2) * Real.sqrt (Real.log n) := by
    calc Real.sqrt (Real.log ((r : ℝ) + 2)) ≤ Real.sqrt (2 * Real.log n) := Real.sqrt_le_sqrt hlog
      _ = Real.sqrt 2 * Real.sqrt (Real.log n) := Real.sqrt_mul (by norm_num) _
      _ ≤ (3 / 2) * Real.sqrt (Real.log n) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          rw [Real.sqrt_le_left (by norm_num)]
          norm_num
  have hr2 : (r : ℝ) ^ 2 ≤ 3 * C₅ * (n * Real.sqrt (Real.log n)) := by
    have hsl := Real.sqrt_nonneg (Real.log n)
    calc (r : ℝ) ^ 2
        ≤ 2 * C₅ * Real.sqrt (Real.log ((r : ℝ) + 2)) * T := hsq.le
      _ ≤ 2 * C₅ * ((3 / 2) * Real.sqrt (Real.log n)) * n := by gcongr
      _ = 3 * C₅ * (n * Real.sqrt (Real.log n)) := by ring
  rw [← Real.sqrt_mul (Nat.cast_nonneg n), ← Real.sqrt_mul (by positivity)]
  exact (Real.le_sqrt' (by exact_mod_cast hr1)).2 hr2

end HighDimLawler

universe u

/-- `t.hd-lawler` (statement lines 1168-1173, proof lines 1175-1222): let `(𝒳_n)` be external DLA on `ℤ^3`. Then there
is a constant `C` such that, almost surely, `rad(𝒳_n) ≤ C n^{1/2} (log n)^{1/4}` for all sufficiently large `n`. The
conclusion is the body of `Book.Statement.t_hd_lawler`.

Proof (book order): the deterministic bound `eq:hd-product-budget` (`HighDimLawler.hd_product_budget`, lines
1176-1189, with the constant of `p.hd-capacity-diameter`, `hd_capacity_diameter`); the product `W` and the sum over
paths and times (`HighDimLawler.measure_inter_maxNormTime_le`, lines 1191-1213, used here on the whole space); for
`m = ⌊r^2/(2 C_5 √(log(r + 2)))⌋` the bound is at most `54 r^2 2^{-r}` (`HighDimLawler.coef_le`, lines 1214-1215); by
the Borel–Cantelli lemma, almost surely `T_{2r} > m` for all sufficiently large `r` (lines 1215-1216, the algebra in
`HighDimLawler.sq_lt_of_floor_lt`). As in the proof
of `t.hd-kesten`, `r` is the integer with `T_{2r} ≤ n < T_{2r+2}` (lines 1216-1218; the lemmas of `HighDimKesten`); then
`rad(𝒳_n) ≤ 3√3 r` (line 1218), and since `r ≤ T_{2r} ≤ n`, `r^2 ≤ 2 C_5 n √(log(r + 2)) ≤ 3 C_5 n √(log n)` (lines
1219-1221, `HighDimLawler.le_sqrt_of_sq_lt`, which carries the FILL of this step), so `C = 3√3 √(3 C_5)`. -/
theorem hd_lawler : ∃ C : ℝ,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin 3 → ℤ)) (Z : ℕ → Ω → Fin 3 → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf 3) μ X Z →
        ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (1 / 2 : ℝ) * (Real.log n) ^ (1 / 4 : ℝ) := by
  obtain ⟨c, hc, hK⟩ := hd_capacity_diameter hd_harmonic hd_green_bounds 3 le_rfl
  have hcap : ∀ K : Finset (Fin 3 → ℤ), IsZdConnected (K : Set (Fin 3 → ℤ)) → 2 ≤ K.card →
      c * zdDiam K / Real.log (zdDiam K + 2) ≤ zdCap 3 K := fun K h1 h2 => (hK K h1 h2).1 rfl
  set C₅ : ℝ := 6 * Real.exp 1 * Real.sqrt (1 / c) with hC₅
  have hC₅pos : 0 < C₅ := by
    have := Real.sqrt_pos.2 (show (0 : ℝ) < 1 / c by positivity)
    positivity
  refine ⟨3 * Real.sqrt 3 * Real.sqrt (3 * C₅), fun Ω _ μ X Z h => ?_⟩
  haveI := h.isProbabilityMeasure
  have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
  -- line 1214: the choice of `m`
  set m : ℕ → ℕ := fun r => ⌊(r : ℝ) ^ 2 / (2 * C₅ * Real.sqrt (Real.log (r + 2)))⌋₊ with hm
  set s : ℕ → Set Ω := fun r => {ω | (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤
    (maxNormTime (fun n => X n ω) r).toNat + m r} with hs
  -- lines 1207-1215: `P{T_{2r} - T_r ≤ m} ≤ C r^2 2^{-r}`
  have hbound : ∀ r, μ (s r) ≤ ENNReal.ofReal (108 * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (r + 1))) := by
    intro r
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · refine prob_le_one.trans ?_
      rw [ENNReal.one_le_ofReal]
      norm_num
    · have h1 := HighDimLawler.measure_inter_maxNormTime_le hc hcap h hr (m r) (G := Set.univ) MeasurableSet.univ
      rw [Set.univ_inter, measure_univ, mul_one] at h1
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      refine (HighDimLawler.coef_le hc hr).trans ?_
      have h2 : (54 : ℝ) * (r : ℝ) ^ 2 * (1 / 2) ^ r = 108 * ((r : ℝ) ^ 2 * (1 / 2) ^ (r + 1)) := by
        rw [pow_succ]
        ring
      rw [h2]
      push_cast
      gcongr
      linarith
  have hsum : Summable fun r : ℕ => 108 * (((r + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (r + 1)) :=
    ((summable_nat_add_iff 1).2 (summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ))
      (by rw [Real.norm_eq_abs, abs_of_pos] <;> norm_num))).mul_left 108
  have htsum : ∑' r, μ (s r) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  -- lines 1215-1216: the Borel–Cantelli lemma
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  obtain ⟨R, hR⟩ := eventually_atTop.1 hω
  have hT : ∀ r : ℕ, R ≤ r → (r : ℝ) ^ 2 <
      2 * C₅ * Real.sqrt (Real.log (r + 2)) * ((maxNormTime (fun n => X n ω) (2 * r)).toNat : ℝ) := by
    intro r hrR
    have h0 : ¬ ((maxNormTime (fun n => X n ω) (2 * r)).toNat ≤ (maxNormTime (fun n => X n ω) r).toNat + m r) :=
      hR r hrR
    have h1 : m r + 1 ≤ (maxNormTime (fun n => X n ω) (2 * r)).toNat := by omega
    exact HighDimLawler.sq_lt_of_floor_lt hC₅pos r h1
  -- lines 1216-1218: `n` large, and the integer `r` with `T_{2r} ≤ n < T_{2r+2}`
  rw [eventually_atTop]
  refine ⟨max 2 (maxNormTime (fun n => X n ω) (2 * (R + 1))).toNat, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hnT : (maxNormTime (fun n => X n ω) (2 * (R + 1))).toNat ≤ n := (le_max_right _ _).trans hn
  have hex : ∃ k : ℕ, n < (maxNormTime (fun n => X n ω) (2 * k)).toNat :=
    ⟨n + 1, lt_of_lt_of_le (by omega) (HighDimKesten.le_maxNormTime_toNat hg ω (2 * (n + 1)))⟩
  classical
  obtain ⟨k, hk, hmin⟩ : ∃ k : ℕ, n < (maxNormTime (fun n => X n ω) (2 * k)).toNat ∧
      ∀ j < k, (maxNormTime (fun n => X n ω) (2 * j)).toNat ≤ n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj => not_lt.1 (Nat.find_min hex hj)⟩
  have hkR : R + 1 < k := by
    by_contra hle
    have h1 : (maxNormTime (fun n => X n ω) (2 * k)).toNat ≤
        (maxNormTime (fun n => X n ω) (2 * (R + 1))).toNat :=
      ENat.toNat_le_toNat (HighDimKesten.maxNormTime_mono hg ω (by omega)) (maxNormTime_ne_top hg ω _)
    omega
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hTn : (maxNormTime (fun n => X n ω) (2 * r)).toNat ≤ n := hmin r (Nat.lt_succ_self r)
  have hr1 : 1 ≤ r := by omega
  -- line 1218: `rad(𝒳_n) ≤ 3√3 r`
  have hrad : zdRad (X n ω) ≤ Real.sqrt 3 * (3 * r) := by
    obtain ⟨u, hu, hurad⟩ := exists_zdNorm_eq_zdRad (A := X n ω) ⟨0, hg.zero_mem n ω⟩
    have h1 := HighDimKesten.supNormZ_lt_of_lt_maxNormTime hg ω hk hu
    have h2 : (Digraph.supNormZ u : ℝ) ≤ 3 * r := by exact_mod_cast (show Digraph.supNormZ u ≤ 3 * r by omega)
    have h3 := HighDimKesten.zdNorm_le_sqrt_mul_supNormZ u
    rw [Nat.cast_ofNat] at h3
    rw [← hurad]
    exact h3.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
  -- lines 1219-1221: `r ≤ T_{2r} ≤ n`, so `r^2 ≤ C n √(log n)`
  have hrn : 2 * r ≤ n := (HighDimKesten.le_maxNormTime_toNat hg ω (2 * r)).trans hTn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hTnR : ((maxNormTime (fun n => X n ω) (2 * r)).toNat : ℝ) ≤ n := by exact_mod_cast hTn
  have hr := HighDimLawler.le_sqrt_of_sq_lt hC₅pos hn2 (by omega) hr1 (Nat.cast_nonneg _) hTnR (hT r (by omega))
  have hpow1 : (n : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt n := (Real.sqrt_eq_rpow n).symm
  have hpow2 : (Real.log n) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (Real.log n)) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hlogn.le]
    norm_num
  rw [hpow1, hpow2]
  calc zdRad (X n ω) ≤ Real.sqrt 3 * (3 * r) := hrad
    _ ≤ Real.sqrt 3 * (3 * (Real.sqrt (3 * C₅) * (Real.sqrt n * Real.sqrt (Real.sqrt (Real.log n))))) := by gcongr
    _ = 3 * Real.sqrt 3 * Real.sqrt (3 * C₅) * Real.sqrt n * Real.sqrt (Real.sqrt (Real.log n)) := by ring

end LaplacianGrowth.ExternalDLA
