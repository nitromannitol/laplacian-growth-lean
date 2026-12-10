import LaplacianGrowth.Growth.ExternalDLA.HighDimBudget
import LaplacianGrowth.Growth.ExternalDLA.HighDimCapacity
import LaplacianGrowth.Growth.ExternalDLA.HighDimKesten
import LaplacianGrowth.Growth.ExternalDLA.Existence
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Process.Stopping

/-!
# The telescoping identity eq:hd-telescoping, the bound eq:hd-product-budget and the product W (lines 1152-1202)

The first sections of `HighDimLawler`, moved unchanged; `LaplacianGrowth.Growth.ExternalDLA.HighDimLawler` imports this module.
-/

open MeasureTheory Filter Topology

open scoped ENNReal

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth

variable {d : ℕ}

/-- The attachment probabilities `p_j := H_{𝒳_{j-1}}(Z_j)`, `j ≥ 1` (line 1152), of a sequence of clusters `X` and of
added sites `Z`: `H_A(z) = ℋ_{∂A}(z)` (line 787) is `zdHarmonicMeasureInf d ((zd d).outerBoundary A) z`. The value at
`j = 0`, where the book leaves `p_j` undefined, is not used. -/
noncomputable def attachmentProb (X : ℕ → Finset (Fin d → ℤ)) (Z : ℕ → Fin d → ℤ) (j : ℕ) : ℝ :=
  zdHarmonicMeasureInf d ((zd d).outerBoundary (X (j - 1) : Set (Fin d → ℤ))) (Z j)

namespace HighDimLawler

/-! ### `eq:hd-telescoping` (lines 1152-1163) -/

/-- FILL (used at line 1155, stated without proof): for `z ∈ B ⊂ K`, `esc_K(z) ≤ esc_B(z)`, because a walk from `z`
that never returns to `K` never returns to `B`. -/
theorem zdEsc_anti {B K : Set (Fin d → ℤ)} (hBK : B ⊆ K) {z : Fin d → ℤ} (hz : z ∈ B) :
    zdEsc d K z ≤ zdEsc d B z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [zdEsc_of_mem hz, zdEsc_of_mem (hBK hz)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [Digraph.returnTime_eq_top_iff] at hω ⊢
  exact fun n hn hmem => hω n hn (hBK hmem)

section Harmonic

/-- `eq:hd-dla-law` read at every site (lines 791-798): for a finite nonempty `A` and every site `v`,
`H_A(v) = ℋ_{∂A}(v) = esc_Ā(v)/cap(Ā)`, `Ā = A ∪ ∂A`. For `v ∈ ∂A` this is `eq:hd-dla-law`
(`HighDimAncestral.hd_dla_law`). FILL: for `v ∉ ∂A` both sides vanish, `ℋ_{∂A}` because it is carried by `∂A`, and
`esc_Ā` because it vanishes off `Ā` and on `A` (lines 797-798). -/
theorem zdHarmonicMeasureInf_outerBoundary_eq (hd : 3 ≤ d) {A : Finset (Fin d → ℤ)} (hA : A.Nonempty)
    (v : Fin d → ℤ) :
    zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) v =
      zdEsc d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) v /
        zdCap d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) := by
  by_cases hv : v ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))
  · exact (HighDimAncestral.hd_dla_law hd_harmonic hd hA hv).1.trans (HighDimAncestral.hd_dla_law hd_harmonic hd hA hv).2
  · rw [zdHarmonicMeasureInf_of_notMem (by omega) hv]
    by_cases hvA : v ∈ (A : Set (Fin d → ℤ))
    · rw [HighDimAncestral.zdEsc_closure_of_mem (by omega) hvA, zero_div]
    · rw [zdEsc_of_notMem (fun h' => h'.elim hvA hv), zero_div]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- Lines 1152-1156: since `𝒳_j ⊂ 𝒳̄_{j-1}`, by `l.hd-budget` `cap(𝒳_j) ≤ cap(𝒳̄_{j-1})`, and
`esc_{𝒳̄_{j-1}}(Z_j) ≤ esc_{𝒳_j}(Z_j)`, so by `eq:hd-dla-law`, `p_j ≤ ℋ_{𝒳_j}(Z_j)`; also `p_j ≥ 0`. Here `j = n + 1`. -/
theorem attachmentProb_le (hd : 3 ≤ d) (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) :
    0 ≤ attachmentProb (fun k => X k ω) (fun k => Z k ω) (n + 1) ∧
      attachmentProb (fun k => X k ω) (fun k => Z k ω) (n + 1) ≤
        zdHarmonicMeasureInf d (X (n + 1) ω : Set (Fin d → ℤ)) (Z (n + 1) ω) := by
  have hd1 : 1 ≤ d := by omega
  have hA : (X n ω).Nonempty := ⟨0, h.zero_mem n ω⟩
  have hne : (X (n + 1) ω).Nonempty := ⟨0, h.zero_mem (n + 1) ω⟩
  set K : Set (Fin d → ℤ) := (X n ω : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (X n ω : Set (Fin d → ℤ)) with hK
  have hKfin : K.Finite := (X n ω).finite_toSet.union (BallExit.outerBoundary_finite _ (X n ω).finite_toSet)
  -- `𝒳_{n+1} ⊂ 𝒳̄_n`
  have hsub : X (n + 1) ω ⊆ hKfin.toFinset := by
    intro x hx
    rw [h.X_succ, Finset.mem_insert] at hx
    rw [Set.Finite.mem_toFinset]
    rcases hx with rfl | hx
    · exact Or.inr (h.Z_mem_outerBoundary n ω)
    · exact Or.inl (Finset.mem_coe.2 hx)
  -- `cap(𝒳_{n+1}) ≤ cap(𝒳̄_n)` by `l.hd-budget`
  have hcap := (hd_budget d hd (X (n + 1) ω) hKfin.toFinset hne hsub).1.2
  rw [hKfin.coe_toFinset] at hcap
  have hcappos : 0 < zdCap d (X (n + 1) ω : Set (Fin d → ℤ)) :=
    HighDimBudget.zdCap_pos hd (hd_harmonic d hd _ hne).1.2
  have hZmem : Z (n + 1) ω ∈ X (n + 1) ω := HighDimAncestral.Z_succ_mem_X h n ω
  -- `esc_{𝒳̄_n}(Z_{n+1}) ≤ esc_{𝒳_{n+1}}(Z_{n+1})`
  have hesc : zdEsc d K (Z (n + 1) ω) ≤ zdEsc d (X (n + 1) ω : Set (Fin d → ℤ)) (Z (n + 1) ω) :=
    zdEsc_anti (fun x hx => hKfin.mem_toFinset.1 (hsub (Finset.mem_coe.1 hx))) (Finset.mem_coe.2 hZmem)
  -- `eq:hd-dla-law` and `p.hd-harmonic`(b)
  have hp : attachmentProb (fun k => X k ω) (fun k => Z k ω) (n + 1) = zdEsc d K (Z (n + 1) ω) / zdCap d K :=
    zdHarmonicMeasureInf_outerBoundary_eq hd hA _
  rw [hp, HighDimBudget.zdHarmonicMeasureInf_eq hd1 ((hd_harmonic d hd _ hne).2 _ hZmem)]
  exact ⟨div_nonneg (zdEsc_nonneg _ _) (zdCap_nonneg _),
    div_le_div₀ (zdEsc_nonneg _ _) hesc hcappos (by linarith)⟩

/-- Lines 1157-1158: `l.hd-budget` with `A = 𝒳_{j-1}` and `E = 𝒳_j` gives
`p_j^2 ≤ ℋ_{𝒳_j}(Z_j)^2 ≤ 1/cap(𝒳_{j-1}) - 1/cap(𝒳_j)`. Here `j = n + 1`. -/
theorem attachmentProb_sq_le (hd : 3 ≤ d) (h : IsGrowthProcess μ X Z) (n : ℕ) (ω : Ω) :
    attachmentProb (fun k => X k ω) (fun k => Z k ω) (n + 1) ^ 2 ≤
      1 / zdCap d (X n ω : Set (Fin d → ℤ)) - 1 / zdCap d (X (n + 1) ω : Set (Fin d → ℤ)) := by
  obtain ⟨h0, hle⟩ := attachmentProb_le hd h n ω
  have hA : (X n ω).Nonempty := ⟨0, h.zero_mem n ω⟩
  have hb := (hd_budget d hd (X n ω) (X (n + 1) ω) hA
    (by rw [h.X_succ]; exact Finset.subset_insert _ _)).2 (Z (n + 1) ω)
    (fun hmem => (h.Z_mem_outerBoundary n ω).1 (Finset.mem_coe.2 hmem)) (h.X_succ n ω)
  exact (pow_le_pow_left₀ h0 hle 2).trans hb

/-- Lines 1157-1163, the sum over `k < j ≤ N`: `∑_{k < j ≤ N} p_j^2 ≤ 1/cap(𝒳_k) - 1/cap(𝒳_N)`. -/
theorem sum_Ioc_attachmentProb_sq_le (hd : 3 ≤ d) (h : IsGrowthProcess μ X Z) (ω : Ω) {k N : ℕ} (hkN : k ≤ N) :
    ∑ j ∈ Finset.Ioc k N, attachmentProb (fun k => X k ω) (fun k => Z k ω) j ^ 2 ≤
      1 / zdCap d (X k ω : Set (Fin d → ℤ)) - 1 / zdCap d (X N ω : Set (Fin d → ℤ)) := by
  induction N, hkN using Nat.le_induction with
  | base => simp
  | succ N hkN ih =>
    rw [Finset.sum_Ioc_succ_top hkN]
    have := attachmentProb_sq_le hd h N ω
    linarith

end Harmonic

end HighDimLawler

open HighDimLawler

section Telescoping

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- `eq:hd-telescoping` (lines 1152-1163): `∑_{j > k} p_j^2 ≤ 1/cap(𝒳_k)` for every `k ≥ 0`, where
`p_j = H_{𝒳_{j-1}}(Z_j)` (`attachmentProb`), for every outcome `ω`. The sum over `j > k` is given in two forms: every
finite set `S` of times `j > k` has `∑_{j ∈ S} p_j^2 ≤ 1/cap(𝒳_k)` (the form used at lines 1181-1187), and the series
`∑_{j ≥ k+1} p_j^2` converges with sum at most `1/cap(𝒳_k)`. Only the growth rules of the clusters enter (external
DLA is such a process).

Proof (book order): `p_j ≤ ℋ_{𝒳_j}(Z_j)` (`attachmentProb_le`, lines 1152-1156), then `l.hd-budget` with `A = 𝒳_{j-1}`,
`E = 𝒳_j` (`attachmentProb_sq_le`, lines 1157-1158), summed over `k < j ≤ N` (`sum_Ioc_attachmentProb_sq_le`); the sum
telescopes and `1/cap(𝒳_N) ≥ 0`. -/
theorem hd_telescoping (hd : 3 ≤ d) (h : IsGrowthProcess μ X Z) (ω : Ω) (k : ℕ) :
    (∀ S : Finset ℕ, (∀ j ∈ S, k < j) →
        ∑ j ∈ S, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2 ≤
          1 / zdCap d (X k ω : Set (Fin d → ℤ))) ∧
      Summable (fun j : ℕ => attachmentProb (fun n => X n ω) (fun n => Z n ω) (k + 1 + j) ^ 2) ∧
      ∑' j : ℕ, attachmentProb (fun n => X n ω) (fun n => Z n ω) (k + 1 + j) ^ 2 ≤
        1 / zdCap d (X k ω : Set (Fin d → ℤ)) := by
  have hfin : ∀ S : Finset ℕ, (∀ j ∈ S, k < j) →
      ∑ j ∈ S, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2 ≤
        1 / zdCap d (X k ω : Set (Fin d → ℤ)) := by
    intro S hS
    set N := max k (S.sup id) with hN
    have hsub : S ⊆ Finset.Ioc k N := fun j hj =>
      Finset.mem_Ioc.2 ⟨hS j hj, (Finset.le_sup (f := id) hj).trans (le_max_right _ _)⟩
    have h1 := sum_Ioc_attachmentProb_sq_le hd h ω (le_max_left k (S.sup id))
    have h2 : 0 ≤ 1 / zdCap d (X N ω : Set (Fin d → ℤ)) := one_div_nonneg.2 (zdCap_nonneg _)
    calc ∑ j ∈ S, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2
        ≤ ∑ j ∈ Finset.Ioc k N, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ 1 / zdCap d (X k ω : Set (Fin d → ℤ)) := by linarith
  have hrange : ∀ n : ℕ, ∑ j ∈ Finset.range n,
      attachmentProb (fun n => X n ω) (fun n => Z n ω) (k + 1 + j) ^ 2 ≤
        1 / zdCap d (X k ω : Set (Fin d → ℤ)) := by
    intro n
    have h1 := hfin ((Finset.range n).image fun j => k + 1 + j) (by
      intro j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      omega)
    rwa [Finset.sum_image fun a _ b _ hab => by omega] at h1
  exact ⟨hfin, summable_of_sum_range_le (fun _ => sq_nonneg _) hrange,
    Real.tsum_le_of_sum_range_le (fun _ => sq_nonneg _) hrange⟩

end Telescoping

namespace HighDimLawler

/-! ### The deterministic bound `eq:hd-product-budget` (lines 1176-1189) -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → Finset (Fin d → ℤ)}
  {Z : ℕ → Ω → Fin d → ℤ}

/-- Lines 1178-1180: the set `𝒳_{T_r}` contains `0` and a site of maximum norm `r`, so its diameter is at least
`r`; for `r ≥ 1` it has at least two sites. -/
theorem le_zdDiam_maxNormTime (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ≤ zdDiam (X (maxNormTime (fun n => X n ω) r).toNat ω) ∧
      2 ≤ (X (maxNormTime (fun n => X n ω) r).toNat ω).card := by
  obtain ⟨⟨x, hx, hxr⟩, -⟩ := exists_supNormZ_eq_maxNormTime (maxNormTime_ne_top h ω r)
  refine ⟨?_, ?_⟩
  · have h1 := zdNorm_sub_le_zdDiam hx (h.zero_mem _ ω)
    rw [sub_zero] at h1
    have h2 := HighDimKesten.supNormZ_le_zdNorm x
    rw [hxr] at h2
    exact h2.trans h1
  · have h1 := HighDimAncestral.supNormZ_le_of_mem h hx
    rw [h.card]
    omega

section Budget

variable {c : ℝ} (hc : 0 < c)
  (hcap : ∀ K : Finset (Fin 3 → ℤ), IsZdConnected (K : Set (Fin 3 → ℤ)) → 2 ≤ K.card →
    c * zdDiam K / Real.log (zdDiam K + 2) ≤ zdCap 3 K)
  {X : ℕ → Ω → Finset (Fin 3 → ℤ)} {Z : ℕ → Ω → Fin 3 → ℤ}

include hc hcap

/-- Lines 1180-1181: by `p.hd-capacity-diameter` (the hypothesis `hcap`, its case `d = 3` with the constant `c`) and
`eq:hd-telescoping`, `∑_{j > T_r} p_j^2 ≤ C log(r + 2)/r` with `C = 1/c`: the diameter of `𝒳_{T_r}` is at least `r`
(`le_zdDiam_maxNormTime`) and `t ↦ t/log(t + 2)` increases (`HighDimCapacity.div_log_add_two_mono`, book lines
845-846), so `cap(𝒳_{T_r}) ≥ c r/log(r + 2)`. The sum over `j > T_r` is over any finite set of such times. -/
theorem sum_attachmentProb_sq_le_log (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) (S : Finset ℕ)
    (hS : ∀ j ∈ S, (maxNormTime (fun n => X n ω) r).toNat < j) :
    ∑ j ∈ S, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2 ≤ Real.log (r + 2) / (c * r) := by
  obtain ⟨hdiam, hcard⟩ := le_zdDiam_maxNormTime h ω hr
  have h1 := (hd_telescoping le_rfl h ω (maxNormTime (fun n => X n ω) r).toNat).1 S hS
  have h2 := hcap _ (h.isZdConnected (maxNormTime (fun n => X n ω) r).toNat ω) hcard
  set D := zdDiam (X (maxNormTime (fun n => X n ω) r).toNat ω) with hD
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 < Real.log (r + 2) := Real.log_pos (by linarith)
  have h3 := HighDimCapacity.div_log_add_two_mono hr0.le hdiam
  have h4 : c * r / Real.log (r + 2) ≤
      zdCap 3 (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin 3 → ℤ)) := by
    calc c * r / Real.log (r + 2) = c * (r / Real.log (r + 2)) := by ring
      _ ≤ c * (D / Real.log (D + 2)) := mul_le_mul_of_nonneg_left h3 hc.le
      _ = c * D / Real.log (D + 2) := by ring
      _ ≤ _ := h2
  have h5 : 0 < c * r / Real.log (r + 2) := by positivity
  calc ∑ j ∈ S, attachmentProb (fun n => X n ω) (fun n => Z n ω) j ^ 2
      ≤ 1 / zdCap 3 (X (maxNormTime (fun n => X n ω) r).toNat ω : Set (Fin 3 → ℤ)) := h1
    _ ≤ 1 / (c * r / Real.log (r + 2)) := one_div_le_one_div_of_le h5 h4
    _ = Real.log (r + 2) / (c * r) := by rw [one_div_div]

/-- `eq:hd-product-budget` (lines 1182-1189): by the inequality between the arithmetic and geometric means, all times
`T_r < t_1 < ⋯ < t_r` satisfy `∏_{i=1}^r p_{t_i} ≤ ((1/r) ∑_{i=1}^r p_{t_i}^2)^{r/2} ≤ (C_4 √(log(r + 2))/r)^r`, with
`C_4 = √(1/c)`. The middle term is used squared (`(∏ p_{t_i})^2 ≤ ((1/r) ∑ p_{t_i}^2)^r`), which is the same
inequality without the real exponent `r/2`. -/
theorem hd_product_budget (h : IsGrowthProcess μ X Z) (ω : Ω) {r : ℕ} (hr : 1 ≤ r) (t : Fin r → ℕ)
    (ht : StrictMono t) (hT : ∀ i, (maxNormTime (fun n => X n ω) r).toNat < t i) :
    ∏ i, attachmentProb (fun n => X n ω) (fun n => Z n ω) (t i) ≤
      (Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r) ^ r := by
  set p := attachmentProb (fun n => X n ω) (fun n => Z n ω) with hp
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hlog : 0 < Real.log (r + 2) := Real.log_pos (by linarith)
  have hp0 : ∀ i, 0 ≤ p (t i) := by
    intro i
    obtain ⟨n, hn⟩ : ∃ n, t i = n + 1 := ⟨t i - 1, by have := hT i; omega⟩
    rw [hn]
    exact (attachmentProb_le le_rfl h n ω).1
  -- the sum of the squares (lines 1180-1181)
  have hsum : ∑ i, p (t i) ^ 2 ≤ Real.log (r + 2) / (c * r) := by
    have h1 := sum_attachmentProb_sq_le_log hc hcap h ω hr (Finset.univ.image t) (by
      intro j hj
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hj
      exact hT i)
    rwa [Finset.sum_image fun a _ b _ hab => ht.injective hab] at h1
  -- the inequality between the arithmetic and geometric means
  have hamgm : ∏ i, (p (t i) ^ 2) ^ (1 / (r : ℝ)) ≤ ∑ i, 1 / (r : ℝ) * p (t i) ^ 2 :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (r : ℝ)) (fun i => p (t i) ^ 2)
      (fun _ _ => by positivity)
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
      (fun _ _ => sq_nonneg _)
  have hpow : (∏ i, (p (t i) ^ 2) ^ (1 / (r : ℝ))) ^ r = (∏ i, p (t i)) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sq_nonneg _), one_div, inv_mul_cancel₀ hr0.ne', Real.rpow_one]
  set B := Real.sqrt (1 / c) * Real.sqrt (Real.log (r + 2)) / r with hB
  have hB0 : 0 ≤ B := by positivity
  have hBsq : B ^ 2 = 1 / (r : ℝ) * (Real.log (r + 2) / (c * r)) := by
    rw [hB, div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hlog.le]
    field_simp
  have hA : ∑ i, 1 / (r : ℝ) * p (t i) ^ 2 ≤ B ^ 2 := by
    rw [← Finset.mul_sum, hBsq]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hsq : (∏ i, p (t i)) ^ 2 ≤ (B ^ r) ^ 2 := by
    have hBr : (B ^ r) ^ 2 = (B ^ 2) ^ r := by ring
    rw [← hpow, hBr]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (sq_nonneg _) _) (hamgm.trans hA) r
  exact (pow_le_pow_iff_left₀ (Finset.prod_nonneg fun i _ => hp0 i) (pow_nonneg hB0 r) two_ne_zero).1 hsq

end Budget

/-! ### The product `W` (lines 1195-1202) -/

section Weight

/-- The factor `𝟙_{E}/q` of `W` (lines 1196-1201) for a deterministic time `n ≥ 1` and a site `w`: `E` is the event
`Z_n = w` and `q = H_{𝒳_{n-1}}(w)`, which is the conditional probability `P(E ∣ 𝓕_{n-1})` of external DLA (line 1197;
`measure_inter_site`). The values are in `[0, ∞]`; `0/0 = 0` as in line 1198, and on the null event `E ∩ {q = 0}` the
value is `∞`. -/
noncomputable def attachWeight (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ) (n : ℕ)
    (w : Fin d → ℤ) (ω : Ω) : ℝ≥0∞ :=
  (Z n ⁻¹' {w}).indicator
    (fun ω => (ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (X (n - 1) ω : Set (Fin d → ℤ))) w))⁻¹) ω

/-- FILL (the event `E_i` of line 1196 is in `𝓕_{n+1}`): `Z_{n+1} = w` if and only if `w ∈ 𝒳_{n+1}` and `w ∉ 𝒳_n`. -/
theorem measurableSet_Z_preimage (h : IsGrowthProcess μ X Z) (n : ℕ) (w : Fin d → ℤ) :
    MeasurableSet[growthSigma X (n + 1)] (Z (n + 1) ⁻¹' {w}) := by
  have hset : Z (n + 1) ⁻¹' {w} = X (n + 1) ⁻¹' {A | w ∈ A} ∩ (X n ⁻¹' {A | w ∈ A})ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_compl_iff]
    constructor
    · intro hZ
      refine ⟨?_, ?_⟩
      · rw [h.X_succ, hZ]
        exact Finset.mem_insert_self _ _
      · rw [← hZ]
        exact fun hmem => (h.Z_mem_outerBoundary n ω).1 (Finset.mem_coe.2 hmem)
    · rintro ⟨h1, h2⟩
      rw [h.X_succ, Finset.mem_insert] at h1
      rcases h1 with h1 | h1
      · exact h1.symm
      · exact absurd h1 h2
  rw [hset]
  exact (measurable_growthSigma X le_rfl (Set.to_countable _).measurableSet).inter
    (measurable_growthSigma X (Nat.le_succ n) (Set.to_countable _).measurableSet).compl

/-- FILL: the factor `𝟙_{E}/q` at time `n + 1` is `𝓕_{n+1}`-measurable. -/
theorem measurable_attachWeight (h : IsGrowthProcess μ X Z) (n : ℕ) (w : Fin d → ℤ) :
    Measurable[growthSigma X (n + 1)] (attachWeight X Z (n + 1) w) := by
  have hq : Measurable[growthSigma X (n + 1)] fun ω =>
      (ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) w))⁻¹ :=
    (Measurable.of_discrete (f := fun A : Finset (Fin d → ℤ) =>
      (ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) w))⁻¹)).comp
      (measurable_growthSigma X (Nat.le_succ n))
  exact hq.indicator (measurableSet_Z_preimage h n w)

/-- Line 1197, `q = P(E ∣ 𝓕_n)` for `E = {Z_{n+1} = w}`, integrated over an event `F ∈ 𝓕_n`:
`P(F ∩ {Z_{n+1} = w}) = ∫_F H_{𝒳_n}(w) dP`. This is the conditional law of external DLA (lines 139-142, the library form
`IsExternalDLA.measureReal_inter_site`) on each event `F ∩ {𝒳_n = A}`; for `w ∉ ∂A` both sides vanish. -/
theorem measure_inter_site (hd : 1 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) (n : ℕ) (w : Fin d → ℤ)
    {F : Set Ω} (hF : MeasurableSet[growthSigma X n] F) :
    μ (F ∩ Z (n + 1) ⁻¹' {w}) = ∫⁻ ω in F,
      ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) w) ∂μ := by
  haveI := h.isProbabilityMeasure
  have hm := growthSigma_le h.measurable_X n
  set q : Finset (Fin d → ℤ) → ℝ :=
    fun A => zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) w with hq
  have hFA : ∀ A : Finset (Fin d → ℤ), MeasurableSet[growthSigma X n] (F ∩ X n ⁻¹' {A}) := fun A =>
    hF.inter (measurable_growthSigma X le_rfl (measurableSet_singleton A))
  have hdisj : Pairwise (Function.onFun Disjoint fun A : Finset (Fin d → ℤ) => F ∩ X n ⁻¹' {A}) := by
    intro A B hAB
    exact Set.disjoint_left.2 fun ω hA hB => hAB (hA.2.symm.trans hB.2)
  have hU : F = ⋃ A : Finset (Fin d → ℤ), F ∩ X n ⁻¹' {A} := by
    ext ω
    simp
  have hterm : ∀ A : Finset (Fin d → ℤ), μ ((F ∩ X n ⁻¹' {A}) ∩ Z (n + 1) ⁻¹' {w}) =
      ∫⁻ ω in F ∩ X n ⁻¹' {A}, ENNReal.ofReal (q (X n ω)) ∂μ := by
    intro A
    have hconst : ∫⁻ ω in F ∩ X n ⁻¹' {A}, ENNReal.ofReal (q (X n ω)) ∂μ =
        ENNReal.ofReal (q A) * μ (F ∩ X n ⁻¹' {A}) := by
      rw [setLIntegral_congr_fun (hm _ (hFA A)) (g := fun _ => ENNReal.ofReal (q A))
        (fun ω hω => by rw [show X n ω = A from hω.2]), setLIntegral_const]
    rw [hconst]
    by_cases hw : w ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))
    · have h1 := IsExternalDLA.measureReal_inter_site h n (hFA A) (fun ω hω => hω.2) hw
      rw [← ofReal_measureReal (μ := μ) (s := (F ∩ X n ⁻¹' {A}) ∩ Z (n + 1) ⁻¹' {w}), h1,
        ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal]
    · have hempty : (F ∩ X n ⁻¹' {A}) ∩ Z (n + 1) ⁻¹' {w} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨-, hA⟩, hZ⟩
        exact hw (by rw [← hA, ← hZ]; exact h.Z_mem_outerBoundary n ω)
      rw [hempty, measure_empty, show q A = 0 from zdHarmonicMeasureInf_of_notMem hd hw, ENNReal.ofReal_zero,
        zero_mul]
  calc μ (F ∩ Z (n + 1) ⁻¹' {w}) = μ (⋃ A : Finset (Fin d → ℤ), (F ∩ X n ⁻¹' {A}) ∩ Z (n + 1) ⁻¹' {w}) := by
        rw [← Set.iUnion_inter, ← hU]
    _ = ∑' A : Finset (Fin d → ℤ), μ ((F ∩ X n ⁻¹' {A}) ∩ Z (n + 1) ⁻¹' {w}) :=
        measure_iUnion (fun A B hAB => (hdisj hAB).mono Set.inter_subset_left Set.inter_subset_left)
          (fun A => (hm _ (hFA A)).inter (h.measurable_Z n (measurableSet_singleton w)))
    _ = ∑' A : Finset (Fin d → ℤ), ∫⁻ ω in F ∩ X n ⁻¹' {A}, ENNReal.ofReal (q (X n ω)) ∂μ := tsum_congr hterm
    _ = ∫⁻ ω in ⋃ A : Finset (Fin d → ℤ), F ∩ X n ⁻¹' {A}, ENNReal.ofReal (q (X n ω)) ∂μ :=
        (lintegral_iUnion (fun A => hm _ (hFA A)) hdisj _).symm
    _ = ∫⁻ ω in F, ENNReal.ofReal (q (X n ω)) ∂μ := by rw [← hU]

/-- Lines 1197-1198: `E[𝟙_{E}/q ∣ 𝓕_n] ≤ 1` for `E = {Z_{n+1} = w}` and `q = P(E ∣ 𝓕_n)`, in integrated form: for every
`𝓕_n`-measurable `k ≥ 0`, `E[k 𝟙_{E}/q] ≤ E[k]`. By `measure_inter_site`, `E[g 𝟙_E] = E[g q]` for every
`𝓕_n`-measurable `g ≥ 0`; take `g = k/q`. -/
theorem lintegral_mul_attachWeight_le (hd : 1 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) (n : ℕ)
    (w : Fin d → ℤ) {k : Ω → ℝ≥0∞} (hk : Measurable[growthSigma X n] k) :
    ∫⁻ ω, k ω * attachWeight X Z (n + 1) w ω ∂μ ≤ ∫⁻ ω, k ω ∂μ := by
  haveI := h.isProbabilityMeasure
  have hm := growthSigma_le h.measurable_X n
  have hE : MeasurableSet (Z (n + 1) ⁻¹' {w}) := h.measurable_Z n (measurableSet_singleton w)
  set ρ : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (X n ω : Set (Fin d → ℤ))) w) with hρdef
  have hρ : Measurable[growthSigma X n] ρ :=
    (Measurable.of_discrete (f := fun A : Finset (Fin d → ℤ) =>
      ENNReal.ofReal (zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) w))).comp
      (measurable_growthSigma X le_rfl)
  have hg : Measurable[growthSigma X n] fun ω => k ω * (ρ ω)⁻¹ := hk.mul hρ.inv
  have hν : (μ.restrict (Z (n + 1) ⁻¹' {w})).trim hm = (μ.trim hm).withDensity ρ := by
    refine @Measure.ext _ (growthSigma X n) _ _ fun s hs => ?_
    rw [trim_measurableSet_eq hm hs, Measure.restrict_apply (hm s hs), withDensity_apply _ hs,
      restrict_trim hm μ hs, lintegral_trim hm hρ]
    exact measure_inter_site hd h n w hs
  calc ∫⁻ ω, k ω * attachWeight X Z (n + 1) w ω ∂μ
      = ∫⁻ ω, (Z (n + 1) ⁻¹' {w}).indicator (fun ω => k ω * (ρ ω)⁻¹) ω ∂μ := by
        refine lintegral_congr fun ω => ?_
        show k ω * (Z (n + 1) ⁻¹' {w}).indicator (fun ω => (ρ ω)⁻¹) ω = _
        by_cases hω : ω ∈ Z (n + 1) ⁻¹' {w}
        · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω]
        · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, mul_zero]
    _ = ∫⁻ ω, k ω * (ρ ω)⁻¹ ∂(μ.restrict (Z (n + 1) ⁻¹' {w})) := lintegral_indicator hE _
    _ = ∫⁻ ω, k ω * (ρ ω)⁻¹ ∂((μ.restrict (Z (n + 1) ⁻¹' {w})).trim hm) := (lintegral_trim hm hg).symm
    _ = ∫⁻ ω, (ρ * fun ω => k ω * (ρ ω)⁻¹) ω ∂(μ.trim hm) := by
        rw [hν]
        exact lintegral_withDensity_eq_lintegral_mul _ hρ hg
    _ = ∫⁻ ω, (ρ * fun ω => k ω * (ρ ω)⁻¹) ω ∂μ := lintegral_trim hm (hρ.mul hg)
    _ ≤ ∫⁻ ω, k ω ∂μ := by
        refine lintegral_mono fun ω => ?_
        show ρ ω * (k ω * (ρ ω)⁻¹) ≤ k ω
        calc ρ ω * (k ω * (ρ ω)⁻¹) = k ω * (ρ ω * (ρ ω)⁻¹) := by ring
          _ ≤ k ω * 1 := mul_le_mul_right (ENNReal.mul_inv_le_one _) _
          _ = k ω := mul_one _

/-- Lines 1199-1202: `W = ∏_i 𝟙_{E_i}/q_i` satisfies `E[W ∣ 𝓕_{T_r}] ≤ 1`, by conditioning successively on the
σ-algebras of the times before the sites are added, starting from the last one. Here the times `t_1 < ⋯ < t_r` are
deterministic and larger than `k₀`, the sites are `u_1, …, u_r`, and the conclusion is integrated over an event
`G ∈ 𝓕_{k₀}`: `E[W 𝟙_G] ≤ P(G)`. (The book's times are `T_r + j_i`; on the event `T_r = k₀` they are `k₀ + j_i`, see
`measure_inter_maxNormTime_le`.) -/
theorem lintegral_prod_attachWeight_le (hd : 1 ≤ d) (h : IsExternalDLA (zdHarmonicMeasureInf d) μ X Z) {k₀ : ℕ}
    {G : Set Ω} (hG : MeasurableSet[growthSigma X k₀] G) :
    ∀ (r : ℕ) (t : Fin r → ℕ) (u : Fin r → Fin d → ℤ), StrictMono t → (∀ i, k₀ < t i) →
      ∫⁻ ω in G, ∏ i, attachWeight X Z (t i) (u i) ω ∂μ ≤ μ G
  | 0, t, u, _, _ => by simp
  | r + 1, t, u, ht, hk => by
    have hg : IsGrowthProcess μ X Z := h.toIsGrowthProcess
    have hGm : MeasurableSet G := growthSigma_le hg.measurable_X k₀ G hG
    obtain ⟨N, hN⟩ : ∃ N, t (Fin.last r) = N + 1 := ⟨t (Fin.last r) - 1, by have := hk (Fin.last r); omega⟩
    have hmeas : Measurable[growthSigma X N]
        (G.indicator fun ω => ∏ i : Fin r, attachWeight X Z (t i.castSucc) (u i.castSucc) ω) := by
      refine Measurable.indicator ?_ (growthSigma_mono X (by have := hk (Fin.last r); omega) _ hG)
      refine Finset.measurable_prod _ fun i _ => ?_
      obtain ⟨n, hn⟩ : ∃ n, t i.castSucc = n + 1 := ⟨t i.castSucc - 1, by have := hk i.castSucc; omega⟩
      have hlt : t i.castSucc < t (Fin.last r) := ht (Fin.castSucc_lt_last i)
      rw [hn]
      exact (measurable_attachWeight hg n (u i.castSucc)).mono (growthSigma_mono X (by omega)) le_rfl
    calc ∫⁻ ω in G, ∏ i, attachWeight X Z (t i) (u i) ω ∂μ
        = ∫⁻ ω, G.indicator (fun ω => ∏ i : Fin r, attachWeight X Z (t i.castSucc) (u i.castSucc) ω) ω *
            attachWeight X Z (N + 1) (u (Fin.last r)) ω ∂μ := by
          rw [← lintegral_indicator hGm]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ G
          · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Fin.prod_univ_castSucc, hN]
          · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, zero_mul]
      _ ≤ ∫⁻ ω, G.indicator (fun ω => ∏ i : Fin r, attachWeight X Z (t i.castSucc) (u i.castSucc) ω) ω ∂μ :=
          lintegral_mul_attachWeight_le hd h N _ hmeas
      _ = ∫⁻ ω in G, ∏ i : Fin r, attachWeight X Z (t i.castSucc) (u i.castSucc) ω ∂μ :=
          lintegral_indicator hGm _
      _ ≤ μ G := lintegral_prod_attachWeight_le hd h hG r (fun i => t i.castSucc) (fun i => u i.castSucc)
          (fun i j hij => ht (Fin.castSucc_lt_castSucc_iff.2 hij)) (fun i => hk _)

end Weight

end HighDimLawler
end LaplacianGrowth.ExternalDLA
