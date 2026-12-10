import Mathlib.Probability.IdentDistrib
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Uniform integrability of identically distributed variables, and Fatou's lemma with an integrable lower bound

Exercises `x.iid.ui` and `x.fatou.lowerbound` of `chapter-divisible-sandpile.tex`; the solutions are in
`chapter-solutions.tex`, lines 4988-5007 and 5009-5018 (book pin `65beea4`). Expectations of nonnegative quantities are
lower Lebesgue integrals; the expectation of a random variable `W` with values in `EReal` is `∫⁻ W⁺ - ∫⁻ W⁻`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace LaplacianGrowth

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### `x.iid.ui` -/

section IidUi

/-- The tail `|t| 1{|t| > K}` of a real number, with values in `[0, ∞]`. -/
noncomputable def exIU_tail (K t : ℝ) : ℝ≥0∞ :=
  {s : ℝ | K < |s|}.indicator (fun s => ENNReal.ofReal |s|) t

theorem exIU_measurable_tail (K : ℝ) : Measurable (exIU_tail K) :=
  (ENNReal.measurable_ofReal.comp continuous_abs.measurable).indicator
    (measurableSet_lt measurable_const continuous_abs.measurable)

omit [MeasurableSpace Ω] in
theorem exIU_tail_apply (K : ℝ) (f : Ω → ℝ) (ω : Ω) :
    {ω | K < |f ω|}.indicator (fun ω => ENNReal.ofReal |f ω|) ω = exIU_tail K (f ω) := by
  unfold exIU_tail
  by_cases h : K < |f ω|
  · rw [Set.indicator_of_mem (show ω ∈ {ω | K < |f ω|} from h),
      Set.indicator_of_mem (show f ω ∈ {s : ℝ | K < |s|} from h)]
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | K < |f ω|} from h),
      Set.indicator_of_notMem (show f ω ∉ {s : ℝ | K < |s|} from h)]

variable (P : Measure Ω) (Z : ℕ → Ω → ℝ)

/-- Solution lines 4989-4994: since `Z_n` has the law of `Z_1`, `E[|Z_n| 1{|Z_n| > K}] = E[|Z_1| 1{|Z_1| > K}]`. -/
theorem exIU_tail_eq (hid : ∀ n, IdentDistrib (Z n) (Z 0) P P) (K : ℝ) (n : ℕ) :
    ∫⁻ ω, {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P
      = ∫⁻ ω, {ω | K < |Z 0 ω|}.indicator (fun ω => ENNReal.ofReal |Z 0 ω|) ω ∂P := by
  simp only [exIU_tail_apply]
  exact ((hid n).comp (exIU_measurable_tail K)).lintegral_eq

/-- Solution lines 4995-4996: `E[|Z_1| 1{|Z_1| > K}] → 0` as `K → ∞` by dominated convergence (dominated by `|Z_1|`,
integrable, and pointwise `0` once `K ≥ |Z_1|`). -/
theorem exIU_tendsto_tail (hZ : ∀ n, Measurable (Z n)) (h1 : ∫⁻ ω, ENNReal.ofReal |Z 0 ω| ∂P < ⊤) :
    Tendsto (fun K : ℝ => ∫⁻ ω, {ω | K < |Z 0 ω|}.indicator (fun ω => ENNReal.ofReal |Z 0 ω|) ω ∂P) atTop
      (𝓝 0) := by
  simp only [exIU_tail_apply]
  have hbound : ∀ (K : ℝ) (ω : Ω), exIU_tail K (Z 0 ω) ≤ ENNReal.ofReal |Z 0 ω| := by
    intro K ω
    unfold exIU_tail
    by_cases h : K < |Z 0 ω|
    · rw [Set.indicator_of_mem (show Z 0 ω ∈ {s : ℝ | K < |s|} from h)]
    · rw [Set.indicator_of_notMem (show Z 0 ω ∉ {s : ℝ | K < |s|} from h)]
      exact zero_le
  have hpt : ∀ ω, Tendsto (fun K => exIU_tail K (Z 0 ω)) atTop (𝓝 0) := by
    intro ω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |Z 0 ω|] with K hK
    unfold exIU_tail
    rw [Set.indicator_of_notMem (show Z 0 ω ∉ {s : ℝ | K < |s|} from not_lt.2 hK)]
  have hlim := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop)
    (F := fun K ω => exIU_tail K (Z 0 ω)) (f := fun _ => 0) (fun ω => ENNReal.ofReal |Z 0 ω|)
    (Eventually.of_forall fun K => (exIU_measurable_tail K).comp (hZ 0))
    (Eventually.of_forall fun K => ae_of_all _ (hbound K)) h1.ne (ae_of_all _ hpt)
  simpa using hlim

/-- Solution lines 4995-4998: `sup_n E[|Z_n| 1{|Z_n| > K}] → 0`, i.e. `(Z_n)` is uniformly integrable. -/
theorem exIU_uniformlyIntegrable (hZ : ∀ n, Measurable (Z n)) (hid : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (h1 : ∫⁻ ω, ENNReal.ofReal |Z 0 ω| ∂P < ⊤) :
    Tendsto (fun K : ℝ => ⨆ n, ∫⁻ ω, {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P)
      atTop (𝓝 0) := by
  have h : (fun K : ℝ => ⨆ n, ∫⁻ ω, {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P)
      = fun K : ℝ => ∫⁻ ω, {ω | K < |Z 0 ω|}.indicator (fun ω => ENNReal.ofReal |Z 0 ω|) ω ∂P := by
    funext K
    simp only [exIU_tail_eq P Z hid K]
    exact iSup_const
  rw [h]
  exact exIU_tendsto_tail P Z hZ h1

omit [MeasurableSpace Ω] in
/-- FILL (pointwise form of solution lines 4998-5002): `|z| 1_A ≤ |z| 1{|z| > K} + K 1_A`. -/
theorem exIU_indicator_le (A : Set Ω) (f : Ω → ℝ) (K : ℝ) (ω : Ω) :
    A.indicator (fun ω => ENNReal.ofReal |f ω|) ω
      ≤ {ω | K < |f ω|}.indicator (fun ω => ENNReal.ofReal |f ω|) ω
        + A.indicator (fun _ => ENNReal.ofReal K) ω := by
  by_cases hA : ω ∈ A
  · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA]
    by_cases hK : K < |f ω|
    · rw [Set.indicator_of_mem (show ω ∈ {ω | K < |f ω|} from hK)]
      exact le_self_add
    · exact (ENNReal.ofReal_le_ofReal (not_lt.1 hK)).trans le_add_self
  · rw [Set.indicator_of_notMem hA]
    exact zero_le

/-- Solution lines 4998-5002: for an event `A`, `E[|Z_n| 1_A] ≤ E[|Z_1| 1{|Z_1| > K}] + K P(A)`. -/
theorem exIU_indicator_lintegral_le (hZ : ∀ n, Measurable (Z n)) (hid : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (A : Set Ω) (K : ℝ) (n : ℕ) :
    ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P
      ≤ ∫⁻ ω, {ω | K < |Z 0 ω|}.indicator (fun ω => ENNReal.ofReal |Z 0 ω|) ω ∂P + ENNReal.ofReal K * P A := by
  have hmeas : Measurable fun ω => {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω := by
    simp only [exIU_tail_apply]
    exact (exIU_measurable_tail K).comp (hZ n)
  calc ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P
      ≤ ∫⁻ ω, ({ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω
          + A.indicator (fun _ => ENNReal.ofReal K) ω) ∂P :=
        lintegral_mono fun ω => exIU_indicator_le A (Z n) K ω
    _ = ∫⁻ ω, {ω | K < |Z n ω|}.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P
          + ∫⁻ ω, A.indicator (fun _ => ENNReal.ofReal K) ω ∂P := lintegral_add_left hmeas _
    _ ≤ ∫⁻ ω, {ω | K < |Z 0 ω|}.indicator (fun ω => ENNReal.ofReal |Z 0 ω|) ω ∂P + ENNReal.ofReal K * P A := by
        rw [exIU_tail_eq P Z hid K n]
        exact add_le_add le_rfl (lintegral_indicator_const_le A _)

/-- Solution lines 5002-5006: given `ε > 0`, choose `K > 0` with `E[|Z_1| 1{|Z_1| > K}] < ε/2` and `δ = ε/(2K)`;
then `sup_n E[|Z_n| 1_A] < ε` whenever `P(A) < δ`. -/
theorem exIU_exists_delta (hZ : ∀ n, Measurable (Z n)) (hid : ∀ n, IdentDistrib (Z n) (Z 0) P P)
    (h1 : ∫⁻ ω, ENNReal.ofReal |Z 0 ω| ∂P < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A : Set Ω, MeasurableSet A → P A < ENNReal.ofReal δ →
      ⨆ n, ∫⁻ ω, A.indicator (fun ω => ENNReal.ofReal |Z n ω|) ω ∂P < ENNReal.ofReal ε := by
  have hev := (exIU_tendsto_tail P Z hZ h1).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) from ENNReal.ofReal_pos.2 (by linarith)))
  obtain ⟨K, hKε, hK⟩ := (hev.and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨ε / (2 * K), div_pos hε (by linarith), fun A _ hA => ?_⟩
  have hKA : ENNReal.ofReal K * P A < ENNReal.ofReal (ε / 2) := by
    have h2 : ENNReal.ofReal K * P A < ENNReal.ofReal K * ENNReal.ofReal (ε / (2 * K)) :=
      ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.2 hK).ne' ENNReal.ofReal_ne_top hA
    rw [← ENNReal.ofReal_mul hK.le] at h2
    have hK0 : K ≠ 0 := hK.ne'
    have h3 : K * (ε / (2 * K)) = ε / 2 := by field_simp
    rwa [h3] at h2
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ ε / 2) (by linarith : (0 : ℝ) ≤ ε / 2)]
    congr 1
    ring
  refine lt_of_le_of_lt (iSup_le fun n => exIU_indicator_lintegral_le P Z hZ hid A K n) ?_
  rw [← hsum]
  exact ENNReal.add_lt_add hKε hKA

end IidUi

/-! ### `x.fatou.lowerbound` -/

section Fatou

/-- A real number, as an element of `EReal`, has positive part `ofReal`. -/
theorem exFL_toENNReal_coe (x : ℝ) : (x : EReal).toENNReal = ENNReal.ofReal x := by
  rw [EReal.toENNReal_of_ne_top (EReal.coe_ne_top x), EReal.toReal_coe]

/-- FILL (part of "adding `E Y`", solution line 5017): adding a real constant commutes with the `liminf` of a
sequence in `[0, ∞]` seen in `EReal` (the map `x ↦ x + c` is monotone and continuous). -/
theorem exFL_liminf_add (a : ℕ → ℝ≥0∞) (c : ℝ) :
    ((liminf a atTop : ℝ≥0∞) : EReal) + c = liminf (fun n => (a n : EReal) + c) atTop := by
  have hmono : Monotone fun x : ℝ≥0∞ => (x : EReal) + c := fun x y hxy =>
    add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.2 hxy) le_rfl
  have hcont : ContinuousAt (fun x : ℝ≥0∞ => (x : EReal) + c) (liminf a atTop) :=
    (EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot c)) (Or.inr (EReal.coe_ne_top c))).comp
      (continuous_coe_ennreal_ereal.continuousAt.prodMk continuousAt_const)
  exact hmono.map_liminf_of_continuousAt a hcont

/-- FILL (pointwise form of "adding `E Y`"): for `w ∈ [0, ∞]`, real `y` and `W = w + y`,
`W⁺ + y⁻ = w + y⁺ + W⁻`. -/
theorem exFL_parts (w : ℝ≥0∞) (y : ℝ) :
    ((w : EReal) + y).toENNReal + ENNReal.ofReal (-y) = w + ENNReal.ofReal y + (-((w : EReal) + y)).toENNReal := by
  induction w using ENNReal.recTopCoe with
  | top =>
    rw [EReal.coe_ennreal_top, EReal.top_add_coe, EReal.toENNReal_top, EReal.neg_top, EReal.toENNReal_bot]
    simp
  | coe a =>
    rw [EReal.coe_nnreal_eq_coe_real, ← EReal.coe_add, ← EReal.coe_neg, exFL_toENNReal_coe, exFL_toENNReal_coe,
      ← ENNReal.ofReal_coe_nnreal]
    have ha : (0 : ℝ) ≤ a := a.2
    rcases le_total 0 y with hy | hy
    · rw [ENNReal.ofReal_of_nonpos (by linarith : -y ≤ 0), ENNReal.ofReal_of_nonpos (by linarith : -((a : ℝ) + y) ≤ 0),
        ENNReal.ofReal_add ha hy]
    rcases le_total 0 ((a : ℝ) + y) with hay | hay
    · rw [ENNReal.ofReal_of_nonpos hy, ENNReal.ofReal_of_nonpos (by linarith : -((a : ℝ) + y) ≤ 0),
        ← ENNReal.ofReal_add hay (by linarith : 0 ≤ -y)]
      simp
    · rw [ENNReal.ofReal_of_nonpos hy, ENNReal.ofReal_of_nonpos hay, zero_add, add_zero,
        ← ENNReal.ofReal_add ha (by linarith : 0 ≤ -((a : ℝ) + y))]
      congr 1
      ring

/-- FILL: `∫⁻ Y⁺ < ∞` for an integrable real `Y`. -/
theorem exFL_lintegral_ofReal_lt_top {P : Measure Ω} {Y : Ω → ℝ} (hY : Integrable Y P) :
    ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ⊤ := by
  refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hY.hasFiniteIntegral
  rw [Real.enorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self _)

/-- FILL (arithmetic in `EReal`): from `A + B = C + D + E` in `[0, ∞]` with `B`, `D`, `E` finite,
`A - E = C + (D - B)`. -/
theorem exFL_ereal_arith {A B C D E : ℝ≥0∞} (hB : B ≠ ⊤) (hD : D ≠ ⊤) (hE : E ≠ ⊤) (h : A + B = C + D + E) :
    (A : EReal) - E = (C : EReal) + ((D.toReal - B.toReal : ℝ) : EReal) := by
  lift B to ℝ≥0 using hB
  lift D to ℝ≥0 using hD
  lift E to ℝ≥0 using hE
  rw [ENNReal.coe_toReal, ENNReal.coe_toReal, EReal.coe_nnreal_eq_coe_real E]
  induction C using ENNReal.recTopCoe with
  | top =>
    have hA : A = ⊤ := by
      by_contra hA
      have : A + (B : ℝ≥0∞) ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA, ENNReal.coe_ne_top⟩
      rw [h, top_add, top_add] at this
      exact this rfl
    rw [hA, EReal.coe_ennreal_top, EReal.top_sub_coe, EReal.top_add_coe]
  | coe c =>
    have hA : A ≠ ⊤ := by
      intro hA
      rw [hA, top_add] at h
      exact (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩,
        ENNReal.coe_ne_top⟩) h.symm
    lift A to ℝ≥0 using hA
    rw [EReal.coe_nnreal_eq_coe_real, EReal.coe_nnreal_eq_coe_real, ← EReal.coe_sub, ← EReal.coe_add,
      EReal.coe_eq_coe_iff]
    have h' : (A : ℝ) + B = c + D + E := by exact_mod_cast h
    linarith

variable {P : Measure Ω}

/-- FILL ("adding `E Y`", lines 5016-5017, with values in `EReal`): if `W = h + Y` with `h ≥ 0` measurable and `Y`
integrable, then `E W = ∫⁻ h + E Y`, where `E W = ∫⁻ W⁺ - ∫⁻ W⁻`. -/
theorem exFL_expect_eq {W : Ω → EReal} {h : Ω → ℝ≥0∞} {Y : Ω → ℝ} (hh : Measurable h) (hY : Integrable Y P)
    (hW : ∀ ω, W ω = (h ω : EReal) + Y ω) :
    ((∫⁻ ω, (W ω).toENNReal ∂P : ℝ≥0∞) : EReal) - ((∫⁻ ω, (-W ω).toENNReal ∂P : ℝ≥0∞) : EReal)
      = ((∫⁻ ω, h ω ∂P : ℝ≥0∞) : EReal) + ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  have hYp : AEMeasurable (fun ω => ENNReal.ofReal (Y ω)) P := hY.aemeasurable.ennreal_ofReal
  have hYn : AEMeasurable (fun ω => ENNReal.ofReal (-Y ω)) P := hY.aemeasurable.neg.ennreal_ofReal
  have hBf : ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P < ⊤ := exFL_lintegral_ofReal_lt_top hY.neg
  have hDf : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P < ⊤ := exFL_lintegral_ofReal_lt_top hY
  have hEf : ∫⁻ ω, (-W ω).toENNReal ∂P < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun ω => ?_) hBf
    rw [hW ω, ← exFL_toENNReal_coe, EReal.coe_neg]
    refine EReal.toENNReal_le_toENNReal (EReal.neg_le_neg_iff.2 ?_)
    exact le_add_of_nonneg_left (EReal.coe_ennreal_nonneg _)
  have hsum : ∫⁻ ω, (W ω).toENNReal ∂P + ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P
      = ∫⁻ ω, h ω ∂P + ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P + ∫⁻ ω, (-W ω).toENNReal ∂P := by
    rw [← lintegral_add_right' _ hYn, ← lintegral_add_left hh,
      ← lintegral_add_left' (show AEMeasurable (fun ω => h ω + ENNReal.ofReal (Y ω)) P from hh.aemeasurable.add hYp)]
    refine lintegral_congr fun ω => ?_
    rw [hW ω]
    exact exFL_parts (h ω) (Y ω)
  rw [exFL_ereal_arith hBf.ne hDf.ne hEf.ne hsum, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY]

/-- `x.fatou.lowerbound` (solution lines 5010-5017): Fatou's lemma applied to the nonnegative variables `Z_n - Y`,
`E[liminf (Z_n - Y)] ≤ liminf E(Z_n - Y)`, and then `E Y` added to both sides. -/
theorem exFL_fatou (Z : ℕ → Ω → ℝ) (Y : Ω → ℝ) (hZ : ∀ n, Measurable (Z n)) (hYm : Measurable Y)
    (hY : Integrable Y P) (hYZ : ∀ n ω, Y ω ≤ Z n ω) :
    ((∫⁻ ω, (liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
        - ((∫⁻ ω, (-liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
      ≤ liminf (fun n => ((∫⁻ ω, ENNReal.ofReal (Z n ω) ∂P : ℝ≥0∞) : EReal)
        - ((∫⁻ ω, ENNReal.ofReal (-Z n ω) ∂P : ℝ≥0∞) : EReal)) atTop := by
  -- the nonnegative random variables `Z_n - Y` (line 5010)
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω => ENNReal.ofReal (Z n ω - Y ω)
  have hgm : ∀ n, Measurable (g n) := fun n => ENNReal.measurable_ofReal.comp ((hZ n).sub hYm)
  have hpt : ∀ n ω, (Z n ω : EReal) = (g n ω : EReal) + Y ω := by
    intro n ω
    show (Z n ω : EReal) = ((ENNReal.ofReal (Z n ω - Y ω) : ℝ≥0∞) : EReal) + Y ω
    rw [EReal.coe_ennreal_ofReal, max_eq_left (sub_nonneg.2 (hYZ n ω)), ← EReal.coe_add,
      sub_add_cancel]
  -- `liminf Z_n = liminf (Z_n - Y) + Y`
  have hL : ∀ ω, liminf (fun n => (Z n ω : EReal)) atTop = ((liminf (fun n => g n ω) atTop : ℝ≥0∞) : EReal) + Y ω := by
    intro ω
    rw [exFL_liminf_add]
    congr 1
    funext n
    exact hpt n ω
  -- Fatou's lemma for `Z_n - Y` (lines 5011-5015)
  have hF : ∫⁻ ω, liminf (fun n => g n ω) atTop ∂P ≤ liminf (fun n => ∫⁻ ω, g n ω ∂P) atTop :=
    lintegral_liminf_le hgm
  -- adding `E Y` (line 5017), on the left and for each `n` on the right
  have hLHS : ((∫⁻ ω, (liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
        - ((∫⁻ ω, (-liminf (fun n => (Z n ω : EReal)) atTop).toENNReal ∂P : ℝ≥0∞) : EReal)
      = ((∫⁻ ω, liminf (fun n => g n ω) atTop ∂P : ℝ≥0∞) : EReal) + ((∫ ω, Y ω ∂P : ℝ) : EReal) :=
    exFL_expect_eq (W := fun ω => liminf (fun n => (Z n ω : EReal)) atTop) (Measurable.liminf hgm) hY hL
  have hZn : ∀ n, ((∫⁻ ω, ENNReal.ofReal (Z n ω) ∂P : ℝ≥0∞) : EReal)
        - ((∫⁻ ω, ENNReal.ofReal (-Z n ω) ∂P : ℝ≥0∞) : EReal)
      = ((∫⁻ ω, g n ω ∂P : ℝ≥0∞) : EReal) + ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
    intro n
    have e1 : ∫⁻ ω, ENNReal.ofReal (Z n ω) ∂P = ∫⁻ ω, (Z n ω : EReal).toENNReal ∂P :=
      lintegral_congr fun ω => (exFL_toENNReal_coe _).symm
    have e2 : ∫⁻ ω, ENNReal.ofReal (-Z n ω) ∂P = ∫⁻ ω, (-(Z n ω : EReal)).toENNReal ∂P :=
      lintegral_congr fun ω => by rw [← EReal.coe_neg, exFL_toENNReal_coe]
    rw [e1, e2]
    exact exFL_expect_eq (W := fun ω => (Z n ω : EReal)) (hgm n) hY (hpt n)
  have hR : liminf (fun n => ((∫⁻ ω, ENNReal.ofReal (Z n ω) ∂P : ℝ≥0∞) : EReal)
        - ((∫⁻ ω, ENNReal.ofReal (-Z n ω) ∂P : ℝ≥0∞) : EReal)) atTop
      = liminf (fun n => ((∫⁻ ω, g n ω ∂P : ℝ≥0∞) : EReal) + ((∫ ω, Y ω ∂P : ℝ) : EReal)) atTop :=
    congrArg (fun u => liminf u atTop) (funext hZn)
  rw [hLHS, hR, ← exFL_liminf_add (fun n => ∫⁻ ω, g n ω ∂P) (∫ ω, Y ω ∂P)]
  exact add_le_add (EReal.coe_ennreal_le_coe_ennreal_iff.2 hF) le_rfl

end Fatou

end LaplacianGrowth
