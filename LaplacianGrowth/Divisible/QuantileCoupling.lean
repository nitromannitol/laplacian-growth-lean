import Mathlib.Probability.CDF
import Mathlib.Probability.ProductMeasure

/-!
# Quantile coupling (`chapter-divisible-sandpile.tex`, lines 1129-1134)

The quantile function `Q_ν(u) = inf {s | u ≤ F_ν(s)}` of a law `ν` on `ℝ` pushes the uniform law on `(0,1)` to `ν`, and `ν₁ ≤ ν₂` in the
stochastic order (`F_{ν₁} ≥ F_{ν₂}`) gives `Q_{ν₁} ≤ Q_{ν₂}`. Taking products, coordinatewise quantile maps of one family of uniform variables
couple two product laws, so monotone functions have a smaller mean under the stochastically smaller product law.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace LaplacianGrowth.QuantileCoupling

/-- The uniform law on `(0, 1)`. -/
noncomputable def unifLaw : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

instance : IsProbabilityMeasure unifLaw := ⟨by simp [unifLaw]⟩

/-- The quantile function `Q_ν(u) = inf {s | u ≤ F_ν(s)}` for `u ∈ (0, 1)` (and `0` elsewhere). -/
noncomputable def quantile (ν : Measure ℝ) (u : ℝ) : ℝ := if u ∈ Ioo (0 : ℝ) 1 then sInf {s | u ≤ cdf ν s} else 0

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
theorem set_nonempty {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : {s | u ≤ cdf ν s}.Nonempty := by
  obtain ⟨s0, hs0⟩ := ((tendsto_cdf_atTop (μ := ν)).eventually (lt_mem_nhds hu.2)).exists
  exact ⟨s0, hs0.le⟩

omit [IsProbabilityMeasure ν] in
theorem set_bddBelow {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : BddBelow {s | u ≤ cdf ν s} := by
  obtain ⟨s1, hs1⟩ := (eventually_atBot.1 ((tendsto_cdf_atBot (μ := ν)).eventually (gt_mem_nhds hu.1)))
  refine ⟨s1, fun s hs => ?_⟩
  by_contra h
  push Not at h
  exact absurd (hs1 s h.le) (not_lt.2 hs)

omit [IsProbabilityMeasure ν] in
/-- The Galois connection `Q_ν(u) ≤ s ↔ u ≤ F_ν(s)` for `u ∈ (0, 1)`. -/
theorem quantile_le_iff {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (s : ℝ) : quantile ν u ≤ s ↔ u ≤ cdf ν s := by
  simp only [quantile, if_pos hu]
  constructor
  · intro h
    have hne := set_nonempty ν hu
    have h1 : u ≤ cdf ν (sInf {s | u ≤ cdf ν s}) := by
      have hr : Tendsto (cdf ν) (𝓝[>] (sInf {s | u ≤ cdf ν s})) (𝓝 (cdf ν (sInf {s | u ≤ cdf ν s}))) :=
        ((cdf ν).right_continuous _).mono Ioi_subset_Ici_self |>.tendsto
      refine ge_of_tendsto hr (eventually_nhdsWithin_of_forall fun s' hs' => ?_)
      obtain ⟨t, ht, hts⟩ := exists_lt_of_csInf_lt hne (show sInf {s | u ≤ cdf ν s} < s' from hs')
      exact ht.trans (monotone_cdf ν hts.le)
    exact h1.trans (monotone_cdf ν h)
  · intro h
    exact csInf_le (set_bddBelow ν hu) h

omit [IsProbabilityMeasure ν] in
theorem quantile_mono_of_cdf_le {ν' : Measure ℝ} [IsProbabilityMeasure ν'] (h : ∀ s, cdf ν' s ≤ cdf ν s) (u : ℝ) :
    quantile ν u ≤ quantile ν' u := by
  by_cases hu : u ∈ Ioo (0 : ℝ) 1
  · rw [quantile_le_iff ν hu]
    have := (quantile_le_iff ν' hu (quantile ν' u)).1 le_rfl
    exact this.trans (h _)
  · simp [quantile, hu]

omit [IsProbabilityMeasure ν] in
theorem measurable_quantile : Measurable (quantile ν) := by
  refine measurable_of_Iic fun s => ?_
  have : quantile ν ⁻¹' Iic s = (Ioo (0 : ℝ) 1 ∩ Iic (cdf ν s)) ∪ ((Ioo (0 : ℝ) 1)ᶜ ∩ {_u | (0 : ℝ) ≤ s}) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff ν hu]
    · simp [quantile, hu]
  rw [this]
  refine (measurableSet_Ioo.inter measurableSet_Iic).union (measurableSet_Ioo.compl.inter ?_)
  by_cases hs : (0 : ℝ) ≤ s <;> simp [hs]

/-- The quantile function maps the uniform law on `(0,1)` to `ν`. -/
theorem map_quantile : unifLaw.map (quantile ν) = ν := by
  haveI : IsProbabilityMeasure (unifLaw.map (quantile ν)) := Measure.isProbabilityMeasure_map (measurable_quantile ν).aemeasurable
  refine Measure.ext_of_Iic _ _ fun s => ?_
  rw [Measure.map_apply (measurable_quantile ν) measurableSet_Iic, unifLaw,
    Measure.restrict_apply (measurable_quantile ν measurableSet_Iic), ← ofReal_cdf ν s]
  have hset : quantile ν ⁻¹' Iic s ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 ∩ Iic (cdf ν s) := by
    ext u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · simp [hu, quantile_le_iff ν hu]
    · simp [hu]
  rw [hset]
  have hF0 := cdf_nonneg (μ := ν) s
  have hF1 := cdf_le_one (μ := ν) s
  refine le_antisymm ?_ ?_
  · calc volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf ν s)) ≤ volume (Ioc (0 : ℝ) (cdf ν s)) :=
          measure_mono fun u hu => (⟨hu.1.1, hu.2⟩ : u ∈ Ioc (0 : ℝ) (cdf ν s))
      _ = _ := by simp
  · calc ENNReal.ofReal (cdf ν s) = volume (Ioo (0 : ℝ) (cdf ν s)) := by simp
      _ ≤ _ := measure_mono fun u hu => (⟨⟨hu.1, hu.2.trans_le hF1⟩, hu.2.le⟩ : u ∈ Ioo (0 : ℝ) 1 ∩ Iic (cdf ν s))

section Product

variable {V : Type*}

theorem measurable_coord_quantile (μ : V → Measure ℝ) :
    Measurable fun (u : V → ℝ) (v : V) => quantile (μ v) (u v) :=
  measurable_pi_lambda _ fun v => (measurable_quantile (μ v)).comp (measurable_pi_apply v)

/-- A product law is the image of a product of uniforms under the coordinatewise quantile maps. -/
theorem infinitePi_eq_map_quantile (μ : V → Measure ℝ) [∀ v, IsProbabilityMeasure (μ v)] :
    Measure.infinitePi μ = (Measure.infinitePi fun _ : V => unifLaw).map (fun (u : V → ℝ) (v : V) => quantile (μ v) (u v)) := by
  rw [Measure.infinitePi_map_pi _ (fun v => measurable_quantile (μ v))]
  congr 1
  funext v
  exact (map_quantile (μ v)).symm

/-- Coupling: if each `μs v` is stochastically smaller than `μb v` (`F_{μb v} ≤ F_{μs v}`), a monotone function has a smaller mean under
the product of the `μs v` (book lines 1132-1134: "coupling the conditional and unconditional laws through their quantile functions"). -/
theorem integral_infinitePi_le (μs μb : V → Measure ℝ) [∀ v, IsProbabilityMeasure (μs v)] [∀ v, IsProbabilityMeasure (μb v)]
    (hcdf : ∀ v s, cdf (μb v) s ≤ cdf (μs v) s) {f : (V → ℝ) → ℝ} (hfm : Measurable f)
    (hmono : ∀ x y : V → ℝ, (∀ v, x v ≤ y v) → f x ≤ f y)
    (his : Integrable f (Measure.infinitePi μs)) (hib : Integrable f (Measure.infinitePi μb)) :
    ∫ σ, f σ ∂(Measure.infinitePi μs) ≤ ∫ σ, f σ ∂(Measure.infinitePi μb) := by
  rw [infinitePi_eq_map_quantile μs] at his ⊢
  rw [infinitePi_eq_map_quantile μb] at hib ⊢
  rw [integral_map (measurable_coord_quantile μs).aemeasurable hfm.aestronglyMeasurable,
    integral_map (measurable_coord_quantile μb).aemeasurable hfm.aestronglyMeasurable]
  rw [integrable_map_measure hfm.aestronglyMeasurable (measurable_coord_quantile μs).aemeasurable] at his
  rw [integrable_map_measure hfm.aestronglyMeasurable (measurable_coord_quantile μb).aemeasurable] at hib
  exact integral_mono his hib fun u => hmono _ _ fun v => quantile_mono_of_cdf_le (μs v) (hcdf v) (u v)

end Product

section Cond

variable {V : Type*} [DecidableEq V] (ν : Measure ℝ) [IsProbabilityMeasure ν] (S : Finset V) (c : ℝ)

/-- The law that is `ν` conditioned on `(-∞, c]` on the coordinates in `S` and `ν` elsewhere. -/
noncomputable def condLaw (v : V) : Measure ℝ := if v ∈ S then (ProbabilityTheory.cond ν (Iic c)) else ν

variable {ν S c}

theorem isProbabilityMeasure_condLaw (hp : ν (Iic c) ≠ 0) (v : V) : IsProbabilityMeasure (condLaw ν S c v) := by
  unfold condLaw
  split_ifs
  · exact cond_isProbabilityMeasure hp
  · infer_instance

/-- Conditioning a product law on the product event `{∀ v ∈ S, σ v ≤ c}` gives the product law `condLaw` (up to the normalisation
`ν(Iic c)^|S|`): book line 1130, "conditioning on `A_x` lowers the masses in the ball in the stochastic order and leaves the other masses
unchanged". -/
theorem restrict_infinitePi_eq (hp : ν (Iic c) ≠ 0) :
    (Measure.infinitePi fun _ : V => ν).restrict {σ | ∀ v ∈ S, σ v ≤ c} =
      ν (Iic c) ^ S.card • Measure.infinitePi (condLaw ν S c) := by
  haveI : ∀ v : V, IsProbabilityMeasure (condLaw ν S c v) := isProbabilityMeasure_condLaw hp
  have hpt : ν (Iic c) ≠ ⊤ := measure_ne_top ν _
  have hpk : ν (Iic c) ^ S.card ≠ 0 := pow_ne_zero _ hp
  have hpkt : ν (Iic c) ^ S.card ≠ ⊤ := ENNReal.pow_ne_top hpt
  have key : (ν (Iic c) ^ S.card)⁻¹ • (Measure.infinitePi fun _ : V => ν).restrict {σ | ∀ v ∈ S, σ v ≤ c} =
      Measure.infinitePi (condLaw ν S c) := by
    refine Measure.eq_infinitePi _ fun s t ht => ?_
    classical
    set P := Measure.infinitePi fun _ : V => ν with hP
    have hA : MeasurableSet {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} := by
      have : {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} = ⋂ v ∈ S, (fun σ : V → ℝ => σ v) ⁻¹' Iic c := by
        ext σ; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun v _ => measurable_pi_apply v measurableSet_Iic
    have hpi : MeasurableSet ((s : Set V).pi t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.smul_apply, Measure.restrict_apply hpi, smul_eq_mul]
    -- reduce to the finset `s' = s ∪ S`
    set t'' : V → Set ℝ := fun i => if i ∈ s then t i else univ with ht''
    have ht''m : ∀ i, MeasurableSet (t'' i) := fun i => by simp only [ht'']; split_ifs; exacts [ht i, MeasurableSet.univ]
    set t' : V → Set ℝ := fun i => t'' i ∩ (if i ∈ S then Iic c else univ) with ht'
    have ht'm : ∀ i, MeasurableSet (t' i) := fun i => by
      refine (ht''m i).inter ?_
      split_ifs
      exacts [measurableSet_Iic, MeasurableSet.univ]
    have hset : {σ : V → ℝ | ∀ v ∈ S, σ v ≤ c} ∩ (s : Set V).pi t = ((s ∪ S : Finset V) : Set V).pi t' := by
      ext σ
      simp only [mem_inter_iff, mem_setOf_eq, Set.mem_pi, Finset.mem_coe, Finset.coe_union, ht', ht'', mem_union]
      constructor
      · rintro ⟨h1, h2⟩ i hi
        refine ⟨?_, ?_⟩
        · by_cases his : i ∈ s
          · simp [his, h2 i his]
          · simp [his]
        · by_cases hiS : i ∈ S
          · simpa [hiS] using h1 i hiS
          · simp [hiS]
      · intro h
        refine ⟨fun v hv => ?_, fun i hi => ?_⟩
        · have := (h v (Or.inr hv)).2
          simpa [hv] using this
        · have := (h i (Or.inl hi)).1
          simpa [hi] using this
    have hL : P (((s ∪ S : Finset V) : Set V).pi t') = ∏ i ∈ s ∪ S, ν (t' i) := Measure.infinitePi_pi _ fun i _ => ht'm i
    rw [Set.inter_comm, hset, hL]
    -- the right-hand side
    have hR : ∏ i ∈ s, condLaw ν S c i (t i) = ∏ i ∈ s ∪ S, condLaw ν S c i (t'' i) := by
      rw [← Finset.prod_subset (Finset.subset_union_left (s₂ := S))]
      · exact Finset.prod_congr rfl fun i hi => by simp [ht'', hi]
      · intro i _ his
        simp [ht'', his]
    have hpk' : ν (Iic c) ^ S.card = ∏ i ∈ s ∪ S, if i ∈ S then ν (Iic c) else 1 := by
      rw [Finset.prod_ite_mem, Finset.union_inter_cancel_right, Finset.prod_const]
    have hterm : ∀ i ∈ s ∪ S, ν (t' i) = (if i ∈ S then ν (Iic c) else 1) * condLaw ν S c i (t'' i) := by
      intro i _
      by_cases hi : i ∈ S
      · rw [if_pos hi, condLaw, if_pos hi, ProbabilityTheory.cond_apply measurableSet_Iic, ← mul_assoc,
          ENNReal.mul_inv_cancel hp hpt, one_mul]
        congr 1
        simp [ht', hi, Set.inter_comm]
      · rw [if_neg hi, one_mul, condLaw, if_neg hi]
        simp [ht', hi]
    rw [hR, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← hpk', ← mul_assoc,
      ENNReal.inv_mul_cancel hpk hpkt, one_mul]
  rw [← key, smul_smul, ENNReal.mul_inv_cancel hpk hpkt, one_smul]

/-- Conditioning on `(-∞, c]` lowers the law in the stochastic order: `F_{ν[·|Iic c]} ≥ F_ν`. -/
theorem cdf_le_cdf_condLaw (hp : ν (Iic c) ≠ 0) (v : V) (s : ℝ) : cdf ν s ≤ cdf (condLaw ν S c v) s := by
  haveI := isProbabilityMeasure_condLaw (S := S) hp v
  by_cases hv : v ∈ S
  · have hpt : ν (Iic c) ≠ ⊤ := measure_ne_top ν _
    have hcond : condLaw ν S c v = ProbabilityTheory.cond ν (Iic c) := by simp [condLaw, hv]
    have h1 : ν (Iic s) ≤ (ProbabilityTheory.cond ν (Iic c)) (Iic s) := by
      rw [ProbabilityTheory.cond_apply measurableSet_Iic]
      rcases le_or_gt s c with hsc | hsc
      · rw [Iic_inter_Iic, inf_of_le_right hsc]
        exact le_mul_of_one_le_left (zero_le) (ENNReal.one_le_inv.2 prob_le_one)
      · rw [Iic_inter_Iic, inf_of_le_left hsc.le, ENNReal.inv_mul_cancel hp hpt]
        exact prob_le_one
    rw [cdf_eq_real, cdf_eq_real, hcond, measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) h1
  · simp [condLaw, hv]

end Cond

end LaplacianGrowth.QuantileCoupling
