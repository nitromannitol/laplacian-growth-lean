import LaplacianGrowth.Divisible.NotStabilizing

/-!
# `r.one-sided-integrability`: parts (b) and (c) of `p.notstab` for laws integrable on one side only

`chapter-divisible-sandpile.tex` (book pin `65beea4`), `r.one-sided-integrability`, lines 1477-1492: "Parts (b) and (c)
extend by truncation to laws integrable on one side only."

Book-line map:
* lines 1488-1489, "The truncations are integrable, their means tend to `E σ(o)` by monotone convergence", in the form
  used on lines 1481-1482 ("choose `M` so large that `E[σ(o) ∧ M] > 1`") and 1481-1482 ("choose `M` so large that
  `E[σ(o) ∨ (-M)] < 1`"): `integrable_min_natCast`, `ofReal_neg_min_natCast`, `iSup_lintegral_ofReal_min`,
  `exists_integral_min_gt`, `exists_integral_max_lt`;
* lines 1489-1490, "truncating coordinatewise preserves invariance and ergodicity": `measurable_coordwise`,
  `isInvariantLaw_map_coordwise`, `isErgodicLaw_map_coordwise`;
* lines 1483-1484 and 1487, "since `σ ∧ M ≤ σ`, so does `σ`, by `l.monotonicity`" and "since `σ ≤ σ ∨ (-M)`, so does
  `σ`": `divStabilizes_of_le`;
* lines 1480-1484 (the case `E[σ(o)_-] < ∞`, `E σ(o) ∈ (1, ∞]`, by part (b)): `explodes_of_one_sided`;
* lines 1484-1487 (the case `E[σ(o)_+] < ∞`, `E σ(o) ∈ [-∞, 1)`, by part (c)): `stabilizes_of_one_sided`;
* the remark as stated: `one_sided_integrability`.
-/

open MeasureTheory Filter
open scoped ENNReal

universe u

namespace LaplacianGrowth
namespace OneSidedIntegrability

open Digraph BoundedDegree CriticalDensity

/-! ### The truncations of a real random variable (lines 1488-1489) -/

section Real

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}

/-- `r.one-sided-integrability` (65beea4 line 1488, "The truncations are integrable"): if `E[f_-] < ∞` then `f ∧ M` is
integrable for every integer `M ≥ 0`. FILL: `|f ∧ M| ≤ f_- + M`. -/
theorem integrable_min_natCast [IsFiniteMeasure μ] (hf : Measurable f)
    (hneg : ∫⁻ x, ENNReal.ofReal (-(f x)) ∂μ < ⊤) (M : ℕ) : Integrable (fun x => min (f x) (M : ℝ)) μ := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hg : Integrable (fun x => (ENNReal.ofReal (-(f x))).toReal + (M : ℝ)) μ :=
    (integrable_toReal_of_lintegral_ne_top (ENNReal.measurable_ofReal.comp hf.neg).aemeasurable hneg.ne).add
      (integrable_const _)
  refine hg.mono' (hf.min measurable_const).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have h2 : -(f x) ≤ max (-(f x)) 0 := le_max_left _ _
  have h3 : (0 : ℝ) ≤ max (-(f x)) 0 := le_max_right _ _
  rw [Real.norm_eq_abs, ENNReal.toReal_ofReal', abs_le]
  exact ⟨le_min (by linarith) (by linarith), (min_le_right _ _).trans (by linarith)⟩

/-- FILL (`r.one-sided-integrability`, 65beea4 lines 1488-1489): truncating above at `M ≥ 0` does not change the
negative part, `(a ∧ M)_- = a_-`. -/
theorem ofReal_neg_min_natCast (a : ℝ) (M : ℕ) : ENNReal.ofReal (-(min a (M : ℝ))) = ENNReal.ofReal (-a) := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rcases le_total a (M : ℝ) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith)]

/-- `r.one-sided-integrability` (65beea4 lines 1488-1489, "their means tend to `E σ(o)` by monotone convergence"), for
the positive parts: `E[(f ∧ M)_+] ↑ E[f_+]` as `M → ∞`. -/
theorem iSup_lintegral_ofReal_min (hf : Measurable f) :
    ⨆ M : ℕ, ∫⁻ x, ENNReal.ofReal (min (f x) (M : ℝ)) ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
  have h := lintegral_iSup (μ := μ) (f := fun (M : ℕ) x => ENNReal.ofReal (min (f x) (M : ℝ)))
    (fun M => ENNReal.measurable_ofReal.comp (hf.min measurable_const))
    (fun M N hMN x => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.2 hMN)))
  rw [← h]
  refine lintegral_congr fun x => le_antisymm (iSup_le fun M => ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
  obtain ⟨M, hM⟩ := exists_nat_ge (f x)
  exact le_iSup_of_le M (by rw [min_eq_left hM])

/-- `r.one-sided-integrability` (65beea4 lines 1481-1482, "choose `M` so large that `E[σ(o) ∧ M] > 1`", with lines
1488-1489): if `E[f_-] < ∞` and `E f > c`, written `c_+ + E[f_-] < E[f_+] + c_-` in `[0, ∞]`, then for some integer
`M ≥ 0` the truncation `f ∧ M` is integrable with `E[f ∧ M] > c`. -/
theorem exists_integral_min_gt [IsFiniteMeasure μ] (hf : Measurable f)
    (hneg : ∫⁻ x, ENNReal.ofReal (-(f x)) ∂μ < ⊤) {c : ℝ}
    (hm : ENNReal.ofReal c + ∫⁻ x, ENNReal.ofReal (-(f x)) ∂μ <
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ + ENNReal.ofReal (-c)) :
    ∃ M : ℕ, Integrable (fun x => min (f x) (M : ℝ)) μ ∧ c < ∫ x, min (f x) (M : ℝ) ∂μ := by
  rw [← iSup_lintegral_ofReal_min hf, ENNReal.iSup_add, lt_iSup_iff] at hm
  obtain ⟨M, hM⟩ := hm
  have hint := integrable_min_natCast hf hneg M
  refine ⟨M, hint, ?_⟩
  have hA : ∫⁻ x, ENNReal.ofReal (min (f x) (M : ℝ)) ∂μ ≠ ⊤ := hint.lintegral_lt_top.ne
  have h := (ENNReal.toReal_lt_toReal (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hneg.ne⟩)
    (ENNReal.add_ne_top.2 ⟨hA, ENNReal.ofReal_ne_top⟩)).2 hM
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hneg.ne, ENNReal.toReal_add hA ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal'] at h
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  simp only [ofReal_neg_min_natCast]
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc, max_eq_right (by linarith)] at h
    linarith
  · rw [max_eq_right hc, max_eq_left (by linarith)] at h
    linarith

/-- `r.one-sided-integrability` (65beea4 lines 1485-1486, "choose `M` so large that `E[σ(o) ∨ (-M)] < 1`", with lines
1488-1489): if `E[f_+] < ∞` and `E f < c`, written `c_- + E[f_+] < E[f_-] + c_+` in `[0, ∞]`, then for some integer
`M ≥ 0` the truncation `f ∨ (-M)` is integrable with `E[f ∨ (-M)] < c`. "Likewise": `exists_integral_min_gt` for `-f`
and `-c`, since `f ∨ (-M) = -((-f) ∧ M)`. -/
theorem exists_integral_max_lt [IsFiniteMeasure μ] (hf : Measurable f)
    (hpos : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) {c : ℝ}
    (hm : ENNReal.ofReal (-c) + ∫⁻ x, ENNReal.ofReal (f x) ∂μ <
      ∫⁻ x, ENNReal.ofReal (-(f x)) ∂μ + ENNReal.ofReal c) :
    ∃ M : ℕ, Integrable (fun x => max (f x) (-(M : ℝ))) μ ∧ ∫ x, max (f x) (-(M : ℝ)) ∂μ < c := by
  have hneg' : ∫⁻ x, ENNReal.ofReal (-(-(f x))) ∂μ < ⊤ := by simpa only [neg_neg] using hpos
  have hm' : ENNReal.ofReal (-c) + ∫⁻ x, ENNReal.ofReal (-(-(f x))) ∂μ <
      ∫⁻ x, ENNReal.ofReal (-(f x)) ∂μ + ENNReal.ofReal (-(-c)) := by simpa only [neg_neg] using hm
  obtain ⟨M, hint, hlt⟩ := exists_integral_min_gt (f := fun x => -(f x)) hf.neg hneg' hm'
  have e : (fun x => max (f x) (-(M : ℝ))) = fun x => -(min (-(f x)) (M : ℝ)) := by
    funext x
    rw [← max_neg_neg, neg_neg]
  refine ⟨M, ?_, ?_⟩
  · rw [e]
    exact hint.neg
  · rw [e, integral_neg]
    linarith

end Real

/-! ### Truncating coordinatewise (lines 1489-1490) -/

section Coordwise

variable {V : Type u} {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)} {g : ℝ → ℝ}

/-- FILL (`r.one-sided-integrability`, 65beea4 lines 1489-1490, "truncating coordinatewise"): applying a measurable
`g : ℝ → ℝ` at every vertex is a measurable map of configurations. -/
theorem measurable_coordwise (hg : Measurable g) : Measurable fun (σ : V → ℝ) (v : V) => g (σ v) :=
  measurable_pi_lambda _ fun v => hg.comp (measurable_pi_apply v)

/-- `r.one-sided-integrability` (65beea4 lines 1489-1490, "truncating coordinatewise preserves invariance"): if the
law `P` of `σ` is `Γ`-invariant, then so is the law of `(g(σ(v)))_v`. FILL: the map commutes with the action of every
permutation of the vertices. -/
theorem isInvariantLaw_map_coordwise (hg : Measurable g) (hP : IsInvariantLaw Γ P) :
    IsInvariantLaw Γ (P.map fun (σ : V → ℝ) (v : V) => g (σ v)) := by
  intro φ hφ
  have hT := measurable_coordwise (V := V) hg
  have hA := measurable_configAct φ
  have hcomm : configAct φ ∘ (fun (σ : V → ℝ) (v : V) => g (σ v)) =
      (fun (σ : V → ℝ) (v : V) => g (σ v)) ∘ configAct φ := rfl
  rw [Measure.map_map hA hT, hcomm, ← Measure.map_map hT hA, hP φ hφ]

/-- `r.one-sided-integrability` (65beea4 lines 1489-1490, "truncating coordinatewise preserves ... ergodicity"): if
the law `P` of `σ` is `Γ`-ergodic, then so is the law of `(g(σ(v)))_v`. FILL: the preimage of a `Γ`-invariant event
under the map is a `Γ`-invariant event, since the map commutes with the action. -/
theorem isErgodicLaw_map_coordwise (hg : Measurable g) (hP : IsErgodicLaw Γ P) :
    IsErgodicLaw Γ (P.map fun (σ : V → ℝ) (v : V) => g (σ v)) := by
  intro E hE hinv
  have hT := measurable_coordwise (V := V) hg
  rw [Measure.map_apply hT hE]
  refine hP _ (hT hE) fun φ hφ => ?_
  show (fun (σ : V → ℝ) (v : V) => g (σ v)) ⁻¹' (configAct φ ⁻¹' E) = _
  rw [hinv φ hφ]

end Coordwise

/-! ### The two cases of the remark -/

variable {V : Type u} [DecidableEq V] {G : Digraph V} {Γ : Subgroup (Equiv.Perm V)} {P : Measure (V → ℝ)}

/-- `r.one-sided-integrability` (65beea4 lines 1483-1484, "since `σ ∧ M ≤ σ`, so does `σ`, by `l.monotonicity`", and
line 1487): if `σ ≤ η` and `η` stabilizes, then `σ` stabilizes. By `l.monotonicity` (`divOdometerInf_mono`),
`u_∞^σ ≤ u_∞^η < ∞`; FILL: a finite `u_∞^σ = inf 𝓕_σ` means that `𝓕_σ` is nonempty, which is stabilization
(`t.LAP` (iii), `divStabilizes_iff_nonempty`). -/
theorem divStabilizes_of_le [Nontrivial V] (hs : G.IsSimple) (hc : G.IsStronglyConnected) {σ η : V → ℝ}
    (h : σ ≤ η) (hη : G.DivStabilizes η) : G.DivStabilizes σ := by
  obtain ⟨x⟩ : Nonempty V := inferInstance
  have hlt : G.divOdometerInf σ x < ⊤ := (G.divOdometerInf_mono σ η h x).trans_lt (inf_lt_top G hs hc hη x)
  rw [G.divStabilizes_iff_nonempty hs hc]
  by_contra hne
  have hemp : G.divF σ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
  have : G.divOdometerInf σ x = ⊤ := by unfold divOdometerInf; simp [hemp]
  exact absurd hlt (by rw [this]; exact lt_irrefl _)

/-- `r.one-sided-integrability` (65beea4 lines 1480-1484): let the law `P` of `σ` be `Γ`-invariant and `Γ`-ergodic
(`Γ` a transitive group of automorphisms). If `E[σ(o)_-] < ∞` and `E σ(o) ∈ (1, ∞]`, "then choose `M` so large that
`E[σ(o) ∧ M] > 1` (`exists_integral_min_gt`); by part (b) (`Cd.notstab_b`, for the law of `σ ∧ M`, which is invariant
and ergodic), `σ ∧ M` explodes almost surely, and since `σ ∧ M ≤ σ`, so does `σ`, by `l.monotonicity`"
(`divStabilizes_of_le`). -/
theorem explodes_of_one_sided [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) (herg : IsErgodicLaw Γ P) {o : V}
    (hneg : ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ⊤)
    (hm : 1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ∫⁻ σ, ENNReal.ofReal (σ o) ∂P) :
    P {σ | G.DivStabilizes σ} = 0 := by
  have hm1 : ENNReal.ofReal (1 : ℝ) + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P <
      ∫⁻ σ, ENNReal.ofReal (σ o) ∂P + ENNReal.ofReal (-(1 : ℝ)) := by
    rw [ENNReal.ofReal_one, ENNReal.ofReal_of_nonpos (by norm_num), add_zero]
    exact hm
  obtain ⟨M, hint, hmean⟩ := exists_integral_min_gt (μ := P) (f := fun σ : V → ℝ => σ o) (measurable_pi_apply o)
    hneg hm1
  have hg : Measurable fun a : ℝ => min a (M : ℝ) := measurable_id.min measurable_const
  have hT := measurable_coordwise (V := V) hg
  haveI : IsProbabilityMeasure (P.map fun (σ : V → ℝ) (v : V) => min (σ v) (M : ℝ)) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  have H' : Cd G Γ (P.map fun (σ : V → ℝ) (v : V) => min (σ v) (M : ℝ)) :=
    ⟨H.hs, H.hsym, H.hc, H.hΓ, H.htr, isInvariantLaw_map_coordwise hg H.hP⟩
  have ho : AEStronglyMeasurable (fun σ : V → ℝ => σ o) (P.map fun (σ : V → ℝ) (v : V) => min (σ v) (M : ℝ)) :=
    (measurable_pi_apply o).aestronglyMeasurable
  have h0 := H'.notstab_b (isErgodicLaw_map_coordwise hg herg) ((integrable_map_measure ho hT.aemeasurable).2 hint)
    (by rw [integral_map hT.aemeasurable ho]; exact hmean)
  rw [Measure.map_apply hT (measurableSet_stabilizes G H.hs H.hsym H.hc o)] at h0
  exact measure_mono_null (fun σ hσ => divStabilizes_of_le H.hs H.hc (fun v => min_le_left _ _) hσ) h0

/-- `r.one-sided-integrability` (65beea4 lines 1484-1487): let the law `P` of `σ` be `Γ`-invariant and `Γ`-ergodic
(`Γ` a transitive group of automorphisms). "Likewise, if `E[σ(o)_+] < ∞` and `E σ(o) ∈ [-∞, 1)`, then choose `M` so
large that `E[σ(o) ∨ (-M)] < 1` (`exists_integral_max_lt`); by part (c) (`Cd.notstab_c`, for the law of `σ ∨ (-M)`,
which is invariant and ergodic), `σ ∨ (-M)` stabilizes almost surely, and since `σ ≤ σ ∨ (-M)`, so does `σ`"
(`divStabilizes_of_le`). -/
theorem stabilizes_of_one_sided [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) (herg : IsErgodicLaw Γ P)
    {o : V} (hpos : ∫⁻ σ, ENNReal.ofReal (σ o) ∂P < ⊤)
    (hm : ∫⁻ σ, ENNReal.ofReal (σ o) ∂P < 1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P) :
    P {σ | G.DivStabilizes σ} = 1 := by
  have hm1 : ENNReal.ofReal (-(1 : ℝ)) + ∫⁻ σ, ENNReal.ofReal (σ o) ∂P <
      ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P + ENNReal.ofReal (1 : ℝ) := by
    rw [ENNReal.ofReal_one, ENNReal.ofReal_of_nonpos (by norm_num), zero_add, add_comm]
    exact hm
  obtain ⟨M, hint, hmean⟩ := exists_integral_max_lt (μ := P) (f := fun σ : V → ℝ => σ o) (measurable_pi_apply o)
    hpos hm1
  have hg : Measurable fun a : ℝ => max a (-(M : ℝ)) := measurable_id.max measurable_const
  have hT := measurable_coordwise (V := V) hg
  haveI : IsProbabilityMeasure (P.map fun (σ : V → ℝ) (v : V) => max (σ v) (-(M : ℝ))) :=
    Measure.isProbabilityMeasure_map hT.aemeasurable
  have H' : Cd G Γ (P.map fun (σ : V → ℝ) (v : V) => max (σ v) (-(M : ℝ))) :=
    ⟨H.hs, H.hsym, H.hc, H.hΓ, H.htr, isInvariantLaw_map_coordwise hg H.hP⟩
  have ho : AEStronglyMeasurable (fun σ : V → ℝ => σ o) (P.map fun (σ : V → ℝ) (v : V) => max (σ v) (-(M : ℝ))) :=
    (measurable_pi_apply o).aestronglyMeasurable
  have h1 := H'.notstab_c (isErgodicLaw_map_coordwise hg herg) ((integrable_map_measure ho hT.aemeasurable).2 hint)
    (by rw [integral_map hT.aemeasurable ho]; exact hmean)
  rw [Measure.map_apply hT (measurableSet_stabilizes G H.hs H.hsym H.hc o)] at h1
  refine le_antisymm prob_le_one ?_
  rw [← h1]
  exact measure_mono fun σ hσ => divStabilizes_of_le H.hs H.hc (fun v => le_max_left _ _) hσ

/-- `r.one-sided-integrability` (`chapter-divisible-sandpile.tex`, 65beea4 lines 1478-1490): parts (b) and (c) of
`p.notstab` for laws integrable on one side only. Under a `Γ`-invariant and `Γ`-ergodic law (`Γ` a transitive group
of automorphisms): if `E[σ(o)_-] < ∞` and `E σ(o) ∈ (1, ∞]`, then `σ` explodes almost surely
(`explodes_of_one_sided`); if `E[σ(o)_+] < ∞` and `E σ(o) ∈ [-∞, 1)`, then `σ` stabilizes almost surely
(`stabilizes_of_one_sided`). -/
theorem one_sided_integrability [Nontrivial V] [IsProbabilityMeasure P] (H : Cd G Γ P) (herg : IsErgodicLaw Γ P)
    (o : V) :
    (∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ⊤ →
      1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P < ∫⁻ σ, ENNReal.ofReal (σ o) ∂P →
        P {σ | G.DivStabilizes σ} = 0) ∧
    (∫⁻ σ, ENNReal.ofReal (σ o) ∂P < ⊤ →
      ∫⁻ σ, ENNReal.ofReal (σ o) ∂P < 1 + ∫⁻ σ, ENNReal.ofReal (-(σ o)) ∂P →
        P {σ | G.DivStabilizes σ} = 1) :=
  ⟨fun hneg hm => explodes_of_one_sided H herg hneg hm, fun hpos hm => stabilizes_of_one_sided H herg hpos hm⟩

end OneSidedIntegrability
end LaplacianGrowth
