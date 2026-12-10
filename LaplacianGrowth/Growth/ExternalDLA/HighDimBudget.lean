import LaplacianGrowth.Growth.ExternalDLA.HighDimAncestral
import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Walk.FirstStepIntegral

/-!
# The capacity budget in dimension `d ≥ 3` (`chapter-external-dla.tex`, book pin `65beea4`)

`l.hd-budget` (statement lines 1109-1123, proof lines 1125-1150). Line numbers are lines of `chapter-external-dla.tex`
at `65beea4`; the objects are those of `HighDimDefs.lean` (`zdEsc`, `zdCap`, `zdHitFiniteProb`,
`zdHarmonicMeasureInf`), simple random walk from `z` is `(zd d).walkPath z` under `driverLaw`, `τ_A` is
`Digraph.hitTime`, and `𝒢` is `zdGreen d`.

Input: `p.hd-harmonic` (lines 726-742), the library result `hd_harmonic` (`HighDimHarmonic.lean`). Its part
(a) gives `eq:hd-last-exit` for `A` and for `E` and `cap(A) ≥ 1/(2d 𝒢(0)) > 0`; its part (b) gives
`ℋ_E = esc_E/cap(E)`.

Book-line map (the main result `hd_budget` is in `LaplacianGrowth.ExternalDLA`, the steps in
`LaplacianGrowth.ExternalDLA.HighDimBudget`):

* `prob_hitTime_eq_top`: `P_z{τ_A = ∞} = 1 - P_z{τ_A < ∞}` (used at lines 1136-1137).
* `zdCap_eq_sum_esc_mul_hitFiniteProb`: `cap(A) = ∑_{z ∈ E} esc_E(z) P_z{τ_A < ∞}` (lines 1126-1135): the left side of
  `eq:hd-last-exit` for `E` at `y = w ∈ A` is one, then `eq:hd-last-exit` for `E` at `y = w`, the sums exchanged,
  `𝒢` even (line 1129, `HighDimAncestral.zdGreen_neg`), and `eq:hd-last-exit` for `A` at `y = z`.
* `zdCap_sub_zdCap_eq_sum`: the identity of `l.hd-budget` (lines 1136-1137): subtract from
  `cap(E) = ∑_{z ∈ E} esc_E(z)`, and `P_z{τ_A < ∞} = 1` for `z ∈ A`.
* `esc_le_prob_hitTime_eq_top`: if `E = A ∪ {z}`, a walk from `z` that never returns to `E` never hits `A`, so
  `P_z{τ_A = ∞} ≥ esc_E(z)` (lines 1137-1139).
* `zdCap_pos`: `cap(A) > 0`, from `cap(A) ≥ 1/(2d 𝒢(0))` (`p.hd-harmonic`(a), line 734) and `𝒢(0) > 0`
  (`l.crude-potential`, library form `KilledGreen.crude_potential`). The book uses it without comment when it divides
  by `cap(A)` (lines 1144-1145); FILL.
* `zdHarmonicMeasureInf_eq`: `ℋ_E = esc_E/cap(E)` (`p.hd-harmonic`(b), cited at line 1141): the limit exists, so the
  `limUnder` is it.
* `hd_budget`: `l.hd-budget` (lines 1109-1150); its conclusion is the body of `Book.Statement.l_hd_budget`. The second
  part is the display of lines 1143-1149, from the identity, `P_z{τ_A = ∞} ≥ esc_E(z)`, `cap(A) ≤ cap(E)` and
  `ℋ_E = esc_E/cap(E)` (lines 1139-1142).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.ExternalDLA

open LaplacianGrowth

variable {d : ℕ}

namespace HighDimBudget

/-- `P_z{τ_A = ∞} = 1 - P_z{τ_A < ∞}` (used at lines 1136-1137): the two events are complementary. -/
theorem prob_hitTime_eq_top (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) :
    (driverLaw {ω | Digraph.hitTime A ((zd d).walkPath z ω) = ⊤}).toReal = 1 - zdHitFiniteProb d A z := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hmeas : Measurable fun ω => Digraph.hitTime A ((zd d).walkPath z ω) :=
    (Digraph.measurable_hitTime A).comp (Digraph.measurable_walkPath (zd d) z)
  have hm : MeasurableSet {ω | Digraph.hitTime A ((zd d).walkPath z ω) ≠ ⊤} :=
    hmeas (measurableSet_singleton ⊤).compl
  have hc : {ω | Digraph.hitTime A ((zd d).walkPath z ω) = ⊤} =
      {ω | Digraph.hitTime A ((zd d).walkPath z ω) ≠ ⊤}ᶜ := by
    ext ω
    simp
  rw [hc, prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
  rfl

/-- Lines 1126-1135: `cap(A) = 2d ∑_{w ∈ A} esc_A(w) ∑_{z ∈ E} 𝒢(z - w) esc_E(z) = ∑_{z ∈ E} esc_E(z) P_z{τ_A < ∞}`.
Each `w ∈ A` lies in `E`, so the left side of `eq:hd-last-exit` for `E` at `y = w` is one; apply `eq:hd-last-exit` to
`E` at `y = w`, exchange the sums, and apply `eq:hd-last-exit` to `A` at `y = z`, `𝒢` being even. The two instances
of `eq:hd-last-exit` are the hypotheses `hA` and `hE`. -/
theorem zdCap_eq_sum_esc_mul_hitFiniteProb (hd : 1 ≤ d) {A E : Finset (Fin d → ℤ)} (hAE : A ⊆ E)
    (hA : ∀ y : Fin d → ℤ, zdHitFiniteProb d A y = 2 * d * ∑ x ∈ A, zdGreen d (x - y) * zdEsc d A x)
    (hE : ∀ y : Fin d → ℤ, zdHitFiniteProb d E y = 2 * d * ∑ x ∈ E, zdGreen d (x - y) * zdEsc d E x) :
    zdCap d (A : Set (Fin d → ℤ)) = ∑ z ∈ E, zdEsc d E z * zdHitFiniteProb d A z := by
  calc zdCap d (A : Set (Fin d → ℤ)) = ∑ w ∈ A, zdEsc d A w * zdHitFiniteProb d E w := by
        rw [zdCap_coe_finset]
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [zdHitFiniteProb_of_mem (Finset.mem_coe.2 (hAE hw)), mul_one]
    _ = ∑ w ∈ A, ∑ z ∈ E, 2 * d * zdGreen d (z - w) * zdEsc d E z * zdEsc d A w := by
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [hE w, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring
    _ = ∑ z ∈ E, ∑ w ∈ A, 2 * d * zdGreen d (w - z) * zdEsc d A w * zdEsc d E z := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
        rw [← neg_sub w z, HighDimAncestral.zdGreen_neg hd]
        ring
    _ = ∑ z ∈ E, zdEsc d E z * zdHitFiniteProb d A z := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [hA z, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        ring

/-- The identity of `l.hd-budget` (lines 1136-1137): subtracting `cap(A) = ∑_{z ∈ E} esc_E(z) P_z{τ_A < ∞}` from
`cap(E) = ∑_{z ∈ E} esc_E(z)`, and noting that `P_z{τ_A < ∞} = 1` for `z ∈ A`,
`cap(E) - cap(A) = ∑_{z ∈ E ∖ A} esc_E(z) P_z{τ_A = ∞}`. -/
theorem zdCap_sub_zdCap_eq_sum (hd : 1 ≤ d) {A E : Finset (Fin d → ℤ)} (hAE : A ⊆ E)
    (hA : ∀ y : Fin d → ℤ, zdHitFiniteProb d A y = 2 * d * ∑ x ∈ A, zdGreen d (x - y) * zdEsc d A x)
    (hE : ∀ y : Fin d → ℤ, zdHitFiniteProb d E y = 2 * d * ∑ x ∈ E, zdGreen d (x - y) * zdEsc d E x) :
    zdCap d (E : Set (Fin d → ℤ)) - zdCap d (A : Set (Fin d → ℤ)) = ∑ z ∈ E \ A, zdEsc d E z *
      (driverLaw {ω | Digraph.hitTime (A : Set (Fin d → ℤ)) ((zd d).walkPath z ω) = ⊤}).toReal := by
  rw [zdCap_eq_sum_esc_mul_hitFiniteProb hd hAE hA hE, zdCap_coe_finset E, ← Finset.sum_sub_distrib,
    ← Finset.sum_sdiff hAE]
  have hzero : ∑ z ∈ A, (zdEsc d E z - zdEsc d E z * zdHitFiniteProb d A z) = 0 :=
    Finset.sum_eq_zero fun z hz => by rw [zdHitFiniteProb_of_mem (Finset.mem_coe.2 hz), mul_one, sub_self]
  rw [hzero, add_zero]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [prob_hitTime_eq_top]
  ring

/-- Lines 1137-1139: if `E = A ∪ {z}` with `z ∉ A`, a walk from `z` that never returns to `E` never hits `A`, so
`P_z{τ_A = ∞} ≥ esc_E(z)`. -/
theorem esc_le_prob_hitTime_eq_top {A : Finset (Fin d → ℤ)} {z : Fin d → ℤ} (hz : z ∉ A) :
    zdEsc d (insert z A : Finset (Fin d → ℤ)) z ≤
      (driverLaw {ω | Digraph.hitTime (A : Set (Fin d → ℤ)) ((zd d).walkPath z ω) = ⊤}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [zdEsc_of_mem (Finset.mem_coe.2 (Finset.mem_insert_self z A))]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun ω hω => ?_)
  simp only [Set.mem_setOf_eq] at hω ⊢
  rw [Digraph.returnTime_eq_top_iff] at hω
  by_contra hne
  obtain ⟨j, hj, -⟩ := Digraph.hitT_attain _ _ hne
  rcases j with _ | j
  · exact hz hj
  · exact hω (j + 1) (by omega) (Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hj)))

/-- FILL (used at lines 1144-1145, dividing by `cap(A)`): `cap(K) > 0` for a finite nonempty `K`, from
`cap(K) ≥ 1/(2d 𝒢(0))` (`p.hd-harmonic`(a), line 734, the hypothesis `hcap`) and `𝒢(0) > 0` (`l.crude-potential`,
`KilledGreen.crude_potential`). -/
theorem zdCap_pos (hd : 3 ≤ d) {K : Set (Fin d → ℤ)} (hcap : 1 / (2 * d * zdGreen d 0) ≤ zdCap d K) :
    0 < zdCap d K := by
  have hG : 0 < zdGreen d 0 := (KilledGreen.crude_potential d hd).1 0
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact lt_of_lt_of_le (by positivity) hcap

/-- `ℋ_K(x) = esc_K(x)/cap(K)` (`p.hd-harmonic`(b), cited at line 1141): the normalized hitting probabilities converge
(the hypothesis `hlim`), so the `limUnder` defining `ℋ_K(x)` is their limit. -/
theorem zdHarmonicMeasureInf_eq (hd : 1 ≤ d) {K : Set (Fin d → ℤ)} {x : Fin d → ℤ}
    (hlim : Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite (𝓝 (zdEsc d K x / zdCap d K))) :
    zdHarmonicMeasureInf d K x = zdEsc d K x / zdCap d K := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  exact hlim.limUnder_eq

end HighDimBudget

open HighDimBudget

/-- `l.hd-budget` (statement lines 1109-1123, proof lines 1125-1150): let `d ≥ 3` and let `A ⊂ E` be finite nonempty
subsets of `ℤ^d`. Then `cap(E) - cap(A) = ∑_{z ∈ E ∖ A} esc_E(z) P_z{τ_A = ∞} ≥ 0`, and if `E = A ∪ {z}` for a site
`z ∉ A`, then `1/cap(A) - 1/cap(E) ≥ ℋ_E(z)^2`. The conclusion is the body of the frozen statement
`Book.Statement.l_hd_budget`.

Input: `p.hd-harmonic` (lines 726-742), the library result `hd_harmonic`.

Proof (book order): the identity is `zdCap_sub_zdCap_eq_sum` (lines 1126-1137), its right side is a sum of products of
nonnegative numbers. For `E = A ∪ {z}`, `E ∖ A = {z}`, `P_z{τ_A = ∞} ≥ esc_E(z)` (`esc_le_prob_hitTime_eq_top`, lines
1137-1139), `cap(A) ≤ cap(E)` and `ℋ_E = esc_E/cap(E)` (lines 1139-1142), and the display of lines 1143-1149:
`1/cap(A) - 1/cap(E) = esc_E(z) P_z{τ_A = ∞}/(cap(A) cap(E)) ≥ esc_E(z)^2/cap(E)^2 = ℋ_E(z)^2`. -/
theorem hd_budget :
    ∀ d : ℕ, 3 ≤ d → ∀ A E : Finset (Fin d → ℤ), A.Nonempty → A ⊆ E →
      (zdCap d E - zdCap d A = ∑ z ∈ E \ A, zdEsc d E z *
          (driverLaw {ω | Digraph.hitTime (A : Set (Fin d → ℤ)) ((zd d).walkPath z ω) = ⊤}).toReal ∧
        0 ≤ zdCap d E - zdCap d A) ∧
      ∀ z : Fin d → ℤ, z ∉ A → E = insert z A →
        zdHarmonicMeasureInf d E z ^ 2 ≤ 1 / zdCap d A - 1 / zdCap d E := by
  intro d hd A E hA hAE
  have hd1 : 1 ≤ d := by omega
  obtain ⟨⟨hlastA, hcapA⟩, -⟩ := hd_harmonic d hd A hA
  obtain ⟨⟨hlastE, -⟩, hbE⟩ := hd_harmonic d hd E (hA.mono hAE)
  -- lines 1126-1137: the identity
  have hid := zdCap_sub_zdCap_eq_sum hd1 hAE hlastA hlastE
  have hnonneg : 0 ≤ zdCap d (E : Set (Fin d → ℤ)) - zdCap d (A : Set (Fin d → ℤ)) := by
    rw [hid]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (zdEsc_nonneg _ z) ENNReal.toReal_nonneg
  refine ⟨⟨hid, hnonneg⟩, fun z hz hEz => ?_⟩
  -- lines 1137-1149: the case `E = A ∪ {z}`
  have hzE : z ∈ E := hEz ▸ Finset.mem_insert_self z A
  have hsd : E \ A = {z} := by
    ext x
    rw [hEz, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx | hx, hxA⟩
      · exact hx
      · exact absurd hx hxA
    · rintro rfl
      exact ⟨Or.inl rfl, hz⟩
  rw [hsd, Finset.sum_singleton] at hid
  have hP := esc_le_prob_hitTime_eq_top (d := d) hz
  rw [← hEz] at hP
  set P := (driverLaw {ω | Digraph.hitTime (A : Set (Fin d → ℤ)) ((zd d).walkPath z ω) = ⊤}).toReal with hPdef
  set e := zdEsc d (E : Set (Fin d → ℤ)) z with hedef
  set cA := zdCap d (A : Set (Fin d → ℤ)) with hcAdef
  set cE := zdCap d (E : Set (Fin d → ℤ)) with hcEdef
  have hcA : 0 < cA := zdCap_pos hd hcapA
  have hcAE : cA ≤ cE := by linarith
  have hcE : 0 < cE := hcA.trans_le hcAE
  have he : 0 ≤ e := zdEsc_nonneg _ z
  rw [zdHarmonicMeasureInf_eq hd1 (hbE z hzE)]
  have hkey : 1 / cA - 1 / cE = e * P / (cA * cE) := by
    rw [← hid]
    field_simp
  rw [hkey, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  calc e ^ 2 * (cA * cE) ≤ e ^ 2 * (cE * cE) := by gcongr
    _ = (e * e) * cE ^ 2 := by ring
    _ ≤ (e * P) * cE ^ 2 := by gcongr

end LaplacianGrowth.ExternalDLA
