import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic
import LaplacianGrowth.Growth.ExternalDLA.Existence
import LaplacianGrowth.Potential.ExitDistribution

/-!
# External DLA on `ℤ^d`, `d ≥ 3`: the law of the attachment site, and existence

`chapter-external-dla.tex` (book pin `65beea4`), lines 785-798, after `p.hd-harmonic`.

Helpers are in the namespace `HighDimExistence`; the results are in `LaplacianGrowth.ExternalDLA`.

* `zdHarmonicMeasureInf_eq_div`: `ℋ_K(x)`, the limit in `p.hd-harmonic`(b), is `esc_K(x)/cap(K)` (line 785).
* `isHarmonicMeasureLaw_zdHarmonicMeasureInf`: for every finite nonempty `K`, `ℋ_K` is a probability on `K`, so that
  external DLA on `ℤ^d` (line 787, the process of `d.external-dla` with `ℤ^d` in place of `ℤ^2`) is well
  defined. FILL: the book takes this from `p.hd-harmonic`(b) without comment; `ℋ_K = esc_K/cap(K)` on `K`, with
  `cap(K) > 0` by `p.hd-harmonic`(a), and `ℋ_K = 0` off `K`.
* `exists_isExternalDLA_zdHarmonicMeasureInf`: for every `d ≥ 3` external DLA on `ℤ^d` exists, from
  `exists_isExternalDLA` (`Existence.lean`).
* `eq:hd-dla-law` (lines 787-796): a walk started outside `Ā = A ∪ ∂A` hits `Ā` and `∂A` at the same time and at the
  same site (`hitTime_closure_eq`), so `H_A(z) = ℋ_{Ā}(z) = esc_{Ā}(z)/cap(Ā)` for `z ∈ ∂A` (`hd_dla_law`); and
  `esc_{Ā}` vanishes on `A` (lines 797-798, `zdEsc_closure_of_mem`).
-/

open MeasureTheory Filter Topology

universe u

namespace LaplacianGrowth.ExternalDLA

variable {d : ℕ}

/-! ### The harmonic measure from infinity -/

/-- `ℋ_K(x)`, "the limit `ℋ_K(x)` in part (b)" (line 785): for `d ≥ 3`, `K` finite nonempty and `x ∈ K`,
`ℋ_K(x) = esc_K(x)/cap(K)` (`p.hd-harmonic`(b), `tendsto_zdHitProb_div_zdHitFiniteProb`). -/
theorem zdHarmonicMeasureInf_eq_div (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) {x : Fin d → ℤ}
    (hx : x ∈ K) : zdHarmonicMeasureInf d K x = zdEsc d K x / zdCap d K := by
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact (tendsto_zdHitProb_div_zdHitFiniteProb hd K hK hx).limUnder_eq

/-- FILL (lines 785-787): for `d ≥ 3` and every finite nonempty `K`, `ℋ_K` is a probability on `K`: on `K` it is
`esc_K/cap(K)` (`zdHarmonicMeasureInf_eq_div`), with `cap(K) ≥ 1/(2d 𝒢(0)) > 0` (`p.hd-harmonic`(a),
`one_div_le_zdCap`) and `cap(K) = ∑_{x ∈ K} esc_K(x)` (line 718); off `K` it is `0`. This is what external DLA on
`ℤ^d` (line 787) needs of `ℋ`. -/
theorem isHarmonicMeasureLaw_zdHarmonicMeasureInf (hd : 3 ≤ d) :
    IsHarmonicMeasureLaw (zdHarmonicMeasureInf d) := fun K hK => by
  have hG0 := (KilledGreen.crude_potential d hd).1 0
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hcap : 0 < zdCap d (K : Set (Fin d → ℤ)) := lt_of_lt_of_le (by positivity) (one_div_le_zdCap hd K hK)
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [zdHarmonicMeasureInf_eq_div hd K hK hz]
    exact div_nonneg (zdEsc_nonneg _ _) hcap.le
  · rw [Finset.sum_congr rfl fun x hx => zdHarmonicMeasureInf_eq_div hd K hK hx, ← Finset.sum_div,
      ← zdCap_coe_finset, div_self hcap.ne']

/-- External DLA on `ℤ^d` (line 787) exists for every `d ≥ 3`: the construction of `exists_isExternalDLA` with
the harmonic measure from infinity `ℋ`, a probability on each finite nonempty set
(`isHarmonicMeasureLaw_zdHarmonicMeasureInf`). -/
theorem exists_isExternalDLA_zdHarmonicMeasureInf (hd : 3 ≤ d) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ))
      (Z : ℕ → Ω → Fin d → ℤ), IsExternalDLA (zdHarmonicMeasureInf d) μ X Z :=
  exists_isExternalDLA (by omega) (isHarmonicMeasureLaw_zdHarmonicMeasureInf hd)

/-! ### `eq:hd-dla-law` (lines 787-798) -/

namespace HighDimExistence

/-- "A walk started outside the closure `Ā = A ∪ ∂A` can enter `Ā` only through `∂A`, so it hits `Ā` and `∂A` at the
same time and at the same site" (lines 787-790): the walk moves between neighbours (`ExitDistribution.walkPath_adj`),
and a site outside `Ā` next to a site of `A` would be in `∂A`. -/
theorem hitTime_closure_eq (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {y : Fin d → ℤ}
    (hy : y ∉ A ∪ (zd d).outerBoundary A) (ω : ℕ → ℝ) :
    Digraph.hitTime (A ∪ (zd d).outerBoundary A) ((zd d).walkPath y ω) =
      Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath y ω) := by
  set p := (zd d).walkPath y ω with hp
  refine le_antisymm ?_ ?_
  · by_cases hH : Digraph.hitTime ((zd d).outerBoundary A) p = ⊤
    · rw [hH]
      exact le_top
    obtain ⟨n, hn, hnH⟩ := Digraph.hitT_attain _ p hH
    rw [hnH]
    exact Digraph.hitT_le_of_mem _ p n (Or.inr hn)
  · by_cases hH : Digraph.hitTime (A ∪ (zd d).outerBoundary A) p = ⊤
    · rw [hH]
      exact le_top
    obtain ⟨n, hn, hnH⟩ := Digraph.hitT_attain _ p hH
    rw [hnH]
    refine Digraph.hitT_le_of_mem _ p n ?_
    rcases hn with hA | hB
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
        rcases n with _ | m
        · exact absurd (Or.inl hA) hy
        · exact ⟨m, rfl⟩
      have hlt : (m : ℕ∞) < Digraph.hitTime (A ∪ (zd d).outerBoundary A) p := by
        rw [hnH]
        exact_mod_cast Nat.lt_succ_self m
      have hm : p m ∉ A ∪ (zd d).outerBoundary A := fun h =>
        absurd (Digraph.hitT_le_of_mem _ p m h) (not_le.2 hlt)
      exact hm (Or.inr ⟨fun h => hm (Or.inl h), p (m + 1), hA,
        (zd_isSymmetric d _ _).1 (ExitDistribution.walkPath_adj hd y ω m)⟩)
    · exact hB

/-- From outside `Ā`, `P_y{X_{τ_Ā} = z, τ_Ā < ∞} = P_y{X_{τ_∂A} = z, τ_∂A < ∞}` (lines 787-790). -/
theorem zdHitProb_closure_eq (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {y : Fin d → ℤ}
    (hy : y ∉ A ∪ (zd d).outerBoundary A) (z : Fin d → ℤ) :
    zdHitProb d (A ∪ (zd d).outerBoundary A) y z = zdHitProb d ((zd d).outerBoundary A) y z := by
  simp only [zdHitProb, hitTime_closure_eq hd A hy]

/-- From outside `Ā`, `P_y{τ_Ā < ∞} = P_y{τ_∂A < ∞}` (lines 787-790). -/
theorem zdHitFiniteProb_closure_eq (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {y : Fin d → ℤ}
    (hy : y ∉ A ∪ (zd d).outerBoundary A) :
    zdHitFiniteProb d (A ∪ (zd d).outerBoundary A) y = zdHitFiniteProb d ((zd d).outerBoundary A) y := by
  simp only [zdHitFiniteProb, hitTime_closure_eq hd A hy]

end HighDimExistence

open HighDimExistence in
/-- `eq:hd-dla-law` (lines 792-796): for `d ≥ 3`, `A ⊂ ℤ^d` finite nonempty and `z ∈ ∂A`,
`H_A(z) = ℋ_{Ā}(z) = esc_{Ā}(z)/cap(Ā)`, with `H_A(z) = ℋ_{∂A}(z)` (line 787) and `Ā = A ∪ ∂A`. By
`p.hd-harmonic`(b) for the finite set `Ā`, the conditional law of `X_{τ_Ā}` tends to `esc_{Ā}/cap(Ā)`; for `y ∉ Ā` it is
the conditional law of `X_{τ_∂A}` (`zdHitProb_closure_eq`, `zdHitFiniteProb_closure_eq`), and `Ā` is finite. -/
theorem hd_dla_law (hd : 3 ≤ d) (A : Finset (Fin d → ℤ)) (hA : A.Nonempty) {z : Fin d → ℤ}
    (hz : z ∈ (zd d).outerBoundary (A : Set (Fin d → ℤ))) :
    zdHarmonicMeasureInf d ((zd d).outerBoundary (A : Set (Fin d → ℤ))) z =
        zdHarmonicMeasureInf d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z ∧
      zdHarmonicMeasureInf d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z =
        zdEsc d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z /
          zdCap d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) := by
  have hd1 : 1 ≤ d := by omega
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  set B : Finset (Fin d → ℤ) := A ∪ (finite_outerBoundary A).toFinset with hB
  have hBc : (B : Set (Fin d → ℤ)) = (A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ)) := by
    rw [hB, Finset.coe_union, Set.Finite.coe_toFinset]
  have hzB : z ∈ B := by
    rw [← Finset.mem_coe, hBc]
    exact Or.inr hz
  have hlim := tendsto_zdHitProb_div_zdHitFiniteProb hd B (Finset.Nonempty.mono Finset.subset_union_left hA) hzB
  rw [hBc] at hlim
  have h2 : zdHarmonicMeasureInf d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z =
      zdEsc d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) z /
        zdCap d ((A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ))) :=
    hlim.limUnder_eq
  refine ⟨?_, h2⟩
  rw [h2]
  refine Tendsto.limUnder_eq (hlim.congr' ?_)
  filter_upwards [B.eventually_cofinite_notMem] with y hy
  have hy' : y ∉ (A : Set (Fin d → ℤ)) ∪ (zd d).outerBoundary (A : Set (Fin d → ℤ)) := by
    rw [← hBc]
    exact fun h => hy (Finset.mem_coe.1 h)
  rw [zdHitProb_closure_eq hd1 _ hy', zdHitFiniteProb_closure_eq hd1 _ hy']

namespace HighDimExistence

/-- "Every neighbor of a site of `A` lies in `Ā`, so `esc_{Ā}` vanishes on `A`" (lines 797-798): from `x ∈ A` the
walk is in `Ā` at time `1`. -/
theorem zdEsc_closure_of_mem (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ A) :
    zdEsc d (A ∪ (zd d).outerBoundary A) x = 0 := by
  rw [zdEsc_of_mem (Or.inl hx)]
  have h : {ω | Digraph.returnTime (A ∪ (zd d).outerBoundary A) ((zd d).walkPath x ω) = ⊤} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    intro htop
    apply Digraph.returnTime_eq_top_iff.1 htop 1 le_rfl
    by_cases h1 : (zd d).walkPath x ω 1 ∈ A
    · exact Or.inl h1
    · exact Or.inr ⟨h1, x, hx, ExitDistribution.walkPath_adj hd x ω 0⟩
  rw [h, measure_empty, ENNReal.toReal_zero]

end HighDimExistence

end LaplacianGrowth.ExternalDLA
