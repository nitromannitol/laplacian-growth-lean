import LaplacianGrowth.MultipleSources.ExercisesOval
import LaplacianGrowth.Continuum.HarmonicSmooth
import LaplacianGrowth.Continuum.EquivalentDefs
import LaplacianGrowth.Continuum.Planar
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Exercise `x.ms-quadrature`: the quadrature identity of `Ω(q)`

Exercise `x.ms-quadrature` of `chapter-multiple-sources.tex` (lines 947-952); solution `chapter-solutions.tex`, lines
3620-3636 (book pin `65beea4`): for `h` harmonic near `closure Ω(q)`, `∫_{Ω(q)} h dA = h(0) + h(q)`. The solution
tests the distributional Laplacian of `U_q` (`ExercisesOval.integral_potentialU_mul_laplacian`) against `ψ = χ h`,
with `χ` a smooth cutoff equal to one near `closure Ω(q)`. The analysis is on `ℝ² = EucSpace 2` through `Continuum.Planar.planarEquiv`.
-/

open MeasureTheory Filter Topology Set Metric
open scoped Manifold ContDiff

namespace LaplacianGrowth.MultipleSources.ExercisesOval

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.MultipleSources
open DomainContinuity

/-- Solution lines 3621-3623 (FILL, the cutoff the solution chooses): for a compact `K` inside an open `V ⊂ ℝ²`
there is a smooth `χ` with compact support in `V`, equal to `1` on an open set `W ⊇ K`. From Mathlib's smooth
Urysohn lemma (`exists_contMDiff_support_eq_eq_one_iff`) for the thickenings `K_{δ/2} ⊂ K_δ`, `cthickening δ K ⊆ V`. -/
theorem exists_cutoff {K V : Set (EucSpace 2)} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : EucSpace 2 → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ V ∧
      ∃ W : Set (EucSpace 2), IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hV hKV
  have hts : cthickening (δ / 2) K ⊆ thickening δ K :=
    cthickening_subset_thickening' hδ (by linarith) K
  obtain ⟨χ, hχ, -, hsupp, hone⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, EucSpace 2) (n := (⊤ : ℕ∞))
    isOpen_thickening isClosed_cthickening hts
  have htsupp : tsupport χ ⊆ cthickening δ K := by
    rw [tsupport, hsupp]
    exact closure_thickening_subset_cthickening δ K
  refine ⟨χ, contMDiff_iff_contDiff.1 hχ, ?_, htsupp.trans hsub, thickening (δ / 2) K, isOpen_thickening,
    self_subset_thickening (by linarith) K, fun x hx => (hone x).1 (thickening_subset_cthickening _ _ hx)⟩
  exact (isCompact_of_isClosed_isBounded isClosed_cthickening hK.isBounded.cthickening).of_isClosed_subset
    (isClosed_tsupport χ) htsupp

/-- FILL (the Laplacian depends only on the germ): `f = g` near `x` gives `Δf(x) = Δg(x)`. -/
theorem euclLaplacian_congr {f g : EucSpace 2 → ℝ} {x : EucSpace 2} (h : f =ᶠ[𝓝 x] g) :
    euclLaplacian 2 f x = euclLaplacian 2 g x := by
  unfold euclLaplacian
  rw [(h.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

/-- Solution line 3623 (FILL, "`ψ = χh`, extended by zero outside that neighborhood"): `χ H` is `C²` on all of `ℝ²` when
`H` is `C^∞` on the open set `V'` and `tsupport χ ⊆ V'`; off `V'` it vanishes near each point. -/
theorem contDiff_cutoff_mul {χ H : EucSpace 2 → ℝ} {V' : Set (EucSpace 2)} (hV' : IsOpen V')
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hχV : tsupport χ ⊆ V')
    (hH : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H V') : ContDiff ℝ 2 fun x => χ x * H x := by
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := DistributionalSuper.natCast_le_top 2
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ V'
  · exact (hχ.contDiffAt.mul (hH.contDiffAt (hV'.mem_nhds hx))).of_le h2
  · have hz : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hx (hχV h)
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz] with y hy
    rw [hy, Pi.zero_apply, zero_mul]

/-- `x.ms-quadrature` (solution lines 3620-3636). `h` is smooth by `t.harmonicsmooth` (Q1); choose `χ` smooth with
compact support where `h` is harmonic, `χ = 1` near `closure Ω(q)`, and `ψ = χh` (Q2); by `c.otherorder` and
`c.otherorder.dist`, `∫ U_q Δψ = ∫_{Ω(q)} h - h(0) - h(q)` (Q3); the left side is zero since `Δψ = Δh = 0` near
`closure Ω(q)` and `U_q = 0` outside `Ω(q)` by `t.ms-oval` (Q4). -/
theorem quadrature (hext : HExt) (q : ℂ) {V : Set ℂ} (hV : IsOpen V) (hclV : closure (limitShape q) ⊆ V)
    {h : ℂ → ℝ} (hh : IsMVHarmonicOn V h) :
    IntegrableOn h (limitShape q) ∧ ∫ z in limitShape q, h z = h 0 + h q := by
  -- the transfer to `ℝ²`
  set V' : Set (EucSpace 2) := Continuum.Planar.planarEquiv '' V with hV'def
  have hV'o : IsOpen V' := Continuum.Planar.planarEquiv.toHomeomorph.isOpenMap V hV
  set H : EucSpace 2 → ℝ := h ∘ Continuum.Planar.planarEquiv.symm with hHdef
  have hHarm : IsMVHarmonicOn V' H := Planar.isMVHarmonicOn_planarEquiv_image_iff.2 hh
  -- Q1: `h` is smooth (`t.harmonicsmooth`), with `ΔH = 0` on `V'`
  have hHsmooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H V' := hHarm.contDiffOn (by norm_num)
  have hHlap : ∀ x ∈ V', euclLaplacian 2 H x = 0 :=
    ((isMVHarmonicOn_iff_isHarmonicR (d := 2) (by norm_num) hV'o).1 hHarm).2
  have hmemV' : ∀ z ∈ V, Continuum.Planar.planarEquiv z ∈ V' := fun z hz => ⟨z, hz, rfl⟩
  -- Q2: the cutoff `χ` and `ψ = χ H`
  have hKc : IsCompact (closure (limitShape q)) := (isBounded_limitShape q).isCompact_closure
  have hK'c : IsCompact (Continuum.Planar.planarEquiv '' closure (limitShape q)) := hKc.image Continuum.Planar.planarEquiv.continuous
  obtain ⟨χ, hχ, hχc, hχV, W, hWo, hKW, hχ1⟩ :=
    exists_cutoff hK'c hV'o (image_mono hclV)
  have hWin : ∀ z ∈ closure (limitShape q), Continuum.Planar.planarEquiv z ∈ W := fun z hz => hKW ⟨z, hz, rfl⟩
  set ψ : EucSpace 2 → ℝ := fun x => χ x * H x with hψdef
  have hψ : ContDiff ℝ 2 ψ := contDiff_cutoff_mul hV'o hχ hχV hHsmooth
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψH : ∀ z ∈ closure (limitShape q), ψ (Continuum.Planar.planarEquiv z) = h z := by
    intro z hz
    show χ (Continuum.Planar.planarEquiv z) * h (Continuum.Planar.planarEquiv.symm (Continuum.Planar.planarEquiv z)) = h z
    rw [hχ1 _ (hWin z hz), one_mul, LinearIsometryEquiv.symm_apply_apply]
  -- Q4: the left side `∫ U_q Δψ` is zero
  have hQ4 : ∀ x, potentialU q (Continuum.Planar.planarEquiv.symm x) * euclLaplacian 2 ψ x = 0 := by
    intro x
    by_cases hx : Continuum.Planar.planarEquiv.symm x ∈ limitShape q
    · have hxW : x ∈ W := by
        have := hWin _ (subset_closure hx)
        rwa [LinearIsometryEquiv.apply_symm_apply] at this
      have hgerm : ψ =ᶠ[𝓝 x] H := by
        filter_upwards [hWo.mem_nhds hxW] with y hy
        show χ y * H y = H y
        rw [hχ1 y hy, one_mul]
      have hxV' : x ∈ V' := by
        have := hmemV' _ (hclV (subset_closure hx))
        rwa [LinearIsometryEquiv.apply_symm_apply] at this
      rw [euclLaplacian_congr hgerm, hHlap x hxV', mul_zero]
    · rw [potentialU_eq_zero hext q hx, zero_mul]
  -- Q3: `∫ U_q Δψ = ∫_{Ω(q)} h - h(0) - h(q)`
  have hQ3 := integral_potentialU_mul_laplacian q hψ hψc
  rw [integral_eq_zero_of_ae (ae_of_all _ hQ4)] at hQ3
  obtain ⟨hsrc0, hsrcq⟩ := zero_mem_limitShape_and_mem q
  rw [hψH 0 (subset_closure hsrc0), hψH q (subset_closure hsrcq)] at hQ3
  have hmeas : MeasurableSet (limitShape q) := (DivisibleLimit.isOpen_limitShape q).measurableSet
  have hind : ∫ x, shiftedIndicator q 0 x * ψ x = ∫ z in limitShape q, h z := by
    have hpt : ∀ x, shiftedIndicator q 0 x * ψ x = (limitShape q).indicator h (Continuum.Planar.planarEquiv.symm x) := by
      intro x
      by_cases hx : Continuum.Planar.planarEquiv.symm x ∈ limitShape q
      · have hx' : (0 : ℂ) + Continuum.Planar.planarEquiv.symm x ∈ limitShape q := by rwa [zero_add]
        have hψx := hψH _ (subset_closure hx)
        rw [LinearIsometryEquiv.apply_symm_apply] at hψx
        show (limitShape q).indicator (fun _ => (1 : ℝ)) ((0 : ℂ) + Continuum.Planar.planarEquiv.symm x) * ψ x = _
        rw [indicator_of_mem hx', indicator_of_mem hx, one_mul, hψx]
      · have hx' : (0 : ℂ) + Continuum.Planar.planarEquiv.symm x ∉ limitShape q := by rwa [zero_add]
        show (limitShape q).indicator (fun _ => (1 : ℝ)) ((0 : ℂ) + Continuum.Planar.planarEquiv.symm x) * ψ x = _
        rw [indicator_of_notMem hx', indicator_of_notMem hx, zero_mul]
    rw [integral_congr_ae (ae_of_all _ hpt),
      Continuum.Planar.planarEquiv.symm.measurePreserving.integral_comp Continuum.Planar.planarEquiv.symm.toHomeomorph.measurableEmbedding,
      integral_indicator hmeas]
  rw [hind] at hQ3
  -- integrability: `h` is continuous on the compact `closure Ω(q) ⊆ V`
  have hcont : ContinuousOn h V := by
    have hc : ContinuousOn (H ∘ Continuum.Planar.planarEquiv) V :=
      hHsmooth.continuousOn.comp Continuum.Planar.planarEquiv.continuous.continuousOn fun z hz => hmemV' z hz
    refine hc.congr fun z _ => ?_
    show h z = h (Continuum.Planar.planarEquiv.symm (Continuum.Planar.planarEquiv z))
    rw [LinearIsometryEquiv.symm_apply_apply]
  refine ⟨((hcont.mono hclV).integrableOn_compact hKc).mono_set subset_closure, ?_⟩
  linarith

end LaplacianGrowth.MultipleSources.ExercisesOval
