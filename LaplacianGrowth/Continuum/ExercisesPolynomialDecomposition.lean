import LaplacianGrowth.Continuum.ExercisesPolynomialRadial

/-!
# `x.harmonic-polynomial-decomposition` as one theorem (pin `65beea4`)

The exercise `x.harmonic-polynomial-decomposition` (chapter line 2425 of `chapter-continuous-potential-theory.tex`;
solution `chapter-solutions.tex`, lines 694-731) with the statement of
`Book/Statements/ContinuousPotentialExercisesPolynomial.lean`, assembled from `ExercisesPolynomialRadial`
(`RadialPoly.*`) and `ExercisesPolynomialPlanar` (`PlanarPoly.*`). The statement's `𝒫_m(d)` (`homogeneousPolys`, with
`𝒫_m(d) = {0}` for `m < 0`) is written unfolded, `if 0 ≤ m then homogeneousSubmodule (Fin d) ℝ m.toNat else ⊥`
(the local notation `𝒫[d, m]`), and `Harm_m(d)` (`harmonicHomogeneousPolys`) as `𝒫[d, m] ⊓ ker (mvLapLin d)`.
-/

open MvPolynomial

namespace LaplacianGrowth.Continuum.RadialPoly

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `𝒫_m(d)` of the frozen statement, unfolded (`Statement.homogeneousPolys`). -/
local notation "𝒫[" d ", " m "]" =>
  (ite ((0 : ℤ) ≤ m) (homogeneousSubmodule (Fin d) ℝ (Int.toNat m)) (⊥ : Submodule ℝ (MvPolynomial (Fin d) ℝ)))

/-- `𝒫_m(d)` of the statement for a natural number `m` is Mathlib's `homogeneousSubmodule`. -/
theorem homogeneousPolys_natCast (d m : ℕ) : 𝒫[d, (m : ℤ)] = homogeneousSubmodule (Fin d) ℝ m := by
  simp

/-- `𝒫_m(d) = {0}` when `m < 0` (the proof of the frozen sanity lemma `Statement.homogeneousPolys_of_neg`, for the
unfolded `𝒫_m(d)`). -/
theorem homogeneousPolys_of_neg (d : ℕ) {m : ℤ} (hm : m < 0) : 𝒫[d, m] = ⊥ := by
  simp [not_le.2 hm]

/-- `x.harmonic-polynomial-decomposition` (65beea4 line 2425; `chapter-solutions.tex` lines 694-731). (a) For
`m < 2` every polynomial of `𝒫_m(d)` is harmonic and `𝒫_{m-2}(d) = {0}`; for `m ≥ 2` the map `q ↦ Δ(|x|² q)` on
`𝒫_{m-2}(d)` is injective by `x.radial-factor-not-harmonic`, hence bijective (`harm_sup_map_eq`,
`harm_inf_map_eq_bot`). (b) Dimensions in (a) (`finrank_harm`). (c) Stars and bars (`finrank_homogeneousSubmodule`).
(d) `dim Harm_m(2) = 2` and the two polynomials are harmonic, homogeneous and linearly independent (`span_pair`,
`PlanarPoly.linearIndependent_pair`). -/
theorem harmonic_polynomial_decomposition :
    (∀ d : ℕ, 2 ≤ d → ∀ m : ℕ,
      ((𝒫[d, (m : ℤ)] ⊓ LinearMap.ker (mvLapLin d)) ⊓
            (𝒫[d, (m : ℤ) - 2]).map (LinearMap.mulLeft ℝ (∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2)) = ⊥ ∧
        (𝒫[d, (m : ℤ)] ⊓ LinearMap.ker (mvLapLin d)) ⊔
            (𝒫[d, (m : ℤ) - 2]).map (LinearMap.mulLeft ℝ (∑ i, (X i : MvPolynomial (Fin d) ℝ) ^ 2)) =
          𝒫[d, (m : ℤ)]) ∧
      (Module.finrank ℝ ↥(𝒫[d, (m : ℤ)] ⊓ LinearMap.ker (mvLapLin d)) : ℤ) =
        (Module.finrank ℝ ↥(𝒫[d, (m : ℤ)]) : ℤ) - (Module.finrank ℝ ↥(𝒫[d, (m : ℤ) - 2]) : ℤ) ∧
      Module.finrank ℝ ↥(𝒫[d, (m : ℤ)]) = (d + m - 1).choose (d - 1)) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ P Q : MvPolynomial (Fin 2) ℝ,
      (∀ x y : ℝ, eval ![x, y] P = (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).re) ∧
      (∀ x y : ℝ, eval ![x, y] Q = (((x : ℂ) + (y : ℂ) * Complex.I) ^ m).im) ∧
      LinearIndependent ℝ ![P, Q] ∧
      Submodule.span ℝ (Set.range ![P, Q]) = 𝒫[2, (m : ℤ)] ⊓ LinearMap.ker (mvLapLin 2) := by
  refine ⟨fun d hd m => ?_, fun m hm => ?_⟩
  · have hd1 : 1 ≤ d := le_trans one_le_two hd
    have hc : Module.finrank ℝ ↥(𝒫[d, (m : ℤ)]) = (d + m - 1).choose (d - 1) := by
      rw [homogeneousPolys_natCast, finrank_homogeneousSubmodule]
      exact Nat.choose_symm_of_eq_add (by omega)
    rcases Nat.lt_or_ge m 2 with hm | hm
    · have hneg : 𝒫[d, (m : ℤ) - 2] = ⊥ :=
        homogeneousPolys_of_neg d (by omega)
      have hharm : 𝒫[d, (m : ℤ)] ⊓ LinearMap.ker (mvLapLin d) = 𝒫[d, (m : ℤ)] := by
        rw [homogeneousPolys_natCast]
        exact harm_eq_of_lt_two hm
      rw [hneg, Submodule.map_bot, hharm]
      exact ⟨⟨by simp, by simp⟩, by simp, hc⟩
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have hidx : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by
        push_cast
        ring
      rw [homogeneousPolys_natCast] at hc
      rw [hidx, homogeneousPolys_natCast, homogeneousPolys_natCast]
      have hb := finrank_harm hd1 n
      exact ⟨⟨harm_inf_map_eq_bot hd1 _ _, harm_sup_map_eq hd1 n⟩, by omega, hc⟩
  · refine ⟨PlanarPoly.rePow m, PlanarPoly.imPow m, fun x y => (PlanarPoly.eval_rePow_imPow m x y).1,
      fun x y => (PlanarPoly.eval_rePow_imPow m x y).2, PlanarPoly.linearIndependent_pair hm, ?_⟩
    rw [homogeneousPolys_natCast]
    exact span_pair hm

end LaplacianGrowth.Continuum.RadialPoly
