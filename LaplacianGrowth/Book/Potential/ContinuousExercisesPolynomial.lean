import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesPolynomial
import LaplacianGrowth.Continuum.ExercisesPolynomialPlanar
import LaplacianGrowth.Continuum.ExercisesPolynomialConformal
import LaplacianGrowth.Continuum.ExercisesPolynomialDecomposition
import LaplacianGrowth.Continuum.ExercisesPolynomialParabolaExtension

/-!
# Exercises of `chapter-continuous-potential-theory.tex` on harmonic polynomials (book pin `65beea4`)

The Book statements of `x.powersofz.continuum`, `x.conformal-laplacian`, `x.radial-factor-not-harmonic`,
`x.harmonic-polynomial-decomposition` and `x.vanishing-on-parabola`, proved from the library
(`LaplacianGrowth/Continuum/ExercisesPolynomial*.lean`), on the routes of `chapter-solutions.tex` (lines 574-591,
604-618, 683-692, 694-731, 733-776).
-/

open MvPolynomial

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- `x.powersofz.continuum` (65beea4 line 2378; `chapter-solutions.tex` lines 574-591): `1` and the real and
imaginary parts of `(x + iy)^k`, `k ≥ 1`, form a basis for the space of harmonic polynomials in `ℝ²`. The homogeneous
parts of a harmonic polynomial are harmonic; the part of degree `k` has the polar form `r^k q(θ)` with
`q'' + k² q = 0`, so it is a combination of `Re (x + iy)^k` and `Im (x + iy)^k` (`PlanarPoly.span_reImFamily`);
homogeneous polynomials of different degrees are linearly independent (`PlanarPoly.linearIndependent_reImFamily`). -/
theorem x_powersofz_continuum : Statement.x_powersofz_continuum :=
  ⟨PlanarPoly.rePow, PlanarPoly.imPow, fun k x y => (PlanarPoly.eval_rePow_imPow k x y).1,
    fun k x y => (PlanarPoly.eval_rePow_imPow k x y).2, PlanarPoly.linearIndependent_reImFamily,
    PlanarPoly.span_reImFamily⟩

/-- `x.conformal-laplacian` (65beea4 line 2390; `chapter-solutions.tex` lines 604-618):
`Δ(u ∘ ψ)(z) = |ψ'(z)|² (Δu)(ψ(z))`, by the chain rule and the Cauchy-Riemann equations
(`Conformal.laplacian_comp_holomorphic`). -/
theorem x_conformal_laplacian : Statement.x_conformal_laplacian :=
  fun _ _ h₁ h₂ _ hψ hmaps _ hu _ hz => Conformal.laplacian_comp_holomorphic h₁ h₂ hψ hmaps hu hz

/-- `x.radial-factor-not-harmonic` (65beea4 line 2419; `chapter-solutions.tex` lines 683-692): for `d ≥ 2` and a
nonzero polynomial `p`, `p(x)|x|²` is not harmonic: it would be a second harmonic extension of `p` from the unit
sphere, of degree `deg p + 2` (`RadialPoly.not_isMVHarmonicOn_mul_normSq`). -/
theorem x_radial_factor_not_harmonic : Statement.x_radial_factor_not_harmonic :=
  fun _ hd _ hp => RadialPoly.not_isMVHarmonicOn_mul_normSq (le_trans one_le_two hd) hp

/-- `x.harmonic-polynomial-decomposition` (65beea4 line 2425; `chapter-solutions.tex` lines 694-731). (a) For
`m < 2` every polynomial of `𝒫_m(d)` is harmonic and `𝒫_{m-2}(d) = {0}`; for `m ≥ 2` the map `q ↦ Δ(|x|² q)` on
`𝒫_{m-2}(d)` is injective by `x.radial-factor-not-harmonic`, hence bijective (`RadialPoly.harm_sup_map_eq`,
`RadialPoly.harm_inf_map_eq_bot`). (b) Dimensions in (a) (`RadialPoly.finrank_harm`). (c) Stars and bars
(`RadialPoly.finrank_homogeneousSubmodule`). (d) `dim Harm_m(2) = 2` and the two polynomials are harmonic, homogeneous
and linearly independent (`RadialPoly.span_pair`, `PlanarPoly.linearIndependent_pair`). Assembled in
`RadialPoly.harmonic_polynomial_decomposition` (`LaplacianGrowth.Continuum.ExercisesPolynomialDecomposition`). -/
theorem x_harmonic_polynomial_decomposition : Statement.x_harmonic_polynomial_decomposition :=
  RadialPoly.harmonic_polynomial_decomposition

/-- `x.vanishing-on-parabola` (65beea4 line 2448; `chapter-solutions.tex` lines 733-776), with `x_d` the last
coordinate and `x_1` the first. (a) The minimum principle for `v_M - u` on `W_M`, with
`v_M(x) = (1/cos 1) cos(x_1/√M) exp(-(M - x_d)/√M)` (`Parabola.le_of_boundary`). (b) Part (a) for `u/(C_1 M^k)` and
`-u/(C_1 M^k)`, and `M → ∞` (`Parabola.eq_zero_of_polynomial_growth`). (c) The claim: `g ↦ Δ(pg)` is injective on
`V_{m-2}` by part (b), hence surjective, and `h = F - pg` (`Parabola.exists_harmonic_extension`). -/
theorem x_vanishing_on_parabola : Statement.x_vanishing_on_parabola := by
  intro d hd
  have h0l : (⟨0, by omega⟩ : Fin d) ≠ ⟨d - 1, by omega⟩ :=
    Fin.ne_of_val_ne (by show (0 : ℕ) ≠ d - 1; omega)
  exact ⟨fun F => Parabola.exists_harmonic_extension h0l F,
    fun _ hM _ hu huc hpar htop => Parabola.le_of_boundary h0l hM hu huc hpar htop,
    fun _ hu huc hbd C k hk hgrow => Parabola.eq_zero_of_polynomial_growth h0l hu huc hbd C k hk hgrow⟩

end LaplacianGrowth.Book
