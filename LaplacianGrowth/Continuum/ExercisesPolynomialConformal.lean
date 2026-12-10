import LaplacianGrowth.Continuum.Planar
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Complex.Norm

/-!
# `x.conformal-laplacian`: the Laplacian of `u ∘ ψ` (`chapter-continuous-potential-theory.tex`, pin `65beea4`)

Exercise `x.conformal-laplacian` (chapter line 2390): for `Ω₁, Ω₂ ⊂ ℂ` open, `ψ : Ω₁ → Ω₂` holomorphic and
`u ∈ C²(Ω₂)`, `Δ(u ∘ ψ)(z) = |ψ'(z)|² (Δu)(ψ(z))`. The proof is the book's (`chapter-solutions.tex`, lines 604-618;
the lines cited below are lines of that file). `ℝ²` is `ℂ`, with the directions `e₁ = 1`, `e₂ = i` (`dirs`); the
components of `ψ` are `ψ₁ = Re ψ`, `ψ₂ = Im ψ` (`comps`); `∂_i u = Du(e_i)`, `∂_{ij} u = D²u(e_i, e_j)`; the gradient of
`ψ_i` is `∇ψ_i = (Dψ_i(1), Dψ_i(i))`, and the Laplacian of `v : ℂ → ℝ` is `D²v(z)(1, 1) + D²v(z)(i, i)`, as in
`LaplacianGrowth.Continuum.Planar`.

* Lines 605-613 (writing `ψ = (ψ₁, ψ₂)`, the chain rule
  `Δ(u ∘ ψ) = ∑_{i,j} (∂_{ij}u)(ψ) ∇ψ_i · ∇ψ_j + ∑_i (∂_i u)(ψ) Δψ_i`, for a `C²` map `ψ`): `fderiv_apply_eq_sum`
  (`Dψ(w)(b) = ∑_i Dψ_i(w)(b) e_i`), `fderiv_comp_apply` (first derivative), `snd_fderiv_comp_apply` (second
  derivative in a direction `b`), `laplacian_comp` (the printed formula).
* Line 615 ("the components of `ψ` are harmonic"): `laplacian_comps_eq_zero`, by the body result of the chapter,
  lines 379-389 of `chapter-continuous-potential-theory.tex` (the library's `Planar.laplacian_re_eq_zero`, for
  `ψ₁ = Re ψ` and for `ψ₂ = Im ψ = Re(-iψ)`).
* Lines 615-617 ("by the Cauchy-Riemann equations their gradients are orthogonal with common squared norm `|ψ'|²`"):
  `gradient_orthogonal`, by the library's `Planar.cauchy_riemann`.
* Lines 616-617 ("so the right side reduces to `|ψ'|²(Δu)∘ψ`"): `laplacian_comp_holomorphic`.
* FILL (the regularity the chain rule needs): a holomorphic map is `C²` as a map of `ℝ²` (chapter line 386,
  "holomorphic functions are infinitely differentiable"; Mathlib's `DifferentiableOn.contDiffOn`).
-/

open Topology

namespace LaplacianGrowth.Continuum.Conformal

open LaplacianGrowth LaplacianGrowth.Continuum

variable {Ω₁ Ω₂ : Set ℂ} {ψ : ℂ → ℂ} {u : ℂ → ℝ}

/-- The coordinate directions of `ℂ = ℝ²`: `e₁ = 1` (index `0`) and `e₂ = i` (index `1`). -/
noncomputable def dirs : Fin 2 → ℂ := ![1, Complex.I]

/-- The components `ψ₁ = Re ψ` (index `0`) and `ψ₂ = Im ψ` (index `1`) of a map `ψ : ℂ → ℂ` (line 605). -/
def comps (ψ : ℂ → ℂ) : Fin 2 → ℂ → ℝ := ![fun w => (ψ w).re, fun w => (ψ w).im]

theorem dirs_zero : dirs 0 = 1 := rfl

theorem dirs_one : dirs 1 = Complex.I := rfl

theorem comps_zero (ψ : ℂ → ℂ) : comps ψ 0 = fun w => (ψ w).re := rfl

theorem comps_one (ψ : ℂ → ℂ) : comps ψ 1 = fun w => (ψ w).im := rfl

/-- Line 605, writing `ψ = (ψ₁, ψ₂)`: `Dψ(w)(b) = Dψ₁(w)(b) e₁ + Dψ₂(w)(b) e₂` for `ψ` real differentiable at `w`. -/
theorem fderiv_apply_eq_sum {w : ℂ} (hψ : DifferentiableAt ℝ ψ w) (b : ℂ) :
    fderiv ℝ ψ w b = ∑ i, fderiv ℝ (comps ψ i) w b • dirs i := by
  have h0 : fderiv ℝ (comps ψ 0) w b = (fderiv ℝ ψ w b).re := by
    have h := (Complex.reCLM.hasFDerivAt (x := ψ w)).comp w hψ.hasFDerivAt
    rw [show comps ψ 0 = Complex.reCLM ∘ ψ from rfl, h.fderiv]
    simp
  have h1 : fderiv ℝ (comps ψ 1) w b = (fderiv ℝ ψ w b).im := by
    have h := (Complex.imCLM.hasFDerivAt (x := ψ w)).comp w hψ.hasFDerivAt
    rw [show comps ψ 1 = Complex.imCLM ∘ ψ from rfl, h.fderiv]
    simp
  rw [Fin.sum_univ_two, h0, h1, dirs_zero, dirs_one]
  apply Complex.ext <;> simp

/-- The chain rule (line 605), first derivative: `D(u ∘ ψ)(w)(b) = ∑_i Dψ_i(w)(b) (∂_i u)(ψ(w))`. -/
theorem fderiv_comp_apply {w : ℂ} (hψ : DifferentiableAt ℝ ψ w) (hu : DifferentiableAt ℝ u (ψ w)) (b : ℂ) :
    fderiv ℝ (u ∘ ψ) w b = ∑ i, fderiv ℝ (comps ψ i) w b * fderiv ℝ u (ψ w) (dirs i) := by
  rw [fderiv_comp w hu hψ, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum hψ b, map_sum]
  simp only [map_smul, smul_eq_mul]

/-- The components of a `C²` map are `C²`. -/
theorem contDiffAt_comps {z : ℂ} (hψ : ContDiffAt ℝ 2 ψ z) (i : Fin 2) : ContDiffAt ℝ 2 (comps ψ i) z := by
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp z hψ
  · exact Complex.imCLM.contDiff.contDiffAt.comp z hψ

/-- The chain rule (lines 605-613), second derivative in a direction `b`, for a `C²` map `ψ`:
`D²(u ∘ ψ)(z)(b, b) = ∑_{i,j} (∂_{ij}u)(ψ(z)) Dψ_i(z)(b) Dψ_j(z)(b) + ∑_i (∂_i u)(ψ(z)) D²ψ_i(z)(b, b)`, by
differentiating the first derivative (`fderiv_comp_apply`) with the product rule. -/
theorem snd_fderiv_comp_apply (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hψ : ContDiffOn ℝ 2 ψ Ω₁)
    (hmaps : Set.MapsTo ψ Ω₁ Ω₂) (hu : ContDiffOn ℝ 2 u Ω₂) {z : ℂ} (hz : z ∈ Ω₁) (b : ℂ) :
    fderiv ℝ (fderiv ℝ (u ∘ ψ)) z b b =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) (ψ z) (dirs i) (dirs j) *
          (fderiv ℝ (comps ψ i) z b * fderiv ℝ (comps ψ j) z b) +
        ∑ i, fderiv ℝ u (ψ z) (dirs i) * fderiv ℝ (fderiv ℝ (comps ψ i)) z b b := by
  have hψz : ContDiffAt ℝ 2 ψ z := hψ.contDiffAt (hΩ₁.mem_nhds hz)
  have hu2 : ContDiffAt ℝ 2 u (ψ z) := hu.contDiffAt (hΩ₂.mem_nhds (hmaps hz))
  have hc := contDiffAt_comps hψz
  rw [← Planar.fderiv_fderiv_apply (hu2.comp z hψz)]
  have hev : (fun w => fderiv ℝ (u ∘ ψ) w b) =ᶠ[𝓝 z]
      fun w => fderiv ℝ (comps ψ 0) w b * fderiv ℝ u (ψ w) (dirs 0) +
        fderiv ℝ (comps ψ 1) w b * fderiv ℝ u (ψ w) (dirs 1) :=
    Filter.eventually_of_mem (hΩ₁.mem_nhds hz) fun w hw => by
      beta_reduce
      rw [fderiv_comp_apply ((hψ.contDiffAt (hΩ₁.mem_nhds hw)).differentiableAt (by norm_num))
        ((hu.contDiffAt (hΩ₂.mem_nhds (hmaps hw))).differentiableAt (by norm_num)) b, Fin.sum_univ_two]
  rw [hev.fderiv_eq]
  have hg : ∀ i, HasFDerivAt (fun w => fderiv ℝ (comps ψ i) w b)
      (fderiv ℝ (fun w => fderiv ℝ (comps ψ i) w b) z) z := fun i =>
    (Planar.differentiableAt_fderiv_apply (hc i) b).hasFDerivAt
  have hh : ∀ i, HasFDerivAt (fun w => fderiv ℝ u (ψ w) (dirs i))
      ((fderiv ℝ (fun p => fderiv ℝ u p (dirs i)) (ψ z)).comp (fderiv ℝ ψ z)) z := fun i =>
    (Planar.differentiableAt_fderiv_apply hu2 (dirs i)).hasFDerivAt.comp z
      (hψz.differentiableAt (by norm_num)).hasFDerivAt
  have hsum : HasFDerivAt (fun w => fderiv ℝ (comps ψ 0) w b * fderiv ℝ u (ψ w) (dirs 0) +
        fderiv ℝ (comps ψ 1) w b * fderiv ℝ u (ψ w) (dirs 1))
      ((fderiv ℝ (comps ψ 0) z b • (fderiv ℝ (fun p => fderiv ℝ u p (dirs 0)) (ψ z)).comp (fderiv ℝ ψ z) +
          fderiv ℝ u (ψ z) (dirs 0) • fderiv ℝ (fun w => fderiv ℝ (comps ψ 0) w b) z) +
        (fderiv ℝ (comps ψ 1) z b • (fderiv ℝ (fun p => fderiv ℝ u p (dirs 1)) (ψ z)).comp (fderiv ℝ ψ z) +
          fderiv ℝ u (ψ z) (dirs 1) • fderiv ℝ (fun w => fderiv ℝ (comps ψ 1) w b) z)) z :=
    ((hg 0).mul (hh 0)).add ((hg 1).mul (hh 1))
  rw [hsum.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, Planar.fderiv_fderiv_apply hu2, Planar.fderiv_fderiv_apply (hc 0),
    Planar.fderiv_fderiv_apply (hc 1)]
  rw [fderiv_apply_eq_sum (hψz.differentiableAt (by norm_num)) b]
  simp only [Fin.sum_univ_two, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- The chain rule of lines 605-613, for a `C²` map `ψ = (ψ₁, ψ₂)`:
`Δ(u ∘ ψ) = ∑_{i,j} (∂_{ij}u)(ψ) ∇ψ_i · ∇ψ_j + ∑_i (∂_i u)(ψ) Δψ_i`, with `∇ψ_i · ∇ψ_j = ∂ₓψ_i ∂ₓψ_j + ∂ᵧψ_i ∂ᵧψ_j`
and `Δψ_i = ∂ₓ²ψ_i + ∂ᵧ²ψ_i` (`snd_fderiv_comp_apply` in the directions `1` and `i`). -/
theorem laplacian_comp (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hψ : ContDiffOn ℝ 2 ψ Ω₁)
    (hmaps : Set.MapsTo ψ Ω₁ Ω₂) (hu : ContDiffOn ℝ 2 u Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    fderiv ℝ (fderiv ℝ (u ∘ ψ)) z 1 1 + fderiv ℝ (fderiv ℝ (u ∘ ψ)) z Complex.I Complex.I =
      ∑ i, ∑ j, fderiv ℝ (fderiv ℝ u) (ψ z) (dirs i) (dirs j) *
          (fderiv ℝ (comps ψ i) z 1 * fderiv ℝ (comps ψ j) z 1 +
            fderiv ℝ (comps ψ i) z Complex.I * fderiv ℝ (comps ψ j) z Complex.I) +
        ∑ i, fderiv ℝ u (ψ z) (dirs i) *
          (fderiv ℝ (fderiv ℝ (comps ψ i)) z 1 1 + fderiv ℝ (fderiv ℝ (comps ψ i)) z Complex.I Complex.I) := by
  rw [snd_fderiv_comp_apply hΩ₁ hΩ₂ hψ hmaps hu hz 1, snd_fderiv_comp_apply hΩ₁ hΩ₂ hψ hmaps hu hz Complex.I]
  simp only [Fin.sum_univ_two]
  ring

/-- Line 615: "the components of `ψ` are harmonic", `Δψ_i = 0` on `Ω₁`, by the body result of the chapter (lines
379-389 of `chapter-continuous-potential-theory.tex`: the real and imaginary parts of a holomorphic function are
harmonic), the library's `Planar.laplacian_re_eq_zero` for `ψ₁ = Re ψ` and for `ψ₂ = Im ψ = Re(-iψ)`. -/
theorem laplacian_comps_eq_zero (hΩ₁ : IsOpen Ω₁) (hψ : DifferentiableOn ℂ ψ Ω₁) {z : ℂ} (hz : z ∈ Ω₁)
    (i : Fin 2) :
    fderiv ℝ (fderiv ℝ (comps ψ i)) z 1 1 + fderiv ℝ (fderiv ℝ (comps ψ i)) z Complex.I Complex.I = 0 := by
  fin_cases i
  · exact Planar.laplacian_re_eq_zero hΩ₁ hψ hz
  · have h := Planar.laplacian_re_eq_zero hΩ₁ (hψ.const_mul (-Complex.I)) hz
    have he : (fun w => (-Complex.I * ψ w).re) = comps ψ 1 := by
      funext w
      simp [comps_one]
    rw [he] at h
    exact h

/-- Lines 615-617: "by the Cauchy-Riemann equations their gradients are orthogonal with common squared norm
`|ψ'|²`": for `ψ` holomorphic at `z`, the gradients `∇ψ₁ = (∂ₓψ₁, ∂ᵧψ₁)`, `∇ψ₂ = (∂ₓψ₂, ∂ᵧψ₂)` satisfy
`∇ψ₁ · ∇ψ₂ = 0` and `|∇ψ₁|² = |∇ψ₂|² = |ψ'(z)|²`, by the Cauchy-Riemann equations `∂ₓψ₁ = ∂ᵧψ₂`, `∂ᵧψ₁ = -∂ₓψ₂`
(the library's `Planar.cauchy_riemann`) and `ψ'(z) = ∂ₓψ₁ + i ∂ₓψ₂`. -/
theorem gradient_orthogonal {z : ℂ} (hψ : DifferentiableAt ℂ ψ z) :
    fderiv ℝ (comps ψ 0) z 1 * fderiv ℝ (comps ψ 1) z 1 +
        fderiv ℝ (comps ψ 0) z Complex.I * fderiv ℝ (comps ψ 1) z Complex.I = 0 ∧
      fderiv ℝ (comps ψ 0) z 1 * fderiv ℝ (comps ψ 0) z 1 +
        fderiv ℝ (comps ψ 0) z Complex.I * fderiv ℝ (comps ψ 0) z Complex.I = ‖deriv ψ z‖ ^ 2 ∧
      fderiv ℝ (comps ψ 1) z 1 * fderiv ℝ (comps ψ 1) z 1 +
        fderiv ℝ (comps ψ 1) z Complex.I * fderiv ℝ (comps ψ 1) z Complex.I = ‖deriv ψ z‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := Planar.cauchy_riemann hψ
  have hx1 : fderiv ℝ (comps ψ 0) z 1 = (deriv ψ z).re := by
    rw [comps_zero, Planar.fderiv_re_apply hψ, mul_one]
  have hx2 : fderiv ℝ (comps ψ 1) z 1 = (deriv ψ z).im := by
    rw [comps_one, Planar.fderiv_im_apply hψ, mul_one]
  rw [← comps_zero, ← comps_one] at h1 h2
  have hy2 : fderiv ℝ (comps ψ 1) z Complex.I = (deriv ψ z).re := h1.symm.trans hx1
  have hy1 : fderiv ℝ (comps ψ 0) z Complex.I = -(deriv ψ z).im := by rw [h2, hx2]
  have hn : ‖deriv ψ z‖ ^ 2 = (deriv ψ z).re ^ 2 + (deriv ψ z).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hx1, hx2, hy1, hy2, hn]
  exact ⟨by ring, by ring, by ring⟩

/-- `x.conformal-laplacian` (lines 604-618): for `Ω₁, Ω₂ ⊂ ℂ` open, `ψ : Ω₁ → Ω₂` holomorphic, `u ∈ C²(Ω₂)` and
`z ∈ Ω₁`, `Δ(u ∘ ψ)(z) = |ψ'(z)|² (Δu)(ψ(z))`. The chain rule (`laplacian_comp`, lines 605-613; FILL: `ψ` is `C²`,
chapter line 386), the components of `ψ` are harmonic (`laplacian_comps_eq_zero`, line 615), and their gradients are
orthogonal with common squared norm `|ψ'|²` (`gradient_orthogonal`, lines 615-617), so the right side reduces to
`|ψ'|² (Δu) ∘ ψ` (lines 616-617). -/
theorem laplacian_comp_holomorphic (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hψ : DifferentiableOn ℂ ψ Ω₁)
    (hmaps : Set.MapsTo ψ Ω₁ Ω₂) (hu : ContDiffOn ℝ 2 u Ω₂) {z : ℂ} (hz : z ∈ Ω₁) :
    fderiv ℝ (fderiv ℝ (u ∘ ψ)) z 1 1 + fderiv ℝ (fderiv ℝ (u ∘ ψ)) z Complex.I Complex.I =
      ‖deriv ψ z‖ ^ 2 *
        (fderiv ℝ (fderiv ℝ u) (ψ z) 1 1 + fderiv ℝ (fderiv ℝ u) (ψ z) Complex.I Complex.I) := by
  have hψz : DifferentiableAt ℂ ψ z := hψ.differentiableAt (hΩ₁.mem_nhds hz)
  have hψ2 : ContDiffOn ℝ 2 ψ Ω₁ := (hψ.contDiffOn hΩ₁).restrict_scalars ℝ
  rw [laplacian_comp hΩ₁ hΩ₂ hψ2 hmaps hu hz]
  obtain ⟨g01, g00, g11⟩ := gradient_orthogonal hψz
  have g10 : fderiv ℝ (comps ψ 1) z 1 * fderiv ℝ (comps ψ 0) z 1 +
      fderiv ℝ (comps ψ 1) z Complex.I * fderiv ℝ (comps ψ 0) z Complex.I = 0 := by
    rw [mul_comm (fderiv ℝ (comps ψ 1) z 1), mul_comm (fderiv ℝ (comps ψ 1) z Complex.I)]
    exact g01
  simp only [Fin.sum_univ_two]
  rw [g00, g01, g10, g11, laplacian_comps_eq_zero hΩ₁ hψ hz 0, laplacian_comps_eq_zero hΩ₁ hψ hz 1, dirs_zero,
    dirs_one]
  ring

end LaplacianGrowth.Continuum.Conformal
