import LaplacianGrowth.Potential.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The Laplacian of a function of `|x - c|²`

Book: `chapter-discrete-potential-theory.tex` ("DP") 1390-1391 and 1407-1409 (`h_η` is harmonic off `η*`, because `𝒢` is, and `h_η`
is a smooth function of `ρ² > 0`), and `chapter-continuous-potential-theory.tex` ("CP") Exercise `x.derivation-of-green` (line 2633):
`x ↦ f(|x|²)` is harmonic exactly when `2 s f''(s) + d f'(s) = 0`.

For `f : ℝ → ℝ` that is `C²` on an open set `S ⊂ ℝ` and `c ∈ ℝ^d`, the function `x ↦ f(|x - c|²)` is `C²` on `{x : |x - c|² ∈ S}`
(`contDiffOn_comp_sq`) and its Laplacian at such an `x` is `4 s f''(s) + 2 d f'(s)` at `s = |x - c|²` (`euclLaplacian_comp_sq`).
Hence `x ↦ f(|x - c|²)` is harmonic where `f` solves the radial equation (`isHarmonicR_comp_sq`, and `isHarmonicR_comp_sq_off`,
harmonic off the centre `c` for `f` that is `C²` on `(0, ∞)`).

FILL (the book leaves the exercise to the reader): the Laplacian is computed as the sum of the pure second partial derivatives
`∂_i²` (`Taylor.euclLaplacian_eq`), each read along the line `t ↦ x + t 𝐞_i` (`Taylor.iteratedDeriv_line`), where
`|x + t 𝐞_i - c|² = s + 2 t (x - c)_i + t²`; the one-variable chain rule gives `4 (x - c)_i² f''(s) + 2 f'(s)`, and
`∑_i (x - c)_i² = |x - c|²`.
-/

open Filter Topology Set

namespace LaplacianGrowth.LaplacianRadial

variable {d : ℕ}

/-- A function `f` that is `C²` on an open set `S` composed with the quadratic `t ↦ a + b t + t²` has second derivative
`f''(a) b² + 2 f'(a)` at `t = 0`, when `a ∈ S`. -/
theorem iteratedDeriv_two_comp_quad {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S) {a b : ℝ}
    (ha : a ∈ S) : iteratedDeriv 2 (fun t : ℝ => f (a + b * t + t ^ 2)) 0 = deriv (deriv f) a * b ^ 2 + deriv f a * 2 := by
  have hq : ∀ t : ℝ, HasDerivAt (fun t : ℝ => a + b * t + t ^ 2) (b + 2 * t) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => b * t) b t := by simpa using (hasDerivAt_id t).const_mul b
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    exact ((h1.const_add a).add h2).congr_deriv (by ring)
  have hfd : ∀ u ∈ S, DifferentiableAt ℝ f u := fun u hu =>
    (hf.contDiffAt (hS.mem_nhds hu)).differentiableAt (by norm_num)
  have hf1 : ContDiffOn ℝ 1 (deriv f) S := hf.deriv_of_isOpen hS (by norm_num)
  have hfd' : ∀ u ∈ S, DifferentiableAt ℝ (deriv f) u := fun u hu =>
    (hf1.contDiffAt (hS.mem_nhds hu)).differentiableAt (by norm_num)
  have hN : {t : ℝ | a + b * t + t ^ 2 ∈ S} ∈ 𝓝 (0 : ℝ) := by
    have hc : Continuous fun t : ℝ => a + b * t + t ^ 2 := by fun_prop
    refine (hS.preimage hc).mem_nhds ?_
    simpa using ha
  have h1 : deriv (fun t : ℝ => f (a + b * t + t ^ 2)) =ᶠ[𝓝 0] fun t => deriv f (a + b * t + t ^ 2) * (b + 2 * t) :=
    Filter.eventuallyEq_of_mem hN fun t ht =>
      ((hfd _ ht).hasDerivAt.comp t (hq t)).deriv
  have h2 : HasDerivAt (fun t : ℝ => deriv f (a + b * t + t ^ 2) * (b + 2 * t))
      (deriv (deriv f) a * b * b + deriv f a * 2) 0 := by
    have hq0 : HasDerivAt (fun t : ℝ => a + b * t + t ^ 2) (b + 2 * 0) 0 := hq 0
    have e0 : a + b * 0 + 0 ^ 2 = a := by ring
    have hd0 : HasDerivAt (deriv f) (deriv (deriv f) a) (a + b * 0 + 0 ^ 2) := by
      rw [e0]; exact (hfd' a ha).hasDerivAt
    have hl : HasDerivAt (fun t : ℝ => b + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add b
    have := (hd0.comp 0 hq0).mul hl
    refine this.congr_deriv ?_
    simp
  have e2 : iteratedDeriv 2 (fun t : ℝ => f (a + b * t + t ^ 2)) = deriv (deriv fun t : ℝ => f (a + b * t + t ^ 2)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  rw [e2, h1.deriv_eq, h2.deriv]
  ring

/-- `x ↦ f(|x - c|²)` is `C²` on `{x : |x - c|² ∈ S}` when `f` is `C²` on `S`. -/
theorem contDiffOn_comp_sq {f : ℝ → ℝ} {S : Set ℝ} (hf : ContDiffOn ℝ 2 f S) (c : EucSpace d) :
    ContDiffOn ℝ 2 (fun z : EucSpace d => f (‖z - c‖ ^ 2)) {z | ‖z - c‖ ^ 2 ∈ S} :=
  hf.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffOn fun _ hz => hz

/-- The pure second partial derivative `∂_i²` of `x ↦ f(|x - c|²)` at `x` is `4 (x - c)_i² f''(s) + 2 f'(s)`, `s = |x - c|²`. -/
theorem purePartial_comp_sq {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S) (c z : EucSpace d)
    (hz : ‖z - c‖ ^ 2 ∈ S) (i : Fin d) :
    purePartial d 2 (fun x : EucSpace d => f (‖x - c‖ ^ 2)) i z =
      4 * (z - c) i ^ 2 * deriv (deriv f) (‖z - c‖ ^ 2) + 2 * deriv f (‖z - c‖ ^ 2) := by
  have hU : IsOpen {x : EucSpace d | ‖x - c‖ ^ 2 ∈ S} := hS.preimage (by fun_prop)
  have hline := Taylor.iteratedDeriv_line hU (contDiffOn_comp_sq hf c) z (eucBasis d i) 2 le_rfl 0
    (by simpa using hz)
  rw [zero_smul, add_zero] at hline
  unfold purePartial
  rw [← hline]
  have hfun : (fun t : ℝ => f (‖z + t • eucBasis d i - c‖ ^ 2)) =
      fun t : ℝ => f (‖z - c‖ ^ 2 + (2 * (z - c) i) * t + t ^ 2) := by
    funext t
    congr 1
    have e : z + t • eucBasis d i - c = (z - c) + t • eucBasis d i := by abel
    rw [e, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp [eucBasis, EuclideanSpace.inner_single_right]
    ring
  rw [hfun, iteratedDeriv_two_comp_quad hS hf hz]
  ring

/-- The Laplacian of `x ↦ f(|x - c|²)` at `x` is `4 s f''(s) + 2 d f'(s)` at `s = |x - c|²`, for `f` that is `C²` on an open set
`S ∋ |x - c|²` (the computation behind CP Exercise `x.derivation-of-green`, line 2633; DP 1390-1391). -/
theorem euclLaplacian_comp_sq {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S) (c z : EucSpace d)
    (hz : ‖z - c‖ ^ 2 ∈ S) :
    euclLaplacian d (fun x : EucSpace d => f (‖x - c‖ ^ 2)) z =
      4 * ‖z - c‖ ^ 2 * deriv (deriv f) (‖z - c‖ ^ 2) + 2 * d * deriv f (‖z - c‖ ^ 2) := by
  rw [Taylor.euclLaplacian_eq]
  simp only [purePartial_comp_sq hS hf c z hz]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  have hn : ∑ i, (z - c) i ^ 2 = ‖z - c‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq (z - c)).symm
  rw [hn]
  simp
  ring

/-- `x ↦ f(|x - c|²)` is harmonic (`C²` with vanishing Laplacian, `IsHarmonicR`) at the points `x` with `|x - c|² ∈ S`, when `f` is `C²`
on the open set `S` and solves the radial equation `2 s f''(s) + d f'(s) = 0` on `S` (DP 1390-1391, 1409). -/
theorem isHarmonicR_comp_sq {f : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S)
    (hode : ∀ s ∈ S, 2 * s * deriv (deriv f) s + d * deriv f s = 0) (c : EucSpace d) {Ω : Set (EucSpace d)}
    (hΩ : ∀ z ∈ Ω, ‖z - c‖ ^ 2 ∈ S) : IsHarmonicR d Ω (fun x : EucSpace d => f (‖x - c‖ ^ 2)) := by
  refine ⟨(contDiffOn_comp_sq hf c).mono hΩ, fun z hz => ?_⟩
  rw [euclLaplacian_comp_sq hS hf c z (hΩ z hz)]
  linear_combination 2 * hode _ (hΩ z hz)

/-- Harmonic off the centre: for `f` that is `C²` on `(0, ∞)` and solves `2 s f''(s) + d f'(s) = 0` there, `x ↦ f(|x - c|²)` is
harmonic on every set `Ω` not containing `c` (DP 1390, "`𝒢` is harmonic off the origin, so `h_η` is harmonic off `η*`"). -/
theorem isHarmonicR_comp_sq_off {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Ioi 0))
    (hode : ∀ s, 0 < s → 2 * s * deriv (deriv f) s + d * deriv f s = 0) (c : EucSpace d) {Ω : Set (EucSpace d)}
    (hc : c ∉ Ω) : IsHarmonicR d Ω (fun x : EucSpace d => f (‖x - c‖ ^ 2)) :=
  isHarmonicR_comp_sq isOpen_Ioi hf (fun s hs => hode s hs) c fun z hz =>
    pow_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h : z = c => hc (by rwa [h] at hz))) 2

end LaplacianGrowth.LaplacianRadial
