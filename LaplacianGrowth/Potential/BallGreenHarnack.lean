import LaplacianGrowth.Potential.BallGreenContinuous
import LaplacianGrowth.Continuum.Harnack

/-!
# The Harnack bound for the Green function of a ball

Book: `chapter-discrete-potential-theory.tex` ("DP"), `l.continuous-killed-green` (b), statement DP 1490-1497, proof DP 1510-1513.

Let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)`, `h_y` as in `Potential/BallGreenContinuous.lean`, and `𝒢_B(x, y) = 𝒢(x - y) - h_y(x)`.
For `0 < s < t < r`, every `p ∈ B` with `|p| ≥ t` and all `ξ, η ∈ 𝔹̄(0, s)`,
`𝒢_B(ξ, p) ≤ ((t + s)/(t - s))^d 𝒢_B(η, p)`. This is the second conjunct of the frozen statement
`Statement.l_continuous_killed_green` (`continuous_killed_green_right`; the first conjunct is
`BallGreenContinuous.continuous_killed_green_left`).

The proof follows the book (DP 1510-1513): "Since `|p| ≥ t`, the function `𝒢_B(·, p)` is positive and harmonic in `𝔹(0, t)` by part (a)."
(`ballGreen_pos` and `ballGreen_isHarmonicR` restricted to `𝔹(0, t) ⊂ B ∖ {p}`, after the identification `h p = imageGreen d r p`
on `B̄` of `eq_imageGreen`.) "Theorem `t.harnack`, applied to `z ↦ 𝒢_B(tz, p)` on `𝔹(0, 1)` with `s/t` in place of `r`, gives the bound"
(`Continuum.Harnack.harnack` at `x = ξ/t`, `y = η/t ∈ 𝔹̄(0, s/t)`).

FILLs (the book states these without proof; marked in the docstrings):
* `isHarmonicR_comp_smul_ball`: `z ↦ u(tz)` is harmonic in `𝔹(0, 1)` when `u` is harmonic in `𝔹(0, t)` (`Δ(u(t ·)) = t² (Δu)(t ·)`,
  by the chain rule for the iterated derivative), and, with the bridge `isMVHarmonicOn_iff_isHarmonicR`, harmonic in the mean value sense.
* the arithmetic `(1 + s/t)/(1 - s/t) = (t + s)/(t - s)`.
-/

open Filter Topology Set Metric
open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.ImageGreen LaplacianGrowth.Continuum

namespace LaplacianGrowth.BallGreenContinuous

variable {d : ℕ}

/-- FILL (DP 1510-1513, "applied to `z ↦ 𝒢_B(tz, p)` on `𝔹(0, 1)`"): harmonicity under `z ↦ tz`. If `u` is `C²` with `Δu = 0` in
`𝔹(0, t)`, `t > 0`, then `z ↦ u(tz)` is `C²` with vanishing Laplacian in `𝔹(0, 1)`: `Δ(u(t ·))(z) = t² (Δu)(tz)`, by the chain rule
for the iterated derivative (the composition with the linear map `z ↦ tz` on the open set `{z : tz ∈ 𝔹(0, t)}`). -/
theorem isHarmonicR_comp_smul_ball {t : ℝ} (ht : 0 < t) {u : EucSpace d → ℝ} (hu : IsHarmonicR d (ball (0 : EucSpace d) t) u) :
    IsHarmonicR d (ball (0 : EucSpace d) 1) (fun z => u (t • z)) := by
  set g : EucSpace d →L[ℝ] EucSpace d := t • ContinuousLinearMap.id ℝ (EucSpace d) with hg
  have hgapp : ∀ z, g z = t • z := fun z => rfl
  have hmaps : ∀ z ∈ ball (0 : EucSpace d) 1, g z ∈ ball (0 : EucSpace d) t := fun z hz => by
    rw [hgapp, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_of_lt_one_right ht (mem_ball_zero_iff.1 hz)
  have hopen : IsOpen (g ⁻¹' ball (0 : EucSpace d) t) := isOpen_ball.preimage g.continuous
  have hcomp : ContDiff ℝ 2 (fun z : EucSpace d => t • z) := contDiff_id.const_smul t
  refine ⟨hu.1.comp hcomp.contDiffOn (fun z hz => hgapp z ▸ hmaps z hz), fun z hz => ?_⟩
  have key : ∀ m : Fin 2 → EucSpace d,
      iteratedFDeriv ℝ 2 (fun w => u (t • w)) z m = t ^ 2 * iteratedFDeriv ℝ 2 u (t • z) m := by
    intro m
    have h1 : (fun w => u (t • w)) = u ∘ g := rfl
    rw [h1]
    have hw : z ∈ g ⁻¹' ball (0 : EucSpace d) t := hmaps z hz
    rw [← iteratedFDerivWithin_of_isOpen 2 hopen hw,
      g.iteratedFDerivWithin_comp_right hu.1 isOpen_ball.uniqueDiffOn hopen.uniqueDiffOn (hmaps z hz) le_rfl,
      iteratedFDerivWithin_of_isOpen 2 isOpen_ball (hmaps z hz)]
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have := (iteratedFDeriv ℝ 2 u (g z)).map_smul_univ (fun _ => t) m
    simp only [hgapp, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this ⊢
    rw [this]
  unfold euclLaplacian
  simp only [key, ← Finset.mul_sum]
  have h0 := hu.2 (t • z) (hgapp z ▸ hmaps z hz)
  unfold euclLaplacian at h0
  rw [h0, mul_zero]

/-- `l.continuous-killed-green` (b) (65beea4 DP 1490-1497, proof DP 1510-1513, frozen statement `Statement.l_continuous_killed_green`,
second conjunct): let `d ≥ 2`, `r > 0`, `B = 𝔹(0, r)`, and for `y ∈ B` let `h y` be continuous on `B̄`, harmonic in `B`, with boundary
values `𝒢(· - y)`. For `0 < s < t < r`, every `p ∈ B` with `|p| ≥ t` and all `ξ, η ∈ 𝔹̄(0, s)`,
`𝒢(ξ - p) - h p ξ ≤ ((t + s)/(t - s))^d (𝒢(η - p) - h p η)`.

The proof: `h p = imageGreen d r p` on `B̄` (`eq_imageGreen`), so `𝒢(x - p) - h p x = ballGreen d r x p` for `x ∈ B̄`. Since `|p| ≥ t`,
`𝒢_B(·, p)` is positive (`ballGreen_pos`) and harmonic (`ballGreen_isHarmonicR`) in `𝔹(0, t) ⊂ B ∖ {p}`, so `z ↦ 𝒢_B(tz, p)` is positive
and harmonic in `𝔹(0, 1)` (`isHarmonicR_comp_smul_ball`, FILL, and the bridge `isMVHarmonicOn_iff_isHarmonicR`). The Harnack inequality
`t.harnack` (`Continuum.Harnack.harnack`) for it, at `s/t` in place of `r` and at the points `ξ/t, η/t ∈ 𝔹̄(0, s/t)`, gives the bound
with `(1 + s/t)/(1 - s/t) = (t + s)/(t - s)` (FILL). -/
theorem continuous_killed_green_right (d : ℕ) (hd : 2 ≤ d) (r : ℝ) (hr : 0 < r) (h : EucSpace d → EucSpace d → ℝ)
    (hh : ∀ y ∈ Metric.ball (0 : EucSpace d) r, ContinuousOn (h y) (Metric.closedBall 0 r) ∧
      IsHarmonicR d (Metric.ball 0 r) (h y) ∧ ∀ x ∈ Metric.sphere (0 : EucSpace d) r, h y x = contGreen d (x - y)) :
    ∀ s t : ℝ, 0 < s → s < t → t < r → ∀ p ∈ Metric.ball (0 : EucSpace d) r, t ≤ ‖p‖ →
      ∀ ξ ∈ Metric.closedBall (0 : EucSpace d) s, ∀ η ∈ Metric.closedBall (0 : EucSpace d) s,
        contGreen d (ξ - p) - h p ξ ≤ ((t + s) / (t - s)) ^ d * (contGreen d (η - p) - h p η) := by
  intro s t hs hst htr p hp htp ξ hξ η hη
  have hd1 : 1 ≤ d := by omega
  have ht : 0 < t := hs.trans hst
  have hts : 0 < t - s := sub_pos.2 hst
  have hpr : ‖p‖ < r := mem_ball_zero_iff.1 hp
  -- `h p = imageGreen d r p` on `B̄`, so `𝒢(x - p) - h p x = 𝒢_B(x, p)` on `𝔹̄(0, s) ⊂ B̄`
  have hid : ∀ x ∈ closedBall (0 : EucSpace d) s, contGreen d (x - p) - h p x = ballGreen d r x p := fun x hx => by
    rw [eq_imageGreen d hd r hr h hh hp x (closedBall_subset_closedBall (hst.le.trans htr.le) hx)]
    rfl
  rw [hid ξ hξ, hid η hη]
  -- `|p| ≥ t`: `𝔹(0, t) ⊂ B ∖ {p}`, where `𝒢_B(·, p)` is positive and harmonic (part (a))
  have hsub : ball (0 : EucSpace d) t ⊆ ball 0 r \ {p} := fun x hx =>
    ⟨ball_subset_ball htr.le hx, fun hxp => by
      rw [hxp] at hx
      exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 htp)⟩
  have hharm : IsHarmonicR d (ball (0 : EucSpace d) t) (fun x => ballGreen d r x p) :=
    ⟨(ballGreen_isHarmonicR hr hpr).1.mono hsub, fun x hx => (ballGreen_isHarmonicR hr hpr).2 x (hsub hx)⟩
  -- `z ↦ 𝒢_B(tz, p)` on `𝔹(0, 1)`
  have hscal : ∀ z ∈ ball (0 : EucSpace d) 1, t • z ∈ ball (0 : EucSpace d) t := fun z hz => by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_lt_of_lt_one_right ht (mem_ball_zero_iff.1 hz)
  have hMV : IsMVHarmonicOn (ball (0 : EucSpace d) 1) (fun z => ballGreen d r (t • z) p) :=
    (isMVHarmonicOn_iff_isHarmonicR hd1 isOpen_ball).2 (isHarmonicR_comp_smul_ball ht hharm)
  have hpos : ∀ z ∈ ball (0 : EucSpace d) 1, 0 ≤ ballGreen d r (t • z) p := fun z hz =>
    (ballGreen_pos hd hr hpr (ball_subset_ball htr.le (hscal z hz)) (hsub (hscal z hz)).2).le
  -- `t.harnack` with `s/t` in place of `r`, at `ξ/t` and `η/t`
  have hst1 : s / t < 1 := (div_lt_one ht).2 hst
  have hmem : ∀ x ∈ closedBall (0 : EucSpace d) s, t⁻¹ • x ∈ closedBall (0 : EucSpace d) (s / t) := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg ht.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (mem_closedBall_zero_iff.1 hx) ht.le
  have key := Harnack.harnack hd1 hst1 (h := fun z => ballGreen d r (t • z) p) hpos hMV (hmem ξ hξ) (hmem η hη)
  simp only [smul_inv_smul₀ ht.ne'] at key
  have harith : (1 + s / t) / (1 - s / t) = (t + s) / (t - s) := by
    have : t - s ≠ 0 := hts.ne'
    field_simp
  rwa [harith] at key

end LaplacianGrowth.BallGreenContinuous
