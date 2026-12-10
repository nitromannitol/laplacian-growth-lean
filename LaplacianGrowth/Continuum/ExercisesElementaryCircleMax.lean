import LaplacianGrowth.Continuum.Planar
import LaplacianGrowth.Continuum.MinimumPrinciple
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# The maximum principle for the real part of a polynomial on the unit disk (Exercise `x.circleproduct` (a))

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.circleproduct` (line 2665); solution in
`chapter-solutions.tex`, lines 1129-1150 (book pin `65beea4`). This file has the step of lines 1133-1135: "Applying the
maximum principle to the real part of `p`, which has value `1` at the origin, there is a point `z` on the unit circle
with `Re p(z) ≥ 1`". The real part of a holomorphic function is harmonic (`Planar.isMVHarmonicOn_re`, book lines
379-389), and the maximum principle is the library's `minimumPrinciple_attained` (`l.minimumprinciple` (a): the minimum
over the closed disk is attained on the circle) on the unit disk of `ℝ² = ℂ` (`Planar.planarEquiv`), for the
superharmonic function `-Re p`.
-/

open Set Metric Topology MeasureTheory

namespace LaplacianGrowth.Continuum.ExercisesElementary

open LaplacianGrowth.Continuum.Planar

/-- Solution of `x.circleproduct` (a), lines 1133-1135: a polynomial `p` with `p(0) = 1` has a point `w` of the unit
circle with `Re p(w) ≥ 1` ("applying the maximum principle to the real part of `p`, which has value `1` at the
origin"). `Re p` is harmonic (`Planar.isMVHarmonicOn_re`; FILL, used tacitly by the solution, with the identification
`ℝ² = ℂ` of line 379). The maximum principle (`minimumPrinciple_attained`, `l.minimumprinciple` (a), for `-Re p` on the
unit disk) gives a point `w` of the circle with `Re p ≤ Re p(w)` on the closed disk, in particular
`1 = Re p(0) ≤ Re p(w)`. -/
theorem exists_one_le_re_eval (P : Polynomial ℂ) (h0 : P.eval 0 = 1) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ 1 ≤ (P.eval w).re := by
  have hcP : Continuous fun z : ℂ => (P.eval z).re := Complex.continuous_re.comp P.continuous
  -- `Re p` is harmonic on `ℂ = ℝ²`
  have hharm : IsMVHarmonicOn (univ : Set ℂ) (fun z => (P.eval z).re) :=
    isMVHarmonicOn_re (φ := fun z => P.eval z) isOpen_univ P.differentiable.differentiableOn
  have hharm2 : IsMVHarmonicOn (univ : Set (EucSpace 2)) (fun x => (P.eval (planarEquiv.symm x)).re) := by
    have h := (isMVHarmonicOn_planarEquiv_image_iff (Ω := univ)).2 hharm
    rw [image_univ_of_surjective planarEquiv.surjective] at h
    exact h
  have hc2 : Continuous fun x : EucSpace 2 => -(P.eval (planarEquiv.symm x)).re :=
    (hcP.comp planarEquiv.symm.continuous).neg
  have h0mem : (0 : EucSpace 2) ∈ closure (ball (0 : EucSpace 2) 1) := subset_closure (mem_ball_self one_pos)
  -- the maximum principle on the unit disk: the minimum of `-Re p` is attained on the circle
  obtain ⟨y, hy, hmin⟩ := minimumPrinciple_attained (d := 2) (by norm_num) Metric.isBounded_ball isOpen_ball
    (u := fun x => ((-(P.eval (planarEquiv.symm x)).re : ℝ) : EReal)) (fun _ _ => EReal.coe_ne_bot _)
    ((continuous_coe_real_ereal.comp hc2).lowerSemicontinuous.lowerSemicontinuousOn _)
    (hharm2.neg.isSuperharmonicOn.mono (subset_univ _)) ⟨0, h0mem⟩
  rw [frontier_ball (0 : EucSpace 2) one_ne_zero, mem_sphere_zero_iff_norm] at hy
  refine ⟨planarEquiv.symm y, by rw [LinearIsometryEquiv.norm_map, hy], ?_⟩
  have key := hmin 0 h0mem
  rw [EReal.coe_le_coe_iff, LinearIsometryEquiv.map_zero, h0, Complex.one_re] at key
  linarith

end LaplacianGrowth.Continuum.ExercisesElementary
