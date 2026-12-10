import LaplacianGrowth.Potential.GreenAsymptoticsGamma
import LaplacianGrowth.Potential.GreenAsymptoticsSymmetry
import LaplacianGrowth.Potential.GreenAsymptoticsLog
import LaplacianGrowth.Potential.GreenAsymptoticsPlane
import LaplacianGrowth.Potential.GreenAsymptoticsSpace
import LaplacianGrowth.Potential.GreenContinuumIntegral

/-!
# `t.greenasymp`: the lattice side

`chapter-discrete-potential-theory.tex` (pin `65beea4`), section `s.green-asymptotics` (lines 2152-2374), proof of `t.greenasymp` (lines 2300-2374).
`eq:continuum-partial-integral` is `GreenContinuum.continuum_partial_integral` (`Potential/GreenContinuumIntegral.lean`,
book 2254-2283); `greenasymp_ge_three` puts the two halves together for `d ≥ 3`.

* `GreenAsymptoticsGamma`: stage G, the estimates on `γ(θ)` and `eq:green-integrand-error` (book 2303-2321).
* `GreenAsymptoticsSymmetry`: stage S, the symmetries of the lattice and the reduction to the maximal last coordinate (book 2301-2302, 2156-2158).
* `GreenAsymptoticsLog`, `GreenAsymptoticsPlane`: stage D2, the planar case (book 2246-2253); the theorem `greenasymp_two`.
* `GreenAsymptoticsSpace`: stage D3E, `d = e + 1 ≥ 3` (book 2323-2335): `green_sub_continuum_le`, its version for all `x` with `|x| ≥ 1` after the reduction S
  (`green_sub_continuum_le_norm`), and the assembly `greenasymp_ge_three_of_continuum` from `eq:continuum-partial-integral` as a hypothesis.
-/

namespace LaplacianGrowth.GreenAsymptotics

/-- `t.greenasymp` for `d = e + 1 ≥ 3` (book 2323-2335): the lattice-continuum comparison
`greenasymp_ge_three_of_continuum` with `eq:continuum-partial-integral` (`GreenContinuum.continuum_partial_integral`,
book 2254-2283). -/
theorem greenasymp_ge_three (e : ℕ) (he : 2 ≤ e) :
    ∃ C R : ℝ, ∀ x : Fin (e + 1) → ℤ, R ≤ zdNorm x →
      |zdGreen (e + 1) x - greenConstAd (e + 1) * zdNorm x ^ (2 - ((e + 1 : ℕ) : ℝ))| ≤
        C * zdNorm x ^ (-((e + 1 : ℕ) : ℝ)) :=
  greenasymp_ge_three_of_continuum e he fun u m hm =>
    GreenContinuum.continuum_partial_integral e he u m hm

end LaplacianGrowth.GreenAsymptotics

/-! Moved from `Growth/IDLA/TrenchesSymmetry.lean` (shared by several modules). -/

namespace LaplacianGrowth.IDLA.Trenches

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- A hitting time is infinite exactly when the path never enters the set. -/
theorem hitTime_eq_top_iff {V : Type*} (A : Set V) (p : ℕ → V) : Digraph.hitTime A p = ⊤ ↔ ∀ j, p j ∉ A := by
  constructor
  · intro h j hj
    have := Digraph.hitT_le_of_mem A p j hj
    rw [h] at this
    exact absurd this (by simp)
  · intro h
    unfold Digraph.hitTime
    simp [h]

end

end LaplacianGrowth.IDLA.Trenches
