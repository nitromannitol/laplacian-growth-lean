import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesElementary
import LaplacianGrowth.Continuum.ExercisesElementaryCalculus
import LaplacianGrowth.Continuum.ExercisesElementaryEarnshaw
import LaplacianGrowth.Continuum.ExercisesElementaryCircle
import LaplacianGrowth.Continuum.ExercisesElementaryOneDim

/-!
# Five elementary exercises of the chapter on continuous potential theory (book pin `65beea4`)

The Book statements of the exercises `x.boundedhessian`, `x.derivation-of-green`, `x.earnshaw`, `x.circleproduct` and
`x.superharmonicinonedimension` of `chapter-continuous-potential-theory.tex` (statements in
`LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesElementary`), proved from the library on the routes of the
solutions in `chapter-solutions.tex` (`LaplacianGrowth.Continuum.ExercisesElementaryCalculus`, `...Earnshaw`, `...Circle`,
`...OneDim`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum LaplacianGrowth.Continuum.ExercisesElementary

/-- `x.boundedhessian` (65beea4 line 2622; solution lines 1078-1091,
`ExercisesElementary.le_half_norm_sq_of_hessian_le`): if `f ≥ 0` is `C²` on `𝔹(0, 1)`, `f(0) = 0` and `D²f ≤ I`, then
`f(x) ≤ |x|²/2`. The origin is a minimum, so `∇f(0) = 0`; Taylor's formula with integral remainder along `t ↦ tx` and the
bound on the Hessian give the claim. -/
theorem x_boundedhessian : Statement.x_boundedhessian :=
  fun _ _ _ hf hnn h0 hH _ hx => le_half_norm_sq_of_hessian_le hf hnn h0 hH hx

/-- `x.derivation-of-green` (65beea4 line 2633; solution lines 1093-1106): for `f ∈ C²(0, ∞)` and `d ≥ 2`, `f(|x|²)` is
harmonic off the origin if and only if `2s f''(s) + d f'(s) = 0` (`ExercisesElementary.isMVHarmonicOn_comp_sq_iff`), if and
only if `f'(s) = c s^{-d/2}` (`ExercisesElementary.radial_ode_iff`); integrating, `f = c₁ log s + c₂` for `d = 2`
(`ExercisesElementary.eq_log_of_deriv_eq`) and `f = c₃ s^{-(d-2)/2} + c₄` for `d ≥ 3`
(`ExercisesElementary.eq_rpow_of_deriv_eq`); together `ExercisesElementary.derivation_of_green`. -/
theorem x_derivation_of_green : Statement.x_derivation_of_green :=
  derivation_of_green

/-- `x.earnshaw` (65beea4 line 2654; solution lines 1108-1127, `ExercisesElementary.not_isLocalMin_sum_contGreen`): the
energy of the `i`-th charge in the field of the others, `x ↦ q_i ∑_{j ≠ i} q_j G(x - y_j)`, has no local minimum at
`y_i`. It is harmonic and real analytic off the other charges; a local minimum would make it constant near `y_i` (strong
minimum principle), hence constant off the other charges (analytic continuation), and it is unbounded near each of
them. -/
theorem x_earnshaw : Statement.x_earnshaw :=
  fun _ hd _ _ q y hy i hqi ⟨_, hki, hqk⟩ => not_isLocalMin_sum_contGreen hd q y hy i hqi hki hqk

/-- `x.circleproduct` (65beea4 line 2665; solution lines 1129-1150): for `n ≥ 1` points `z_k` on the unit circle there is
`w` on the circle with `∏ |w - z_k| ≥ 1` (`ExercisesElementary.exists_one_le_prod_norm_sub`, maximum principle), even
`≥ 2` (`ExercisesElementary.exists_two_le_prod_norm_sub`, averaging over the `n`-th roots of unity), and for the roots
of unity the product is at most `2` on the circle (`ExercisesElementary.prod_norm_sub_rootsOfUnity_le`), with equality
when `w^n = -1` (`ExercisesElementary.rootsOfUnity_prod_norm_sub_sharp`). -/
theorem x_circleproduct : Statement.x_circleproduct :=
  fun _ hn => ⟨exists_one_le_prod_norm_sub hn, exists_two_le_prod_norm_sub hn, prod_norm_sub_rootsOfUnity_le hn⟩

/-- `x.superharmonicinonedimension` (65beea4 line 2701; solution lines 1250-1273): a lower semicontinuous superharmonic
function on `ℝ` lies above its chords (minimum principle), so it is concave; it is finite everywhere
(`ExercisesElementary.ne_top_of_isSuperharmonicOn`), continuous (`ExercisesElementary.continuous_of_isSuperharmonicOn`) and
differentiable off a countable set (`ExercisesElementary.countable_not_differentiableAt_toReal`). The function `-|x|` is
superharmonic and not differentiable at the origin (`ExercisesElementary.isSuperharmonicOn_neg_abs`,
`ExercisesElementary.not_differentiableAt_neg_abs`). -/
theorem x_superharmonicinonedimension : Statement.x_superharmonicinonedimension := by
  unfold Statement.x_superharmonicinonedimension
  refine ⟨fun u hu hlsc => ⟨ne_top_of_isSuperharmonicOn hu hlsc, continuous_of_isSuperharmonicOn hu hlsc,
    countable_not_differentiableAt_toReal hu hlsc⟩, fun x => ((-|x| : ℝ) : EReal), isSuperharmonicOn_neg_abs, ?_,
    fun _ => EReal.coe_ne_top _, 0, not_differentiableAt_neg_abs⟩
  exact (continuous_coe_real_ereal.comp continuous_abs.neg).lowerSemicontinuous

end LaplacianGrowth.Book
