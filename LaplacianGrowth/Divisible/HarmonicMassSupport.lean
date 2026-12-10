import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.OdometerSupport

/-!
# `l.divsand-harmonic-mass` without a hypothesis on the support of the odometer

`divisible-foundations.tex` (book pin `65beea4`), lemma `l.divsand-harmonic-mass` (line 291), proof lines 301-313:
the finiteness of the support of `u_∞` (lines 302-303) and then the summation by parts
(`finsum_divFinal_sub_mul_eq_zero`, `Divisible/HarmonicMass.lean`).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `l.divsand-harmonic-mass` (book `65beea4` line 291; proof lines 301-313): if `σ` has finite support and
stabilizes, then `∑_v (σ_∞(v) - σ(v)) h(v) = 0` for every `h` harmonic on `{u_∞ > 0}`. "Since the support of `u_∞` is
finite (trivially if `V` is finite, and by Lemma l.odom-support(ii) otherwise)" (lines 302-303): the two cases, the
second by `divStabilizes_of_finite_support` (`l.odom-support` (ii)); then the summation by parts of lines 303-312,
`finsum_divFinal_sub_mul_eq_zero`. -/
theorem finsum_divFinal_sub_mul_eq_zero_of_support_finite (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V)
    (hv : IsThorough v) (h : V → ℝ) (hh : ∀ x, 0 < G.divOdometerLim σ v x → G.laplacian h x = 0) :
    ∑ᶠ x, (G.divFinal σ v x - σ x) * h x = 0 := by
  have hfin : {x | 0 < G.divOdometerLim σ v x}.Finite := by
    rcases finite_or_infinite V with hV | hV
    · exact Set.toFinite _
    · exact (G.divStabilizes_of_finite_support hsimple hsymm hc σ hσ).2 v hv
  exact G.finsum_divFinal_sub_mul_eq_zero hsimple hsymm σ v hfin h hh

end LaplacianGrowth.Digraph
