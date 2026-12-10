import LaplacianGrowth.Growth.DivisibleScaling.FiniteSourceTopplings
import LaplacianGrowth.Growth.DivisibleScaling.PointSourceObstacle
import LaplacianGrowth.Growth.DivisibleScaling.DivSandCirc
import LaplacianGrowth.Growth.DivisibleScaling.OdomQuadratic
import LaplacianGrowth.Growth.DivisibleScaling.AbelianBallBounds
import LaplacianGrowth.Book.Statements.DivisibleScaling

/-!
# Divisible sandpile scaling (`chapter-divisible-zd-scaling.tex`, book `65beea4`)

Book statements of the chapter, proved from the library (`LaplacianGrowth/Growth/DivisibleScaling/`).

`l_finite_source_topplings_v2` is the lemma `l.finite-source-topplings` at book pin `65beea4`, where (ii) reads "every
sequence of legal topplings has length at most `n³/(2d)`" (line 435) and the proof of (ii) is lines 459-466. The library
section `DivisibleScaling.FiniteSourceTopplings` (`Growth/DivisibleScaling/FiniteSourceTopplings.lean`) proves this (ii)
by the printed proof, one declaration per printed sentence, and every line number in that section is a line of the
chapter file at `65beea4`. The last printed step (line 466, the inequality
`M_t ≤ ∑_{w ∈ W} σ_t(w)|w|²`) does not hold; it is replaced by the correction of erratum E-075 (the declarations marked
ROUTE DEVIATION (erratum E-075)). (i) and (iii) are unchanged in the book and are taken from the library as for
`l_finite_source_topplings`. Objects, as in `Growth/DivisibleScaling/FiniteSourceTopplings.lean`: the sandpile
`n δ₀` is `zdSandpile (Pi.single 0 (n : ℤ))`, a finite sequence of topplings is a list `l` of sites, `W` is
`(l.map Subtype.val).toFinset`, the number of grains at `x` at the end is `toppleList` at `x`, `|x|²` is `sqNorm x`, and
distances from `0` are bounded through the `ℓ¹` norm `∑ᵢ |xᵢ|`.
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.finite-source-topplings` (book lines 425-438, proof 440-483): from `n` grains at the origin, (i) the grains left
on a set of toppled sites are at least its number of internal edges (lines 431-434, proof 441-448), (ii) every legal
sequence is finite, (iii) two finite sequences of legal topplings that both end in stable sandpiles topple each site
the same number of times (line 436; proof lines 469-482: `g_t ≤ f` by induction on `t`, the site `z` toppled at time
`t` has `g_{t-1}(z) < f(z)`, then symmetry; library `DivisibleScaling.zdCnt_le_of_isStable`, `zdCnt_eq_of_isStable`).
Library: `DivisibleScaling.finite_source_topplings`. Part (ii) is the statement printed at `2b6269b`: at `65beea4`
(line 435) part (ii) bounds the length by `n^3/(2d)`; the successor is `l_finite_source_topplings_v2`, whose (ii) has
this statement as its second conjunct (erratum E-075 for the printed proof of (ii), lines 459-466). -/
theorem l_finite_source_topplings : Statement.l_finite_source_topplings :=
  fun _d hd n hn => DivisibleScaling.finite_source_topplings hd n hn

/-- `l.finite-source-topplings` at book pin `65beea4` (statement lines 425-438, proof lines 440-483): from `n` grains at
the origin, (i) the grains left on a set of toppled sites are at least its number of internal edges (proof lines
441-448), (ii) every sequence of legal topplings has length at most `n³/(2d)` (proof lines 459-466), (iii) two
stabilizing legal sequences topple each site equally often (proof lines 469-482). (i) and (iii) are unchanged from the
earlier pin. Library: `DivisibleScaling.finite_source_topplings_v2`. (ii) is
`DivisibleScaling.FiniteSourceTopplings.two_mul_length_le_cube` for a finite sequence, by the printed proof with the
last step corrected (ROUTE DEVIATION (erratum E-075), marked at that declaration), and
`DivisibleScaling.FiniteSourceTopplings.no_infinite_legal_sequence` for an infinite sequence. -/
theorem l_finite_source_topplings_v2 : Statement.l_finite_source_topplings_v2 :=
  fun _d hd n hn => DivisibleScaling.finite_source_topplings_v2 hd n hn

/-- `l.pointsourceobstacle` (book lines 192-213, proof 226-266): the obstacle `γ` of a point source against the
reference constant `γ_r`: (i) the quadratic lower bound away from the origin, (ii) a bound in the annulus of width `b`
about the sphere of radius `r`, (iii) the weaker quadratic lower bound `(r - |x|)²/(8d) - C` at every site. Library:
`DivisibleScaling.pointsourceobstacle`. -/
theorem l_pointsourceobstacle : Statement.l_pointsourceobstacle :=
  fun _d hd => DivisibleScaling.pointsourceobstacle hd

/-- `t.divsandcirc` (book lines 85-111, proof 269-352): the divisible sandpile from `m δ₀` topples every site of
`𝔹^∙_{r-c}` and its occupied set lies in `𝔹^∙_{r+c}`, and on `𝔹^∙_{r+c}` its odometer is given by
`eq:pointsourceodomest` up to a constant depending only on `d`. Library: `DivisibleScaling.divsandcirc`. -/
theorem t_divsandcirc : Statement.t_divsandcirc :=
  fun _d hd => DivisibleScaling.divsandcirc hd

/-- `p.divsandodomquadraticgrowth` (book lines 357-369, proof 371-380): the odometer of the divisible sandpile from
`m δ₀` satisfies `u_∞(x) ≥ (r - |x|)²/2 - C` on `𝔹^∙_r ∖ 𝔹^∙_{r/3}`, with `C` depending only on `d`. Library:
`DivisibleScaling.divsandodomquadraticgrowth`. -/
theorem p_divsandodomquadraticgrowth : Statement.p_divsandodomquadraticgrowth :=
  fun _d hd => DivisibleScaling.divsandodomquadraticgrowth hd

/-- `p.abelian-ball-bounds` (book lines 488-497, proof 499-632): for `0 < a < d`, the set `S_n` of sites that topple when the
abelian sandpile with `n` grains at `0` stabilizes satisfies `𝔹_{(2d-1)^{-1/d} r - c} ⊆ S_n ⊆ 𝔹_{a^{-1/d} r + C}`. The proof uses
`t.divsandcirc`. Library: `DivisibleScaling.abelian_ball_bounds`. -/
theorem p_abelian_ball_bounds : Statement.p_abelian_ball_bounds :=
  DivisibleScaling.abelian_ball_bounds t_divsandcirc

end LaplacianGrowth.Book
