import LaplacianGrowth.Continuum.LscExercises
import LaplacianGrowth.Book.Statements.ContinuousPotentialExercisesLsc

/-!
# The exercises on lower semicontinuity (book pin `65beea4`, `chapter-continuous-potential-theory.tex`)

The Book statements of the exercises `x.liminf`, `x.openhalfline`, `x.lowersemiinfimumattained`, `x.supremumoflsc` and
`x.supremumofcontinuous` (chapter lines 2148-2184; solutions `chapter-solutions.tex`, lines 126-202), proved from the
library (`LaplacianGrowth.Continuum.LscExercises`) by the solutions' arguments, and the bridge between Mathlib's lower
semicontinuity and the book's definition by sequences (chapter line 125).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth LaplacianGrowth.Continuum

/-- Chapter line 125 (65beea4; `LaplacianGrowth.Continuum.LscExercises.lowerSemicontinuousWithinAt_iff_seq`): Mathlib's
lower semicontinuity at a point is the book's definition by sequences. -/
theorem bridge_lowerSemicontinuousWithinAt_iff_seq : Statement.bridge_lowerSemicontinuousWithinAt_iff_seq :=
  fun _ _ _ _ _ _ => LscExercises.lowerSemicontinuousWithinAt_iff_seq

/-- `x.liminf` (65beea4 chapter line 2148; solution lines 126-140): the first half is
`LscExercises.exists_nhds_of_seq_le_liminf` (lines 127-130) and the second half is
`LscExercises.seq_le_liminf_of_forall_nhds` (lines 132-139).
DIFFERENCE OF FORM (E-036): the solution chooses "`x_n ∈ 𝔹(x,1/n)`" (lines 128-129),
`n ≥ 1`; sequences in Lean are indexed by `ℕ` from `0`, so the points are taken in `𝔹(x, 1/(n+1)) ∩ Ω`, `n ≥ 0` (the
same sequence, reindexed; `∩ Ω` because `u` is only considered on `Ω`). -/
theorem x_liminf : Statement.x_liminf :=
  fun _ _ _ hΩ _ _ hx =>
    ⟨fun h _ hε => LscExercises.exists_nhds_of_seq_le_liminf hΩ hx h hε,
      fun h _ _ hlim => LscExercises.seq_le_liminf_of_forall_nhds
        (fun ε hε => let ⟨U, _, hU, hUu⟩ := h ε hε; ⟨U, hU, hUu⟩) hlim⟩

/-- `x.openhalfline` (65beea4 chapter line 2159; solution lines 142-153; `LscExercises.openhalfline`).
DIFFERENCE OF FORM (E-035): the solution argues with the book's definition of lower
semicontinuity by sequences (chapter line 125); the statement uses Mathlib's `LowerSemicontinuousWithinAt`, which has
no sequences in it, so the definition by sequences is reached through the bridge
`LscExercises.lowerSemicontinuousWithinAt_iff_seq`. -/
theorem x_openhalfline : Statement.x_openhalfline :=
  fun _ _ _ hΩ _ _ => LscExercises.openhalfline hΩ

/-- `x.lowersemiinfimumattained` (65beea4 chapter line 2165; solution lines 155-165;
`LscExercises.exists_eq_iInf_of_isCompact`), the successor statement: the infimum is attained (lines 156-163), and in
particular it is `> -∞` (lines 163-164, `LscExercises.iInf_ne_bot_of_eq`).
DIFFERENCE OF FORM (E-035): the solution argues with the book's definition of lower
semicontinuity by sequences (chapter line 125); the statement uses Mathlib's `LowerSemicontinuousWithinAt`, which has
no sequences in it, so the definition by sequences is reached through the bridge
`LscExercises.lowerSemicontinuousWithinAt_iff_seq`. -/
theorem x_lowersemiinfimumattained_v2 : Statement.x_lowersemiinfimumattained_v2 :=
  fun _ _ _ hK hne _ hbot hu => LscExercises.exists_eq_iInf_of_isCompact hK hne hbot hu

/-- `x.lowersemiinfimumattained` (65beea4 chapter line 2165; solution lines 155-165): the first conjunct of
`x_lowersemiinfimumattained_v2`.
DIFFERENCE OF FORM (E-035): the solution argues with the book's definition of lower
semicontinuity by sequences (chapter line 125); the statement uses Mathlib's `LowerSemicontinuousWithinAt`, which has
no sequences in it, so the definition by sequences is reached through the bridge
`LscExercises.lowerSemicontinuousWithinAt_iff_seq`. -/
theorem x_lowersemiinfimumattained : Statement.x_lowersemiinfimumattained :=
  fun d hd K hK hne u hbot hu => (x_lowersemiinfimumattained_v2 d hd K hK hne u hbot hu).1

/-- `x.supremumoflsc` (65beea4 chapter line 2171; solution lines 167-175;
`LscExercises.lowerSemicontinuousWithinAt_biSup_seq`).
DIFFERENCE OF FORM (E-035): the solution argues with the book's definition of lower
semicontinuity by sequences (chapter line 125); the statement uses Mathlib's `LowerSemicontinuousWithinAt`, which has
no sequences in it, so the definition by sequences is reached through the bridge
`LscExercises.lowerSemicontinuousWithinAt_iff_seq`. -/
theorem x_supremumoflsc : Statement.x_supremumoflsc :=
  fun _ _ _ _ _ _ _ _ _ h => LscExercises.lowerSemicontinuousWithinAt_biSup_seq h

/-- `x.supremumofcontinuous` (65beea4 chapter line 2177; solution lines 177-202; `LscExercises.exists_family`): the
solution's argument proves both parts and does not use compactness; (a) is (b) for the real function `u` read in
`ℝ ∪ {+∞}`.
DIFFERENCE OF FORM (E-037): "Let `ψ = arctan ∘ u`, with `arctan(+∞) = π/2`" (line 179)
and "choose `δ>0` with `ψ ≥ ψ(x)-ε` on `K ∩ 𝔹(x,δ)`" (lines 187-189). A Lean function `u` to `[-∞, +∞]` is total, so
`LscExercises.arctanE` also has a value at `-∞` (`-π/2`), never used on `K`, where `u > -∞`; and the `δ` is read off
Mathlib's definition of lower semicontinuity within `K` (`LscExercises.exists_delta`), the solution citing no lemma
for it.
DIFFERENCE OF FORM (E-052): the solution's `f_n(x) = inf_{y ∈ K} {ψ(y) + n|x - y|}`, `n ≥ 1` (lines 182-187), is
`LscExercises.fSeq`: the infimum is `ciInf` in ℝ, whose side conditions are nonempty `K` and the printed lower bound
`-π/2` (`LscExercises.fSeq_bddBelow`); `n = 0` is defined but not used.
DIFFERENCE OF FORM (E-035): the solution argues with the book's definition of lower
semicontinuity by sequences (chapter line 125); the statement uses Mathlib's `LowerSemicontinuousWithinAt`, which has
no sequences in it, so the definition by sequences is reached through the bridge
`LscExercises.lowerSemicontinuousWithinAt_iff_seq` (here for the contradiction with lower semicontinuity at `x`,
lines 194-195, in `LscExercises.le_of_tendsto_seq`). -/
theorem x_supremumofcontinuous : Statement.x_supremumofcontinuous :=
  ⟨fun _ _ _ _ _ hu => LscExercises.exists_family hu (fun _ _ => EReal.coe_ne_bot _),
    fun _ _ _ _ hbot hu => LscExercises.exists_family hu hbot⟩

end LaplacianGrowth.Book
