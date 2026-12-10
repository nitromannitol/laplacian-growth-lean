import LaplacianGrowth.Divisible.ExercisesThoroughFinite
import LaplacianGrowth.Divisible.ExercisesThoroughOrder
import LaplacianGrowth.Divisible.ExercisesThoroughJump
import LaplacianGrowth.Book.Statements.DivisibleSandpileExercisesThorough

/-!
# Two exercises of `chapter-divisible-sandpile.tex`: `x.subset-thorough` and `x.jump`

Book statements, proved from the library (`LaplacianGrowth.Divisible.ExercisesThorough*`) on the routes of the
solutions (`chapter-solutions.tex`, lines 4668-4734 and 4736-4764, book pin `65beea4`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `x.subset-thorough`. Part (a) for sequences and for rounds of parallel toppling, then part (b): the odometer of
a sequence that topples only vertices of `V_*` is the same for every order, and is the odometer of parallel toppling
on `V_*`. -/
theorem x_subset_thorough : Statement.x_subset_thorough.{u} := by
  intro V _ G hsimple hsymm hc _ σ
  exact ⟨fun v hfin hne x => Rounds.divOdometerLim_lt_top_of_finite G hsimple hsymm hc σ v hfin hne x,
    fun A hfin hne x => Rounds.iSup_roundOdometer_lt_top G hsimple hsymm hc σ A hfin hne x,
    fun v hfin hne hv =>
      ⟨fun v' hsame hv' x => Rounds.divOdometerLim_eq_of_same G hsimple hsymm hc σ v v' hfin hne hv hsame hv' x,
        fun x => Rounds.divOdometerLim_eq_inside G hsimple hsymm hc σ v hfin hne hv x⟩⟩

/-- `x.jump`. The function `t ↦ U_t^σ(v)` is nondecreasing and right-continuous with `U_0^σ(v) = 0` (`d.toppling`
(i)), increases only by jumps (ii), and has no decreasing sequence of jump times ((iii) with `v_i = v`). -/
theorem x_jump : Statement.x_jump.{u} := by
  intro V _ G _ _ _ _ U hU σ v
  exact PureJump.exists_jump_representation (F := fun t => U t v σ) (hU.mono v σ) (hU.rightCont v σ) (hU.zero v σ)
    (hU.jump v σ) fun ⟨τ, hτ, hdisc⟩ => hU.noBackwardChain σ ⟨fun _ => v, τ, hτ, hdisc, fun _ => Or.inl rfl⟩

end LaplacianGrowth.Book
