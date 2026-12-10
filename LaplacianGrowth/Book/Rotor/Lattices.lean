import LaplacianGrowth.Rotor.MirrorCoupling
import LaplacianGrowth.Rotor.CycleLemma
import LaplacianGrowth.Rotor.DirectedRecurrence
import LaplacianGrowth.Rotor.QuantRecurrence
import LaplacianGrowth.Book.Rotor.Layer
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the directed lattices

Book statements, proved from the library (`LaplacianGrowth.Rotor.MirrorCoupling`, `LaplacianGrowth.Rotor.CycleLemma`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth

/-- `l.mirror-rotor-coupling`. -/
theorem l_mirror_rotor_coupling : Statement.l_mirror_rotor_coupling :=
  fun L n w => mirror_rotor_coupling L n w

/-- `l.cycle`. -/
theorem l_cycle : Statement.l_cycle :=
  fun L ω a m Λ hm hc hd hn t ht => l_cycle_lib L ω a m Λ hm hc hd hn t ht

/-- `t.directed-recurrent`. -/
theorem t_directed_recurrent : Statement.t_directed_recurrent :=
  fun L => t_directed_recurrent_lib t_layer L

/-- `t.quant-recurrence`. -/
theorem t_quant_recurrence : Statement.t_quant_recurrence :=
  t_quant_recurrence_lib t_layer

end LaplacianGrowth.Book
