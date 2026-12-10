import LaplacianGrowth.Rotor.StoppedOdometer
import LaplacianGrowth.Rotor.FiniteBallLimit
import LaplacianGrowth.Rotor.SchrammBound
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the finite and the infinite experiment

Book statements, proved from the library (`LaplacianGrowth.Rotor.StoppedOdometer`, `LaplacianGrowth.Rotor.SchrammBound`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `t.schramm-rotor-bound`. -/
theorem t_schramm_rotor_bound : Statement.t_schramm_rotor_bound.{u} :=
  fun G hc hnt hlf o ρ => @Digraph.schramm_rotor_bound _ _ G hc hnt hlf o ρ

/-- `l.rotor-stopped-odometer`. -/
theorem l_rotor_stopped_odometer : Statement.l_rotor_stopped_odometer.{u} :=
  fun G hc _ hlf o ρ n r _ _ x => G.expDepartures_finite_le hc hlf o r ρ n x

/-- `l.rotor-local-stabilization`. -/
theorem l_rotor_local_stabilization : Statement.l_rotor_local_stabilization.{u} :=
  fun G hc _ hlf o ρ n K hK => G.so_local_stab hc hlf o ρ n K hK

/-- `l.rotor-finite-ball-limit`. -/
theorem l_rotor_finite_ball_limit : Statement.l_rotor_finite_ball_limit.{u} :=
  fun G hc _ hlf o ρ n _ => G.fb_main hc hlf o ρ n

end LaplacianGrowth.Book
