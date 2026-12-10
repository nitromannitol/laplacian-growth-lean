import LaplacianGrowth.Book.Statements.RotorExercisesRangeSharp
import LaplacianGrowth.Rotor.ExercisesRangeSharpLimit

/-!
# Proof of the exercise `x.rotor-range-sharp` of `chapter-rotor-basic.tex`

Book pin `65beea4`; the solution is `chapter-solutions.tex` lines 5173-5201. The library proof follows it:
the diamond and its reflecting boundaries for the clockwise rotors (`reflecting`, lines 5174-5176), the proof of
`p.circuitconverse` with `S_n = B(0, n - 1)` (`circuit_edges`, lines 5177-5180), the range of the `n`th circuit
(`circuitRange_eq`, lines 5180-5181), the counts of vertices and edges of the diamond and the circuit length `8n^2`
(`card_dfin`, `card_both`, `card_out`, `card_in`, `incident_encard`, `tt_succ`, lines 5183-5189), `T(n)` and `#R_{T(n)}`
(`three_tt`, `range_ncard`, lines 5190-5195) and the limit (`ratio_tendsto`, `limit_const`, lines 5195-5199).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth.ExercisesRangeSharp

/-- `x.rotor-range-sharp` (line 2478; solution `chapter-solutions.tex` lines 5173-5201): the initial rotors `rho0` (the
edge just before the edges into the smaller diamond) work for all four claims. -/
theorem x_rotor_range_sharp : Statement.x_rotor_range_sharp := by
  refine ⟨rho0, fun n hn => ⟨(circuit_edges n hn).1, circuitRange_eq hn⟩, ⟨6, fun n hn => time_bound hn⟩,
    ⟨3, fun n hn => range_bound hn⟩, ratio_tendsto⟩

end LaplacianGrowth.Book
