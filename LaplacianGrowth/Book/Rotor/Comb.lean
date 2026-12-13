import LaplacianGrowth.Rotor.CombCircuits
import LaplacianGrowth.Rotor.CombConcentration
import LaplacianGrowth.Rotor.CombDiamond
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: the comb in `ℤ^d`

Book statements, proved from the library (`LaplacianGrowth.Rotor.CombCircuits`, `LaplacianGrowth.Rotor.CombDiamond`).
-/

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `l.comb-circuits` (65beea4 lines 2160-2178, proof 2180-2201). -/
theorem l_comb_circuits : Statement.l_comb_circuits :=
  fun _ _ G hG ρ n _ hF => comb_circuits G hG ρ n hF

/-- `l.comb-concentration`. -/
theorem l_comb_concentration : Statement.l_comb_concentration :=
  comb_concentration

/-- `t.comb-diamond`. -/
theorem t_comb_diamond : Statement.t_comb_diamond :=
  fun d hd a ha => comb_diamond d hd a ha

/-- `c.comb-range-growth` (65beea4 statement lines 2387-2400, proof lines 2402-2418; `comb_range_growth`). -/
theorem c_comb_range_growth : Statement.c_comb_range_growth :=
  fun d hd G hG hH => comb_range_growth d hd G hG hH

end LaplacianGrowth.Book
