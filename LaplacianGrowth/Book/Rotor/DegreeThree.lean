import LaplacianGrowth.Rotor.DegreeThree
import LaplacianGrowth.Book.Statements.Rotor

/-!
# `chapter-rotor-basic.tex`: rotor walk on graphs of maximum degree three

Book statement, proved from the library (`LaplacianGrowth.Rotor.DegreeThree`).
-/

universe u

namespace LaplacianGrowth.Book

open LaplacianGrowth Digraph

/-- `c.degree-three-recurrence`. -/
theorem c_degree_three_recurrence : Statement.c_degree_three_recurrence.{u} :=
  fun G hs hsym hc _ h3 => G.degree_three_recurrence hs hsym hc h3

end LaplacianGrowth.Book
