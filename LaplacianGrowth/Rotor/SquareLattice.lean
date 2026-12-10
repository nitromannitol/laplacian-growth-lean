import LaplacianGrowth.Rotor.Basic

/-!
# The square lattice with the clockwise rotor mechanism

Book `chapter-rotor-basic.tex` at `65beea4`, line 76 and `t.square-recurrence` (line 1990).
-/

namespace LaplacianGrowth

/-- The square lattice `ℤ^2` with the clockwise rotor mechanism (`chapter-rotor-basic.tex` line 76, "north, east, south, west"):
the out-edges of `x` are numbered `0, 1, 2, 3` and lead to `x + (0, 1)`, `x + (1, 0)`, `x + (0, -1)`, `x + (-1, 0)`. -/
def squareClockwise : Digraph (Fin 2 → ℤ) where
  deg _ := 4
  head x k := x + (![![0, 1], ![1, 0], ![0, -1], ![-1, 0]] : Fin 4 → Fin 2 → ℤ) k

/-- Sanity: `squareClockwise` is a simple digraph whose edges are the lattice edges, and `deg = 4`. -/
example : squareClockwise.IsSimple ∧ (∀ x y, squareClockwise.Adj x y ↔ ∑ i, |x i - y i| = 1) ∧
    ∀ x, squareClockwise.deg x = 4 := by
  refine ⟨⟨?_, ?_⟩, ?_, fun _ => rfl⟩
  · intro v i h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases i <;> simp [squareClockwise] at h0 h1
  · intro v i j hij
    fin_cases i <;> fin_cases j <;> simp [squareClockwise, funext_iff, Fin.forall_fin_two] at hij ⊢
  · intro x y
    constructor
    · rintro ⟨k, rfl⟩
      fin_cases k <;> simp [squareClockwise, Fin.sum_univ_two]
    · intro h
      simp only [Fin.sum_univ_two] at h
      have hc : (x 0 - y 0 = 1 ∧ x 1 = y 1) ∨ (x 0 - y 0 = -1 ∧ x 1 = y 1) ∨ (x 0 = y 0 ∧ x 1 - y 1 = 1) ∨
          (x 0 = y 0 ∧ x 1 - y 1 = -1) := by
        rcases abs_cases (x 0 - y 0) with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
          rcases abs_cases (x 1 - y 1) with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> omega
      rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨⟨3, by show 3 < 4; omega⟩, by funext i; fin_cases i <;> simp [squareClockwise] <;> omega⟩
      · exact ⟨⟨1, by show 1 < 4; omega⟩, by funext i; fin_cases i <;> simp [squareClockwise] <;> omega⟩
      · exact ⟨⟨2, by show 2 < 4; omega⟩, by funext i; fin_cases i <;> simp [squareClockwise] <;> omega⟩
      · exact ⟨⟨0, by show 0 < 4; omega⟩, by funext i; fin_cases i <;> simp [squareClockwise] <;> omega⟩

end LaplacianGrowth
