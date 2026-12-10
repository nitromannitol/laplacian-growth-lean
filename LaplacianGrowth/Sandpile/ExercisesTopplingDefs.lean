import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The reflection process on a cycle: definitions

Exercise `x.pentagon.problem` of `chapter-sandpile.tex` (book pin `65beea4`, lines 2379-2391): each vertex of a cycle with
`N` vertices carries a real label, and a reflection replaces a triple of consecutive labels `x, y, z` with `y < 0` by
`x + y, -y, z + y`. The vertices of the cycle are `ZMod N`, consecutive vertices being `i - 1, i, i + 1`.
-/

namespace LaplacianGrowth.CycleReflection

variable {N : ℕ}

/-- The labels after the replacement centered at `i` (`chapter-sandpile.tex`, lines 2384-2385): the labels `x, y, z` at
`i - 1, i, i + 1` become `x + y, -y, z + y`, the other labels do not change. (The three vertices are distinct when
`N ≥ 3`.) The condition `y < 0` is not part of this function: see `IsReflectionSeq`. -/
noncomputable def reflect (a : ZMod N → ℝ) (i : ZMod N) : ZMod N → ℝ :=
  fun j => if j = i then -a i else if j = i - 1 ∨ j = i + 1 then a j + a i else a j

/-- The labels after the replacements centered at the vertices of `l`, in order. -/
noncomputable def reflectList (a : ZMod N → ℝ) (l : List (ZMod N)) : ZMod N → ℝ :=
  l.foldl reflect a

/-- A sequence of reflections from the labels `a`: the list of the centers of successive replacements, each made at a
vertex whose current label is negative (`chapter-sandpile.tex`, lines 2384-2385, "where `y < 0`"). -/
def IsReflectionSeq : (ZMod N → ℝ) → List (ZMod N) → Prop
  | _, [] => True
  | a, i :: l => a i < 0 ∧ IsReflectionSeq (reflect a i) l

/-- Sanity: the center of a replacement changes sign. -/
theorem reflect_apply_self (a : ZMod N → ℝ) (i : ZMod N) : reflect a i i = -a i := by
  simp [reflect]

/-- Sanity: on a cycle with five vertices and labels `1, -1, 2, 0, 0` at `0, 1, 2, 3, 4`, the replacement centered at `1`
gives `0, 1, 1` at `0, 1, 2`. -/
example :
    let a : ZMod 5 → ℝ := fun j => if j = 0 then 1 else if j = 1 then -1 else if j = 2 then 2 else 0
    reflect a 1 0 = 0 ∧ reflect a 1 1 = 1 ∧ reflect a 1 2 = 1 := by
  intro a
  have h01 : (0 : ZMod 5) ≠ 1 := by decide
  have h10 : (1 : ZMod 5) ≠ 0 := by decide
  have h21 : (2 : ZMod 5) ≠ 1 := by decide
  have h20 : (2 : ZMod 5) ≠ 0 := by decide
  have e0 : (0 : ZMod 5) = 1 - 1 := by decide
  have e2 : (2 : ZMod 5) = 1 + 1 := by decide
  have a0 : a 0 = 1 := by simp [a]
  have a1 : a 1 = -1 := by simp [a, h10]
  have a2 : a 2 = 2 := by simp [a, h20, h21]
  refine ⟨?_, ?_, ?_⟩
  · show (if (0 : ZMod 5) = 1 then -a 1 else if (0 : ZMod 5) = 1 - 1 ∨ (0 : ZMod 5) = 1 + 1 then a 0 + a 1
      else a 0) = 0
    rw [if_neg h01, if_pos (Or.inl e0)]
    linarith
  · show (if (1 : ZMod 5) = 1 then -a 1 else if (1 : ZMod 5) = 1 - 1 ∨ (1 : ZMod 5) = 1 + 1 then a 1 + a 1
      else a 1) = 1
    rw [if_pos (rfl : (1 : ZMod 5) = 1)]
    linarith
  · show (if (2 : ZMod 5) = 1 then -a 1 else if (2 : ZMod 5) = 1 - 1 ∨ (2 : ZMod 5) = 1 + 1 then a 2 + a 1
      else a 2) = 1
    rw [if_neg h21, if_pos (Or.inr e2)]
    linarith

end LaplacianGrowth.CycleReflection
