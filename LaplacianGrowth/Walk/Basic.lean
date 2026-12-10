import LaplacianGrowth.Graph.Digraph
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Simple random walk on a digraph, driven by uniform instructions

Simple random walk chooses an out-edge uniformly at each step (book, `chapter-sandpile.tex` and
`chapter-discrete-potential-theory.tex`). It is realized on the driver space `ℕ → ℝ` with the product of uniform laws on
`[0, 1)`: the instruction `u` at a vertex `x` with `deg x ≥ 1` selects the out-edge `⌊deg x · u⌋`. At a vertex without
out-edges the walk stays put. `P_x` is the law of the path `walkPath x`.
-/

open MeasureTheory

namespace LaplacianGrowth

/-- Prepend `a` to the sequence `s` (instructions or paths). -/
def seqCons {α : Type*} (a : α) (s : ℕ → α) : ℕ → α := fun n => Nat.casesOn n a s

/-- The law of the instruction sequence: i.i.d. uniform on `[0, 1)`. -/
noncomputable def driverLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ => stepLaw

/-- A stopping time for the natural filtration of a path (book `chapter-divisible-sandpile.tex`, lines 670-671):
whether `T = k` is decided by the first `k + 1` positions. -/
def IsPathStoppingTime {V : Type*} (T : (ℕ → V) → ℕ) : Prop :=
  ∀ p p' k, T p = k → (∀ j ≤ k, p j = p' j) → T p' = k

namespace Digraph

variable {V : Type*} (G : Digraph V)

/-- The out-edge selected by the instruction `u` at `x` (`⌊deg x · u⌋`, clamped to a valid index). -/
noncomputable def stepIndex (x : V) (h : 0 < G.deg x) (u : ℝ) : Fin (G.deg x) :=
  ⟨min ⌊(G.deg x : ℝ) * u⌋₊ (G.deg x - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt h Nat.one_pos)⟩

/-- One step of simple random walk from `x` with instruction `u`. -/
noncomputable def stepTo (x : V) (u : ℝ) : V := if h : 0 < G.deg x then G.head x (G.stepIndex x h u) else x

/-- The path of simple random walk from `x` driven by the instructions `ω`. -/
noncomputable def walkPath (x : V) (ω : ℕ → ℝ) : ℕ → V
  | 0 => x
  | n + 1 => G.stepTo (walkPath x ω n) (ω n)

/-- The expectation `E_x[F(X)]` of a function of the path of simple random walk from `x`. -/
noncomputable def walkExp (x : V) (F : (ℕ → V) → ℝ) : ℝ := ∫ ω, F (G.walkPath x ω) ∂driverLaw

/-- The hitting time `τ_A = inf {k ≥ 0 : p k ∈ A}` of a path (`⊤` if it never enters `A`). -/
noncomputable def hitTime (A : Set V) (p : ℕ → V) : ℕ∞ := ⨅ (k : ℕ) (_ : p k ∈ A), (k : ℕ∞)

/-- The expected hitting time `E_x τ_A ∈ [0, ∞]` of simple random walk from `x`. -/
noncomputable def expHitTime (A : Set V) (x : V) : ENNReal :=
  ∫⁻ ω, ((hitTime A (G.walkPath x ω) : ℕ∞) : ENNReal) ∂driverLaw

/-- The probability that simple random walk from `v`, stopped on first hitting `Z`, stops in `Y` (book `p.hp`, line 216):
the walk is in `Y` at some time `n` and outside `Z` before `n`. -/
noncomputable def hitProbIn (Z Y : Set V) (v : V) : ℝ :=
  (driverLaw {ω | ∃ n, G.walkPath v ω n ∈ Y ∧ ∀ k < n, G.walkPath v ω k ∉ Z}).toReal

end Digraph

end LaplacianGrowth
