import LaplacianGrowth.Rotor.Basic
import Mathlib.Probability.ProductMeasure

/-!
# The directed lattices `F` and Manhattan, uniform rotor configurations

Book `chapter-rotor-basic.tex` at `65beea4`, lines 1326-1345. A rotor mechanism is the numbering of the out-edges; on both lattices every vertex has two out-edges, so
the mechanism is unique. The uniform random rotor configuration is the product of the uniform laws on the out-edges.
-/

open MeasureTheory

namespace LaplacianGrowth

/-! ### Uniform rotor configurations -/

/-- The uniform law on `Fin k` (`k ≥ 1`): mass `1/k` at each point. -/
noncomputable def uniformLaw (k : ℕ) : Measure (Fin k) := (k : ENNReal)⁻¹ • Measure.count

/-- Sanity: `uniformLaw k` is a probability measure for `k ≥ 1`, with mass `1/k` at each point. -/
theorem uniformLaw_isProb (k : ℕ) (hk : k ≠ 0) : IsProbabilityMeasure (uniformLaw k) := by
  refine ⟨?_⟩
  rw [uniformLaw, Measure.smul_apply, Measure.count_univ]
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  have hk' : (k : ENNReal) ≠ 0 := by exact_mod_cast hk
  simp [ENNReal.inv_mul_cancel hk' (by simp)]

example : uniformLaw 2 {0} = 2⁻¹ := by simp [uniformLaw]

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The law of the uniform random rotor configuration (`chapter-rotor-basic.tex` lines 1340-1341: the initial rotors are independent
and each is uniform on the outgoing edges of its vertex): the product of the uniform laws on the out-edges `Fin (deg v)`. It
is a probability measure when every vertex has `deg ≥ 1`, which holds for the directed lattices below. -/
noncomputable def uniformRotorLaw : Measure (G.RotorConfig (∅ : Set V)) :=
  Measure.infinitePi fun v : {v : V // v ∉ (∅ : Set V)} => uniformLaw (G.deg v.1)

end Digraph

/-! ### The directed lattices `F` and Manhattan -/

/-- The two orientations of the square grid `ℤ^2` of `chapter-rotor-basic.tex` lines 1329-1339. -/
inductive DirectedLattice
  | manhattan
  | fLattice
  deriving DecidableEq, Fintype

namespace DirectedLattice

/-- The `F`-lattice and the Manhattan lattice as digraphs on `ℤ^2` (`chapter-rotor-basic.tex` lines 1332-1337). Each vertex has
two out-edges, so the rotor mechanism (exits alternate) is unique and the numbering of the out-edges is immaterial. A point is
`(x, y) = (v 0, v 1)`; the `x`-coordinate is the column and `y` the row.
Manhattan: out-edge `0` is horizontal (east if the row `y` is even, west if odd), out-edge `1` is vertical (south if the
column `x` is even, north if odd). `F`-lattice: at an even site (`x + y` even) out-edge `0` is north and `1` south; at an odd
site `0` is east and `1` west. -/
def digraph (L : DirectedLattice) : Digraph (Fin 2 → ℤ) where
  deg _ := 2
  head v i :=
    match L with
    | manhattan =>
        if i.val = 0 then v + ![if v 1 % 2 = 0 then 1 else -1, 0] else v + ![0, if v 0 % 2 = 0 then -1 else 1]
    | fLattice =>
        if (v 0 + v 1) % 2 = 0 then (if i.val = 0 then v + ![0, 1] else v + ![0, -1])
        else (if i.val = 0 then v + ![1, 0] else v + ![-1, 0])

/-- Sanity: the out-edges of the origin are east and south in the Manhattan lattice, north and south in the `F`-lattice; the
out-edges of `(1, 0)` (odd site, even row, odd column) are east and north (Manhattan), east and west (`F`). -/
example :
    (manhattan.digraph.head 0 (0 : Fin 2) = ![1, 0] ∧ manhattan.digraph.head 0 (1 : Fin 2) = ![0, -1]) ∧
    (fLattice.digraph.head 0 (0 : Fin 2) = ![0, 1] ∧ fLattice.digraph.head 0 (1 : Fin 2) = ![0, -1]) ∧
    (manhattan.digraph.head ![1, 0] (0 : Fin 2) = ![2, 0] ∧ manhattan.digraph.head ![1, 0] (1 : Fin 2) = ![1, 1]) ∧
    (fLattice.digraph.head ![1, 0] (0 : Fin 2) = ![2, 0] ∧ fLattice.digraph.head ![1, 0] (1 : Fin 2) = ![0, 0]) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide

end DirectedLattice

/-- Sanity: the uniform rotor configuration of a lattice is a probability measure (every vertex has `deg = 2`). -/
example (L : DirectedLattice) : IsProbabilityMeasure L.digraph.uniformRotorLaw := by
  have : ∀ v : {v : Fin 2 → ℤ // v ∉ (∅ : Set (Fin 2 → ℤ))}, IsProbabilityMeasure (uniformLaw (L.digraph.deg v.1)) := by
    intro v
    have h : uniformLaw (L.digraph.deg v.1) = uniformLaw 2 := rfl
    rw [h]
    exact uniformLaw_isProb 2 (by norm_num)
  unfold Digraph.uniformRotorLaw
  infer_instance

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Sanity: when every vertex has positive out-degree, `G.uniformRotorLaw` is a probability measure. -/
example (h : ∀ v, 1 ≤ G.deg v) : IsProbabilityMeasure G.uniformRotorLaw := by
  haveI : ∀ v : {v : V // v ∉ (∅ : Set V)}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
    fun v => uniformLaw_isProb _ (by have := h v.1; omega)
  unfold uniformRotorLaw
  infer_instance

end Digraph

end LaplacianGrowth
