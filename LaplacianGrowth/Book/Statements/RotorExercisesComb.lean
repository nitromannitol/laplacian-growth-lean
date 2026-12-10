import LaplacianGrowth.Book.Statements.Rotor
import LaplacianGrowth.Rotor.Comb
import Mathlib.Analysis.Convex.Hull
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statements: exercises of `chapter-rotor-basic.tex` (the comb with lopsided cyclic orders)

One `Prop` per exercise (book pin `65beea4`): `x.comb-lopsided`. Docstring line numbers are lines of
`chapter-rotor-basic.tex` of `65beea4`. No new definition is needed.

Readings, as in the frozen comb statements `l_comb_circuits`, `t_comb_diamond`, `c_comb_range_growth`
(`Statements/Rotor.lean`): the comb in `ℤ^d` with a rotor mechanism is a digraph `G` on `Fin d → ℤ` with
`IsCombMechanism G`, the numbering `Fin (G.deg x)` of the out-edges of `x` being the cyclic order at `x`; "advancing the
rotor" moves from out-edge `i` to out-edge `finRotate _ i` (`i + 1 mod deg x`), as `Digraph.advance` does; independent
uniform initial rotors are the law `G.uniformRotorLaw`; rotor walk from the root is the walk from `0`; `T(n)` is
`G.circuitTime ρ 0 n`, `𝖠_n` is `G.circuitRange ρ 0 n`, `𝖱_t` is `G.rotorRange ρ 0 t`, `par` is `combPar`. A cyclic order
is given by the numbering only up to rotation, so every hypothesis on the cyclic orders is stated through `finRotate`
(the edge after an edge), which does not depend on where the numbering starts. Coordinates are indexed from `0`: the
book's `x_j`, `1 ≤ j ≤ d`, is `x (j - 1)`, the book's `𝐞_j` is `Pi.single (j - 1) 1`, and the book's `2(d - j + 1)` is
`2 (d - j)` for the `0`-based index `j`. In `ℤ^2` the first coordinate is east and the second is north.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory Filter
open scoped Pointwise

/-- `x.comb-lopsided` (65beea4 line 2539, statement lines 2540-2580; the hint at line 2580 is not part of the statement).
Extend `t.comb-diamond` and `c.comb-range-growth` to cyclic orders in which `(x, par x)` and `(x, 2x - par x)` are not
half a turn apart. The statement is the conjunction of the two parts.

(a) On the comb in `ℤ^2`, rotor walk from the root with independent uniform initial rotors, and the cyclic order north,
east, west, south at every vertex of the `x`-axis: for every `0 < ε < 1`, almost surely, for all sufficiently large `n`,
`𝖠_n` contains every lattice point of `(1 - ε) P_n` and is contained in `(1 + ε) P_n`, where `P_n` is the quadrilateral
with vertices `(4n, 0)`, `(-4n/3, 0)`, `(0, ±2n)`.

(b) Let `d ≥ 2`; any cyclic order at the root; at each `x ≠ 0` the cyclic order depends only on `j(x)`, as a cyclic order
of the directions `±𝐞_k`, `k ≥ j(x)`; independent uniform initial rotors. With `m_{j,s}` the integer, `1 ≤ m_{j,s} <
2(d - j + 1)`, such that `m_{j,s}` advances take `(x, par x)` to `(x, 2x - par x)` for every `x` with `j(x) = j` and `x_j`
of sign `s`, `q_{j,s} = 1 - m_{j,s} / (2(d - j + 1))` and `K = {x ∈ ℝ^d : ∑_j q_{j,s_j} |x_j| ≤ 1}`: for every
`0 < ε < 1`, almost surely for all large `n`, `(1 - ε) n K ∩ ℤ^d ⊆ 𝖠_n ⊆ (1 + ε) n K ∩ ℤ^d`; `Leb(K) = (1/d!) ∏_j
(q_{j,+}⁻¹ + q_{j,-}⁻¹)`; almost surely `T(n) = (2/(d+1)) Leb(K) n^{d+1} (1 + o(1))`; and almost surely
`#𝖱_t / t^{d/(d+1)} → ((d+1)/2)^{d/(d+1)} Leb(K)^{1/(d+1)}`.

(reading of (a): "the cyclic order north, east, west, south at every vertex of the `x`-axis" is: at every `x` with
`x 1 = 0` (the root included, which lies on the axis and has the same four neighbours), the edge after the edge to
`x + 𝐞_N` is the edge to `x + 𝐞_E`, after `𝐞_E` comes `-𝐞_E` (west), after west comes `-𝐞_N` (south), after south comes
north. The other vertices have degree `2` and no choice. `P_n` is the convex hull in `ℝ^2 = Fin 2 → ℝ` of its four
vertices, `(1 ± ε) P_n` is the scaled set `(1 ± ε) • P_n`, and a lattice point `x` lies in it when its image in `ℝ^2`
does.)

(reading of (b): `j(x)` is the index `j` with `x j ≠ 0` and `x k = 0` for `k > j`. "The cyclic order at `x` depends only on
`j(x)`" is: for `x, y ≠ 0` with `j(x) = j(y)`, if out-edges `i` of `x` and `i'` of `y` have the same direction
(`head x i - x = head y i' - y`), then so have the next ones. The signs `s ∈ {+, -}` are `Bool` (`true` is `+`).
"Let `m_{j,s}` be the unique integer ..." is a universally quantified `m : Fin d → Bool → ℕ` with the stated property;
such an `m` exists and is unique under the hypotheses, so this is the book's `m_{j,s}`: the number of advances from the
edge to `par x` (out-edge `i`) to the edge to `2x - par x` (out-edge `i'`) is `(i' + deg x - i) mod deg x`. The sign
`s_j` of `x_j` for `x ∈ ℝ^d` is `+` when `0 < x_j` and `-` otherwise (either sign may be used at `x_j = 0`, as the book
says). `n K` is the scaled set `(n : ℝ) • K`, a lattice point is in it when its image in `ℝ^d` is, and `Leb` is the
Lebesgue measure `volume` on `Fin d → ℝ`. "`T(n) = c n^{d+1} (1 + o(1))`" is: `T(n)` is finite for all large `n`, and
`T(n) / n^{d+1} → c`, with `c = 2/(d+1) Leb(K)` (`Leb(K)` as a real number, which the formula shows to be finite).) -/
def x_comb_lopsided : Prop :=
  -- (a)
  (∀ G : Digraph (Fin 2 → ℤ), IsCombMechanism G →
    (∀ x : Fin 2 → ℤ, x 1 = 0 → ∀ i : Fin (G.deg x),
      (G.head x i - x = Pi.single 1 1 → G.head x (finRotate _ i) - x = Pi.single 0 1) ∧
      (G.head x i - x = Pi.single 0 1 → G.head x (finRotate _ i) - x = Pi.single 0 (-1)) ∧
      (G.head x i - x = Pi.single 0 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 (-1)) ∧
      (G.head x i - x = Pi.single 1 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 1)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ᶠ n : ℕ in atTop,
        (∀ x : Fin 2 → ℤ, (fun i => (x i : ℝ)) ∈ (1 - ε) • convexHull ℝ
            {![4 * (n : ℝ), 0], ![-(4 * (n : ℝ) / 3), 0], ![0, 2 * (n : ℝ)], ![0, -(2 * (n : ℝ))]} →
          x ∈ G.circuitRange ρ 0 n) ∧
        (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ (1 + ε) • convexHull ℝ
            {![4 * (n : ℝ), 0], ![-(4 * (n : ℝ) / 3), 0], ![0, 2 * (n : ℝ)], ![0, -(2 * (n : ℝ))]})) ∧
  -- (b)
  (∀ d : ℕ, 2 ≤ d → ∀ G : Digraph (Fin d → ℤ), IsCombMechanism G →
    (∀ (j : Fin d) (x y : Fin d → ℤ), x j ≠ 0 → (∀ k, j < k → x k = 0) → y j ≠ 0 → (∀ k, j < k → y k = 0) →
      ∀ (i : Fin (G.deg x)) (i' : Fin (G.deg y)), G.head x i - x = G.head y i' - y →
        G.head x (finRotate _ i) - x = G.head y (finRotate _ i') - y) →
    ∀ m : Fin d → Bool → ℕ,
      (∀ (j : Fin d) (s : Bool), 1 ≤ m j s ∧ m j s < 2 * (d - j.val) ∧
        ∀ x : Fin d → ℤ, x j ≠ 0 → (∀ k, j < k → x k = 0) → (0 < x j ↔ s = true) →
          ∀ i i' : Fin (G.deg x), G.head x i = combPar x → G.head x i' = x + x - combPar x →
            (i'.val + G.deg x - i.val) % G.deg x = m j s) →
      let q : Fin d → Bool → ℝ := fun j s => 1 - (m j s : ℝ) / (2 * ((d : ℝ) - j.val))
      let K : Set (Fin d → ℝ) := {x | ∑ j, q j (decide (0 < x j)) * |x j| ≤ 1}
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ᶠ n : ℕ in atTop,
          (∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ ((1 - ε) * n) • K → x ∈ G.circuitRange ρ 0 n) ∧
          (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ ((1 + ε) * n) • K)) ∧
      volume K = ENNReal.ofReal (1 / (d.factorial : ℝ) * ∏ j, ((q j true)⁻¹ + (q j false)⁻¹)) ∧
      (∀ᵐ ρ ∂G.uniformRotorLaw, (∀ᶠ n : ℕ in atTop, G.circuitTime ρ 0 n < ⊤) ∧
        Tendsto (fun n : ℕ => ((G.circuitTime ρ 0 n).toNat : ℝ) / (n : ℝ) ^ (d + 1)) atTop
          (nhds (2 / ((d : ℝ) + 1) * (volume K).toReal))) ∧
      (∀ᵐ ρ ∂G.uniformRotorLaw,
        Tendsto (fun t : ℕ => ((G.rotorRange ρ 0 t).ncard : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
          (nhds ((((d : ℝ) + 1) / 2) ^ ((d : ℝ) / (d + 1)) * (volume K).toReal ^ ((1 : ℝ) / (d + 1))))))

end LaplacianGrowth.Book.Statement
