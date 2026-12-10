import LaplacianGrowth.Rotor.DirectedLattice
import LaplacianGrowth.Rotor.Circuit

/-!
# The first-glance mirror walk on the directed lattices, and circuit times of a path

Book `chapter-rotor-basic.tex` at `65beea4`, lines 1361-1380. The mirror walk is a deterministic function of the first out-edge of the origin and of the
edge states of the half-dual lattice (`true` = closed).
-/

namespace LaplacianGrowth

/-! ### The first-glance mirror walk -/

/-- Reflection of the direction `δ` by a two-sided mirror along the direction `(1, 1)` (`diag = true`) or `(1, -1)`
(`diag = false`): `(a, b) ↦ (b, a)`, respectively `(a, b) ↦ (-b, -a)`. -/
def reflectAlong (diag : Bool) (δ : Fin 2 → ℤ) : Fin 2 → ℤ := if diag then ![δ 1, δ 0] else ![-δ 1, -δ 0]

/-- The direction of the half-dual edge `e_v` is `(1, 1)` iff `x + y` is odd at `v = (x, y)` (`halfAdj_dir`). -/
def eDiag (v : Fin 2 → ℤ) : Bool := decide ((v 0 + v 1) % 2 = 1)

namespace DirectedLattice

/-- The direction in which the first-glance mirror walk, arriving at `v` with direction `δ`, leaves `v` (`chapter-rotor-basic.tex`
lines 1361-1380). `ω v = true` means that `e_v` is closed. Manhattan: a closed `e_v` gives a mirror parallel to `e_v`, an open
one no mirror (the walker continues straight). `F`-lattice: every vertex has a mirror, parallel to `e_v` if `e_v` is closed
and perpendicular to `e_v` if `e_v` is open. -/
def exitDir (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (v δ : Fin 2 → ℤ) : Fin 2 → ℤ :=
  match L with
  | manhattan => if ω v then reflectAlong (eDiag v) δ else δ
  | fLattice => if ω v then reflectAlong (eDiag v) δ else reflectAlong (!eDiag v) δ

/-- The index of the out-edge of `v` to the point `w` (index `1` if `w` is not a head of `v`, which does not occur for the
exit directions above, `exitDir_isOutEdge`). -/
def edgeIndex (L : DirectedLattice) (v w : Fin 2 → ℤ) : Fin 2 := if L.digraph.head v (0 : Fin 2) = w then 0 else 1

end DirectedLattice

/-- A state of the first-glance mirror walk: the position, the last step, and the rotor at every vertex visited so far
(`none` at unvisited vertices). -/
structure MirrorState where
  pos : Fin 2 → ℤ
  dir : Fin 2 → ℤ
  rot : (Fin 2 → ℤ) → Option (Fin 2)

/-- One step of the first-glance mirror walk (`chapter-rotor-basic.tex` lines 1369-1378) with the percolation configuration
`ω` and the first out-edge `a` chosen at the origin. At the origin, at its first departure, the walker takes the out-edge `a`;
at a vertex `v ≠ 0` visited for the first time it follows the mirror (`exitDir`); in both cases the rotor at `v` is set to the
edge used. At later visits the usual rotor mechanism applies: the rotor is advanced and the walker leaves along it. -/
def mirrorStep (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (s : MirrorState) : MirrorState :=
  let i : Fin 2 :=
    match s.rot s.pos with
    | some r => finRotate 2 r
    | none => if s.pos = 0 then a else L.edgeIndex s.pos (s.pos + L.exitDir ω s.pos s.dir)
  let w := L.digraph.head s.pos i
  ⟨w, w - s.pos, Function.update s.rot s.pos (some i)⟩

/-- The positions of the first-glance mirror walk from the origin: `mirrorPath L ω a t` is the position at time `t`. -/
def mirrorPath (L : DirectedLattice) (ω : (Fin 2 → ℤ) → Bool) (a : Fin 2) (t : ℕ) : Fin 2 → ℤ :=
  ((mirrorStep L ω a)^[t] ⟨0, 0, fun _ => none⟩).pos

/-- Sanity: with no mirror anywhere (`ω = false`) the Manhattan mirror walk that leaves the origin east goes straight east. -/
example : (List.range 5).map (mirrorPath .manhattan (fun _ => false) 0) = [![0, 0], ![1, 0], ![2, 0], ![3, 0], ![4, 0]] := by
  decide

/-- Sanity: on the `F`-lattice with all edges open, every vertex has a mirror perpendicular to `e_v`. The walk leaving the
origin north (`a = 0`) reaches `(0, 1)` (odd site), where the mirror along `(1, -1)` sends the direction `(0, 1)` to `(-1, 0)`:
the walk goes west to `(-1, 1)`. -/
example : (List.range 3).map (mirrorPath .fLattice (fun _ => false) 0) = [![0, 0], ![0, 1], ![-1, 1]] := by
  decide

/-- Sanity (the mirrors make the walk follow edges of the lattice, `chapter-rotor-basic.tex` line 1416): if the walker arrives
at `v` along an edge of the lattice, the exit direction leads along an out-edge of `v`. Both rules depend on `v` only through
`(x mod 2, y mod 2)`, so it is checked for the four residues `v ∈ {0, 1}^2`, the four lattice directions `δ`, both states of
`e_v`, and both lattices. -/
example : ∀ L : DirectedLattice, ∀ a b : Fin 2, ∀ δ ∈ [(![1, 0] : Fin 2 → ℤ), ![-1, 0], ![0, 1], ![0, -1]], ∀ c : Bool,
    (∃ i, L.digraph.head (![(a : ℤ), (b : ℤ)] - δ) i = ![(a : ℤ), (b : ℤ)]) →
      ∃ j, L.digraph.head ![(a : ℤ), (b : ℤ)] j = ![(a : ℤ), (b : ℤ)] + L.exitDir (fun _ => c) ![(a : ℤ), (b : ℤ)] δ := by
  decide

/-! ### Circuit times of a path -/

open Classical in
/-- `T(n)` for a path `p` that departs from `o` with out-degree `d` at the times `r` with `p r = o`: the first time `t` at which
`p t = o` after at least `n d` departures from `o` (`chapter-rotor-basic.tex` line 844), `⊤` if there is none. For the path of
a rotor walk this is `Digraph.circuitTime` (the sanity example below). -/
noncomputable def pathCircuitTime {V : Type*} [DecidableEq V] (d : ℕ) (p : ℕ → V) (o : V) (n : ℕ) : ℕ∞ :=
  if h : ∃ t, p t = o ∧ n * d ≤ Nat.count (fun r => p r = o) t then (Nat.find h : ℕ∞) else ⊤

example {V : Type*} [DecidableEq V] (G : Digraph V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) (n : ℕ) :
    G.circuitTime ρ o n = pathCircuitTime (G.deg o) (G.rotorWalk ρ o) o n := by
  unfold Digraph.circuitTime pathCircuitTime Digraph.IsCircuitEnd Digraph.rotorOdometer
  convert rfl

end LaplacianGrowth

/-! Moved from `Rotor/ExercisesFLatticeMirror.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesFLattice

noncomputable section

open MeasureTheory Digraph

theorem reflectAlong_reflectAlong (b : Bool) (δ : Fin 2 → ℤ) : reflectAlong b (reflectAlong b δ) = δ := by
  cases b <;> funext i <;> fin_cases i <;> simp [reflectAlong]

end

end LaplacianGrowth.ExercisesFLattice
