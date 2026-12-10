import LaplacianGrowth.Rotor.Circuit
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Sandpile.Explosive

/-!
# The infinite and the finite experiment of rotor walk

Book `chapter-rotor-basic.tex` at `65beea4`, lines 1596-1605 and 1692-1702: `n` particles perform rotor walk in turn from `o`, with the rotors never reset, stopping at the first return
to `o` (infinite experiment) or at the first return to `o` or visit to `∂B(o, r)` (finite experiment).
-/

namespace LaplacianGrowth

/-! ### The infinite and the finite experiment -/

namespace Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

open Classical in
/-- The stopping time of one particle of an experiment (`chapter-rotor-basic.tex` lines 1596-1599, 1695-1699): the first time
`t ≥ 1` at which the rotor walk from `o` with rotors `ρ` is in `A`; `⊤` if there is none. The infinite experiment uses
`A = {o}` (return to `o`), the finite experiment with radius `r` uses `A = {o} ∪ ∂B(o, r)`. -/
noncomputable def stopTime (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) : ℕ∞ :=
  if h : ∃ t, 1 ≤ t ∧ G.rotorWalk ρ o t ∈ A then (Nat.find h : ℕ∞) else ⊤

open Classical in
/-- The limiting rotors of a walk from `o` that visits every vertex finitely often (`chapter-rotor-basic.tex` lines 1599-1603:
the rotors of an escaping particle converge pointwise): at `v`, the value taken by the rotor of `v` from some time on.
Where no such value exists (which does not occur for an escaping walk, by the book) it is the initial rotor. -/
noncomputable def limitRotor (ρ : G.RotorConfig (∅ : Set V)) (o : V) : G.RotorConfig (∅ : Set V) := fun v =>
  if h : ∃ T, ∀ t, T ≤ t → G.rotorAt ρ o t v = G.rotorAt ρ o T v then G.rotorAt ρ o (Nat.find h) v else ρ v

open Classical in
/-- The rotors handed to the next particle: the rotors when the particle stops, or the limiting rotors if it never stops. -/
noncomputable def nextRotors (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (o : V) : G.RotorConfig (∅ : Set V) :=
  if G.stopTime A ρ o = ⊤ then G.limitRotor ρ o else G.rotorAt ρ o (G.stopTime A ρ o).toNat

/-- The rotors before the `k`th particle (`k = 0, 1, …`) of the experiment with stopping set `A`; the rotors are never reset. -/
noncomputable def expRotors (A : Set V) (o : V) (ρ : G.RotorConfig (∅ : Set V)) : ℕ → G.RotorConfig (∅ : Set V)
  | 0 => ρ
  | k + 1 => G.nextRotors A (expRotors A o ρ k) o

/-- The total number of departures from `x` by the first `n` particles of the experiment with stopping set `A`
(`N_n(x)` for `A = {o}`, `N_{n,r}(x)` for `A = {o} ∪ ∂B(o, r)`): the times `t` before the stopping time at which a particle
is at `x`. It lies in `ℕ∞`, so no junk value is needed if some count were infinite. -/
noncomputable def expDepartures (A : Set V) (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) (x : V) : ℕ∞ :=
  ∑ k ∈ Finset.range n,
    {t : ℕ | (t : ℕ∞) < G.stopTime A (G.expRotors A o ρ k) o ∧ G.rotorWalk (G.expRotors A o ρ k) o t = x}.encard

open Classical in
/-- `I(ρ, n)` (`chapter-rotor-basic.tex` lines 1603-1604): the number of the first `n` particles of the infinite experiment that
never return to `o`. -/
noncomputable def expEscapes (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k => G.stopTime {o} (G.expRotors {o} o ρ k) o = ⊤).card

/-- The stopping set `{o} ∪ ∂B(o, r)` of the finite experiment (`chapter-rotor-basic.tex` lines 1692-1699); `∂B(o, r)` is
the set of heads of the edges that leave `B(o, r)` (`outerBoundary (ballOut o r)`). -/
def finiteStopSet (o : V) (r : ℕ) : Set V := {o} ∪ G.outerBoundary (G.ballOut o r)

open Classical in
/-- `I_r(ρ, n)` (`chapter-rotor-basic.tex` line 1700): the number of the first `n` particles of the finite experiment of
radius `r` that visit `∂B(o, r)`, that is, that stop (at a finite time `t`) at a vertex of `∂B(o, r)` rather than at `o`. -/
noncomputable def expExits (o : V) (ρ : G.RotorConfig (∅ : Set V)) (r n : ℕ) : ℕ :=
  ((Finset.range n).filter fun k =>
    ∃ t : ℕ, G.stopTime (G.finiteStopSet o r) (G.expRotors (G.finiteStopSet o r) o ρ k) o = t ∧
      G.rotorWalk (G.expRotors (G.finiteStopSet o r) o ρ k) o t ∈ G.outerBoundary (G.ballOut o r)).card

/-- Sanity: with no particle there are no escapes and no exits. -/
example (ρ : G.RotorConfig (∅ : Set V)) (o : V) (r : ℕ) : G.expEscapes o ρ 0 = 0 ∧ G.expExits o ρ r 0 = 0 := by
  simp [expEscapes, expExits]

/-- The stopping time is `t` when the walk is in `A` at time `t` and at no earlier time `s ≥ 1`. -/
theorem stopTime_eq (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (x : V) (t : ℕ) (ht : 1 ≤ t ∧ G.rotorWalk ρ x t ∈ A)
    (hmin : ∀ s, 1 ≤ s → s < t → G.rotorWalk ρ x s ∉ A) : G.stopTime A ρ x = t := by
  classical
  have hex : ∃ t : ℕ, 1 ≤ t ∧ G.rotorWalk ρ x t ∈ A := ⟨t, ht⟩
  unfold stopTime
  rw [dif_pos hex]
  congr 1
  rw [Nat.find_eq_iff]
  exact ⟨ht, fun n hn ⟨hn1, hn2⟩ => hmin n hn1 hn hn2⟩

end Digraph

/-- Sanity: on the directed 2-cycle the first particle returns to `o = 0` after two steps, so the stopping time is `2`. -/
example (ρ : Digraph.cycle2.RotorConfig (∅ : Set (Fin 2))) : Digraph.cycle2.stopTime {0} ρ 0 = 2 := by
  have hw : ∀ ρ : Digraph.cycle2.RotorConfig (∅ : Set (Fin 2)), ∀ x : Fin 2,
      (Digraph.cycle2.walkStep (Z := ∅) (ρ, x)).2 = x + 1 := by
    intro ρ x
    simp [Digraph.walkStep, Digraph.cycle2]
  have hwalk : ∀ t : ℕ, (Digraph.cycle2.rotorWalk ρ 0 t).val = t % 2 := by
    intro t
    induction t with
    | zero => simp [Digraph.rotorWalk]
    | succ t ih =>
      have : Digraph.cycle2.rotorWalk ρ 0 (t + 1) = Digraph.cycle2.rotorWalk ρ 0 t + 1 := by
        simp only [Digraph.rotorWalk, Function.iterate_succ_apply', hw]
      rw [this, Fin.val_add, ih]
      simp
  have hz : ∀ t : ℕ, Digraph.cycle2.rotorWalk ρ 0 t ∈ ({0} : Set (Fin 2)) ↔ t % 2 = 0 := by
    intro t
    rw [Set.mem_singleton_iff, Fin.ext_iff, hwalk]
    simp
  have hex : ∃ t, 1 ≤ t ∧ Digraph.cycle2.rotorWalk ρ 0 t ∈ ({0} : Set (Fin 2)) := ⟨2, by norm_num, (hz 2).2 rfl⟩
  unfold Digraph.stopTime
  rw [dif_pos hex]
  have : ((Nat.find hex : ℕ) : ℕ∞) = 2 := by
    have : Nat.find hex = 2 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨by norm_num, (hz 2).2 rfl⟩, ?_⟩
      intro m hm ⟨h1, h2⟩
      have := (hz m).1 h2
      omega
    rw [this]
    rfl
  convert this

end LaplacianGrowth
