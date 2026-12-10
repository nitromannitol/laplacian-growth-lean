import LaplacianGrowth.Rotor.Experiments

/-!
# Statements: the mistake in a flawed proof of `l.rotor-finite-ball-limit` (`chapter-rotor-basic.tex`)

Exercise `x.finiteball-error` of `chapter-rotor-basic.tex`, book pin `65beea4` (docstring line numbers refer to this pin).
The setting of Section `s.rotor-escape` (lines 1592-1594) and the two experiments are read as in `Statements/Rotor.lean`
(`l_rotor_finite_ball_limit`): `G` strongly connected with at least two vertices (`Nontrivial V`) and finite in-degree and
out-degree (`IsLocallyFinite`); the rotors before the `k`th particle of the infinite experiment are
`expRotors {o} o ρ k`, those of the finite experiment of radius `r` are `expRotors (finiteStopSet o r) o ρ k`; the route
of the `k`th particle of the infinite experiment is `rotorWalk (expRotors {o} o ρ k) o`, it returns to `o` when its
`stopTime {o}` is finite; `B(o, r)` is `ballOut o r` and `∂B(o, r)` is `outerBoundary (ballOut o r)`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

open Classical in
/-- `x.finiteball-error` (65beea4 line 2521). The flawed argument (line 2524): choose `r₁` such that all particles
(among the first `n`) which return to `o` do not leave `B(o, r₁)`, and `r₂` such that all particles which escape to
infinity never return to `B(o, r₁)` after they leave `B(o, r₂)`; "if `r ≥ r₂`, then stopping particles when they hit
`∂B(o, r)` has no effect on the rotors inside `B(o, r₁)`". The mistake, as the solution names it
(`chapter-solutions.tex` lines 5322-5330): an escaping particle stopped at `∂B(o, r)` omits the rotor changes it makes
after that visit, it may re-enter `B(o, r) ∖ B(o, r₁)`, and a later particle can then follow a different route,
re-enter `B(o, r₁)` differently "and leave different rotors there".

Reading: the claim the argument needs, that for `r ≥ r₂` the rotors inside `B(o, r₁)` are the same in the two
experiments before each particle `k ≤ n` (the particles numbered `k = 0, 1, …`, `k = n` meaning after the `n`th
particle), fails; that is, there are `G, o, ρ` in the setting of the section, `n ≥ 1` and radii `r₁ ≤ r₂ ≤ r` with
the two properties of the argument (both about the infinite experiment) such that, for some `k ≤ n` (before particle
`k`, or after the `n`th particle when `k = n`), some rotor at a vertex of `B(o, r₁)` differs between the finite
experiment of radius `r` and the infinite experiment. "Return to `B(o, r₁)` after leaving `B(o, r₂)`" is read on the
route: a time `t` with the particle outside `B(o, r₂)` and a later time `s ≥ t` with the particle in `B(o, r₁)`. The
witness graph is taken in `Type`. -/
def x_finiteball_error : Prop :=
  ∃ (V : Type) (G : Digraph V), G.IsStronglyConnected ∧ Nontrivial V ∧ G.IsLocallyFinite ∧
    ∃ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n r₁ r₂ r : ℕ), 1 ≤ n ∧ r₁ ≤ r₂ ∧ r₂ ≤ r ∧
      (∀ k < n, G.stopTime {o} (G.expRotors {o} o ρ k) o ≠ ⊤ →
        ∀ t : ℕ, (t : ℕ∞) ≤ G.stopTime {o} (G.expRotors {o} o ρ k) o →
          G.rotorWalk (G.expRotors {o} o ρ k) o t ∈ G.ballOut o r₁) ∧
      (∀ k < n, G.stopTime {o} (G.expRotors {o} o ρ k) o = ⊤ →
        ∀ t s : ℕ, t ≤ s → G.rotorWalk (G.expRotors {o} o ρ k) o t ∉ G.ballOut o r₂ →
          G.rotorWalk (G.expRotors {o} o ρ k) o s ∉ G.ballOut o r₁) ∧
      ∃ k ≤ n, ∃ v : {v : V // v ∉ (∅ : Set V)}, v.1 ∈ G.ballOut o r₁ ∧
        G.expRotors (G.finiteStopSet o r) o ρ k v ≠ G.expRotors {o} o ρ k v

end LaplacianGrowth.Book.Statement
