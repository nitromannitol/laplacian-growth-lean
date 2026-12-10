import LaplacianGrowth.Stack.Rotor

/-!
# Statements: exercises of `chapter-rotor-router-single-source.tex` (the abelian property; rotor aggregation on `ℤ`)

One `Prop` per exercise (book pin `65beea4`): `x.rotor-abelian`, `x.rotor-1d`. Docstring line numbers are lines of
`chapter-rotor-router-single-source.tex` ("RR") of `65beea4`. No new definition is needed: every object is in the
library, and the readings are those of the frozen statements of the chapter (`Statements/RotorAggregate.lean`) and of
`l.abelianproperty`, `c.abelianproperty` (`Statements/IDLA.lean`).

Readings common to both statements:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; stacks of instructions are `ρ : Stacks (zd d)`, and `ρ x j` is
  the out-edge index of the `(j+1)`-th arrow of the stack at `x`, whose head is `(zd d).head x (ρ x j)`.
* `n` particles started at `0` are the configuration `Pi.single 0 (n : ℤ)`, and the process starts from
  `StackState.init` of it (no arrow used). A finite sequence of moves is a list of sites; it is legal by `IsLegalSeq`
  (at least two particles at the site just before each move) and complete by `IsCompleteSeq` (it leaves at most one
  particle at each site). The state after the moves of `l` is `moveList ρ s₀ l`: its `σ` is the particle configuration
  and its `used x` is the number of arrows of the stack at `x` already used.
* In rotor aggregation the particles are released one at a time and each moves while its site holds another particle
  (RR 11-15); in the stack picture (RR 81-85, 98-99) every step of such a process, in any order of releasing and
  advancing, is a legal move, and the process has ended exactly when no legal move exists, that is when the sequence is
  complete.
* The rotor aggregate `A^R_n` and the odometer are read as in `t_rotor_shape`: `IsStackAggregate ρ σ₀ A v` says that
  some complete sequence of legal moves from `σ₀` leaves the set `A` occupied and has odometer `v`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack

/-- `x.rotor-abelian` (65beea4 line 701, statement lines 702-706): let `d, n ≥ 1` be integers. Fix rotor stacks on
`ℤ^d`, and start `n` particles at `0`. Then the aggregate and the final rotor configuration do not depend on the order in
which the particles are released or on which active particle is advanced at each step.

(reading: rotor stacks are `ρ` with `IsRotorStack ρ`, as in `t_rotor_shape`. A way of releasing and advancing particles
is a sequence of legal moves from `n δ₀`, and it has ended when it is complete. The statement has three parts.
(1) Some complete sequence of legal moves exists. (2) Every way of making legal moves ends: no infinite sequence of sites
`f` has all its initial segments legal. (3) Every two complete sequences of legal moves leave the same set of sites
occupied (the aggregate) and the same final rotor configuration. The final rotor configuration at `x` is read through
the arrows of the stack at `x` that remain after the `used x` arrows already used: the remaining stacks
`j ↦ ρ x (used x + j)` of the two sequences are equal at every site; for a rotor stack the remaining stack is the rotor
at `x` together with the rotor mechanism. Parts (1) and (2) say that "the aggregate and the final rotor configuration"
exist for every order.) -/
def x_rotor_abelian : Prop :=
  ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ ρ : Stacks (zd d), IsRotorStack ρ →
    (∃ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l ∧
      IsCompleteSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l) ∧
    (∀ f : ℕ → (Fin d → ℤ), ∃ k : ℕ, ¬ IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) ((List.range k).map f)) ∧
    ∀ l₁ l₂ : List (Fin d → ℤ),
      IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l₁ →
      IsCompleteSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l₁ →
      IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l₂ →
      IsCompleteSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l₂ →
        {x | (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l₁).σ x = 1} =
            {x | (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l₂).σ x = 1} ∧
          ∀ (x : Fin d → ℤ) (j : ℕ),
            ρ x ((moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l₁).used x + j) =
              ρ x ((moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l₂).used x + j)

/-- `x.rotor-1d` (65beea4 line 734, statement lines 735-741): consider rotor aggregation on `ℤ` with rotor mechanism
`(East, West)` and with all rotors initially pointing West. For every integer `n ≥ 1`, `A^R_n` is an interval containing
the origin; determine `A^R_n` and the odometer `v_n`. How do the formulas change if all rotors initially point East?

The answers (solution, `chapter-solutions.tex` lines 3550-3600). All rotors initially West: for every `k ≥ 0`,
`A^R_{2k+1} = {-k, …, k}` and `A^R_{2k+2} = {-k, …, k+1}`, that is `A^R_n = {-⌊(n-1)/2⌋, …, ⌊n/2⌋}`;
`v_{2k+1}(x) = (k - |x|)(k - |x| + 1)` for `|x| ≤ k` and `0` otherwise; and for `k ≥ 1`, `v_{2k}(x) = (x + k - 1)(x + k)`
for `-(k-1) ≤ x ≤ -1`, `(k - x)(k - x - 1) + 1` for `0 ≤ x ≤ k - 1`, and `0` otherwise. All rotors initially East:
`A^R_n = {-⌊n/2⌋, …, ⌊(n-1)/2⌋}`, and the odometer is given by the same formulas with `x` replaced by `-x`.

(reading: `ℤ` is `ℤ^1 = Fin 1 → ℤ` with the digraph `zd 1`, a site `x` has the coordinate `x 0`, East of `x` is
`x + 1` and West of `x` is `x - 1` (`1` the site with coordinate one). With the rotor mechanism `(East, West)` and the
rotor at `x` initially West, the successive particles leaving `x` move East, West, East, …: this is the stack `ρ` whose
`(j+1)`-th arrow at `x` points to `x + 1` for even `j` and to `x - 1` for odd `j`; with the rotor initially East the
arrow points to `x - 1` for even `j` and to `x + 1` for odd `j`. The hypothesis on the heads of the arrows determines
`ρ`. As in `t_rotor_shape`, for each `n ≥ 1` a complete sequence of legal moves from `n δ₀` exists, and for every such
sequence the set `A` of occupied sites and the odometer `v` are the stated ones. `A` is given by its two endpoints, with
`⌊·/2⌋` the division of natural numbers; that it is an interval containing the origin is read off from the endpoints.
The odometer is compared in `ℤ`, by the parity of `n`: `n = 2k + 1`, or `n = 2k` (then `k ≥ 1` as `n ≥ 1`). The
statement is the conjunction of the West part and the East part.) -/
def x_rotor_1d : Prop :=
  (∀ ρ : Stacks (zd 1), (∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x + 1 else x - 1) →
    ∀ n : ℕ, 1 ≤ n →
      (∃ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
        A = {x | -(((n - 1) / 2 : ℕ) : ℤ) ≤ x 0 ∧ x 0 ≤ ((n / 2 : ℕ) : ℤ)} ∧
        (∀ k : ℕ, n = 2 * k + 1 → ∀ x : Fin 1 → ℤ,
          (v x : ℤ) = if |x 0| ≤ (k : ℤ) then ((k : ℤ) - |x 0|) * ((k : ℤ) - |x 0| + 1) else 0) ∧
        (∀ k : ℕ, n = 2 * k → ∀ x : Fin 1 → ℤ,
          (v x : ℤ) =
            if -((k : ℤ) - 1) ≤ x 0 ∧ x 0 ≤ -1 then (x 0 + (k : ℤ) - 1) * (x 0 + (k : ℤ))
            else if 0 ≤ x 0 ∧ x 0 ≤ (k : ℤ) - 1 then ((k : ℤ) - x 0) * ((k : ℤ) - x 0 - 1) + 1
            else 0)) ∧
  (∀ ρ : Stacks (zd 1), (∀ (x : Fin 1 → ℤ) (j : ℕ), (zd 1).head x (ρ x j) = if Even j then x - 1 else x + 1) →
    ∀ n : ℕ, 1 ≤ n →
      (∃ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 1 → ℤ)) (v : (Fin 1 → ℤ) → ℕ), IsStackAggregate ρ (Pi.single 0 (n : ℤ)) A v →
        A = {x | -((n / 2 : ℕ) : ℤ) ≤ x 0 ∧ x 0 ≤ (((n - 1) / 2 : ℕ) : ℤ)} ∧
        (∀ k : ℕ, n = 2 * k + 1 → ∀ x : Fin 1 → ℤ,
          (v x : ℤ) = if |x 0| ≤ (k : ℤ) then ((k : ℤ) - |x 0|) * ((k : ℤ) - |x 0| + 1) else 0) ∧
        (∀ k : ℕ, n = 2 * k → ∀ x : Fin 1 → ℤ,
          (v x : ℤ) =
            if -((k : ℤ) - 1) ≤ -(x 0) ∧ -(x 0) ≤ -1 then (-(x 0) + (k : ℤ) - 1) * (-(x 0) + (k : ℤ))
            else if 0 ≤ -(x 0) ∧ -(x 0) ≤ (k : ℤ) - 1 then ((k : ℤ) + x 0) * ((k : ℤ) + x 0 - 1) + 1
            else 0))

end LaplacianGrowth.Book.Statement
