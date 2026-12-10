import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-!
# Statements: `chapter-idla-single-source.tex` (frozen)

One `Prop` per labelled result of the chapter, in book order (book pin `65beea4`): `l.abelianproperty`,
`c.abelianproperty`, `l.idla-fn-quadratic`, `l.idla-product`, `t.IDLAinner`, `l.boxshells`, `l.thetrenches`,
`l.cubedeath`, `t.idlaweak`, `c.idla-hausdorff`. Docstring line numbers are lines of `chapter-idla-single-source.tex` of
`65beea4`: the `\label` line, then the lines of the statement. Definitions in `LaplacianGrowth/Growth/IDLA/Defs.lean`
and `LaplacianGrowth/Stack/Basic.lean`; the radius and the cube are the definitions of the divisible-sandpile chapter in
`LaplacianGrowth/Growth/DivisibleScaling/Defs.lean`, read as in `Book/Statements/DivisibleScaling.lean`.

Readings common to all statements:

* `ℤ^d` is `Fin d → ℤ` with the lattice digraph `zd d`; `|x|` is `zdNorm x`, `𝔹_r = 𝔹(0, r)` is `zdBall d r` (line 26),
  `ω_d` is `unitBallVolume d` (line 25), `Δ` is `(zd d).laplacian` (`Δf(x) = ∑_{y∼x} (f(y) - f(x))`), `∂B` is the outer
  boundary `(zd d).outerBoundary B`. The first coordinate `x_1` is `x ⟨0, _⟩`.
* The radius `r = (n/ω_d)^{1/d}` (lines 183, 308, 727, 826) is `pointSourceRadius d n` (as in `Book/Statements/DivisibleScaling.lean`), written
  `∀ r : ℝ, r = pointSourceRadius d n → …`; it is `(n / ω_d) ^ (1 / d)` with the real power of `Real.rpow`.
* The cube `𝒬(x, h) = {y ∈ ℤ^d : |y - x|_∞ ≤ h}` (line 433) is `zdCube d x h`, a `Finset` with side parameter `h : ℕ`
  (as in `Book/Statements/DivisibleScaling.lean`); `y ∈ zdCube d x h ↔ ∀ i, |y i - x i| ≤ h` is `mem_zdCube`.
* "Positive constants `c, C` depending only on `d`" (lines 27-29) are existential and come right after `d`, before
  every other datum; "a constant `C = C(η, d)`" comes after `η`.
* Independent simple random walks (lines 77, 223, 310, 616): the drivers `ω : ℕ → ℕ → ℝ` under `walksLaw`, particle `i`
  (numbered from `0`; the book numbers from `1`) walking `(zd d).walkPath (s i) (ω i)`. A probability `P{E}` is
  `(walksLaw {ω | E}).toReal` (`walksLaw` is a probability measure; the events are measurable, so the outer measure is
  the measure); a probability `P_x{E}` for one walk from `x` is `(driverLaw {ω | E}).toReal`.
* `A_n`, "the IDLA cluster formed by `n` particles started at `0`" (lines 726, 824-825), is
  `idlaCluster d (fun _ => 0) ω n`, the canonical growing process of lines 7-8.
* Hitting times `τ_A` (line 431) are `Digraph.hitTime A` in `ℕ∞`; `τ_A < ∞` is `≠ ⊤`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### Section `s.idla-stacks`: stacks of instructions -/

/-- `l.abelianproperty` (65beea4 line 84, statement lines 84-90): let `d ≥ 1`. At each site of `ℤ^d`, fix an infinite
stack of arrows, each a directed edge from that site to one of its neighbours, and fix an initial configuration of
finitely many particles. Then every finite sequence of legal moves makes at most as many moves at each site as every
complete sequence of legal moves.

(reading: the stacks are `ρ : Stacks (zd d)`, `ρ x j` the out-edge index of the arrow `ρ_{j+1}(x)`, whose head is a
neighbour of `x`; the initial configuration is `σ₀ : ℤ^d → ℕ` with finite support, read as the integer configuration of
`StackState.init`; a finite sequence of moves is a list of sites, legal by `IsLegalSeq` (at least two particles before
each move, lines 56-57), complete by `IsCompleteSeq` (at most one particle at each site at the end, lines 57-59), and
the number of moves at `x` is `odometer l x`. A complete sequence of legal moves is a list with both properties.) -/
def l_abelianproperty : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ρ : Stacks (zd d), ∀ σ₀ : (Fin d → ℤ) → ℕ, (Function.support σ₀).Finite →
    ∀ l m : List (Fin d → ℤ),
      IsLegalSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l →
      IsCompleteSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l →
      IsLegalSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) m →
        ∀ x, odometer m x ≤ odometer l x

/-- `c.abelianproperty` (65beea4 line 110, statement lines 110-117, Abelian Property): in the setting of
`l.abelianproperty`, every two complete sequences of legal moves make the same number of moves at each site and produce
the same final configuration.

(reading: as in `l_abelianproperty`; the final configuration is the particle count `σ` of the final state
`moveList ρ s₀ l`.) -/
def c_abelianproperty : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ ρ : Stacks (zd d), ∀ σ₀ : (Fin d → ℤ) → ℕ, (Function.support σ₀).Finite →
    ∀ l₁ l₂ : List (Fin d → ℤ),
      IsLegalSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l₁ →
      IsCompleteSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l₁ →
      IsLegalSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l₂ →
      IsCompleteSeq ρ (StackState.init fun x => (σ₀ x : ℤ)) l₂ →
        (∀ x, odometer l₁ x = odometer l₂ x) ∧
          (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l₁).σ =
            (moveList ρ (StackState.init fun x => (σ₀ x : ℤ)) l₂).σ

/-! ### Section `s.idla.point.inner`: the inner bound -/

/-- `l.idla-fn-quadratic` (65beea4 line 180, statement lines 179-197): let `d ≥ 2` and `η > 0`. There is a constant
`C = C(η, d) < ∞` with the following property. Let `n ≥ 1` be a real number, let `r = (n/ω_d)^{1/d} > η`, and let
`B = 𝔹_{r-η}`. If `f : B ∪ ∂B → ℝ` satisfies `Δf = 1 - n δ₀` in `B` and `f = 0` on `∂B`, then
`f(z) ≥ (r - |z|)²/(8d) - C` for `z ∈ B`.

(reading: `r` is `pointSourceRadius d n` (as in `Book/Statements/DivisibleScaling.lean`); `f` is a function on all of `ℤ^d` of which only the values
on `B ∪ ∂B` enter (`Δf` on `B` reads `f` on `B ∪ ∂B`), as in `l_exitharmonic`; `δ₀(x)` is `if x = 0 then 1 else 0`.) -/
def l_idla_fn_quadratic : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ η : ℝ, 0 < η → ∃ C : ℝ,
    ∀ n : ℝ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → η < r →
      ∀ f : (Fin d → ℤ) → ℝ,
        (∀ x ∈ zdBall d (r - η), (zd d).laplacian f x = 1 - n * (if x = 0 then 1 else 0)) →
        (∀ x ∈ (zd d).outerBoundary (zdBall d (r - η)), f x = 0) →
          ∀ z ∈ zdBall d (r - η), (r - zdNorm z) ^ 2 / (8 * d) - C ≤ f z

/-- `l.idla-product` (65beea4 line 220, statement lines 220-234): let `d ≥ 2` and `N ≥ 1` be integers, `B ⊂ ℤ^d`
finite, and `z, s_1, …, s_N ∈ B`. Release `N` particles in order, the `i`th starting at `s_i` and performing simple
random walk, independently of the others. A particle settles at the first unoccupied site of `B` it reaches, and is
paused if it leaves `B` first. Let `I_N` be the set of sites where particles settle. Let `φ = 𝒢_B(·, z)`, let
`L ≥ φ(z)` be a positive real number, and let `0 < λ ≤ 1/(2L)`. Then
`P{z ∉ I_N} ≤ exp{-λ(∑_{i=1}^N φ(s_i) - ∑_{y∈B} φ(y)) + λ² L ∑_{y∈B} φ(y)}`.

(reading: `B` is a `Finset`; the starting sites are `s 0, …, s (N - 1)` of a sequence `s : ℕ → ℤ^d` whose later values
are not used; `I_N` is `pausedRun d B s ω N`; `𝒢_B(y, z)` is the killed Green function `zdKilledGreen d B y z`
(`eq:thegreenkernel`, `chapter-discrete-potential-theory.tex`), finite because `B` is finite (`killedGreen_lt_top`),
read in `ℝ` with `.toReal`.) -/
def l_idla_product : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ N : ℕ, 1 ≤ N → ∀ B : Finset (Fin d → ℤ), ∀ z ∈ B, ∀ s : ℕ → Fin d → ℤ, (∀ i < N, s i ∈ B) →
    ∀ L : ℝ, 0 < L → (zdKilledGreen d ↑B z z).toReal ≤ L → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / (2 * L) →
      (walksLaw {ω | z ∉ pausedRun d ↑B s ω N}).toReal ≤
        Real.exp (-lam * (∑ i ∈ Finset.range N, (zdKilledGreen d ↑B (s i) z).toReal
            - ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal)
          + lam ^ 2 * L * ∑ y ∈ B, (zdKilledGreen d ↑B y z).toReal)

/-- `t.IDLAinner` (65beea4 line 304, statement lines 303-321, IDLA Inner Bound): let `d ≥ 2`. There are positive constants
`c` and `C` depending only on `d` with the following property. Let `n` be a positive integer, let
`r = (n/ω_d)^{1/d} ≥ 4`, and let `B = 𝔹_{r-2}`. Release `n` particles from `0` in order, letting them perform independent
simple random walks. A particle settles when it first reaches an unoccupied site of `B`; if it leaves `B` first, then it
is paused at the exit site. Let `I_n` be the set occupied by the particles that settle in `B`. Then, for every integer
`ρ` with `2 ≤ ρ ≤ r/2`, `P{𝔹_{r-ρ} ⊄ I_n} ≤ C r^d exp(-c ρ³/(r ℓ(r)))`.

(reading: `r` is `pointSourceRadius d n` (as in `Book/Statements/DivisibleScaling.lean`); `I_n` is `pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n`;
`ℓ(r)` is `idlaLogFactor d r`
(`eq:idla-log-factor`, lines 293-299); the integer `ρ ≥ 2` is a natural number.) -/
def t_IDLAinner : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n → 4 ≤ r →
      ∀ ρ : ℕ, 2 ≤ ρ → (ρ : ℝ) ≤ r / 2 →
        (walksLaw {ω | ¬ zdBall d (r - ρ) ⊆ ↑(pausedRun d (zdBall d (r - 2)) (fun _ => 0) ω n)}).toReal ≤
          C * r ^ d * Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r)))

/-! ### Section `s.idla.point.outer`: the outer bound -/

/-- `l.boxshells` (65beea4 line 441, statement lines 440-450): let `d ≥ 2`. There is a constant `c = c(d) > 0` with
the following property. Let `h` be a positive integer, let `y ∈ ℤ^d` satisfy `y_1 = h`, and let
`Π = {x ∈ ℤ^d : x_1 = 0}`. Then `P_y{X_{τ_Π} = z} ≥ c h^{1-d}` for every `z ∈ Π ∩ 𝒬(y, h)`.

(reading: `P_y{X_{τ_Π} = z}` is `zdHitProb d Π y z = P_y{τ_Π < ∞, X_{τ_Π} = z}`: the event `X_{τ_Π} = z` is read on
`{τ_Π < ∞}`, which has probability one (the first coordinate is a recurrent lazy walk), so the two probabilities are
equal; `𝒬(y, h)` is `zdCube d y h`; `h^{1-d}` is the real power.) -/
def l_boxshells : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d, ∃ c : ℝ, 0 < c ∧
    ∀ h : ℕ, 1 ≤ h → ∀ y : Fin d → ℤ, y ⟨0, by omega⟩ = h →
      ∀ z : Fin d → ℤ, z ⟨0, by omega⟩ = 0 → z ∈ zdCube d y h →
        c * (h : ℝ) ^ (1 - (d : ℝ)) ≤ zdHitProb d {x | x ⟨0, by omega⟩ = 0} y z

/-- `l.thetrenches` (65beea4 line 541, statement lines 540-553): let `d ≥ 2`. There is a constant `p = p(d) ∈ (0, 1)`
with the following property. Let `h` and `ρ` be positive integers with `h ≥ 16`, and let `O ⊂ ℤ^d` satisfy
`#(O ∩ 𝒬(0, ρ + h)) ≤ 2^{-2d-4} h^d`. Then, for every `x ∈ ℤ^d ∖ 𝒬(0, ρ + h)`,
`P_x{τ_{𝒬(0,ρ)} < ∞ and τ_{𝒬(0,ρ)} ≤ τ_{ℤ^d∖O}} ≤ p`.

(reading: the cubes `𝒬(0, ρ + h)` and `𝒬(0, ρ)` are `zdCube d 0 (ρ + h)` and `zdCube d 0 ρ`;
`#(O ∩ 𝒬(0, ρ + h))` is `Set.ncard`, the number of sites of a set contained in the finite cube (so the junk value `0` of
`ncard` for infinite sets does not occur); `2^{-2d-4} h^d` is `h^d / 2^{2d+4}`; `ℤ^d ∖ O` is `Oᶜ`. `h ≥ 16` makes `h`
positive.) -/
def l_thetrenches : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ p : ℝ, 0 < p ∧ p < 1 ∧
    ∀ h ρ : ℕ, 1 ≤ ρ → 16 ≤ h → ∀ O : Set (Fin d → ℤ),
      ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) →
      ∀ x : Fin d → ℤ, x ∉ zdCube d 0 (ρ + h) →
        (driverLaw {ω | Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≠ ⊤ ∧
            Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≤
              Digraph.hitTime Oᶜ ((zd d).walkPath x ω)}).toReal ≤ p

/-- `l.cubedeath` (65beea4 line 609, statement lines 608-621): let `d ≥ 2`. There are positive constants `b, c₀, c₁`
depending only on `d` with the following property. Let `ρ` and `k` be positive integers with `k ≤ b ρ^d`. Let
`O ⊂ ℤ^d ∖ 𝒬(0, 3ρ)`, and place one settled particle at each site of `O`. Release `k` additional particles one at a time
from specified sites in `ℤ^d ∖ 𝒬(0, 3ρ)`, letting them perform independent simple random walks until they first reach
unoccupied sites. A particle that never reaches an unoccupied site adds no occupied site. Then the probability that at
least one additional particle visits `𝒬(0, ρ)` is at most `c₀ e^{-c₁ρ}`.

(reading: the cubes `𝒬(0, 3ρ)` and `𝒬(0, ρ)` are `zdCube d 0 (3 * ρ)` and `zdCube d 0 ρ`; the
specified sites are `s 0, …, s (k - 1)` of a sequence `s`; the occupied set when particle `i` is released
is `releaseRun d O s ω i` (the junk exit site of a particle that never reaches an unoccupied site lies in the occupied
set, so such a particle adds no site, `releaseRun_succ_of_hitTime_eq_top`); particle `i` visits `𝒬(0, ρ)` if its walk is
in the cube at some time `t` up to its settling time, the hitting time of the unoccupied sites ("by its settling time
(infinite if it never settles)", lines 659-660), the settling time included.) -/
def l_cubedeath : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ b c₀ c₁ : ℝ, 0 < b ∧ 0 < c₀ ∧ 0 < c₁ ∧
    ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ d →
      ∀ O : Set (Fin d → ℤ), (∀ y ∈ O, y ∉ zdCube d 0 (3 * ρ)) →
      ∀ s : ℕ → Fin d → ℤ, (∀ j < k, s j ∉ zdCube d 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
              (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ)

/-- `t.idlaweak` (65beea4 line 723, statement lines 722-745): let `d ≥ 2`. There are positive constants `c` and `C`
depending only on `d` with the following property. Let `n` be a positive integer, let `A_n` be the IDLA cluster formed
by `n` particles started at `0`, and let `r = (n/ω_d)^{1/d}`. Let `ρ` and `m` be positive integers satisfying
`ρ³ ≥ C r ℓ(r) log(e + r)`, `ρ ≤ r/2` and `m^d ≥ C ρ r^{d-1}`. Then
`P{(𝔹_{r-ρ} ⊂ A_n ⊂ 𝔹_{r+m})^c} ≤ exp(-c ρ³/(r ℓ(r))) + C (r + m)^{d-1} e^{-cm}`.

(reading: `r` is `pointSourceRadius d n`; `A_n` is `idlaCluster d (fun _ => 0) ω n` under
`walksLaw`; the same constant `C` appears in the hypotheses
and in the bound, as printed.) -/
def t_idlaweak : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, r = pointSourceRadius d n →
      ∀ ρ m : ℕ, 1 ≤ ρ → 1 ≤ m →
        C * r * idlaLogFactor d r * Real.log (Real.exp 1 + r) ≤ (ρ : ℝ) ^ 3 → (ρ : ℝ) ≤ r / 2 →
        C * ρ * r ^ (d - 1) ≤ (m : ℝ) ^ d →
          (walksLaw {ω | ¬ (zdBall d (r - ρ) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
              ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m))}).toReal ≤
            Real.exp (-c * ((ρ : ℝ) ^ 3 / (r * idlaLogFactor d r))) + C * (r + m) ^ (d - 1) * Real.exp (-c * m)

/-- `c.idla-hausdorff` (65beea4 line 823, statement lines 822-836): let `d ≥ 2`. For every positive integer `n`, let
`A_n` be the IDLA cluster formed by `n` particles started at `0`, and let `r_n = (n/ω_d)^{1/d}`. There is a constant
`C = C(d) < ∞` such that, almost surely, for all sufficiently large `n`,
`min_{x ∉ A_n} |x| ≥ r_n - C (r_n ℓ(r_n) log(e + r_n))^{1/3}` and
`max_{x ∈ A_n} |x| < r_n + C r_n^{1-2/(3d)} (log(e + r_n))^{2/(3d)}`.

(reading: on the canonical growing process `A_n = idlaCluster d (fun _ => 0) ω n` of lines 7-8 under `walksLaw` (the
reading of the file header; the form for every coupling of the laws `idlaLaw d (fun _ => 0) n` is a library corollary to come); `r_n`
is `pointSourceRadius d n`;
"almost surely, for all sufficiently large `n`" is `∀ᵐ ω, ∃ N, ∀ n ≥ N`; `min_{x ∉ A_n} |x| ≥ R` is `∀ x ∉ A_n, R ≤ |x|`
(the minimum over the infinite complement is attained, the norms of sites forming a discrete set) and
`max_{x ∈ A_n} |x| < R` is `∀ x ∈ A_n, |x| < R` (`A_n` is finite and nonempty for `n ≥ 1`); the powers `1/3`, `1 - 2/(3d)`
and `2/(3d)` are real powers of nonnegative numbers.) -/
def c_idla_hausdorff : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℝ, ∀ᵐ ω ∂walksLaw, ∃ N : ℕ, ∀ n ≥ N,
    ∀ r : ℝ, r = pointSourceRadius d n →
      (∀ x : Fin d → ℤ, x ∉ idlaCluster d (fun _ => 0) ω n →
        r - C * (r * idlaLogFactor d r * Real.log (Real.exp 1 + r)) ^ (1 / 3 : ℝ) ≤ zdNorm x) ∧
      (∀ x ∈ idlaCluster d (fun _ => 0) ω n,
        zdNorm x < r + C * r ^ (1 - 2 / (3 * (d : ℝ))) * Real.log (Real.exp 1 + r) ^ (2 / (3 * (d : ℝ))))

end LaplacianGrowth.Book.Statement
