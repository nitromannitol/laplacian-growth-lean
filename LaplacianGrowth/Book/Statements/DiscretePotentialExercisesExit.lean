import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Rotor.Recurrence
import LaplacianGrowth.Lattice.Basic
import LaplacianGrowth.Walk.Basic
import LaplacianGrowth.Potential.GreenZd

/-!
# Statements: five exercises of `chapter-discrete-potential-theory.tex` on exit times and conditioning

One `Prop` per exercise `\label`, named by the label with `.`, `:` and `-` replaced by `_`. Book pin `65beea4`; the line
numbers in the docstrings are lines of `chapter-discrete-potential-theory.tex` at that pin. The proofs are the theorems
of the same names in `LaplacianGrowth.Book`.

The objects are those of `LaplacianGrowth.Book.Statement.l_ballexittime`, `l_exitharmonic` and `l_polya`: simple random
walk on `ℤ^d` from `x` is `(zd d).walkPath x ω` under `driverLaw`; `τ_{∂A}` is `Digraph.hitTime ((zd d).outerBoundary A)`
of the path (a value in `ℕ∞`, `⊤` if the path never reaches `∂A`); `E_x τ_{∂A}` is `(zd d).expHitTime`;
`E_x[f(X_{τ_{∂A}})]` is `zdExitExp d A f x`; `𝔹^∙_R = zdBall d R`; `𝐞_j` is `Pi.single j 1`.
-/

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph MeasureTheory
open scoped ENNReal

/-- `x.ball-exit-tails` (65beea4 line 2671): "Let `d ≥ 1` and `R ≥ 1`. Strengthen Lemma `l.ballexittime` by proving
that, for every `r > 0`, `P_0{τ_{∂𝔹^∙_R} ≤ rR²} ≤ 2d e^{-1/(2dr)}` and `sup_{x ∈ 𝔹^∙_R} P_x{τ_{∂𝔹^∙_R} > rR²} ≤
2^{1-r/9}`. Deduce that `E_x e^{θ τ_{∂𝔹^∙_R}/R²}` is bounded uniformly in `R ≥ 1` and `x ∈ 𝔹^∙_R` if `θ < (log 2)/9`."

Reading choices. `R` and `r` are real. The event `{τ ≤ rR²}` is "`τ` is a natural number `n` with `n ≤ rR²`", and
`{τ > rR²}` is its complement "every natural value `n` of `τ` has `n > rR²`" (it contains `{τ = ∞}`). The supremum
bound is stated for every `x ∈ 𝔹^∙_R`. Probabilities are real numbers (`toReal` of `driverLaw`). The exponential
moment is the integral in `[0, ∞]` of `e^{θ τ/R²}` with `τ` read as a natural number (`ℕ∞.toNat`); the second bound
already gives `τ < ∞` almost surely, so the value on `{τ = ∞}` does not enter. "Bounded uniformly" is: for each real
`θ < (log 2)/9` there is a real `C` bounding all these moments; this conjunct is outside the quantifier over `R`, as the
uniformity in `R ≥ 1` requires (`d` is fixed first, as in the text). -/
def x_ball_exit_tails : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    (∀ R : ℝ, 1 ≤ R → ∀ r : ℝ, 0 < r →
      (driverLaw {ω | ∃ n : ℕ, hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath 0 ω) = n ∧
          (n : ℝ) ≤ r * R ^ 2}).toReal ≤ 2 * d * Real.exp (-1 / (2 * d * r)) ∧
      ∀ x ∈ zdBall d R,
        (driverLaw {ω | ∀ n : ℕ, hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω) = n →
          r * R ^ 2 < n}).toReal ≤ (2 : ℝ) ^ (1 - r / 9)) ∧
    ∀ θ : ℝ, θ < Real.log 2 / 9 → ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → ∀ x ∈ zdBall d R,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (θ *
        ((hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)).toNat : ℝ) / R ^ 2)) ∂driverLaw ≤
          ENNReal.ofReal C

/-- `x.exit-time-volume` (65beea4 line 3124): "Let `d ≥ 2`. Extend Exercise `x.ball-exit-tails` by showing that there
are `C, c > 0`, depending only on `d`, such that every finite nonempty `A ⊂ ℤ^d` satisfies `E_x τ_{∂A} ≤ C|A|^{2/d}`
and `P_x{τ_{∂A} > t} ≤ 2e^{-ct/|A|^{2/d}}` for `x ∈ A` and `t ≥ 0`, and that balls attain this scale."

Reading choices. `A` is a nonempty `Finset`, `|A|` its cardinality; `t` is real; `{τ > t}` is "every natural value `n`
of `τ` has `n > t`" (it contains `{τ = ∞}`). "Balls attain this scale" is read: there is `c' > 0` (depending only on
`d`) with `E_0 τ_{∂𝔹^∙_R} ≥ c' |𝔹^∙_R|^{2/d}` for every real `R ≥ 1`, so that the bound on `E_x τ_{∂A}` cannot be
improved beyond the constant. -/
def x_exit_time_volume : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    (∀ A : Finset (Fin d → ℤ), A.Nonempty → ∀ x ∈ A,
      (zd d).expHitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) x ≤
          ENNReal.ofReal (C * (A.card : ℝ) ^ ((2 : ℝ) / d)) ∧
        ∀ t : ℝ, 0 ≤ t →
          (driverLaw {ω | ∀ n : ℕ, hitTime ((zd d).outerBoundary (A : Set (Fin d → ℤ))) ((zd d).walkPath x ω) = n →
            t < n}).toReal ≤ 2 * Real.exp (-c * t / (A.card : ℝ) ^ ((2 : ℝ) / d))) ∧
    ∃ c' : ℝ, 0 < c' ∧ ∀ R : ℝ, 1 ≤ R →
      ENNReal.ofReal (c' * ((zdBall d R).ncard : ℝ) ^ ((2 : ℝ) / d)) ≤
        (zd d).expHitTime ((zd d).outerBoundary (zdBall d R)) 0

/-- `x.infiniteexit` (65beea4 line 2685): "Let `A ⊂ ℤ^d` be infinite, and suppose that `P_x{τ_{∂A} < ∞} = 1` for all
`x ∈ A`. (a) Show that if `h₀ : ∂A → ℝ` is bounded, then `h(x) ≔ E_x[h₀(X_{τ_{∂A}})]` is the unique bounded function on
`Ā` that agrees with `h₀` on `∂A` and is discrete harmonic in `A`. (b) Give an example in `ℤ²` of an infinite set `A`
and unbounded boundary data `h₀` for which the expectation in Lemma `l.exitharmonic` is infinite at some `x ∈ A`, while
`E_x τ_{∂A}` is bounded uniformly in `x ∈ A`."

Reading choices. `d ≥ 1`. `Ā = A ∪ ∂A`; `h₀` is a function on `ℤ^d` of which only the values on `∂A` enter (as in
`l_exitharmonic`), bounded on `∂A`; `h = zdExitExp d A h₀`. (a) is: `h` is bounded on `Ā`, equals `h₀` on `∂A`, is
discrete harmonic at every point of `A`, and every function with these three properties equals `h` on `Ā`. (b) is an
existence statement: an infinite `A ⊂ ℤ²` and `h₀ ≥ 0`, unbounded on `∂A`, with `P_x{τ_{∂A} < ∞} = 1` for `x ∈ A`,
`E_x[h₀(X_{τ_{∂A}})] = ∞` (the integral in `[0, ∞]`) for some `x ∈ A`, and a real `C` with `E_x τ_{∂A} ≤ C` for all
`x ∈ A`. -/
def x_infiniteexit : Prop :=
  (∀ d : ℕ, 1 ≤ d → ∀ A : Set (Fin d → ℤ), A.Infinite →
    (∀ x ∈ A, ∀ᵐ ω ∂driverLaw, hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω) ≠ ⊤) →
    ∀ h₀ : (Fin d → ℤ) → ℝ, (∃ M : ℝ, ∀ y ∈ (zd d).outerBoundary A, |h₀ y| ≤ M) →
      (∃ M : ℝ, ∀ y ∈ A ∪ (zd d).outerBoundary A, |zdExitExp d A h₀ y| ≤ M) ∧
      (∀ y ∈ (zd d).outerBoundary A, zdExitExp d A h₀ y = h₀ y) ∧
      (∀ x ∈ A, (zd d).laplacian (zdExitExp d A h₀) x = 0) ∧
      ∀ g : (Fin d → ℤ) → ℝ, (∃ M : ℝ, ∀ y ∈ A ∪ (zd d).outerBoundary A, |g y| ≤ M) →
        (∀ y ∈ (zd d).outerBoundary A, g y = h₀ y) → (∀ x ∈ A, (zd d).laplacian g x = 0) →
          ∀ y ∈ A ∪ (zd d).outerBoundary A, g y = zdExitExp d A h₀ y) ∧
  ∃ A : Set (Fin 2 → ℤ), A.Infinite ∧
    (∀ x ∈ A, ∀ᵐ ω ∂driverLaw, hitTime ((zd 2).outerBoundary A) ((zd 2).walkPath x ω) ≠ ⊤) ∧
    ∃ h₀ : (Fin 2 → ℤ) → ℝ, (∀ y, 0 ≤ h₀ y) ∧ (¬ ∃ M : ℝ, ∀ y ∈ (zd 2).outerBoundary A, h₀ y ≤ M) ∧
      (∃ x ∈ A, ∫⁻ ω, ENNReal.ofReal (h₀ ((zd 2).walkPath x ω
        (hitTime ((zd 2).outerBoundary A) ((zd 2).walkPath x ω)).toNat)) ∂driverLaw = ⊤) ∧
      ∃ C : ℝ, ∀ x ∈ A, (zd 2).expHitTime ((zd 2).outerBoundary A) x ≤ ENNReal.ofReal C

/-- `x.halfspace-conditioning` (65beea4 line 2701): "Let `d ≥ 2` and `h(x) ≔ x_d`. Show that (`eq:h-transform`,
`p^h(x, y) = h(y)/(2d h(x))` for `y ∼ x`) defines transition probabilities from every `x` with `x_d ≥ 1`: to `x ± 𝐞_j`
with probability `1/(2d)` for `j < d`, and to `x ± 𝐞_d` with probability `(x_d ± 1)/(2d x_d)`. Show that, on every
finite path in `{x_d ≥ 1}`, simple random walk conditioned to reach height `R` before height `0` agrees with this
`h`-transform for all large integers `R`."

Reading choices. Coordinates are indexed by `Fin d`, so `x_d` is `x ⟨d - 1, _⟩` and `j < d` is `j.val < d - 1`.
"Transition probabilities from `x`": the values `p^h(x, y)` at the `2d` neighbours `y = (zd d).head x k` are
nonnegative and sum to one, with the stated values. A finite path in `{x_d ≥ 1}` is a nearest-neighbour sequence
`x_0, …, x_n` of sites with last coordinate `≥ 1`; "the walk reaches height `R` before height `0`" is: at some time `m`
the last coordinate of `X_m` is `R` and it is not `0` at any time `< m`. "Agrees for all large `R`": there is `R₀` such
that for every integer `R ≥ R₀` the conditional probability that the walk from `x_0` follows the path for its first `n`
steps, given that event, equals `∏_{j=1}^n p^h(x_{j-1}, x_j)`; the conditional probability is the ratio of the two
probabilities. -/
def x_halfspace_conditioning : Prop :=
  ∀ d : ℕ, ∀ hd : 2 ≤ d,
    let last : Fin d := ⟨d - 1, by omega⟩
    let ph : (Fin d → ℤ) → (Fin d → ℤ) → ℝ := fun x y => (y last : ℝ) / (2 * d * (x last : ℝ))
    (∀ x : Fin d → ℤ, 1 ≤ x last →
      (∀ k : Fin ((zd d).deg x), 0 ≤ ph x ((zd d).head x k)) ∧
      ∑ k : Fin ((zd d).deg x), ph x ((zd d).head x k) = 1 ∧
      (∀ j : Fin d, j.val < d - 1 →
        ph x (x + Pi.single j 1) = 1 / (2 * d) ∧ ph x (x - Pi.single j 1) = 1 / (2 * d)) ∧
      ph x (x + Pi.single last 1) = ((x last : ℝ) + 1) / (2 * d * (x last : ℝ)) ∧
      ph x (x - Pi.single last 1) = ((x last : ℝ) - 1) / (2 * d * (x last : ℝ))) ∧
    ∀ n : ℕ, ∀ γ : ℕ → (Fin d → ℤ), (∀ j ≤ n, 1 ≤ γ j last) → (∀ j < n, (zd d).Adj (γ j) (γ (j + 1))) →
      ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
        (driverLaw {ω | (∀ j ≤ n, (zd d).walkPath (γ 0) ω j = γ j) ∧
            ∃ m, (zd d).walkPath (γ 0) ω m last = R ∧ ∀ i < m, (zd d).walkPath (γ 0) ω i last ≠ 0}).toReal /
          (driverLaw {ω | ∃ m, (zd d).walkPath (γ 0) ω m last = R ∧
            ∀ i < m, (zd d).walkPath (γ 0) ω i last ≠ 0}).toReal =
        ∏ j ∈ Finset.range n, ph (γ j) (γ (j + 1))

/-- `x.coordinate-subspaces` (65beea4 line 2719): "Let `0 ≤ k < d`. Use Lemma `l.polya` to show that simple random walk
in `ℤ^d` visits `{x : x_{k+1} = ⋯ = x_d = 0}` infinitely often almost surely if `d - k ≤ 2`, and finitely often almost
surely if `d - k ≥ 3`."

Reading choices. Coordinates are indexed by `Fin d`, so `x_{k+1}, …, x_d` are the `x i` with `k ≤ i.val`. The walk is
started at an arbitrary `x ∈ ℤ^d` (the starting point is not named in the text; the origin is a case). "Visits `S`
infinitely (finitely) often" is: the set of times `n` with `X_n ∈ S` is infinite (finite). -/
def x_coordinate_subspaces : Prop :=
  ∀ d k : ℕ, k < d → ∀ x : Fin d → ℤ,
    (d - k ≤ 2 → ∀ᵐ ω ∂driverLaw, {n : ℕ | ∀ i : Fin d, k ≤ i.val → (zd d).walkPath x ω n i = 0}.Infinite) ∧
    (3 ≤ d - k → ∀ᵐ ω ∂driverLaw, {n : ℕ | ∀ i : Fin d, k ≤ i.val → (zd d).walkPath x ω n i = 0}.Finite)

end LaplacianGrowth.Book.Statement
