import LaplacianGrowth.Potential.GreenZd

/-!
# Statements: two exercises of `chapter-discrete-potential-theory.tex` (book pin `65beea4`)

One `Prop` per exercise, in book order: `x.discrete-harnack-improved-constant` (line 3146) and `x.harmonic-compactness`
(line 3168). The solutions are in `chapter-solutions.tex`, lines 2495-2542.

Objects, as in `LaplacianGrowth/Book/Statements/DiscretePotential.lean`: `ℤ^d` is `Fin d → ℤ` with the graph `zd d`, its
Laplacian `(zd d).laplacian` and the lattice balls `zdBallAt d z R = 𝔹^∙(z, R)`, exactly as in `l_discrete_harnack`;
`ℝ^d` is `EucSpace d`, the lattice `δℤ^d ⊂ ℝ^d` is `latticeDelta d δ`, the set `Ω_δ^+` of `eq:interiorlatticepoints` is
`interiorLatticePoints d δ Ω`, the discrete Laplacian `Δ_δ^∙` is `discreteLapDelta d δ`, and a harmonic function on an
open set is `IsHarmonicR` (twice continuously differentiable with vanishing Laplacian). The multilinear interpolation
`𝓜_δ f`, not defined in this volume, is the Book-level definition `multilinearInterp` below, written as in
`eq:multilinear-interpolation` (`dirichlet-problem.tex`, lines 1042-1053, same pin).
-/

open Filter Topology

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.discrete-harnack-improved-constant` (65beea4 line 3146): let `d ≥ 2` and `ε > 0`. There is `R₀ = R₀(d, ε) < ∞`
such that for every `z ∈ ℤ^d`, every `R ≥ R₀` and every `h : 𝔹^∙(z, R) → ℝ_{≥0}` that is discrete harmonic at every
lattice point whose nearest neighbours all lie in `𝔹^∙(z, R)`, `max_{𝔹^∙(z, R/2)} h ≤ (3 + ε)^d min_{𝔹^∙(z, R/2)} h`.
Reading choices, as in `l_discrete_harnack`: `h` is a function on `ℤ^d` of which only the values on `𝔹^∙(z, R)` enter;
`max ≤ (3 + ε)^d min` is written as `h x ≤ (3 + ε)^d h y` for all `x, y ∈ 𝔹^∙(z, R/2)` (the two are equivalent on the
finite set `𝔹^∙(z, R/2)`, which is nonempty for `R > 0`); `R₀ < ∞` is a real number. -/
def x_discrete_harnack_improved_constant : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ z : Fin d → ℤ, ∀ R : ℝ, R₀ ≤ R → ∀ h : (Fin d → ℤ) → ℝ,
    (∀ y ∈ zdBallAt d z R, 0 ≤ h y) →
    (∀ y ∈ zdBallAt d z R, (∀ w, (zd d).Adj y w → w ∈ zdBallAt d z R) → (zd d).laplacian h y = 0) →
      ∀ x ∈ zdBallAt d z (R / 2), ∀ y ∈ zdBallAt d z (R / 2), h x ≤ (3 + ε) ^ d * h y

/-- The multilinear interpolation `𝓜_δ f` of a function `f` on `δℤ^d`: Volume II's definition
`eq:multilinear-interpolation` (`dirichlet-problem.tex` lines 1042-1053, pin `65beea4`), which Volume I uses in
`x.harmonic-compactness` without defining it. For `x ∈ ℝ^d` let `x_i^- = δ ⌊x_i/δ⌋` be the largest multiple of
`δ` not exceeding `x_i` (for `δ > 0`), `p_i = (x_i - x_i^-)/δ`, and
`𝓜_δ f(x) = ∑_{b ∈ {0,1}^d} f(x^- + δ b) ∏_i p_i^{b_i} (1 - p_i)^{1 - b_i}`.
Here `f` is a function on `ℝ^d` of which only the values on `δℤ^d` enter, and `{0,1}^d` is `Fin d → Fin 2`. -/
noncomputable def multilinearInterp (d : ℕ) (δ : ℝ) (f : EucSpace d → ℝ) (x : EucSpace d) : ℝ :=
  ∑ b : Fin d → Fin 2, f (WithLp.toLp 2 fun i => δ * ⌊x i / δ⌋ + δ * ((b i : ℕ) : ℝ)) *
    ∏ i, ((x i - δ * ⌊x i / δ⌋) / δ) ^ (b i : ℕ) * (1 - (x i - δ * ⌊x i / δ⌋) / δ) ^ (1 - (b i : ℕ))

/-- `x.harmonic-compactness` (65beea4 line 3168, starred): let `d ≥ 2`, `Ω ⊂ ℝ^d` open and `δ_n ↓ 0`. Let
`h_n : Ω ∩ δ_n ℤ^d → ℝ` have vanishing discrete Laplacian `Δ_{δ_n}^∙ h_n` on `Ω_{δ_n}^+` (`eq:interiorlatticepoints`) and
be bounded on each compact set uniformly in `n`. Then a subsequence of their multilinear interpolations converges
uniformly on compact subsets of `Ω` to a harmonic function.
Reading choices: `δ_n ↓ 0` is `δ_n > 0`, `δ` nonincreasing, `δ_n → 0`; `h_n` is a function on `ℝ^d` of which only the
values on `Ω ∩ δ_n ℤ^d` enter (the interpolation on a compact `K ⊂ Ω` reads, for large `n`, only values at lattice points
of `Ω`, and the conclusion is about large `n`); "bounded on each compact set uniformly in `n`" is: for every compact
`K ⊂ Ω` there is `M` with `|h_n(x)| ≤ M` for all `n` and all `x ∈ K ∩ δ_n ℤ^d`; a subsequence is `h_{φ(k)}` with `φ`
strictly increasing; the limit `u` is harmonic in `Ω` (`IsHarmonicR d Ω u`) and the interpolations converge to it
uniformly on every compact `K ⊂ Ω`. -/
def x_harmonic_compactness : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ Ω : Set (EucSpace d), IsOpen Ω → ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Antitone δ →
    Tendsto δ atTop (𝓝 0) → ∀ h : ℕ → EucSpace d → ℝ,
    (∀ n, ∀ x ∈ interiorLatticePoints d (δ n) Ω, discreteLapDelta d (δ n) (h n) x = 0) →
    (∀ K ⊆ Ω, IsCompact K → ∃ M : ℝ, ∀ n, ∀ x ∈ K ∩ latticeDelta d (δ n), |h n x| ≤ M) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u : EucSpace d → ℝ, IsHarmonicR d Ω u ∧
      ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun k => multilinearInterp d (δ (φ k)) (h (φ k))) u atTop K

end LaplacianGrowth.Book.Statement
