import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Walk.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Statements: exercises `x.beurling-needs-connected` and `x.halfline-independence` of `chapter-external-dla.tex`

One `Prop` per book `\label`. Book pin `65beea4`; docstring line numbers are lines of `chapter-external-dla.tex` at
that pin. The readings are those of `Book/Statements/ExternalDLA.lean`: `ℤ²` is `Fin 2 → ℤ` with the lattice digraph
`zd 2`, the first coordinate of `x` is `x 0` and `𝐞_1` is `![1, 0]`; `ℋ_K` is `extHarmonicMeasure K`; `diam` is
`zdDiam`; simple random walk from `y` is `(zd 2).walkPath y ω` with the instructions `ω` of law `driverLaw`; a random
object lives on an arbitrary probability space and the statement quantifies over all of them, as the chapter does for
processes. No object is new.
-/

open MeasureTheory ProbabilityTheory

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.beurling-needs-connected` (65beea4 line 1301, statement lines 1302-1307): for an integer `L ≥ 2` let
`K_L = {0, L𝐞_1} ⊂ ℤ²`. (a) `ℋ_{K_L}(0) = 1/2`. (b) There are no constants `C < ∞` and `β > 0` such that
`ℋ_K(x) ≤ C (1 + diam K)^{-β}` for every finite `K ⊂ ℤ²` and every `x ∈ K`.

(reading: the two lead-in sentences of the exercise are commentary, (a) and (b) are the claims; `K_L` is the `Finset`
`{0, ![L, 0]}`; a finite set is a `Finset`; `C` is any real number; `(1 + diam K)^{-β}` is the real power.) -/
def x_beurling_needs_connected : Prop :=
  (∀ L : ℕ, 2 ≤ L →
    extHarmonicMeasure (({0, ![(L : ℤ), 0]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 = 1 / 2) ∧
  ¬ ∃ C β : ℝ, 0 < β ∧ ∀ K : Finset (Fin 2 → ℤ), ∀ x ∈ K,
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-β)

/-- `x.halfline-independence` (65beea4 line 1311, statement lines 1312-1332): let `(X_n)_{n≥0}` be simple random walk
in `ℤ²` started at the origin, let `0 < λ < 1`, and let `T` be independent of the walk with
`P{T = k} = λ(1-λ)^k` for `k = 0, 1, 2, …`. Let `V_+` and `V_-` be the events that `X_1, …, X_T` avoid the
nonnegative axis `Λ_+ = {k𝐞_1 : k ≥ 0}` and the negative axis `Λ_- = {k𝐞_1 : k < 0}`. Then `V_+` and `V_-` are
independent.

(reading: on any probability space `(Ω, μ)`, `Ω : Type u`, the walk is `X = (zd 2).walkPath 0 (W ω)` for a measurable
`W : Ω → (ℕ → ℝ)` with law `driverLaw`, and `T : Ω → ℕ` is measurable with the stated law and independent of `W`
(`IndepFun W T μ`); `k𝐞_1` with `k ≥ 0` is a site `x` with `x 1 = 0` and `x 0 ≥ 0`, and with `k < 0` one with
`x 1 = 0` and `x 0 < 0`; "`X_1, …, X_T` avoid `Λ`" is `X_i ∉ Λ` for `1 ≤ i ≤ T` (no condition when `T = 0`);
independence of the two events is `μ(V_+ ∩ V_-) = μ(V_+) μ(V_-)`. The hint is part of the solution's route, not of
the statement.) -/
def x_halfline_independence : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (W : Ω → ℕ → ℝ) (T : Ω → ℕ),
      Measurable W → Measurable T → μ.map W = driverLaw →
      (∀ k : ℕ, μ {ω | T ω = k} = ENNReal.ofReal (lam * (1 - lam) ^ k)) → IndepFun W T μ →
        μ ({ω | ∀ i, 1 ≤ i → i ≤ T ω →
              ¬ ((zd 2).walkPath 0 (W ω) i 1 = 0 ∧ 0 ≤ (zd 2).walkPath 0 (W ω) i 0)} ∩
            {ω | ∀ i, 1 ≤ i → i ≤ T ω →
              ¬ ((zd 2).walkPath 0 (W ω) i 1 = 0 ∧ (zd 2).walkPath 0 (W ω) i 0 < 0)}) =
          μ {ω | ∀ i, 1 ≤ i → i ≤ T ω →
              ¬ ((zd 2).walkPath 0 (W ω) i 1 = 0 ∧ 0 ≤ (zd 2).walkPath 0 (W ω) i 0)} *
            μ {ω | ∀ i, 1 ≤ i → i ≤ T ω →
              ¬ ((zd 2).walkPath 0 (W ω) i 1 = 0 ∧ (zd 2).walkPath 0 (W ω) i 0 < 0)}

end LaplacianGrowth.Book.Statement
