import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Potential.Polya

/-!
# Statements: two exercises of `chapter-external-dla.tex` on the central binomial weights

`x.diagonal-weights` and `x.central-binomial-weights` (book pin `65beea4`; docstring line numbers are lines of
`chapter-external-dla.tex` of `65beea4`). The readings of the chapter's objects are those of the header of
`LaplacianGrowth/Book/Statements/ExternalDLA.lean`: `ℤ²` is `Fin 2 → ℤ`, `ℋ_K` is `extHarmonicMeasure K`, and the
potential kernel `a` is `potentialKernel 2`.

Readings common to both statements:

* `b_k = 4^{-k} C(2k, k)` is `Polya.bm k = Nat.centralBinom k / 4^k`, the library's weight of the book's `b_m`
  (the return probability of `l.polya`).
* The point `z_j = (j - 1)(𝐞_1 + 𝐞_2)` is `![(j : ℤ) - 1, (j : ℤ) - 1]`, and `{z_1, …, z_n}` is the image of
  `Finset.Icc 1 n` under `j ↦ z_j`.
* Simple random walk `(S_m)` on `ℤ` from `0` is `(zd 1).walkPath 0 ω` under `driverLaw` (`ℤ = Fin 1 → ℤ`, as in the
  library).
-/

namespace LaplacianGrowth.Book.Statement

open MeasureTheory LaplacianGrowth

/-- `x.diagonal-weights` (65beea4 line 1243, statement lines 1243-1282): let `b_k = 4^{-k} C(2k, k)`, `n ≥ 1` and
`z_j = (j - 1)(𝐞_1 + 𝐞_2)` for `1 ≤ j ≤ n`. (a) The rational function
`P(s) = ∏_{r=0}^{n-2}(s - r - 1/2) / ∏_{k=0}^{n-1}(s - k)` satisfies `P(s) = ∑_{k=0}^{n-1} b_k b_{n-1-k}/(s - k)`, and
`∑_{j=1}^n b_{j-1} b_{n-j} = 1`. (b) `x ↦ ∑_{j=1}^n b_{j-1} b_{n-j} a(x - z_j)` takes the same value at
`z_1, …, z_n`. (c) The harmonic measure from infinity of `{z_1, …, z_n}` gives mass `b_{j-1} b_{n-j}` to `z_j`, and its
mass at the endpoint `z_1` is between two constant multiples of `n^{-1/2}`.

(reading: `P` is read as a function of a real variable `s` away from its poles `0, 1, …, n - 1`; the identity of (a) is
claimed for every such real `s`. "Deduce that" in (a) and (c) is part of the claim: the conjunction states the deduced
facts. In (c) the two constants are absolute: `∃ c C > 0` before `n`, with `c/√n ≤ ℋ(z_1) ≤ C/√n` for every `n ≥ 1`;
`z_1 = 0`.) -/
def x_diagonal_weights : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ((∀ s : ℝ, (∀ k : ℕ, k < n → s ≠ k) →
        (∏ r ∈ Finset.range (n - 1), (s - r - 1 / 2)) / (∏ k ∈ Finset.range n, (s - k)) =
          ∑ k ∈ Finset.range n, Polya.bm k * Polya.bm (n - 1 - k) / (s - k)) ∧
      ∑ j ∈ Finset.Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) = 1) ∧
    (∃ c : ℝ, ∀ i ∈ Finset.Icc 1 n,
      ∑ j ∈ Finset.Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) *
        potentialKernel 2 (![(i : ℤ) - 1, (i : ℤ) - 1] - ![(j : ℤ) - 1, (j : ℤ) - 1]) = c) ∧
    ∀ j ∈ Finset.Icc 1 n,
      extHarmonicMeasure (((Finset.Icc 1 n).image fun i : ℕ => (![(i : ℤ) - 1, (i : ℤ) - 1] : Fin 2 → ℤ)) :
          Set (Fin 2 → ℤ)) ![(j : ℤ) - 1, (j : ℤ) - 1] =
        Polya.bm (j - 1) * Polya.bm (n - j)) ∧
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    c / Real.sqrt n ≤ extHarmonicMeasure (((Finset.Icc 1 n).image fun i : ℕ =>
        (![(i : ℤ) - 1, (i : ℤ) - 1] : Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 ∧
      extHarmonicMeasure (((Finset.Icc 1 n).image fun i : ℕ =>
        (![(i : ℤ) - 1, (i : ℤ) - 1] : Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 ≤ C / Real.sqrt n

/-- `x.central-binomial-weights` (65beea4 line 1284, statement lines 1284-1299): let `b_k = 4^{-k} C(2k, k)`, `n ≥ 1`,
`(S_m)_{m ≥ 0}` simple random walk on `ℤ` from `0`, and `T` the largest time `m ≤ 2n - 2` with `S_m = 0`. (a) The
probability that `S` does not return to `0` during its first `2ℓ` steps is `b_ℓ`, for every `ℓ ≥ 0`.
(b) `P{T = 2j - 2} = b_{j-1} b_{n-j}` for `1 ≤ j ≤ n`, and `∑_{j=1}^n b_{j-1} b_{n-j} = 1`.

(reading: "does not return to `0` during its first `2ℓ` steps" is `S_m ≠ 0` for `1 ≤ m ≤ 2ℓ`. `T` exists since
`S_0 = 0`; the event `{T = 2j - 2}` is written out from the definition of `T` as the largest zero:
`S_{2j-2} = 0` and `S_m ≠ 0` for `2j - 2 < m ≤ 2n - 2`. Probabilities are real numbers through `.toReal`.) -/
def x_central_binomial_weights : Prop :=
  (∀ ℓ : ℕ, (driverLaw {ω | ∀ m : ℕ, 1 ≤ m → m ≤ 2 * ℓ → (zd 1).walkPath 0 ω m ≠ 0}).toReal = Polya.bm ℓ) ∧
  ∀ n : ℕ, 1 ≤ n →
    (∀ j : ℕ, 1 ≤ j → j ≤ n →
      (driverLaw {ω | (zd 1).walkPath 0 ω (2 * j - 2) = 0 ∧
          ∀ m : ℕ, 2 * j - 2 < m → m ≤ 2 * n - 2 → (zd 1).walkPath 0 ω m ≠ 0}).toReal =
        Polya.bm (j - 1) * Polya.bm (n - j)) ∧
    ∑ j ∈ Finset.Icc 1 n, Polya.bm (j - 1) * Polya.bm (n - j) = 1

end LaplacianGrowth.Book.Statement
