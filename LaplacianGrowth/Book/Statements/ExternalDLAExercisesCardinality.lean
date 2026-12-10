import LaplacianGrowth.Growth.ExternalDLA.HighDimDefs

/-!
# Statements: exercises of `chapter-external-dla.tex` on harmonic measure and the number of sites, `d ≥ 3`

Book pin `65beea4`: `x.hd-cardinality` (lines 1388-1407) and `x.hd-cardinality-sharp` (lines 1409-1425); solutions in
`chapter-solutions.tex` (lines 3857-3897, 3899-3931).

Readings, those of the frozen statements of the section (`LaplacianGrowth/Book/Statements/ExternalDLAHighDim.lean`):
`ℤ^d` is `Fin d → ℤ` with `zd d`; `|x|` is `zdNorm x`; `rad` is `zdRad`; `𝒢` is `zdGreen d`; `esc_K` is `zdEsc d K`,
`cap(K)` is `zdCap d K`, `ℋ_K` is `zdHarmonicMeasureInf d K`; finite sets are `Finset`s, coerced to sets; external DLA on
`ℤ^d` is a process with `IsExternalDLA (zdHarmonicMeasureInf d)` on an arbitrary probability space, `Ω : Type u`, and the
statements quantify over every such process; `𝓕_n` is `growthSigma X n` and `P{E | 𝓕_n}` is Mathlib's `μ⟦E | 𝓕_n⟧`;
constants depending only on `d` are quantified after `d` and before everything else; "almost surely, ... for all
sufficiently large `n`" is `∀ᵐ ω ∂μ, ∀ᶠ n in atTop`. The discrete ball `𝔹^∙_s = {y : |y| < s}` is `zdBall d s`; `e₁` is
the first basis vector, the site `j e₁` is `fun i => if i.val = 0 then j else 0`. Exponents `2/d` and `-(d-2)/d` are real
powers.
-/

open MeasureTheory Filter Topology
open scoped ProbabilityTheory

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `x.hd-cardinality` (65beea4 line 1388, lines 1388-1407): let `d ≥ 3`. (a) For every finite nonempty `K ⊂ ℤ^d` with
`|K| = n`: `2d ∑_{x ∈ K} 𝒢(x - y) ≤ C n^{2/d}` for every `y ∈ ℤ^d`, and `ℋ_K(x) ≤ 1/cap(K) ≤ C n^{-(d-2)/d}` for every
`x ∈ K`. (b) For external DLA `(𝒳_n)` on `ℤ^d`: `P{Z_j = z | 𝓕_{j-1}} ≤ C j^{-(d-2)/d}` for every `j ≥ 1` and every site
`z`; `P{rad(𝒳_n) ≥ ℓ} ≤ (C n^{2/d}/ℓ)^ℓ` for all integers `n, ℓ ≥ 1`; almost surely `rad(𝒳_n) ≤ C n^{2/d}` for all
sufficiently large `n`.

(reading: one constant `C` after `d` for all parts ("`C`" of each part depends only on `d`; every bound is monotone in
`C`, so the largest constant serves all). `ℋ_K(x) ≤ 1/cap(K) ≤ C n^{-(d-2)/d}` is two conjuncts, the second not depending
on `x`. The conditional probability is defined up to null sets: for every `j = n + 1 ≥ 1`, almost surely, for every site
`z`. `P{rad(𝒳_n) ≥ ℓ}` is `μ {ω | ℓ ≤ rad(𝒳_n(ω))}`, a probability, compared in `[0, ∞]` with `ofReal` of the bound.
The hints concern the proof.) -/
def x_hd_cardinality : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C : ℝ,
    (∀ K : Finset (Fin d → ℤ), K.Nonempty →
      (∀ y : Fin d → ℤ, 2 * d * ∑ x ∈ K, zdGreen d (x - y) ≤ C * (K.card : ℝ) ^ (2 / (d : ℝ))) ∧
      (∀ x ∈ K, zdHarmonicMeasureInf d (K : Set (Fin d → ℤ)) x ≤ 1 / zdCap d (K : Set (Fin d → ℤ))) ∧
      1 / zdCap d (K : Set (Fin d → ℤ)) ≤ C * (K.card : ℝ) ^ (-((d : ℝ) - 2) / d)) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) (X : ℕ → Ω → Finset (Fin d → ℤ)) (Z : ℕ → Ω → Fin d → ℤ),
      IsExternalDLA (zdHarmonicMeasureInf d) μ X Z →
        (∀ n : ℕ, ∀ᵐ ω ∂μ, ∀ z : Fin d → ℤ,
          (μ⟦Z (n + 1) ⁻¹' {z} | growthSigma X n⟧) ω ≤ C * ((n : ℝ) + 1) ^ (-((d : ℝ) - 2) / d)) ∧
        (∀ n ℓ : ℕ, 1 ≤ n → 1 ≤ ℓ →
          μ {ω | (ℓ : ℝ) ≤ zdRad (X n ω)} ≤ ENNReal.ofReal ((C * (n : ℝ) ^ (2 / (d : ℝ)) / ℓ) ^ ℓ)) ∧
        ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, zdRad (X n ω) ≤ C * (n : ℝ) ^ (2 / (d : ℝ))

/-- `x.hd-cardinality-sharp` (65beea4 line 1409, lines 1409-1425): let `d ≥ 4`. For integers `s, L ≥ 2` let
`K = 𝔹^∙_s ∪ {j e₁ : 0 ≤ j ≤ Ls}` and `x = Ls e₁`. (a) `cap(𝔹^∙_s) ≤ C s^{d-2}`, and
`cap(E ∪ F) ≤ cap(E) + |F ∖ E|` for all finite nonempty `E, F ⊂ ℤ^d`. (b) There is `L`, depending only on `d`, such that
`esc_K(x) ≥ c` for every `s`; and `ℋ_K(x) ≥ c |K|^{-(d-2)/d}`.

(reading: `C` of (a) after `d`, for every integer `s ≥ 2`; `L ≥ 2` and `c > 0` after `d`, then every integer `s ≥ 2`; one
`c` for both claims of (b) (the smaller serves both). `K` and `x` are `let`s for each `s`; `K` is a `Set` (the ball
`zdBall` is a set), finite, and `|K|` is `Set.ncard K`. The hint concerns the proof.) -/
def x_hd_cardinality_sharp : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    (∃ C : ℝ, ∀ s : ℕ, 2 ≤ s → zdCap d (zdBall d s) ≤ C * (s : ℝ) ^ ((d : ℝ) - 2)) ∧
    (∀ E F : Finset (Fin d → ℤ), E.Nonempty → F.Nonempty →
      zdCap d ((E ∪ F : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ≤ zdCap d (E : Set (Fin d → ℤ)) + ((F \ E).card : ℝ)) ∧
    ∃ L : ℕ, 2 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ s : ℕ, 2 ≤ s →
      let K : Set (Fin d → ℤ) :=
        zdBall d s ∪ {y | ∃ j : ℕ, j ≤ L * s ∧ y = fun i => if i.val = 0 then (j : ℤ) else 0}
      let x : Fin d → ℤ := fun i => if i.val = 0 then ((L * s : ℕ) : ℤ) else 0
      c ≤ zdEsc d K x ∧ c * (K.ncard : ℝ) ^ (-((d : ℝ) - 2) / d) ≤ zdHarmonicMeasureInf d K x

end LaplacianGrowth.Book.Statement
