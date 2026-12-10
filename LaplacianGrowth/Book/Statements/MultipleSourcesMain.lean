import LaplacianGrowth.Stack.Rotor
import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.MultipleSources.Defs

/-!
# Statements: `chapter-multiple-sources.tex`, the main theorem

One `Prop` for the theorem `t.multiple-sources` (book pin `65beea4`, `chapter-multiple-sources.tex`, "MS", lines
79-102), with its three parts (i) divisible sandpile, (ii) rotor aggregation, (iii) internal DLA. Docstring line
numbers are lines of MS. No new definition: the divisible objects are those of `Divisible/`, the stack objects those of
`Stack.Basic` and `Stack.Rotor`, the internal DLA objects those of `Growth/IDLA/Defs.lean`, the multiple-sources
objects those of `MultipleSources/Defs.lean`. The readings are those of the frozen statements of the chapter
(`Book/Statements/MultipleSources.lean`, `Book/Statements/MultipleSourcesRotor.lean`) and of the
internal DLA statements (`Book/Statements/IDLA.lean`), listed in the docstring.
-/

open Filter Topology MeasureTheory

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth LaplacianGrowth.Digraph LaplacianGrowth.Stack LaplacianGrowth.MultipleSources

/-- `t.multiple-sources` (65beea4 line 79, statement lines 79-102), in the setting of lines 65-75: "For each positive
integer `n`, we start all three models from `σ_n = n δ_0 + n δ_{b_n}`, where `b_n ∈ ℤ²`. Let `u_n` be the odometer of
the divisible sandpile, let `ξ_n = σ_n + Δu_n` be its final mass, and let `S_n = {u_n > 0}` be its toppled set. By
Lemma `l.odom-support`, `S_n` is finite and `ξ_n = 1` on `S_n`, and `0 ≤ ξ_n ≤ 1` ... Let `A^R_n` be the rotor
aggregate and `A_n` the internal DLA cluster, both of `2n` sites" (lines 65-72).

"Let `p ∈ ℝ²`, and let `b_n ∈ ℤ²` satisfy `b_n/√n → p` as `n → ∞`. Then the following hold." (lines 80-81)

* (i) "For every `ε > 0` and all sufficiently large `n`, `√n Ω(p)_ε ∩ ℤ² ⊂ {ξ_n = 1} ⊂ {ξ_n > 0} ⊂ √n Ω(p)^ε`."
  (lines 83-88)
* (ii) "For every `ε > 0` and all sufficiently large `n`, uniformly over the rotor stacks,
  `√n Ω(p)_ε ∩ ℤ² ⊂ A^R_n ⊂ √n Ω(p)^ε`." (lines 89-94)
* (iii) "Under every coupling of the clusters `(A_n)_{n ≥ 1}`, with probability one, for every `ε > 0` and all
  sufficiently large `n`, `√n Ω(p)_ε ∩ ℤ² ⊂ A_n ⊂ √n Ω(p)^ε`." (lines 95-100)

(reading, common to the three parts: the plane `ℝ²` is `ℂ` and `ℤ²` is `Fin 2 → ℤ` with the lattice digraph `zd 2`
(as in `Book/Statements/MultipleSources.lean`). `b : ℕ → ℤ²` is indexed from `n = 0`; "`b_n/√n → p`" is
`Tendsto (fun n => pn n (b n)) atTop (𝓝 p)` with `pn n b = b/√n` (the value at `n = 0` plays no role in a limit).
`Ω(p)` is `limitShape p` (lines 43-45), `Ω(p)_ε` and `Ω(p)^ε` are `innerNbhd (limitShape p) ε` and
`outerNbhd (limitShape p) ε` (lines 46-53). A site `x` lies in `√n E` iff `x/√n ∈ E` for `n ≥ 1`, written
`scaledSite n x ∈ E`; since `N` is existential it may be taken `≥ 1`, so the junk value `scaledSite 0 x = 0` is never
forced. An inclusion of sets of sites is written site by site. In (i) and (ii), "for every `ε > 0` and all
sufficiently large `n`" is `∀ ε > 0, ∃ N, ∀ n ≥ N`: `N` is chosen after `p`, `(b_n)` and `ε`.)

(reading of (i): the divisible objects are written as in the frozen `t_LAP` and `t_divsandcirc` (`Book/Statements/DivisibleScaling.lean`):
`σ_n` is `Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)` (for `b_n = 0` this is `2n δ_0`, as is the book's sum), the
odometer `u_n` is `(zd 2).divOdometerLim σ_n v`, with values in `[0, ∞]`, and `ξ_n` is `(zd 2).divFinal σ_n v`, for
every thorough toppling sequence `v`. The facts of the setting (lines 69-71) are the first conjunct of (i), for every
`n`: `S_n = {u_n > 0}` is finite, `u_n < ∞` (so that `ξ_n` is `σ_n` plus the Laplacian of the real odometer),
`ξ_n = 1` on `S_n`, and `0 ≤ ξ_n ≤ 1`. The three inclusions are three implications for each site; the middle one,
`{ξ_n = 1} ⊂ {ξ_n > 0}`, is stated as printed.)

(reading of (ii): as in the frozen `l_ms_rotor_inner` (`Book/Statements/MultipleSourcesRotor.lean`). The rotor stacks (lines 73-75) are
`ρ : Stacks (zd 2)` with `IsRotorStack ρ`; `σ_n` is `Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)`; "uniformly over
the rotor stacks" is `∃ N, ∀ n ≥ N, ∀ ρ, IsRotorStack ρ → …`, one `N` for all rotor stacks. The rotor aggregate
`A^R_n` is read by reading M5 of `Book/Statements/RotorAggregate.lean`: a complete sequence of legal moves from `σ_n` exists, and the set `A` left occupied
by every such sequence (`IsStackAggregate ρ σ_n A v`) lies between the two scaled neighborhoods.)

(reading of (iii): the internal DLA cluster `A_n` "of `2n` sites" (line 72) started from `σ_n` is the cluster of `2n`
particles, particles `0, …, n - 1` started at `0` and particles `n, …, 2n - 1` at `b_n`, released in this order, each
performing an independent simple random walk until it first reaches an unoccupied site (as in `Book/Statements/IDLA.lean`): its law
is `idlaLaw 2 (fun i => if i < n then 0 else b n) (2 * n)`. The book does not fix an order of release; the law does
not depend on it (the stack description of internal DLA with the abelian property,
`chapter-idla-single-source.tex` 74-78 and 129-132), so listing the starts at `0` first is a choice of presentation.
"Under every coupling of the clusters
`(A_n)_{n ≥ 1}`" is: for every probability space `(Ω', μ)`, `Ω' : Type u`, and every family of random finite sets
`A n : Ω' → Finset ℤ²` such that `A n` is measurable with law the law of the cluster for `n`
(`IsIDLACoupling μ A …`), nothing being assumed about the joint law. The family is indexed from `n = 0`, where the
cluster is empty; this adds no constraint. "With probability one, for every `ε > 0` and all sufficiently large `n`"
is `∀ᵐ ω ∂μ, ∀ ε > 0, ∃ N, ∀ n ≥ N`: one event of probability one for all `ε`, with `N` depending on `ω` and `ε`.) -/
def t_multiple_sources : Prop :=
  ∀ (p : ℂ) (b : ℕ → Fin 2 → ℤ), Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p) →
    -- (i) the divisible sandpile
    ((∀ (n : ℕ) (v : ℕ → (Fin 2 → ℤ)), IsThorough v →
        {x : Fin 2 → ℤ | 0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x}.Finite ∧
        ∀ x : Fin 2 → ℤ,
          (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x < ⊤ ∧
          (0 < (zd 2).divOdometerLim (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x →
            (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x = 1) ∧
          0 ≤ (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x ∧
          (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ v : ℕ → (Fin 2 → ℤ), IsThorough v → ∀ x : Fin 2 → ℤ,
        (scaledSite n x ∈ innerNbhd (limitShape p) ε →
          (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x = 1) ∧
        ((zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x = 1 →
          0 < (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x) ∧
        (0 < (zd 2).divFinal (Pi.single 0 (n : ℝ) + Pi.single (b n) (n : ℝ)) v x →
          scaledSite n x ∈ outerNbhd (limitShape p) ε)) ∧
    -- (ii) rotor aggregation
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ ρ : Stacks (zd 2), IsRotorStack ρ →
      (∃ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
        IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v) ∧
      ∀ (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
        IsStackAggregate ρ (Pi.single 0 (n : ℤ) + Pi.single (b n) (n : ℤ)) A v →
          (∀ x : Fin 2 → ℤ, scaledSite n x ∈ innerNbhd (limitShape p) ε → x ∈ A) ∧
          (∀ x ∈ A, scaledSite n x ∈ outerNbhd (limitShape p) ε)) ∧
    -- (iii) internal DLA
    ∀ (Ω' : Type u) [MeasurableSpace Ω'] (μ : Measure Ω') (A : ℕ → Ω' → Finset (Fin 2 → ℤ)),
      IsIDLACoupling μ A (fun n => idlaLaw 2 (fun i => if i < n then 0 else b n) (2 * n)) →
        ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
          (∀ x : Fin 2 → ℤ, scaledSite n x ∈ innerNbhd (limitShape p) ε → x ∈ A n ω) ∧
          (∀ x ∈ A n ω, scaledSite n x ∈ outerNbhd (limitShape p) ε)

end LaplacianGrowth.Book.Statement
