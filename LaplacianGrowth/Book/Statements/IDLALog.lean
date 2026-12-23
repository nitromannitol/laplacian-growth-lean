import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-!
# Statements: `chapter-idla-log-temporary.tex`

Proposed addition of December 2026, from the temporary chapter on the logarithmic fluctuations of internal DLA in `ℤ^d`.
The chapter is not yet checked by the authors. The theorem is known (Jerison, Levine and Sheffield; Asselah and
Gaudillière); only the proof in the chapter is new, and its text has not been refereed.

Readings common to both statements, as in `Book/Statements/IDLA.lean`:

* `ℤ^d` is `Fin d → ℤ`; the discrete ball `𝔹_r` is `zdBall d r`, the sites of Euclidean norm less than `r`, which is
  empty for `r ≤ 0`; the radius `r = (n/ω_d)^{1/d}` is `pointSourceRadius d n`.
* The cluster `A_n` of `n` particles started at the origin is `idlaCluster d (fun _ => 0) ω n`, and the drivers `ω` of
  the independent simple random walks have the law `walksLaw`. One `ω` gives the clusters for all `n`, so they grow one
  from another.
* `log` is the natural logarithm, and the width `m` is `K log r` when `d = 2` and `K √(log r)` when `d ≥ 3`.
-/

open MeasureTheory

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth

/-- `t.idla-log`, for `d ≥ 2` and `p > 0`. For some constants `K` and `n₀` that are fixed by `d` and `p`
alone, every cluster of at least `n₀` particles satisfies `𝔹_{r-m} ⊆ A_n ⊆ 𝔹_{r+m}` except on an event of probability
at most `r^{-p}`.

(reading: `K > 0` is stated too; `r^{-p}` is the real power; the probability of the event is
`(walksLaw {ω | …}).toReal`, and the event is measurable because the cluster takes countably many values. Small `n`,
where `r` or `log r` make the formulas meaningless, are excluded by `n₀`.) -/
def t_idla_log : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ p : ℝ, 0 < p →
    ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      let r := pointSourceRadius d (n : ℝ)
      let m := if d = 2 then K * Real.log r else K * Real.sqrt (Real.log r)
      1 - r ^ (-p) ≤ (walksLaw {ω | zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧
        ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)}).toReal

/-- `c.idla-log-as`, for `d ≥ 2`. One constant `K`, fixed by the dimension, makes both inclusions
`𝔹_{r-m} ⊆ A_n ⊆ 𝔹_{r+m}` (with `r` and `m` as in `t.idla-log`) hold for every large `n`, for almost every choice of
the walks.

(reading: `K > 0` is stated too; the threshold for `n` may depend on the walks.) -/
def c_idla_log_as : Prop :=
  ∀ (d : ℕ), 2 ≤ d →
    ∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂walksLaw, ∀ᶠ n : ℕ in Filter.atTop,
      let r := pointSourceRadius d (n : ℝ)
      let m := if d = 2 then K * Real.log r else K * Real.sqrt (Real.log r)
      zdBall d (r - m) ⊆ ↑(idlaCluster d (fun _ => 0) ω n) ∧ ↑(idlaCluster d (fun _ => 0) ω n) ⊆ zdBall d (r + m)

end LaplacianGrowth.Book.Statement
