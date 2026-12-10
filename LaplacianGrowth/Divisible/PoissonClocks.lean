import LaplacianGrowth.Divisible.PoissonClocksProc

/-!
# Poisson clocks as a toppling procedure (`E.poisson2`)

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 467-503. Suppose every vertex of `G` has degree at most an
integer `deg_max ≥ 1`, and use the independent Poisson clocks of `E.poisson` (ring times with i.i.d. increments,
exponential of mean `1`). Then (1) the event `A_N(v₀, t₀)` has probability at most `(deg_max + 1)^N t₀^N / N!`
(lines 479-488, `measure_backward_chain_le`), and (2) almost surely the displayed formula of lines 472-478 defines a
toppling procedure (lines 489-503, `ae_isGoodClocks` and `existsUnique_poissonClockProc`).
-/

namespace LaplacianGrowth.PoissonClocks

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

universe u

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- `E.poisson2` (65beea4 lines 467-503), Poisson clocks as a toppling procedure, with the ring times
`t_k^v = ringTime ω v k`: (1) `P{A_N(v₀, t₀)} ≤ (deg_max + 1)^N t₀^N / N!`; (2) almost surely the displayed formula
defines a toppling procedure (there is exactly one toppling procedure that satisfies it). -/
theorem poisson_clocks_toppling_procedure (hc : G.IsStronglyConnected) {D : ℕ} (hD : ∀ v, G.deg v ≤ D)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ν = expMeasure 1) :
    (∀ (v₀ : V) (t₀ : ℝ) (N : ℕ), 0 < t₀ → 1 ≤ N →
      iidLaw (V × ℕ) ν {ω | ∃ (w : Fin (N + 1) → V) (τ : Fin (N + 1) → ℝ), w 0 = v₀ ∧ τ 0 = t₀ ∧ StrictAnti τ ∧
          0 < τ (Fin.last N) ∧ ∀ j : Fin N, (∃ k : ℕ, 1 ≤ k ∧ τ j.succ = ringTime ω (w j.succ) k) ∧
            (w j.succ = w j.castSucc ∨ G.Adj (w j.castSucc) (w j.succ))} ≤
        ENNReal.ofReal (((D : ℝ) + 1) ^ N * t₀ ^ N / (N.factorial : ℝ))) ∧
    ∀ᵐ ω ∂iidLaw (V × ℕ) ν, ∃! U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ∧
      ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
        (∑' k : ℕ, if ringTime ω v (k + 1) ≤ t then
          max (σ v + G.laplacian
            (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ) (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0
          else 0) / G.deg v := by
  refine ⟨fun v₀ t₀ N ht₀ _ => measure_backward_chain_le G hD ν hν v₀ ht₀ N, ?_⟩
  filter_upwards [ae_isGoodClocks G ν hc hD hν] with ω h
  exact existsUnique_poissonClockProc G h

end LaplacianGrowth.PoissonClocks
