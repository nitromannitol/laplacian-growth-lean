import LaplacianGrowth.Walk.HitTime

/-!
# Truncated expected hitting times, and comparison of two digraphs

For the proof of `l.lemma:stabilize-on-infinite-graph` (`chapter-sandpile.tex`, lines 553-591) the hitting time of `B^c` on
the infinite graph is compared with the hitting time of the sink `s` on the finite multigraph. Their out-edges agree only up
to a permutation (heads outside `B` are replaced by `s`), so the two walks are not pathwise equal. The truncated expectations
`e_n(x) = E_x[min(τ_A, n)]` obey the first-step recursion
`e_0 = 0`, `e_{n+1}(x) = 1 + (1/deg x) ∑_i e_n(head x i)` off `A` and `e_n = 0` on `A`,
which is invariant under such a relabelling; and `E_x τ_A = sup_n e_n(x)` by monotone convergence.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-- First-step recursion for the truncated expected hitting times. -/
theorem truncHitTime_succ (A : Set V) (n : ℕ) (x : V) (hx : x ∉ A) (hdeg : 0 < G.deg x) :
    G.truncHitTime A (n + 1) x =
      1 + (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x), G.truncHitTime A n (G.head x i) := by
  letI : MeasurableSpace V := ⊤
  have hF : ∀ m : ℕ, Measurable (fun p : ℕ → V => ((min (hitTime A p) (m : ℕ∞) : ℕ∞) : ℝ≥0∞)) := fun m =>
    (measurable_of_countable (fun t : ℕ∞ => ((min t (m : ℕ∞) : ℕ∞) : ℝ≥0∞))).comp (measurable_hitTime_of_measurableSet A MeasurableSpace.measurableSet_top)
  have hpt : ∀ q : ℕ → V, ((min (hitTime A (seqCons x q)) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) =
      ((min (hitTime A q) (n : ℕ∞) : ℕ∞) : ℝ≥0∞) + 1 := fun q => by
    rw [hitTime_seqCons_of_not_mem A x q hx, Nat.cast_succ, min_add_add_right, ENat.toENNReal_add,
      ENat.toENNReal_one]
  have hstep : ∀ i : Fin (G.deg x),
      ∫⁻ ω, ((min (hitTime A (seqCons x (G.walkPath (G.head x i) ω))) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞)
        ∂driverLaw = 1 + G.truncHitTime A n (G.head x i) := by
    intro i
    have hm : Measurable fun ω : ℕ → ℝ =>
        ((min (hitTime A (G.walkPath (G.head x i) ω)) (n : ℕ∞) : ℕ∞) : ℝ≥0∞) :=
      (hF n).comp (measurable_walkPath G _)
    simp only [hpt]
    rw [lintegral_add_left hm (fun _ => (1 : ℝ≥0∞)), lintegral_const, measure_univ, mul_one]
    exact add_comm _ _
  have hmain := lintegral_walkPath_firstStep G x hdeg
    (fun p => ((min (hitTime A p) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞)) (hF (n + 1))
  have hdeg' : (G.deg x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hdeg.ne'
  have hdegT : (G.deg x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  change ∫⁻ ω, ((min (hitTime A (G.walkPath x ω)) ((n + 1 : ℕ) : ℕ∞) : ℕ∞) : ℝ≥0∞) ∂driverLaw = _
  rw [hmain]
  simp only [hstep]
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ENNReal.inv_mul_cancel hdeg' hdegT, add_comm]

/-- Comparison of two digraphs along a vertex map `φ`: if `φ` carries `A` onto the pull-back of `A'`, and off `A` the
out-edges of `x` and of `φ x` have the same heads after `φ` (as multisets, expressed by sums of arbitrary functions), then
all truncated expected hitting times agree. -/
theorem truncHitTime_map {W : Type*} (G' : Digraph W) (A : Set V) (A' : Set W)
    (φ : V → W) (hA : ∀ x, x ∈ A ↔ φ x ∈ A') (hpos : ∀ x, x ∉ A → 0 < G.deg x)
    (hsum : ∀ x, x ∉ A → ∀ c, φ x = c → ∀ g : W → ℝ≥0∞,
      ∑ i, g (φ (G.head x i)) = ∑ j, g (G'.head c j)) :
    ∀ (n : ℕ) (x : V), G.truncHitTime A n x = G'.truncHitTime A' n (φ x) := by
  intro n
  induction n with
  | zero => intro x; rw [FiniteVolume.truncExit_zero, FiniteVolume.truncExit_zero]
  | succ n ih =>
    intro x
    by_cases hx : x ∈ A
    · rw [FiniteVolume.truncExit_of_mem G A _ x hx, FiniteVolume.truncExit_of_mem G' A' _ _ ((hA x).1 hx)]
    · have hx' : φ x ∉ A' := fun h => hx ((hA x).2 h)
      have hdeg : (G.deg x : ℝ≥0∞) = G'.deg (φ x) := by
        have := hsum x hx _ rfl (fun _ => 1)
        simpa using this
      have hdeg' : G.deg x = G'.deg (φ x) := by exact_mod_cast hdeg
      rw [truncHitTime_succ G A n x hx (hpos x hx), truncHitTime_succ G' A' n (φ x) hx' (hdeg' ▸ hpos x hx)]
      simp only [ih]
      rw [hdeg, hsum x hx _ rfl (fun w => G'.truncHitTime A' n w)]

/-- The expected hitting times of `A` and of `A'` agree along a vertex map as in `truncHitTime_map`. -/
theorem expHitTime_map {W : Type*} (G' : Digraph W) (A : Set V) (A' : Set W)
    (φ : V → W) (hA : ∀ x, x ∈ A ↔ φ x ∈ A') (hpos : ∀ x, x ∉ A → 0 < G.deg x)
    (hsum : ∀ x, x ∉ A → ∀ c, φ x = c → ∀ g : W → ℝ≥0∞,
      ∑ i, g (φ (G.head x i)) = ∑ j, g (G'.head c j)) (x : V) :
    G.expHitTime A x = G'.expHitTime A' (φ x) := by
  rw [expHitTime_eq_iSup G A x, expHitTime_eq_iSup G' A' (φ x)]
  exact iSup_congr fun n => truncHitTime_map G G' A A' φ hA hpos hsum n x

/-- Sums over the out-edges of `x`, grouped by the image of the head: a finite-fibre expansion. -/
theorem sum_comp_head {W U : Type*} [Fintype U] [DecidableEq U] (G : Digraph W) (x : W) (f : W → U)
    (g : U → ℝ≥0∞) :
    ∑ i : Fin (G.deg x), g (f (G.head x i)) =
      ∑ u : U, ((Finset.univ.filter fun i : Fin (G.deg x) => f (G.head x i) = u).card : ℝ≥0∞) * g u := by
  calc ∑ i : Fin (G.deg x), g (f (G.head x i))
      = ∑ i : Fin (G.deg x), ∑ u : U, if f (G.head x i) = u then g u else 0 := by simp
    _ = ∑ u : U, ∑ i : Fin (G.deg x), if f (G.head x i) = u then g u else 0 := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end LaplacianGrowth.Digraph
