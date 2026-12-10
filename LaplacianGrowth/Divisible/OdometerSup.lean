import LaplacianGrowth.Divisible.ParallelProc

/-!
# Parallel toppling has odometer `u_∞^σ` (`l.odometer-sup`)

`chapter-divisible-sandpile.tex`, lines 525-557.
-/

open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- `l.odometer-sup` (i): `u_∞^σ` is finite everywhere or `≡ ∞`. -/
theorem divOdometerInf_lt_top_or_eq_top (σ : V → ℝ) :
    (∀ v, G.divOdometerInf σ v < ⊤) ∨ ∀ v, G.divOdometerInf σ v = ⊤ := by
  by_cases h : (G.divF σ).Nonempty
  · obtain ⟨f, hf⟩ := h
    refine Or.inl fun v => ?_
    unfold divOdometerInf
    exact lt_of_le_of_lt (iInf₂_le f hf) ENNReal.ofReal_lt_top
  · refine Or.inr fun v => ?_
    have hempty : ∀ f, f ∉ G.divF σ := fun f hf => h ⟨f, hf⟩
    unfold divOdometerInf
    exact le_antisymm le_top (le_iInf₂ fun f hf => absurd hf (hempty f))

omit [DecidableEq V] in
/-- If `P_∞(y) = ∞`, then `P_k(y)` exceeds every real number for some `k` (the supremum is `∞`). -/
theorem odoSup_exists_gt (σ : V → ℝ) {y : V} (hy : procOdometer G.parallelProc σ y = ⊤) (r : ℝ) :
    ∃ k : ℕ, r < G.parallelOdometer σ k y := by
  have h : ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k y) = ⊤ := (G.procOdometer_parallelProc σ y).symm.trans hy
  have hr : ENNReal.ofReal r < ⨆ k, ENNReal.ofReal (G.parallelOdometer σ k y) := by
    rw [h]
    exact ENNReal.ofReal_lt_top
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hr
  refine ⟨k, ?_⟩
  by_contra hcon
  push Not at hcon
  exact absurd hk (not_lt.2 (ENNReal.ofReal_le_ofReal hcon))

omit [DecidableEq V] in
/-- Book lines 547-554: the update rule gives `P_{k+1}(x) ≥ (P_k(y) + σ(x) - 1)/deg x` for an out-neighbour `y` of `x`
(the other terms of the sum are nonnegative). -/
theorem odoSup_update_ge (σ : V → ℝ) {x y : V} (hdeg : 1 ≤ G.deg x) (hxy : G.Adj x y) (k : ℕ) :
    (G.parallelOdometer σ k y + (σ x - 1)) / G.deg x ≤ G.parallelOdometer σ (k + 1) x := by
  obtain ⟨i, rfl⟩ := hxy
  rw [G.parallelOdometer_succ_eq_max σ k x hdeg]
  refine le_trans ?_ (le_max_right _ _)
  have hsum : G.parallelOdometer σ k (G.head x i) ≤
      ∑ j : Fin (G.deg x), G.parallelOdometer σ k (G.head x j) :=
    Finset.single_le_sum (f := fun j => G.parallelOdometer σ k (G.head x j))
      (fun j _ => G.parallelOdometer_nonneg σ k (G.head x j)) (Finset.mem_univ i)
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  linarith

omit [DecidableEq V] in
/-- Book lines 547-554: if `P_∞(y) = ∞` and `y` is an out-neighbour of `x`, then `P_∞(x) = ∞`. -/
theorem odoSup_top_of_adj (σ : V → ℝ) {x y : V} (hdeg : 1 ≤ G.deg x) (hxy : G.Adj x y)
    (hy : procOdometer G.parallelProc σ y = ⊤) : procOdometer G.parallelProc σ x = ⊤ := by
  rw [G.procOdometer_parallelProc σ x]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.mpr (by omega)
  obtain ⟨k, hk⟩ := G.odoSup_exists_gt σ hy ((G.deg x : ℝ) * (r : ℝ) - σ x + 1)
  have h1 : (r : ℝ) ≤ (G.parallelOdometer σ k y + (σ x - 1)) / G.deg x := by
    rw [le_div_iff₀ hD]
    linarith
  have h2 : ENNReal.ofReal (r : ℝ) ≤ ENNReal.ofReal (G.parallelOdometer σ (k + 1) x) :=
    ENNReal.ofReal_le_ofReal (h1.trans (G.odoSup_update_ge σ hdeg hxy k))
  rw [ENNReal.ofReal_coe_nnreal] at h2
  exact h2.trans (le_iSup (fun k => ENNReal.ofReal (G.parallelOdometer σ k x)) (k + 1))

omit [DecidableEq V] in
/-- `l.odometer-sup` (ii): parallel toppling has odometer `u_∞^σ`. -/
theorem procOdometer_parallelProc_eq_divOdometerInf (hs : G.IsSimple) (hsym : G.IsSymmetric)
    (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) (v : V) :
    procOdometer G.parallelProc σ v = G.divOdometerInf σ v := by
  have hdeg : ∀ x, 1 ≤ G.deg x := one_le_deg_of_isStronglyConnected G hc
  -- `P_∞^σ ≤ u_∞^σ` (book: Proposition `p.generalLAP` (i))
  have hle : ∀ x, procOdometer G.parallelProc σ x ≤ G.divOdometerInf σ x := fun x => by
    unfold divOdometerInf
    exact le_iInf₂ fun f hf => G.procOdometer_le_of_mem_divF hs hsym hdeg σ G.parallelProc
      G.isTopplingProcedure_parallelProc (G.isLegalProc_parallelProc σ) f hf x
  by_cases hfin : ∀ x, procOdometer G.parallelProc σ x < ⊤
  · exact G.procOdometer_eq_divOdometerInf hs hsym hdeg σ G.parallelProc
      G.isTopplingProcedure_parallelProc (G.isLegalProc_parallelProc σ)
      (G.isStabilizing_parallelProc hs hsym hdeg σ hfin) v
  · -- some `w` has `P_∞(w) = ∞`; then `∞` propagates to every vertex along paths into `w`
    push Not at hfin
    obtain ⟨w, hw⟩ := hfin
    have htw : procOdometer G.parallelProc σ w = ⊤ := top_le_iff.1 hw
    have hall : ∀ x, procOdometer G.parallelProc σ x = ⊤ := by
      intro x
      have key : ∀ y, Relation.ReflTransGen G.Adj x y → procOdometer G.parallelProc σ y = ⊤ →
          procOdometer G.parallelProc σ x = ⊤ := by
        intro y hr
        induction hr with
        | refl => exact id
        | tail _ hbc ih => exact fun hy => ih (G.odoSup_top_of_adj σ (hdeg _) hbc hy)
      exact key w (hc x w) htw
    have h1 : ⊤ ≤ G.divOdometerInf σ v := by
      rw [← hall v]
      exact hle v
    exact (hall v).trans (top_le_iff.1 h1).symm

end LaplacianGrowth.Digraph

/-! Moved from `Divisible/PoissonClocksProc.lean` (shared by several modules). -/

namespace LaplacianGrowth.PoissonClocks

noncomputable section

open Filter Topology Set
open scoped NNReal
universe u

variable {V : Type u} (G : Digraph V) {ω : V × ℕ → ℝ}

lemma laplacian_congr_at {f g : V → ℝ} {v : V} (hv : f v = g v) (hh : ∀ i, f (G.head v i) = g (G.head v i)) :
    G.laplacian f v = G.laplacian g v := by
  unfold Digraph.laplacian
  exact Finset.sum_congr rfl fun i _ => by rw [hh i, hv]

end

end LaplacianGrowth.PoissonClocks

/-! Moved from `Divisible/ExercisesTransience.lean` (shared by several modules). -/

namespace LaplacianGrowth.ExercisesTransience

noncomputable section

open MeasureTheory
open scoped ENNReal
open Digraph
universe u

variable {V : Type u} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- `Δ(c g) = c Δg`. -/
theorem laplacian_const_mul (c : ℝ) (g : V → ℝ) (x : V) :
    G.laplacian (fun y => c * g y) x = c * G.laplacian g x := by
  unfold Digraph.laplacian
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end

end LaplacianGrowth.ExercisesTransience
