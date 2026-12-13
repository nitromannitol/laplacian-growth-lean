import LaplacianGrowth.Rotor.HittingWeights
import LaplacianGrowth.Walk.HitProb

/-!
# Rotor walk against random walk: hitting a set (`p.hp`)

`chapter-rotor-basic.tex`, lines 188-234.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] [Fintype V] (G : Digraph V)

omit [DecidableEq V] [Fintype V] in
/-- Book `p.hp` (lines 198-220): the hitting probability `h = hitProbIn Z Y` is harmonic at every vertex outside `Z`.
The path to `Z` gives an out-edge at `v`, so `deg v > 0`. -/
theorem hpC_harmonic_off (Z Y : Set V) (hYZ : Y ⊆ Z) (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z) (v : V)
    (hv : v ∉ Z) : ∑ i : Fin (G.deg v), (G.hitProbIn Z Y v - G.hitProbIn Z Y (G.head v i)) = 0 := by
  obtain ⟨z, hz, hr⟩ := hpath v hv
  have hdeg : 0 < G.deg v := by
    rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, ⟨i, _⟩, _⟩
    · exact absurd (h ▸ hz : v ∈ Z) hv
    · exact Fin.pos i
  exact G.hitProbIn_harmonic Z Y hYZ v hv hdeg

open Classical in
/-- `p.hp` (65beea4 statement lines 188-205, proof lines 208-235). The proof is the printed one (lines 209-234): the weight
`h(v)` of a particle at `v` (`h = hitProbIn Z Y`) is harmonic off `Z` (`hpC_harmonic_off`, line 217), and the weight
changes by at most the bound (`abs_weight_final_sub_le`, lines 213-234). The final weight is the number of particles in
`Y`, since the final state is `0` off `Z`, `h = 1` on `Y` and `h = 0` on `Z ∖ Y` (lines 211-213). The printed appeal to
`l.rotor-hits-absorbing-set` (lines 210-211, "every particle reaches `Z`") is not needed: the statement takes a legal
actuation list that ends in a stable state, so the final state is stable by hypothesis. -/
theorem abs_hittingCount_sub_le (Y Z : Set V) (hYZ : Y ⊆ Z) (hpath : ∀ v, v ∉ Z → ∃ z ∈ Z, G.Reaches v z)
    (σ : V → ℕ) (ρ : G.RotorConfig Z) (l : List {v : V // v ∉ Z}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l)
    (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable) :
    |(∑ y ∈ Y.toFinset, ((G.actuateList ⟨σ, ρ⟩ l).σ y : ℝ)) - ∑ v, (σ v : ℝ) * G.hitProbIn Z Y v| ≤
      (1 / 2) * ∑ w ∈ Zᶜ.toFinset, ∑ i : Fin (G.deg w), |G.hitProbIn Z Y w - G.hitProbIn Z Y (G.head w i)| := by
  -- book lines 210-234: the weight `h(v)` of the particles changes by at most the bound
  have hW := G.abs_weight_final_sub_le Z (G.hitProbIn Z Y)
    (fun w hw => G.hpC_harmonic_off Z Y hYZ hpath w hw) σ ρ l hl
  -- the final configuration is `0` off `Z`, and `h = 1` on `Y`, `h = 0` on `Z \ Y`
  have hcomp : ∑ y ∈ Y.toFinset, ((G.actuateList ⟨σ, ρ⟩ l).σ y : ℝ) =
      ∑ v, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * G.hitProbIn Z Y v := by
    have h1 : ∑ v, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * G.hitProbIn Z Y v =
        ∑ v ∈ Y.toFinset, ((G.actuateList ⟨σ, ρ⟩ l).σ v : ℝ) * G.hitProbIn Z Y v := by
      refine (Finset.sum_subset (Finset.subset_univ Y.toFinset) fun v _ hvY => ?_).symm
      have hvY' : v ∉ Y := fun hY => hvY (Set.mem_toFinset.2 hY)
      by_cases hvZ : v ∈ Z
      · rw [G.hitProbIn_eq_zero Z Y v hvZ hvY', mul_zero]
      · rw [hst v hvZ, Nat.cast_zero, zero_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [G.hitProbIn_eq_one Z Y hYZ v (Set.mem_toFinset.1 hv), mul_one]
  -- the sum over the subtype `{w // w ∉ Z}` is the sum over `Zᶜ.toFinset`
  have hsub : ∑ w : {w : V // w ∉ Z}, ∑ i : Fin (G.deg w.1),
      |G.hitProbIn Z Y w.1 - G.hitProbIn Z Y (G.head w.1 i)| =
      ∑ w ∈ Zᶜ.toFinset, ∑ i : Fin (G.deg w), |G.hitProbIn Z Y w - G.hitProbIn Z Y (G.head w i)| := by
    have hmem : ∀ x : V, x ∈ Zᶜ.toFinset ↔ x ∉ Z := fun x => by simp
    exact (Finset.sum_subtype Zᶜ.toFinset hmem
      (fun w : V => ∑ i : Fin (G.deg w), |G.hitProbIn Z Y w - G.hitProbIn Z Y (G.head w i)|)).symm
  rw [hcomp, ← hsub]
  exact hW

end LaplacianGrowth.Digraph
