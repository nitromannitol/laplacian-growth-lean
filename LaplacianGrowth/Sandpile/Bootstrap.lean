import LaplacianGrowth.Sandpile.Explosive
import Mathlib.Probability.ProductMeasure

/-!
# Bootstrap percolation on boxes of `ℤ^d`

Book `chapter-sandpile.tex` at `65beea4`, lines 2165-2379: Lemma `l.lemma:large-deviation-bp` (line 2184) and Proposition
`p.higherd-exploding` (line 2315), with the definition of bootstrap percolation (line 2170).

Conventions (as in `Sandpile/Explosive.lean`): `ℤ^d` is `zd d` with vertices `Fin d → ℤ`; a sandpile on `ℤ^d` is a plain function
`η : (Fin d → ℤ) → ℤ`, viewed as a `(zd d).Sandpile` by `zdSandpile`; `IsExplosive` and `toHeights` are in
`LaplacianGrowth/Sandpile/Explosive.lean`. i.i.d. fields are coordinate processes under `Measure.infinitePi`.
-/

namespace LaplacianGrowth

/-- The law of an initial infection state of one site in bootstrap percolation (`chapter-sandpile.tex` line 2170): `true`
(infected) with probability `p`, `false` with probability `1 - p`. -/
noncomputable def bernoulliLaw (p : ℝ) : MeasureTheory.Measure Bool :=
  ENNReal.ofReal p • MeasureTheory.Measure.dirac true + ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac false

/-- Sanity: for `p ∈ [0, 1]`, `bernoulliLaw p` is a probability measure, gives mass `p` to `true` and `1 - p` to `false`. -/
example (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) :
    MeasureTheory.IsProbabilityMeasure (bernoulliLaw p) ∧ bernoulliLaw p {true} = ENNReal.ofReal p ∧
      bernoulliLaw p {false} = ENNReal.ofReal (1 - p) := by
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · simp only [bernoulliLaw, MeasureTheory.Measure.add_apply, MeasureTheory.Measure.smul_apply,
      MeasureTheory.Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp (by linarith)]
    simp
  · simp [bernoulliLaw]
  · simp [bernoulliLaw]

/-- Bootstrap percolation on `ℤ^d` (`chapter-sandpile.tex` line 2170, threshold `d`) restricted to the set of sites `B` (a
box in the book), started from the set `A` of initially infected sites. `BootstrapInfected d B A x` says that `x` becomes
infected: sites of `B ∩ A` are infected, infected sites stay infected (the relation is a least fixed point, hence monotone),
and a site of `B` with at least `d` infected neighbours becomes infected. Only sites of `B` are ever infected, so in the
dynamics "in the box" a neighbour outside `B` never counts. Neighbours are the `2d` heads of `zd d`. The `step` rule is
stated with a finite set `S` of `d` infected neighbours (at least `d` infected neighbours, with `S` inside the infected
neighbours), which is strictly positive for the inductive definition. -/
inductive BootstrapInfected (d : ℕ) (B A : Set (Fin d → ℤ)) : (Fin d → ℤ) → Prop
  | init {x : Fin d → ℤ} : x ∈ B → x ∈ A → BootstrapInfected d B A x
  | step {x : Fin d → ℤ} (S : Finset (Fin d → ℤ)) : x ∈ B → d ≤ S.card →
      (∀ y ∈ S, ∃ k, (zd d).head x k = y) → (∀ y ∈ S, BootstrapInfected d B A y) → BootstrapInfected d B A x

/-- A set `B` is *internally spanned* by the initial infection `A` if every site of `B` becomes infected under bootstrap
percolation dynamics in `B` (`chapter-sandpile.tex` line 2175). -/
def IsInternallySpanned (d : ℕ) (B A : Set (Fin d → ℤ)) : Prop := ∀ x ∈ B, BootstrapInfected d B A x

/-- The box `{1, …, m_1} × ⋯ × {1, …, m_d}` in `ℤ^d` (`chapter-sandpile.tex` line 2172: a product of `d` finite intervals;
the side lengths are `m i`). -/
def bpBox {d : ℕ} (m : Fin d → ℕ) : Set (Fin d → ℤ) := {x | ∀ i, 1 ≤ x i ∧ x i ≤ (m i : ℤ)}

/-- Sanity: in dimension one (threshold one), the box `{1, 2}` is internally spanned when only the site `1` is initially
infected. -/
example : IsInternallySpanned 1 (bpBox (fun _ => 2)) {fun _ => 1} := by
  intro x hx
  obtain ⟨h1a, h1b⟩ := hx 0
  have h1c : x 0 ≤ 2 := by simpa using h1b
  by_cases hx1 : x 0 = 1
  · exact BootstrapInfected.init hx (by simp [show x = fun _ => 1 from funext fun i => by
      rw [Subsingleton.elim i 0]; exact hx1])
  · have hx2 : x 0 = 2 := by omega
    refine BootstrapInfected.step {fun _ => 1} hx (by simp) ?_ ?_
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      refine ⟨⟨1, by show 1 < 2 * 1; omega⟩, ?_⟩
      funext i
      rw [Subsingleton.elim i 0]
      simp [zd, hx2]
    · intro y hy
      rw [Finset.mem_singleton] at hy
      subst hy
      exact BootstrapInfected.init (fun i => by simp) (by simp)

/-- Sanity: with no initially infected site, no site is ever infected (in dimension `d ≥ 1`). -/
example (d : ℕ) (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (x : Fin d → ℤ) : ¬ BootstrapInfected d B ∅ x := by
  intro h
  induction h with
  | init _ h => exact h
  | step S _ hS _ _ ih =>
    obtain ⟨y, hy⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    exact ih y hy

/-- Sanity: a set contained in the initially infected set is internally spanned. -/
example (d : ℕ) (B A : Set (Fin d → ℤ)) (h : B ⊆ A) : IsInternallySpanned d B A :=
  fun _ hx => BootstrapInfected.init hx (h hx)

end LaplacianGrowth

/-! Moved from `Percolation/Harris.lean` (shared by several modules). -/

namespace LaplacianGrowth.Percolation

noncomputable section

open Finset
open MeasureTheory

/-- `bernoulliLaw p` is a probability measure for `p ∈ [0, 1]`. -/
theorem bernoulliLaw_isProb {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : IsProbabilityMeasure (bernoulliLaw p) := by
  refine ⟨?_⟩
  simp only [bernoulliLaw, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

end

end LaplacianGrowth.Percolation
