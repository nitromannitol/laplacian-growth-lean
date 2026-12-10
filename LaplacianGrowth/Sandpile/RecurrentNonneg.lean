import LaplacianGrowth.Sandpile.Accessible

/-!
# Recurrent sandpiles are nonnegative (`c.sand`, first step)

`chapter-sandpile.tex` (book pin `65beea4`), lines 912-914 of the proof of `c.sand`: "Every recurrent sandpile is
nonnegative because it is accessible from the zero sandpile, and grain additions and legal topplings preserve
nonnegativity". The proof is the printed invariant along the chain of grain additions and legal topplings from `0`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- A grain addition preserves nonnegativity (book line 913, "grain additions ... preserve nonnegativity"). -/
theorem add_single_nonneg_of_nonneg {σ : G.Sandpile} (hσ : 0 ≤ σ) (v : G.NonSink) : 0 ≤ σ + Pi.single v 1 := by
  have hsingle : (0 : G.Sandpile) ≤ Pi.single v 1 := by simp
  exact add_nonneg hσ hsingle

/-- A legal toppling preserves nonnegativity (book lines 913-914, "legal topplings preserve nonnegativity"): the toppled
vertex held at least `deg v` grains, every other vertex only receives grains. -/
theorem topple_nonneg_of_isUnstable {σ : G.Sandpile} (hσ : 0 ≤ σ) {v : G.NonSink} (hv : G.IsUnstable σ v) :
    0 ≤ G.topple σ v := by
  have hσ' : ∀ w, (0 : ℤ) ≤ σ w := Pi.le_def.1 hσ
  have hadj : ∀ x y, (0 : ℤ) ≤ G.adj x y := fun x y => by positivity
  rw [Pi.le_def]
  intro w
  rw [Pi.zero_apply, topple_apply]
  by_cases hw : w = v
  · rw [if_pos hw, hw]
    have h1 : (G.deg v : ℤ) ≤ σ v := hv
    linarith [hadj v v]
  · rw [if_neg hw]
    linarith [hσ' w, hadj v w]

/-- Nonnegativity is kept along a chain of grain additions and legal topplings (book lines 912-914: each step of the
chain is a grain addition or a legal toppling, and each preserves nonnegativity). -/
theorem nonneg_of_reflTransGen_addOrTopple {ρ σ : G.Sandpile} (hρ : 0 ≤ ρ)
    (h : Relation.ReflTransGen G.AddOrTopple ρ σ) : 0 ≤ σ := by
  induction h with
  | refl => exact hρ
  | tail _ hbc ih =>
    rcases hbc with ⟨v, rfl⟩ | ⟨v, hv, rfl⟩
    · exact G.add_single_nonneg_of_nonneg ih v
    · exact G.topple_nonneg_of_isUnstable ih hv

/-- Step (1) of the proof of `c.sand` (book lines 912-914): every recurrent sandpile is nonnegative, because it is
accessible from the zero sandpile and grain additions and legal topplings preserve nonnegativity. -/
theorem nonneg_of_isRecurrent {σ : G.Sandpile} (h : G.IsRecurrent σ) : 0 ≤ σ :=
  G.nonneg_of_reflTransGen_addOrTopple le_rfl (h.2 0)

end LaplacianGrowth.Digraph
