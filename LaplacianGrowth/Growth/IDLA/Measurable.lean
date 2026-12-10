import LaplacianGrowth.Growth.IDLA.Defs

/-!
# The event of `l.cubedeath` is measurable

`chapter-idla-single-source.tex` (book pin `65beea4`), `l.cubedeath`, statement lines 608-621. Line numbers below are
lines of this file of the book.

The occupied set `releaseRun d O s ω j` of `l.cubedeath` (lines 613-618) starts from an arbitrary, possibly infinite,
set `O`, so it is not a random variable with values in a countable space. The sites added to `O` by the first `j`
released particles form a finite set, `addedRun d O s ω j`, and `releaseRun d O s ω j = O ∪ addedRun d O s ω j`
(`releaseRun_eq_union`). The map `ω ↦ addedRun d O s ω j` is measurable with values in the countable space of finite
sets (`measurable_addedRun`), so the event that particle `j` visits a set `Q` by its settling time is measurable
(`measurableSet_visit_releaseRun`), and so is the event of `l.cubedeath`, a countable union of such events
(`measurableSet_cubedeath_event`), for every `O`. Hence the probability of `l.cubedeath` is the measure `walksLaw` of a
measurable set (`Book/Statements/IDLA.lean`, reading of `P{E}`).

FILL: the book does not discuss measurability.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA

open LaplacianGrowth

variable {d : ℕ}

/-- The sites added to the occupied set `O` by the first `j` released particles of `l.cubedeath` (lines 613-618), a
finite set: particle `j` adds its exit site from `O ∪ addedRun d O s ω j`. (If the particle never leaves the occupied
set, its exit site is the junk value of `exitSite`, a site of the occupied set, so the occupied set does not change,
`releaseRun_eq_union`.) -/
noncomputable def addedRun (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) :
    ℕ → Finset (Fin d → ℤ)
  | 0 => ∅
  | j + 1 => insert (exitSite (O ∪ ↑(addedRun d O s ω j)) ((zd d).walkPath (s j) (ω j))) (addedRun d O s ω j)

/-- The occupied set when particle `j` is released (lines 613-618) is `O` together with the finite set of sites added by
the earlier particles. -/
theorem releaseRun_eq_union (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (j : ℕ) :
    releaseRun d O s ω j = O ∪ ↑(addedRun d O s ω j) := by
  induction j with
  | zero => simp [releaseRun, addedRun]
  | succ j ih => simp only [releaseRun, addedRun, ih, Finset.coe_insert, Set.union_insert]

/-- The finite set of added sites is a random variable with values in the countable space of finite sets. -/
theorem measurable_addedRun (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (j : ℕ) :
    Measurable fun ω : ℕ → ℕ → ℝ => addedRun d O s ω j := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ =>
        insert (exitSite (O ∪ (F : Set (Fin d → ℤ))) ((zd d).walkPath (s j) (ω j))) F := fun F =>
      (measurable_of_countable fun v => insert v F).comp
        ((measurable_exitSite _).comp ((Digraph.measurable_walkPath (zd d) (s j)).comp (measurable_pi_apply j)))
    exact (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
        insert (exitSite (O ∪ (q.2 : Set (Fin d → ℤ))) ((zd d).walkPath (s j) (q.1 j))) q.2) hF).comp
      (measurable_id.prodMk ih)

/-- The event that particle `j` of `l.cubedeath` is in `Q` at time `t`, a time up to its settling time (lines 659-660),
is measurable, for every occupied set `O`. -/
theorem measurableSet_visit_releaseRun_at (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ))
    (j t : ℕ) :
    MeasurableSet {ω : ℕ → ℕ → ℝ |
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ Q} := by
  have hp : Measurable fun ω : ℕ → ℕ → ℝ => (zd d).walkPath (s j) (ω j) :=
    (Digraph.measurable_walkPath (zd d) (s j)).comp (measurable_pi_apply j)
  have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ =>
      (t : ℕ∞) ≤ Digraph.hitTime (O ∪ (F : Set (Fin d → ℤ)))ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ Q := by
    intro F
    have h1 : Measurable fun ω : ℕ → ℕ → ℝ =>
        (t : ℕ∞) ≤ Digraph.hitTime (O ∪ (F : Set (Fin d → ℤ)))ᶜ ((zd d).walkPath (s j) (ω j)) :=
      (measurable_of_countable fun e : ℕ∞ => (t : ℕ∞) ≤ e).comp ((Digraph.measurable_hitTime _).comp hp)
    have h2 : Measurable fun ω : ℕ → ℕ → ℝ => (zd d).walkPath (s j) (ω j) t ∈ Q :=
      (measurable_of_countable fun y : Fin d → ℤ => y ∈ Q).comp ((measurable_pi_apply t).comp hp)
    exact h1.and h2
  have hm := (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
      (t : ℕ∞) ≤ Digraph.hitTime (O ∪ (q.2 : Set (Fin d → ℤ)))ᶜ ((zd d).walkPath (s j) (q.1 j)) ∧
        (zd d).walkPath (s j) (q.1 j) t ∈ Q) hF).comp
    (measurable_id.prodMk (measurable_addedRun O s j))
  have e : {ω : ℕ → ℕ → ℝ |
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ Q} =
      {ω : ℕ → ℕ → ℝ |
        (t : ℕ∞) ≤ Digraph.hitTime (O ∪ ↑(addedRun d O s ω j))ᶜ ((zd d).walkPath (s j) (ω j)) ∧
          (zd d).walkPath (s j) (ω j) t ∈ Q} := by
    ext ω
    simp only [Set.mem_setOf_eq, releaseRun_eq_union]
  rw [e]
  exact measurableSet_setOf.2 hm

/-- The event that particle `j` of `l.cubedeath` visits `Q` by its settling time (lines 659-660, the settling time
included) is measurable, for every occupied set `O`. -/
theorem measurableSet_visit_releaseRun (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ)) (j : ℕ) :
    MeasurableSet {ω : ℕ → ℕ → ℝ | ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ Q} := by
  have e : {ω : ℕ → ℕ → ℝ | ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ Q} =
      ⋃ t : ℕ, {ω : ℕ → ℕ → ℝ |
        (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
          (zd d).walkPath (s j) (ω j) t ∈ Q} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [e]
  exact MeasurableSet.iUnion fun t => measurableSet_visit_releaseRun_at O s Q j t

/-- The event of `l.cubedeath` (lines 618-620), "at least one additional particle visits `𝒬(0, ρ)`" by its
settling time, is measurable for every occupied set `O`, finite or not: the measure `walksLaw` of it is its
probability. -/
theorem measurableSet_cubedeath_event (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k ρ : ℕ) :
    MeasurableSet {ω : ℕ → ℕ → ℝ | ∃ j < k, ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ} := by
  have e : {ω : ℕ → ℕ → ℝ | ∃ j < k, ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
        (zd d).walkPath (s j) (ω j) t ∈ zdCube d 0 ρ} =
      ⋃ j : ℕ, ⋃ (_ : j < k), {ω : ℕ → ℕ → ℝ | ∃ t : ℕ,
        (t : ℕ∞) ≤ Digraph.hitTime (releaseRun d O s ω j)ᶜ ((zd d).walkPath (s j) (ω j)) ∧
          (zd d).walkPath (s j) (ω j) t ∈ (zdCube d 0 ρ : Set (Fin d → ℤ))} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
  rw [e]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ =>
    measurableSet_visit_releaseRun O s (zdCube d 0 ρ : Set (Fin d → ℤ)) j

end LaplacianGrowth.IDLA
