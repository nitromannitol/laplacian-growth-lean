import LaplacianGrowth.Growth.IDLA.StackWalkRestartMarkov

/-!
# The paused process and its restart has the law of IDLA (FILL)

`chapter-idla-single-source.tex` (book pin `65beea4`), lines 341-349, Step 1 of the proof of the inner bound: "If we
restart the paused particles in order, each continuing its own walk until it first reaches an unoccupied site, then the
set of occupied sites has the law of `A_n`. Indeed, every move uses fresh randomness, so we may construct these walks
from stacks of instructions as in Section `s.idla-stacks`, and by the abelian property, Corollary `c.abelianproperty`,
the outcome is the same as when the particles are released one at a time." The book gives no further proof; this file
fills it (FILL).

The argument, as in the book. On the stacks `iidStacks hd u`, the release by the paused process and its restart
(`stackRelease hd B s N u`) is a sequence of stack moves from the configuration of the starting sites, each move legal
(the moving particle stands on a site occupied by a settled particle) and the sequence complete at the end (each site
holds at most one particle): `stackInv_end`. With `B = univ` it is the release one particle at a time. By the abelian
property (`Stack.moveList_eq_of_isCompleteSeq`) both end with the same configuration, so with the same occupied set
(`stackRelease_eq_univ`). Both releases end almost surely (`ae_relDone_stack`, transferred from the walks by the law of
the arrows read). With the laws of `StackWalk.lean`, the paused process and its restart on independent walks has the law
of `A_N` (`walksLaw_map_restartRun`).

## Main statements

* `stackRelease_eq_univ`: on stacks, the paused process and its restart ends with the occupied set of the release one
  particle at a time (the abelian property).
* `walksLaw_map_restartRun`: `restartRun d B s · N` has the law `idlaLaw d s N`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA
variable {d : ℕ}

section RestartRelease

/-! ### Averaging over `I_N` and the paused particles -/

/-- The sites `Y_k` where the first `N` particles of the paused process settle or are paused (IDLA 250-251), as a
function of `k` (the junk value `0` for `k ≥ N`). -/
noncomputable def pausedExits (d : ℕ) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ) (ω : ℕ → ℕ → ℝ) :
    ℕ → Fin d → ℤ :=
  fun k => if k < N then pausedRunExit d B s ω k else 0

theorem pausedExits_of_lt (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) {N k : ℕ} (hk : k < N) (ω : ℕ → ℕ → ℝ) :
    pausedExits d B s N ω k = pausedRunExit d B s ω k := by
  unfold pausedExits
  rw [if_pos hk]

/-- The site `Y_k` where particle `k` of the paused process settles or is paused is a random variable. -/
theorem measurable_pausedRunExit (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k : ℕ) :
    Measurable fun ω : ℕ → ℕ → ℝ => pausedRunExit d B s ω k := by
  have hF : ∀ F : Finset (Fin d → ℤ), Measurable fun ω : ℕ → ℕ → ℝ =>
      exitSite (F : Set (Fin d → ℤ)) ((zd d).walkPath (s k) (ω k)) := fun F =>
    (measurable_exitSite _).comp ((Digraph.measurable_walkPath (zd d) (s k)).comp (measurable_pi_apply k))
  exact (measurable_from_prod_countable_left (f := fun q : (ℕ → ℕ → ℝ) × Finset (Fin d → ℤ) =>
      exitSite (q.2 : Set (Fin d → ℤ)) ((zd d).walkPath (s k) (q.1 k))) hF).comp
    (measurable_id.prodMk (measurable_pausedRun B s k))

/-- The event that the settled set `I_N` is `I` and the particles `k < N` settle or are paused at the sites `y k` is
measurable. -/
theorem measurableSet_pausedRun_eq_and_pausedRunExit_eq (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (I : Finset (Fin d → ℤ)) (y : ℕ → Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℕ → ℝ | pausedRun d B s ω N = I ∧ ∀ k < N, pausedRunExit d B s ω k = y k} := by
  have h1 : MeasurableSet {ω : ℕ → ℕ → ℝ | pausedRun d B s ω N = I} :=
    measurable_pausedRun B s N (measurableSet_singleton I)
  have h2 : MeasurableSet {ω : ℕ → ℕ → ℝ | ∀ k < N, pausedRunExit d B s ω k = y k} := by
    have : {ω : ℕ → ℕ → ℝ | ∀ k < N, pausedRunExit d B s ω k = y k} =
        ⋂ k ∈ Finset.range N, {ω | pausedRunExit d B s ω k = y k} := by
      ext ω; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun k _ => measurable_pausedRunExit B s k (measurableSet_singleton (y k))
  exact h1.inter h2

/-- (iii) of the stack/walk equivalence, averaged over `I_N` and the paused particles (FILL; the form used at IDLA
795-812, "the conditional probability … is at most …", "averaging over `I_n` and the paused particles", and at MS
892-896). Let `G I y` be a property of the settled set `I_N = I` and of the sites `Y_k = y k` where the particles settle
or are paused, and let `E I y` be events of the walks of the restarted particles, of probability at most `c` under
independent walks whenever `G I y`. Then the probability that `G` holds and the walks of the restarted particles are in
`E I_N Y` is at most `c` times the probability of `G`. Proof: sum `walksLaw_inter_restartWalks` over the values of
`I_N` and `Y`. -/
theorem walksLaw_restartWalks_mem_le (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (N : ℕ)
    (G : Finset (Fin d → ℤ) → (ℕ → Fin d → ℤ) → Prop)
    (E : Finset (Fin d → ℤ) → (ℕ → Fin d → ℤ) → Set (ℕ → ℕ → ℝ)) (hE : ∀ I y, MeasurableSet (E I y))
    (c : ℝ≥0∞) (hc : ∀ I y, G I y → walksLaw (E I y) ≤ c) :
    walksLaw {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω) ∧
        restartWalks d B s N (pausedExits d B s N ω) ω ∈ E (pausedRun d B s ω N) (pausedExits d B s N ω)} ≤
      c * walksLaw {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω)} := by
  classical
  -- the values of `(I_N, Y)`: a finite set and the sites of the first `N` particles
  let ext : (Fin N → Fin d → ℤ) → ℕ → Fin d → ℤ := fun y' k => if h : k < N then y' ⟨k, h⟩ else 0
  let atom : Finset (Fin d → ℤ) × (Fin N → Fin d → ℤ) → Set (ℕ → ℕ → ℝ) := fun p =>
    {ω | pausedRun d B s ω N = p.1 ∧ ∀ k < N, pausedRunExit d B s ω k = ext p.2 k}
  have hatom : ∀ p ω, ω ∈ atom p → pausedRun d B s ω N = p.1 ∧ pausedExits d B s N ω = ext p.2 := by
    intro p ω hω
    refine ⟨hω.1, funext fun k => ?_⟩
    by_cases hk : k < N
    · simp only [pausedExits, if_pos hk]
      exact hω.2 k hk
    · simp only [pausedExits, if_neg hk, ext, dif_neg hk]
  have hmem : ∀ ω, ω ∈ atom (pausedRun d B s ω N, fun k : Fin N => pausedRunExit d B s ω k) := fun ω =>
    ⟨rfl, fun k hk => by simp only [ext, dif_pos hk]⟩
  have hatomM : ∀ p, MeasurableSet (atom p) := fun p =>
    measurableSet_pausedRun_eq_and_pausedRunExit_eq B s N p.1 (ext p.2)
  have hdisj : ∀ p q ω, ω ∈ atom p → ω ∈ atom q → p = q := by
    intro p q ω hp hq
    refine Prod.ext (hp.1.symm.trans hq.1) (funext fun k => ?_)
    have h1 := hp.2 k k.2
    have h2 := hq.2 k k.2
    simp only [ext, dif_pos k.2] at h1 h2
    exact h1.symm.trans h2
  have hprod : ∀ p, walksLaw (atom p ∩ restartWalks d B s N (ext p.2) ⁻¹' E p.1 (ext p.2)) =
      walksLaw (atom p) * walksLaw (E p.1 (ext p.2)) := fun p =>
    walksLaw_inter_restartWalks hd B s N p.1 (ext p.2) (hE _ _)
  -- the values for which `G` holds
  let A : Finset (Fin d → ℤ) × (Fin N → Fin d → ℤ) → Set (ℕ → ℕ → ℝ) := fun p =>
    {ω | ω ∈ atom p ∧ G p.1 (ext p.2)}
  have hA_pos : ∀ p, G p.1 (ext p.2) → A p = atom p := fun p hG => by
    ext ω
    simp only [A, Set.mem_setOf_eq, hG, and_true]
  have hA_neg : ∀ p, ¬ G p.1 (ext p.2) → A p = ∅ := fun p hG => by
    ext ω
    simp only [A, Set.mem_setOf_eq, hG, and_false, Set.mem_empty_iff_false]
  have hAM : ∀ p, MeasurableSet (A p) := fun p => by
    by_cases hG : G p.1 (ext p.2)
    · rw [hA_pos p hG]
      exact hatomM p
    · rw [hA_neg p hG]
      exact MeasurableSet.empty
  have hAU : {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω)} = ⋃ p, A p := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · intro h
      refine ⟨_, hmem ω, ?_⟩
      rw [← (hatom _ ω (hmem ω)).2]
      exact h
    · rintro ⟨p, hp, hG⟩
      obtain ⟨h1, h2⟩ := hatom p ω hp
      rw [h1, h2]
      exact hG
  have hsub : {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω) ∧
      restartWalks d B s N (pausedExits d B s N ω) ω ∈ E (pausedRun d B s ω N) (pausedExits d B s N ω)} ⊆
      ⋃ p, (A p ∩ restartWalks d B s N (ext p.2) ⁻¹' E p.1 (ext p.2)) := by
    intro ω hω
    have h2 := (hatom _ ω (hmem ω)).2
    refine Set.mem_iUnion.2 ⟨(pausedRun d B s ω N, fun k : Fin N => pausedRunExit d B s ω k), ⟨hmem ω, ?_⟩, ?_⟩
    · show G _ (ext _)
      rw [← h2]
      exact hω.1
    · show restartWalks d B s N (ext _) ω ∈ E _ (ext _)
      rw [← h2]
      exact hω.2
  have hterm : ∀ p, walksLaw (A p ∩ restartWalks d B s N (ext p.2) ⁻¹' E p.1 (ext p.2)) ≤ c * walksLaw (A p) := by
    intro p
    by_cases hG : G p.1 (ext p.2)
    · rw [hA_pos p hG, hprod p, mul_comm]
      exact mul_le_mul_left (hc _ _ hG) _
    · rw [hA_neg p hG, Set.empty_inter, measure_empty]
      exact zero_le
  calc walksLaw {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω) ∧
        restartWalks d B s N (pausedExits d B s N ω) ω ∈ E (pausedRun d B s ω N) (pausedExits d B s N ω)}
      ≤ walksLaw (⋃ p, (A p ∩ restartWalks d B s N (ext p.2) ⁻¹' E p.1 (ext p.2))) := measure_mono hsub
    _ ≤ ∑' p, walksLaw (A p ∩ restartWalks d B s N (ext p.2) ⁻¹' E p.1 (ext p.2)) := measure_iUnion_le _
    _ ≤ ∑' p, c * walksLaw (A p) := ENNReal.tsum_le_tsum hterm
    _ = c * walksLaw (⋃ p, A p) := by
      rw [ENNReal.tsum_mul_left, measure_iUnion
        (fun p q hpq => Set.disjoint_left.2 fun ω hp hq => hpq (hdisj p q ω hp.1 hq.1)) hAM]
    _ = c * walksLaw {ω | G (pausedRun d B s ω N) (pausedExits d B s N ω)} := by rw [hAU]

end RestartRelease

end LaplacianGrowth.IDLA
