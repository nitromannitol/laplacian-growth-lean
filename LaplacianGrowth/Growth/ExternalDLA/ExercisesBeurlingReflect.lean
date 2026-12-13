import LaplacianGrowth.Growth.ExternalDLA.ExercisesBeurlingPaths
import LaplacianGrowth.Growth.ExternalDLA.Defs
import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The two-point set `K_L = {0, L𝐞_1}`: reflection across the perpendicular bisector

The steps of the solution of `x.beurling-needs-connected` (`chapter-solutions.tex`, lines 3748-3768).

* (a), lines 3749-3758: the reflection `refl L` across the perpendicular bisector `{x_1 = L/2}` preserves `K_L` and
  exchanges `0` and `L𝐞_1` (`refl_mem_KL`, `refl_zero`); applied to the starting point it gives
  `P_{refl y}(first hit of K at refl z) = P_y(first hit of K at z)` (`zdHitProb_refl`); letting the starting point
  tend to infinity gives `ℋ_{K_L}(0) = ℋ_{K_L}(L𝐞_1)` (`extHarmonicMeasure_refl`), and since `ℋ_{K_L}` is a probability
  measure each value is `1/2` (`extHarmonicMeasure_KL`).
* (b), line 3760: `diam(K_L) = L` (`zdDiam_KL`).

The identity of the hit probabilities is the sum over the words of steps of `ExercisesBeurlingPaths` (FILL: the
solution applies the reflection without writing the walk as a word of steps): the event "first hit of `K` at time `n`,
at `z`" is decided by the first `n + 1` sites (`decided_hitAt`), and the hit probability is the sum over `n`
(`driverLaw_hitEvent`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

namespace LaplacianGrowth.ExternalDLA.BeurlingReflect

open BeurlingPaths

/-- The paths whose first visit to `K` is at time `n`, at the site `z`. -/
def hitAt (K : Set (Fin 2 → ℤ)) (z : Fin 2 → ℤ) (n : ℕ) : Set (ℕ → Fin 2 → ℤ) :=
  {p | Digraph.hitTime K p = n ∧ p n = z}

theorem decided_hitAt (K : Set (Fin 2 → ℤ)) (z : Fin 2 → ℤ) (n : ℕ) : Decided n (hitAt K z n) := by
  intro p p' h hp
  obtain ⟨h1, h2⟩ := hp
  rw [Digraph.hitT_eq_nat_iff] at h1
  refine ⟨(Digraph.hitT_eq_nat_iff K p' n).2 ⟨?_, fun j hj => ?_⟩, ?_⟩
  · rw [← h n le_rfl]; exact h1.1
  · rw [← h j hj.le]; exact h1.2 j hj
  · rw [← h n le_rfl]; exact h2

/-- The event of `zdHitProb` is the disjoint union over `n` of "first hit at time `n`, at `z`". -/
theorem hitEvent_eq (K : Set (Fin 2 → ℤ)) (y z : Fin 2 → ℤ) :
    {ω | Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤ ∧
        (zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat = z} =
      ⋃ n : ℕ, {ω | (zd 2).walkPath y ω ∈ hitAt K z n} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, hitAt]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h1
    refine ⟨n, hn.symm, ?_⟩
    rw [← hn] at h2
    simpa using h2
  · rintro ⟨n, h1, h2⟩
    rw [h1]
    exact ⟨ENat.coe_ne_top n, by simpa using h2⟩

/-- The hit probability as a sum over the time of the first hit, each term a sum over words of steps. -/
theorem driverLaw_hitEvent (K : Set (Fin 2 → ℤ)) (y z : Fin 2 → ℤ) :
    driverLaw {ω | Digraph.hitTime K ((zd 2).walkPath y ω) ≠ ⊤ ∧
        (zd 2).walkPath y ω (Digraph.hitTime K ((zd 2).walkPath y ω)).toNat = z} =
      ∑' n, psum y n (hitAt K z n) := by
  rw [hitEvent_eq, measure_iUnion ?_ fun n => measurableSet_walkEvent y n _ (decided_hitAt K z n)]
  · exact tsum_congr fun n => driverLaw_walkEvent y n _ (decided_hitAt K z n)
  · intro m n hmn
    refine Set.disjoint_left.2 fun ω h h' => hmn ?_
    simp only [Set.mem_setOf_eq, hitAt] at h h'
    exact_mod_cast h.1.symm.trans h'.1

/-- The hitting time of a reflection-invariant set is unchanged by reflecting the path. -/
theorem hitTime_refl (c : ℤ) (K : Set (Fin 2 → ℤ)) (hK : ∀ x, refl c x ∈ K ↔ x ∈ K) (p : ℕ → Fin 2 → ℤ) :
    Digraph.hitTime K (fun i => refl c (p i)) = Digraph.hitTime K p := by
  unfold Digraph.hitTime
  simp only [hK]

/-- Applying the reflection to the starting point (lines 3749-3752): for a reflection-invariant `K`, the walk from
`refl y` first hits `K` at `refl z` with the probability that the walk from `y` first hits it at `z`. -/
theorem zdHitProb_refl (c : ℤ) (K : Set (Fin 2 → ℤ)) (hK : ∀ x, refl c x ∈ K ↔ x ∈ K) (y z : Fin 2 → ℤ) :
    zdHitProb 2 K (refl c y) (refl c z) = zdHitProb 2 K y z := by
  unfold zdHitProb
  rw [driverLaw_hitEvent, driverLaw_hitEvent]
  congr 1
  refine tsum_congr fun n => psum_refl c y n _ _ (decided_hitAt K _ n) fun p => ?_
  simp only [hitAt, Set.mem_setOf_eq, hitTime_refl c K hK p, (refl_injective c).eq_iff]

/-- Letting the starting point tend to infinity (lines 3752-3756): `ℋ_K(refl z) = ℋ_K(z)` for a
reflection-invariant `K`. The limit exists by `l.external-harmonic-measure-exists`. -/
theorem extHarmonicMeasure_refl (c : ℤ) (K : Finset (Fin 2 → ℤ)) (hK0 : K.Nonempty)
    (hK : ∀ x, refl c x ∈ (K : Set (Fin 2 → ℤ)) ↔ x ∈ (K : Set (Fin 2 → ℤ))) {z : Fin 2 → ℤ} (hz : z ∈ K) :
    extHarmonicMeasure (K : Set (Fin 2 → ℤ)) (refl c z) = extHarmonicMeasure (K : Set (Fin 2 → ℤ)) z := by
  have hconv := (ExternalHarmonicMeasure.external_harmonic_measure_exists K hK0).1.1
  have hz' : refl c z ∈ K := by exact_mod_cast (hK z).2 hz
  have h2 := (hconv (refl c z) hz').comp (refl_injective c).tendsto_cofinite
  refine tendsto_nhds_unique (h2.congr fun y => ?_) (hconv z hz)
  exact zdHitProb_refl c _ hK y z

/-- The site `L𝐞_1`. -/
def eL (L : ℕ) : Fin 2 → ℤ := ![(L : ℤ), 0]

/-- The set `K_L = {0, L𝐞_1}`. -/
def KL (L : ℕ) : Finset (Fin 2 → ℤ) := {0, eL L}

/-- The reflection exchanges the two sites of `K_L` (line 3750). -/
theorem refl_zero (L : ℕ) : refl L 0 = eL L := by
  ext i; fin_cases i <;> simp [BeurlingPaths.refl, eL]

theorem refl_eL (L : ℕ) : refl L (eL L) = 0 := by
  ext i; fin_cases i <;> simp [BeurlingPaths.refl, eL]

/-- The reflection preserves `K_L` (line 3750). -/
theorem refl_mem_KL (L : ℕ) (x : Fin 2 → ℤ) :
    refl L x ∈ ((KL L : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) ↔ x ∈ ((KL L : Finset (Fin 2 → ℤ)) : Set _) := by
  have hfw : ∀ x, x ∈ KL L → refl L x ∈ KL L := by
    intro x hx
    simp only [KL, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl
    · exact Or.inr (refl_zero L)
    · exact Or.inl (refl_eL L)
  simp only [Finset.mem_coe]
  exact ⟨fun h => refl_refl (L : ℤ) x ▸ hfw _ h, hfw x⟩

theorem zero_ne_eL {L : ℕ} (hL : 2 ≤ L) : (0 : Fin 2 → ℤ) ≠ eL L := by
  intro h
  have := congrFun h 0
  simp [eL] at this
  omega

/-- (a), lines 3752-3758: `ℋ_{K_L}(0) = ℋ_{K_L}(L𝐞_1)`, and the two values sum to `1`, so each is `1/2`. -/
theorem extHarmonicMeasure_KL {L : ℕ} (hL : 2 ≤ L) :
    extHarmonicMeasure ((KL L : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 = 1 / 2 := by
  have hne : (KL L).Nonempty := ⟨0, by simp [KL]⟩
  have hsym : extHarmonicMeasure ((KL L : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) (eL L) =
      extHarmonicMeasure ((KL L : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 := by
    rw [← refl_zero L]
    exact extHarmonicMeasure_refl L (KL L) hne (refl_mem_KL L) (by simp [KL])
  have hsum := (ExternalHarmonicMeasure.external_harmonic_measure_exists (KL L) hne).1.2.2.1
  rw [show KL L = {0, eL L} from rfl, Finset.sum_pair (zero_ne_eL hL)] at hsum
  rw [show ((({0, eL L} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ))) = ((KL L : Finset _) : Set _) from rfl,
    hsym] at hsum
  linarith

theorem zdNorm_eL (L : ℕ) : zdNorm (eL L) = L := by
  simp [zdNorm, Fin.sum_univ_two, eL]

/-- (b), line 3760: `diam(K_L) = L`. -/
theorem zdDiam_KL (L : ℕ) : zdDiam (KL L) = L := by
  apply le_antisymm
  · have hb : ∀ y ∈ KL L, ∀ z ∈ KL L, zdNorm (y - z) ≤ L := by
      intro y hy z hz
      simp only [KL, Finset.mem_insert, Finset.mem_singleton] at hy hz
      have hneg : zdNorm (0 - eL L) = L := by
        simp [zdNorm, Fin.sum_univ_two, eL]
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · simp [zdNorm]
      · exact hneg.le
      · exact ((congrArg zdNorm (sub_zero (eL L))).trans (zdNorm_eL L)).le
      · simp [zdNorm]
    unfold zdDiam
    have : (KL L ×ˢ KL L).sup (fun p => (zdNorm (p.1 - p.2)).toNNReal) ≤ (L : NNReal) :=
      Finset.sup_le fun p hp => by
        rw [Finset.mem_product] at hp
        exact Real.toNNReal_le_iff_le_coe.2 (by simpa using hb _ hp.1 _ hp.2)
    exact_mod_cast this
  · have h := zdNorm_sub_le_zdDiam (K := KL L) (y := eL L) (z := 0) (by simp [KL]) (by simp [KL])
    rwa [sub_zero, zdNorm_eL] at h

/-- `x.beurling-needs-connected` (65beea4 line 1301; solution lines 3748-3768). (a) is
`ExternalDLA.BeurlingReflect.extHarmonicMeasure_KL`. (b), lines 3760-3762: since `diam(K_L) = L`, the bound would
give `1/2 ≤ C(1+L)^{-β}` for every `L ≥ 2`, which fails as `L → ∞`. Solution lines 3762-3768 (the hypothesis of
`t.beurling` cannot be weakened to one point of `K` at distance at least `n - 1` from `x`) answer the second lead-in
sentence of the exercise, which the statement reads as commentary; they are not formalized here. -/
theorem x_beurling_needs_connected :
    (∀ L : ℕ, 2 ≤ L →
      extHarmonicMeasure (({0, ![(L : ℤ), 0]} : Finset (Fin 2 → ℤ)) : Set (Fin 2 → ℤ)) 0 = 1 / 2) ∧
    ¬ ∃ C β : ℝ, 0 < β ∧ ∀ K : Finset (Fin 2 → ℤ), ∀ x ∈ K,
      extHarmonicMeasure (K : Set (Fin 2 → ℤ)) x ≤ C * (1 + zdDiam K) ^ (-β) := by
  refine ⟨fun L hL => ExternalDLA.BeurlingReflect.extHarmonicMeasure_KL hL, ?_⟩
  rintro ⟨C, β, hβ, hb⟩
  have key : ∀ L : ℕ, 2 ≤ L → (1 : ℝ) / 2 ≤ C * (1 + (L : ℝ)) ^ (-β) := fun L hL => by
    have h := hb (ExternalDLA.BeurlingReflect.KL L) 0 (by simp [ExternalDLA.BeurlingReflect.KL])
    rwa [ExternalDLA.BeurlingReflect.extHarmonicMeasure_KL hL, ExternalDLA.BeurlingReflect.zdDiam_KL] at h
  have ht : Tendsto (fun L : ℕ => C * (1 + (L : ℝ)) ^ (-β)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => 1 + (L : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    simpa using ((tendsto_rpow_neg_atTop hβ).comp h1).const_mul C
  obtain ⟨L, hL2, hLs⟩ :=
    ((eventually_ge_atTop 2).and (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
  linarith [key L hL2]

end LaplacianGrowth.ExternalDLA.BeurlingReflect
