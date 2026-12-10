import LaplacianGrowth.Walk.FirstStepIntegral

/-!
# Expected hitting times: first-step analysis

`E_x τ_A = 0` on `A` and `E_x τ_A = 1 + (1/deg x) ∑_i E_{head x i} τ_A` off `A` (in `[0, ∞]`), as used in the proof of
`p.resistancebound` (`chapter-sandpile.tex`, lines 316-321).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-- If the path enters `A` at time `j`, its hitting time is at most `j`. -/
theorem hitT_le_of_mem (A : Set V) (p : ℕ → V) (j : ℕ) (hj : p j ∈ A) : hitTime A p ≤ (j : ℕ∞) :=
  iInf₂_le j hj

/-- If the path enters `A` only at times `≥ n`, its hitting time is at least `n`. -/
theorem hitT_ge_of_forall (A : Set V) (p : ℕ → V) (n : ℕ) (h : ∀ j, p j ∈ A → n ≤ j) :
    (n : ℕ∞) ≤ hitTime A p := by
  unfold hitTime
  exact le_iInf₂ fun j hj => by exact_mod_cast h j hj

/-- A finite hitting time is attained: some `j` with `p j ∈ A` has `hitTime A p = j`. -/
theorem hitT_attain (A : Set V) (p : ℕ → V) (h : hitTime A p ≠ ⊤) :
    ∃ j : ℕ, p j ∈ A ∧ hitTime A p = j := by
  classical
  have hex : ∃ j, p j ∈ A := by
    by_contra hne
    apply h
    unfold hitTime
    simp only [not_exists] at hne
    simp [hne]
  exact ⟨Nat.find hex, Nat.find_spec hex,
    le_antisymm (hitT_le_of_mem A p _ (Nat.find_spec hex))
      (hitT_ge_of_forall A p _ fun j hj => Nat.find_min' hex hj)⟩

/-- The hitting time equals `n` exactly when the path is in `A` at `n` and avoids `A` before `n`. -/
theorem hitT_eq_nat_iff (A : Set V) (p : ℕ → V) (n : ℕ) :
    hitTime A p = n ↔ p n ∈ A ∧ ∀ j < n, p j ∉ A := by
  constructor
  · intro h
    obtain ⟨m, hm, hmH⟩ := hitT_attain A p (by rw [h]; exact ENat.coe_ne_top n)
    have hmn : m = n := by
      have := hmH.symm.trans h
      exact_mod_cast this
    refine ⟨by rw [← hmn]; exact hm, fun j hj hjA => ?_⟩
    have hle : hitTime A p ≤ (j : ℕ∞) := hitT_le_of_mem A p j hjA
    rw [h] at hle
    have : n ≤ j := by exact_mod_cast hle
    omega
  · rintro ⟨hn, hlt⟩
    refine le_antisymm (hitT_le_of_mem A p n hn) (hitT_ge_of_forall A p n fun j hj => ?_)
    by_contra hcon
    exact hlt j (by omega) hj

theorem hitTime_of_mem (A : Set V) (p : ℕ → V) (h : p 0 ∈ A) : hitTime A p = 0 := by
  have h0 : hitTime A p ≤ ((0 : ℕ) : ℕ∞) := hitT_le_of_mem A p 0 h
  exact le_antisymm (by simpa using h0) zero_le

theorem hitTime_seqCons_of_not_mem (A : Set V) (x : V) (p : ℕ → V) (hx : x ∉ A) :
    hitTime A (seqCons x p) = hitTime A p + 1 := by
  apply le_antisymm
  · by_cases hH : hitTime A p = ⊤
    · rw [hH]
      exact le_top
    · obtain ⟨m, hm, hmH⟩ := hitT_attain A p hH
      rw [hmH]
      have h2 : hitTime A (seqCons x p) ≤ ((m + 1 : ℕ) : ℕ∞) := hitT_le_of_mem A (seqCons x p) (m + 1) hm
      exact h2.trans (le_of_eq (Nat.cast_succ m))
  · show hitTime A p + 1 ≤ ⨅ (k : ℕ) (_ : seqCons x p k ∈ A), (k : ℕ∞)
    refine le_iInf₂ fun k hk => ?_
    cases k with
    | zero => exact (hx hk).elim
    | succ j =>
      have hj : p j ∈ A := hk
      have hle : hitTime A p ≤ (j : ℕ∞) := hitT_le_of_mem A p j hj
      exact (add_le_add hle le_rfl).trans (le_of_eq (Nat.cast_succ j).symm)

theorem lintegral_walkPath_firstStep [MeasurableSpace V] (x : V)
    (h : 0 < G.deg x) (F : (ℕ → V) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ ω, F (G.walkPath x ω) ∂driverLaw =
      (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x), ∫⁻ ω, F (seqCons x (G.walkPath (G.head x i) ω)) ∂driverLaw := by
  -- the integrand after the first instruction is measurable
  have hmeasF : Measurable fun p : ℝ × (ℕ → ℝ) => F (seqCons x (G.walkPath (G.stepTo x p.1) p.2)) :=
    hF.comp ((measurable_seqCons_path x).comp (walk1i_measurable_walkPath_stepTo G x))
  -- the driver law is the image of `stepLaw × driverLaw` under `seqCons`; then Fubini in the first instruction
  have key : ∫⁻ ω, F (G.walkPath x ω) ∂driverLaw =
      ∫⁻ u, ∫⁻ ω, F (seqCons x (G.walkPath (G.stepTo x u) ω)) ∂driverLaw ∂stepLaw := by
    have hfm : Measurable fun ω : ℕ → ℝ => F (G.walkPath x ω) := hF.comp (measurable_walkPath G x)
    conv_lhs => rw [driverLaw_eq_map_seqCons]
    rw [lintegral_map hfm measurable_seqCons_real]
    simp only [walkPath_seqCons]
    exact lintegral_prod (fun a : ℝ × (ℕ → ℝ) => F (seqCons x (G.walkPath (G.stepTo x a.1) a.2)))
      hmeasF.aemeasurable
  rw [key]
  have hcell : ∀ i : Fin (G.deg x), MeasurableSet {u : ℝ | G.stepIndex x h u = i} := fun i =>
    walk1_measurable_stepIndex G x h (measurableSet_singleton i)
  -- the integrand depends only on the out-edge selected by the first instruction
  have hfun : ∀ u : ℝ, ∫⁻ ω, F (seqCons x (G.walkPath (G.stepTo x u) ω)) ∂driverLaw =
      ∑ i : Fin (G.deg x), Set.indicator {v : ℝ | G.stepIndex x h v = i}
        (fun _ : ℝ => ∫⁻ ω, F (seqCons x (G.walkPath (G.head x i) ω)) ∂driverLaw) u := by
    intro u
    rw [walk1_stepTo_eq G x h u, Finset.sum_eq_single (G.stepIndex x h u)]
    · exact (Set.indicator_of_mem
        (show u ∈ {v : ℝ | G.stepIndex x h v = G.stepIndex x h u} from rfl)
        (fun _ : ℝ => ∫⁻ ω, F (seqCons x (G.walkPath (G.head x (G.stepIndex x h u)) ω)) ∂driverLaw)).symm
    · intro b _ hb
      exact Set.indicator_of_notMem
        (show u ∉ {v : ℝ | G.stepIndex x h v = b} from fun h' => hb h'.symm) _
    · intro hb
      exact absurd (Finset.mem_univ _) hb
  have hmeasI : ∀ i : Fin (G.deg x), Measurable (Set.indicator {v : ℝ | G.stepIndex x h v = i}
      (fun _ : ℝ => ∫⁻ ω, F (seqCons x (G.walkPath (G.head x i) ω)) ∂driverLaw)) :=
    fun i => measurable_const.indicator (hcell i)
  refine (lintegral_congr hfun).trans ?_
  rw [lintegral_finsetSum _ fun i _ => hmeasI i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_indicator_const (hcell i), stepLaw_stepIndex_eq G x h i, mul_comm]

/-- The hitting time of a measurable set is a measurable function of the path. -/
theorem measurable_hitTime_of_measurableSet [MeasurableSpace V] (A : Set V) (hAm : MeasurableSet A) :
    Measurable (hitTime A : (ℕ → V) → ℕ∞) := by
  rw [ENat.measurable_iff]
  intro n
  have hset : hitTime A ⁻¹' {(n : ℕ∞)} =
      (fun p : ℕ → V => p n) ⁻¹' A ∩ ⋂ j ∈ Set.Iio n, (fun p : ℕ → V => p j) ⁻¹' Aᶜ := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter₂,
      Set.mem_compl_iff, Set.mem_Iio]
    exact hitT_eq_nat_iff A p n
  rw [hset]
  refine (measurable_pi_apply n hAm).inter ?_
  exact MeasurableSet.biInter (Set.to_countable _) fun j _ => measurable_pi_apply j hAm.compl

theorem measurable_hitTime [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] (A : Set V) :
    Measurable (hitTime A : (ℕ → V) → ℕ∞) :=
  measurable_hitTime_of_measurableSet A (Set.to_countable A).measurableSet

theorem expHitTime_of_mem (A : Set V) (x : V) (hx : x ∈ A) : G.expHitTime A x = 0 := by
  have h0 : ∀ ω, hitTime A (G.walkPath x ω) = 0 := fun ω =>
    hitTime_of_mem A _ (show G.walkPath x ω 0 ∈ A from hx)
  unfold expHitTime
  simp [h0]

/-- First-step analysis for expected hitting times. -/
theorem expHitTime_eq_of_not_mem (A : Set V) (x : V) (hx : x ∉ A) (hdeg : 0 < G.deg x) :
    G.expHitTime A x = 1 + (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x), G.expHitTime A (G.head x i) := by
  -- the path space is measured by the discrete σ-algebra on `V`; `expHitTime` does not depend on it
  letI : MeasurableSpace V := ⊤
  have hF : Measurable (fun p : ℕ → V => ((hitTime A p : ℕ∞) : ℝ≥0∞)) :=
    (measurable_of_countable (ENat.toENNReal)).comp (measurable_hitTime_of_measurableSet A MeasurableSpace.measurableSet_top)
  -- one more step adds `1` to the hitting time
  have hpt : ∀ q : ℕ → V, ((hitTime A (seqCons x q) : ℕ∞) : ℝ≥0∞) = ((hitTime A q : ℕ∞) : ℝ≥0∞) + 1 :=
    fun q => by
      rw [hitTime_seqCons_of_not_mem A x q hx, ENat.toENNReal_add, ENat.toENNReal_one]
  have hstep : ∀ i : Fin (G.deg x),
      ∫⁻ ω, ((hitTime A (seqCons x (G.walkPath (G.head x i) ω)) : ℕ∞) : ℝ≥0∞) ∂driverLaw =
        1 + G.expHitTime A (G.head x i) := by
    intro i
    have hm : Measurable fun ω : ℕ → ℝ => ((hitTime A (G.walkPath (G.head x i) ω) : ℕ∞) : ℝ≥0∞) :=
      hF.comp (measurable_walkPath G _)
    simp only [hpt]
    rw [lintegral_add_left hm (fun _ => (1 : ℝ≥0∞)), lintegral_const, measure_univ, mul_one]
    exact add_comm _ _
  have hmain : ∫⁻ ω, ((hitTime A (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) ∂driverLaw =
      (G.deg x : ℝ≥0∞)⁻¹ * ∑ i : Fin (G.deg x),
        ∫⁻ ω, ((hitTime A (seqCons x (G.walkPath (G.head x i) ω)) : ℕ∞) : ℝ≥0∞) ∂driverLaw :=
    lintegral_walkPath_firstStep G x hdeg (fun p => ((hitTime A p : ℕ∞) : ℝ≥0∞)) hF
  have hdeg' : (G.deg x : ℝ≥0∞) ≠ 0 := by exact_mod_cast hdeg.ne'
  have hdegT : (G.deg x : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  change ∫⁻ ω, ((hitTime A (G.walkPath x ω) : ℕ∞) : ℝ≥0∞) ∂driverLaw = _
  rw [hmain]
  simp only [hstep]
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ENNReal.inv_mul_cancel hdeg' hdegT, add_comm]

end LaplacianGrowth.Digraph

/-! Moved from `Divisible/FiniteVolume.lean` (shared by several modules). -/

namespace LaplacianGrowth.FiniteVolume

noncomputable section

open MeasureTheory
open scoped ENNReal
open Digraph
variable {V : Type*} (G : Digraph V)

theorem hitTime_mono {B B' : Set V} (h : B ⊆ B') (p : ℕ → V) : hitTime B' p ≤ hitTime B p := by
  by_cases hH : hitTime B p = ⊤
  · rw [hH]; exact le_top
  · obtain ⟨m, hm, hmH⟩ := hitT_attain B p hH
    rw [hmH]
    exact hitT_le_of_mem B' p m (h hm)

end

end LaplacianGrowth.FiniteVolume

/-! Moved from `Sandpile/InfiniteGraphHit.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {V : Type*} (G : Digraph V)

/-- The truncated expected hitting time `E_x[min(τ_A, n)]`. -/
noncomputable def truncHitTime (A : Set V) (n : ℕ) (x : V) : ℝ≥0∞ :=
  ∫⁻ ω, ((min (hitTime A (G.walkPath x ω)) (n : ℕ∞) : ℕ∞) : ℝ≥0∞) ∂driverLaw

end

end LaplacianGrowth.Digraph

/-! Moved from `Divisible/FiniteVolumePayoff.lean` (shared by several modules). -/

namespace LaplacianGrowth.FiniteVolume

noncomputable section

open MeasureTheory
open scoped ENNReal
open Digraph
variable {V : Type*} (G : Digraph V)

theorem truncExit_of_mem (B : Set V) (n : ℕ) (x : V) (hx : x ∈ B) : Digraph.truncHitTime G B n x = 0 := by
  have h0 : ∀ ω, hitTime B (G.walkPath x ω) = 0 := fun ω => hitTime_of_mem B _ (show G.walkPath x ω 0 ∈ B from hx)
  simp [Digraph.truncHitTime, h0]

end

end LaplacianGrowth.FiniteVolume

/-! Moved from `Sandpile/InfiniteGraphHit.lean` (shared by several modules). -/

namespace LaplacianGrowth.Digraph

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {V : Type*} (G : Digraph V)

/-- Monotone convergence: `E_x τ_A = sup_n E_x[min(τ_A, n)]`. -/
theorem expHitTime_eq_iSup (A : Set V) (x : V) :
    G.expHitTime A x = ⨆ n : ℕ, G.truncHitTime A n x := by
  letI : MeasurableSpace V := ⊤
  have hF : ∀ m : ℕ, Measurable (fun ω : ℕ → ℝ =>
      ((min (hitTime A (G.walkPath x ω)) (m : ℕ∞) : ℕ∞) : ℝ≥0∞)) := fun m =>
    ((measurable_of_countable (fun t : ℕ∞ => ((min t (m : ℕ∞) : ℕ∞) : ℝ≥0∞))).comp (measurable_hitTime_of_measurableSet A MeasurableSpace.measurableSet_top)).comp
      (measurable_walkPath G x)
  have hmono : Monotone fun (m : ℕ) (ω : ℕ → ℝ) =>
      ((min (hitTime A (G.walkPath x ω)) (m : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
    intro m m' hmm' ω
    simp only
    exact ENat.toENNReal_le.2 (min_le_min le_rfl (by exact_mod_cast hmm'))
  have hpt : ∀ t : ℕ∞, (t : ℝ≥0∞) = ⨆ m : ℕ, ((min t (m : ℕ∞) : ℕ∞) : ℝ≥0∞) := by
    intro t
    induction t using ENat.recTopCoe with
    | top =>
      have hm : ∀ m : ℕ, min (⊤ : ℕ∞) (m : ℕ∞) = (m : ℕ∞) := fun m => min_eq_right le_top
      simp only [hm, ENat.toENNReal_top, ENat.toENNReal_coe]
      exact ENNReal.iSup_natCast.symm
    | coe k =>
      apply le_antisymm
      · exact le_iSup_of_le k (by simp)
      · refine iSup_le fun m => ?_
        exact ENat.toENNReal_le.2 (min_le_left _ _)
  unfold expHitTime truncHitTime
  rw [← lintegral_iSup hF hmono]
  exact lintegral_congr fun ω => hpt _

end

end LaplacianGrowth.Digraph

/-! Moved from `Divisible/FiniteVolumePayoff.lean` (shared by several modules). -/

namespace LaplacianGrowth.FiniteVolume

noncomputable section

open MeasureTheory
open scoped ENNReal
open Digraph
variable {V : Type*} (G : Digraph V)

theorem truncExit_zero (B : Set V) (x : V) : Digraph.truncHitTime G B 0 x = 0 := by
  simp [Digraph.truncHitTime]

end

end LaplacianGrowth.FiniteVolume

/-! Moved from `Growth/RotorAggregate/GreenGradBoundFlux.lean` (shared by several modules). -/

namespace LaplacianGrowth.RotorAggregate

noncomputable section

open MeasureTheory
open scoped ENNReal
variable {d : ℕ}

/-- `k < τ_S` exactly when the path avoids `S` up to time `k`. -/
theorem lt_hitTime_iff {V : Type*} (S : Set V) (p : ℕ → V) (k : ℕ) :
    (k : ℕ∞) < Digraph.hitTime S p ↔ ∀ j ≤ k, p j ∉ S := by
  constructor
  · intro h j hj hjS
    have h2 : (k : ℕ∞) < j := lt_of_lt_of_le h (Digraph.hitT_le_of_mem S p j hjS)
    have h3 : k < j := by exact_mod_cast h2
    omega
  · intro h
    have h2 := Digraph.hitT_ge_of_forall S p (k + 1) fun j hj => by
      by_contra hlt
      exact h j (by omega) hj
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) h2

end

end LaplacianGrowth.RotorAggregate
