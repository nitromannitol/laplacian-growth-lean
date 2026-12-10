import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Walk.StrongMarkov

/-!
# Splitting the visits before the exit of a set at the hitting time of a site

`chapter-solutions.tex` (pin `65beea4`), solutions of `x.extremeannular` (lines 2292-2321) and `x.green-one-site`
(lines 2323-2331). Let `A ⊂ ℤ^d`, `z` a site, `τ = τ_{A^c}` and `τ_z` the hitting time of `z`.

* Lines 2324-2326, "Split the visits to `y` before `τ_{∂A}` at time `τ_z`. The earlier ones are the visits before the
  walk leaves `A ∖ {z}`": `kP_split`.
* Lines 2293-2302 and 2326-2328, "by the strong Markov property at `τ_z`" the later visits have expected number
  `P_x{τ_z < τ} · 2d 𝒢_A(z, y)`: `tsum_later_prob` (the strong Markov property is
  `Digraph.lintegral_strongMarkov`, here in the forms `lintegral_shift_hit` and `prob_shift_hit`).
* `killedGreen_split`, `killedGreen_eq_hit_mul`: the two sentences together, in terms of the killed Green function.

The number of visits to `y` before `τ_{A^c}` along a path is `visits A y`, with expectation `2d 𝒢_A(x, y)`
(`lintegral_visits`, the definition `eq:thegreenkernel`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesKilledSplit

open BallExit KilledGreen ExitDistribution KilledGreenFacts

variable {d : ℕ}

/-! ### Hitting times along a path -/

/-- At a finite hitting time of the site `z` the path is at `z`. -/
theorem apply_hitTime_singleton {V : Type*} (z : V) (p : ℕ → V) (h : Digraph.hitTime ({z} : Set V) p ≠ ⊤) :
    p (Digraph.hitTime ({z} : Set V) p).toNat = z := by
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ h
  rw [hjeq, ENat.toNat_coe]
  exact Set.mem_singleton_iff.1 hj

/-- Leaving `A ∖ {z}` is leaving `A` or hitting `z`: `n < τ_{(A ∖ {z})^c}` exactly when `n < τ_{A^c}` and `n < τ_z`. -/
theorem lt_hitTime_diff (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) (n : ℕ) :
    (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ p ↔
      (n : ℕ∞) < Digraph.hitTime Aᶜ p ∧ (n : ℕ∞) < Digraph.hitTime ({z} : Set (Fin d → ℤ)) p := by
  rw [RotorAggregate.lt_hitTime_iff, RotorAggregate.lt_hitTime_iff, RotorAggregate.lt_hitTime_iff]
  constructor
  · intro h
    exact ⟨fun j hj hjA => h j hj (fun hmem => hjA hmem.1), fun j hj hjz => h j hj (fun hmem => hmem.2 hjz)⟩
  · rintro ⟨h1, h2⟩ j hj hmem
    by_cases hA : p j ∈ A
    · by_cases hz : p j ∈ ({z} : Set (Fin d → ℤ))
      · exact h2 j hj hz
      · exact hmem ⟨hA, hz⟩
    · exact h1 j hj hA

/-! ### The number of visits before the exit (`eq:thegreenkernel`) -/

/-- The number of visits of the path `p` to `y` before `τ_{A^c}`: the sum over `n` of the indicators of
`{p_n = y, n < τ_{A^c}}`, with values in `ℝ≥0∞`. -/
noncomputable def visits (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) (p : ℕ → Fin d → ℤ) : ℝ≥0∞ :=
  ∑' n : ℕ, if p n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0

theorem measurable_visits (A : Set (Fin d → ℤ)) (y : Fin d → ℤ) : Measurable (visits A y) := by
  have h : visits A y = fun p : ℕ → Fin d → ℤ =>
      ⨆ N : ℕ, ∑ n ∈ Finset.range N,
        (if p n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) := by
    funext p
    exact ENNReal.tsum_eq_iSup_nat
  rw [h]
  exact Measurable.iSup fun N => Finset.measurable_sum _ fun n _ =>
    Measurable.ite (RotorAggregate.measurableSet_visitEvent A y n) measurable_const measurable_const

/-- The expected number of visits to `y` before `τ_{A^c}` by the walk from `x` is
`∑_n P_x{X_n = y, n < τ_{A^c}} = 2d 𝒢_A(x, y)` (`eq:thegreenkernel`). -/
theorem lintegral_visits (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    ∫⁻ ω, visits A y ((zd d).walkPath x ω) ∂driverLaw = ∑' n : ℕ, kP d A n x y := by
  have hm : ∀ n : ℕ, MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := fun n => measurableSet_kP A n x y
  have h : ∀ ω : ℕ → ℝ, visits A y ((zd d).walkPath x ω) =
      ∑' n : ℕ, (if (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)
        then (1 : ℝ≥0∞) else 0) := fun ω => rfl
  rw [lintegral_congr h,
    lintegral_tsum fun n => (Measurable.ite (hm n) measurable_const measurable_const).aemeasurable]
  refine tsum_congr fun n => ?_
  have hind : (fun ω : ℕ → ℝ => if (zd d).walkPath x ω n = y ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
      {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
        (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}.indicator 1 := by
    funext ω; simp [Set.indicator]
  rw [hind, lintegral_indicator_one (hm n)]
  rfl

/-! ### The visits after `τ_z` (solution lines 2293-2296, 2326-2328) -/

/-- Along a path, the number of visits to `y` at times `n` with `τ_z ≤ n < τ_{A^c}` is, if `τ_z < τ_{A^c}`, the number
of visits to `y` before `τ_{A^c}` of the path after `τ_z`, and `0` otherwise. FILL (the solution's "the later ones"
are counted along the walk restarted at `τ_z`). -/
theorem tsum_later (A : Set (Fin d → ℤ)) (y z : Fin d → ℤ) (p : ℕ → Fin d → ℤ) :
    (∑' m : ℕ, if p m = y ∧ Digraph.hitTime ({z} : Set (Fin d → ℤ)) p ≤ (m : ℕ∞) ∧
        (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0) =
      if Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p then
        visits A y (fun n => p ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) p).toNat + n)) else 0 := by
  by_cases h : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p
  · rw [if_pos h]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt h)
    rw [← hk] at h ⊢
    rw [ENat.toNat_coe]
    set g : ℕ → ℝ≥0∞ := fun m => if p m = y ∧ (k : ℕ∞) ≤ (m : ℕ∞) ∧
      (m : ℕ∞) < Digraph.hitTime Aᶜ p then (1 : ℝ≥0∞) else 0 with hg
    have hsupp : Function.support g ⊆ Set.range (fun n : ℕ => k + n) := by
      intro m hm
      have hkm : k ≤ m := by
        by_contra hcon
        apply hm
        simp only [hg]
        rw [if_neg]
        rintro ⟨-, h2, -⟩
        exact hcon (by exact_mod_cast h2)
      exact ⟨m - k, by show k + (m - k) = m; omega⟩
    have hinj : Function.Injective (fun n : ℕ => k + n) := fun a b hab => Nat.add_left_cancel hab
    refine (hinj.tsum_eq hsupp).symm.trans ?_
    refine tsum_congr fun n => ?_
    simp only [hg]
    refine if_congr ?_ rfl rfl
    rw [lt_hitTime_shift Aᶜ p k n h]
    constructor
    · rintro ⟨h1, -, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, by exact_mod_cast Nat.le_add_right k n, h3⟩
  · rw [if_neg h]
    refine ENNReal.tsum_eq_zero.2 fun m => ?_
    rw [if_neg]
    rintro ⟨-, h2, h3⟩
    exact h (lt_of_le_of_lt h2 h3)

/-- The paths that hit `z` before leaving `A`: `τ_z < τ_{A^c}`. -/
def hitBefore (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
  {p | Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p}

/-- The event `τ_z < τ_{A^c}` is decided by the path up to `τ_z`. -/
theorem hitBefore_decided (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p p' : ℕ → Fin d → ℤ) (k : ℕ)
    (hk : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p = k) (hpp : ∀ j ≤ k, p j = p' j) (hp : p ∈ hitBefore A z) :
    p' ∈ hitBefore A z := by
  have hk' : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p' = k :=
    Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ)) p p' k hk hpp
  have hp1 : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p := hp
  rw [hk] at hp1
  show Digraph.hitTime ({z} : Set (Fin d → ℤ)) p' < Digraph.hitTime Aᶜ p'
  rw [hk']
  rw [RotorAggregate.lt_hitTime_iff] at hp1 ⊢
  intro j hj
  rw [← hpp j hj]
  exact hp1 j hj

theorem hitBefore_event (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) :
    {ω : ℕ → ℝ | (zd d).walkPath x ω ∈ hitBefore A z ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} =
      {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
  ext ω
  constructor
  · intro h
    exact h.1
  · intro h
    have h' : Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := h
    exact ⟨h', lt_of_lt_of_le h' le_top⟩

theorem measurableSet_hit_lt (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) :
    MeasurableSet {ω : ℕ → ℝ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
      Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
  rw [← hitBefore_event A x z]
  exact (zd d).walkSM_measurableSet_stopFinite x
    (Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ))) (hitBefore A z) (hitBefore_decided A z)

/-- The strong Markov property at `τ_z` on the event `τ_z < τ_{A^c}` (solution lines 2294-2295 and 2326), for a
measurable `F ≥ 0` of the path after `τ_z`: `E_x[F(X_{τ_z + ·}); τ_z < τ_{A^c}] = P_x{τ_z < τ_{A^c}} E_z[F]`
(`Digraph.lintegral_strongMarkov`, with `X_{τ_z} = z`). -/
theorem lintegral_shift_hit (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ ω, (if Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω) then
        F (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) else 0) ∂driverLaw =
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * ∫⁻ ω', F ((zd d).walkPath z ω') ∂driverLaw := by
  have hSm := measurableSet_hit_lt A x z
  have key := (zd d).lintegral_strongMarkov x (Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ)))
    (hitBefore A z) (hitBefore_decided A z) F hF
  rw [hitBefore_event A x z] at key
  have h1 : ∫⁻ ω, (if Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω) then
        F (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) else 0) ∂driverLaw =
      ∫⁻ ω in {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)},
        F (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∂driverLaw := by
    rw [← lintegral_indicator hSm]
    refine lintegral_congr fun ω => ?_
    by_cases h : Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)
    · rw [if_pos h, Set.indicator_of_mem (by exact h)]
    · rw [if_neg h, Set.indicator_of_notMem (by exact h)]
  have h2 : ∀ ω ∈ {ω : ℕ → ℝ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)},
      ∫⁻ ω', F ((zd d).walkPath ((zd d).walkPath x ω
        (Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat) ω') ∂driverLaw =
      ∫⁻ ω', F ((zd d).walkPath z ω') ∂driverLaw := by
    intro ω hω
    have hω' : Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := hω
    rw [apply_hitTime_singleton z _ (ne_top_of_lt hω')]
  rw [h1, key, setLIntegral_congr_fun hSm h2, setLIntegral_const, mul_comm]

/-- The strong Markov property at `τ_z` on the event `τ_z < τ_{A^c}`, for events of the path after `τ_z`:
`P_x{X_{τ_z + ·} ∈ B, τ_z < τ_{A^c}} = P_x{τ_z < τ_{A^c}} P_z{X ∈ B}` (`Digraph.driverLaw_strongMarkov`). -/
theorem prob_shift_hit (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) (B : Set (ℕ → Fin d → ℤ)) (hB : MeasurableSet B) :
    driverLaw {ω | (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * driverLaw {ω' | (zd d).walkPath z ω' ∈ B} := by
  have hSm := measurableSet_hit_lt A x z
  have key := (zd d).driverLaw_strongMarkov x (Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ)))
    (hitBefore A z) (hitBefore_decided A z) B hB
  have hS2 : {ω : ℕ → ℝ | (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        (zd d).walkPath x ω ∈ hitBefore A z ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} =
      {ω | (fun n => (zd d).walkPath x ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ B ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    constructor
    · intro h
      exact ⟨h.1, h.2.1⟩
    · intro h
      have h' : Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := h.2
      exact ⟨h.1, h', lt_of_lt_of_le h' le_top⟩
  rw [hS2, hitBefore_event A x z] at key
  have h2 : ∀ ω ∈ {ω : ℕ → ℝ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)},
      driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω
        (Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat) ω' ∈ B} =
      driverLaw {ω' | (zd d).walkPath z ω' ∈ B} := by
    intro ω hω
    have hω' : Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω) := hω
    rw [apply_hitTime_singleton z _ (ne_top_of_lt hω')]
  rw [key, setLIntegral_congr_fun hSm h2, setLIntegral_const, mul_comm]

theorem measurableSet_later (A : Set (Fin d → ℤ)) (x y z : Fin d → ℤ) (n : ℕ) :
    MeasurableSet {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
      Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
  ((Digraph.measurable_walkPath_apply (zd d) x n) (measurableSet_singleton y)).inter
    ((((Digraph.measurable_hitTime ({z} : Set (Fin d → ℤ))).comp (Digraph.measurable_walkPath (zd d) x))
        (Set.to_countable {t : ℕ∞ | t ≤ (n : ℕ∞)}).measurableSet).inter
      (((Digraph.measurable_hitTime Aᶜ).comp (Digraph.measurable_walkPath (zd d) x))
        (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet))

/-- Solution lines 2293-2302 and 2326-2328, "by the strong Markov property at `τ_z`": the visits to `y` at times `n`
with `τ_z ≤ n < τ_{A^c}` have expected number `P_x{τ_z < τ_{A^c}} ∑_n P_z{X_n = y, n < τ_{A^c}}`, that is
`P_x{τ_z < τ_{A^c}} · 2d 𝒢_A(z, y)`. -/
theorem tsum_later_prob (A : Set (Fin d → ℤ)) (x y z : Fin d → ℤ) :
    ∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * ∑' n : ℕ, kP d A n z y := by
  have hm := measurableSet_later A x y z
  have h1 : ∫⁻ ω, (∑' m : ℕ, if (zd d).walkPath x ω m = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (m : ℕ∞) ∧
        (m : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) ∂driverLaw =
      ∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    rw [lintegral_tsum fun n => (Measurable.ite (hm n) measurable_const measurable_const).aemeasurable]
    refine tsum_congr fun n => ?_
    have hind : (fun ω : ℕ → ℝ => if (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω) then (1 : ℝ≥0∞) else 0) =
        {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
          (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}.indicator 1 := by
      funext ω; simp [Set.indicator]
    rw [hind, lintegral_indicator_one (hm n)]
  rw [← h1, lintegral_congr fun ω => tsum_later A y z ((zd d).walkPath x ω),
    lintegral_shift_hit A x z (visits A y) (measurable_visits A y), lintegral_visits]

/-! ### The visits before `τ_z` (solution lines 2324-2326) -/

/-- Solution lines 2324-2326: "Split the visits to `y` before `τ_{∂A}` at time `τ_z`. The earlier ones are the visits
before the walk leaves `A ∖ {z}`": `P_x{X_n = y, n < τ_{A^c}} = P_x{X_n = y, n < τ_{(A ∖ {z})^c}} +
P_x{X_n = y, τ_z ≤ n < τ_{A^c}}`. -/
theorem kP_split (A : Set (Fin d → ℤ)) (x y z : Fin d → ℤ) (n : ℕ) :
    kP d A n x y = kP d (A \ {z}) n x y + driverLaw {ω | (zd d).walkPath x ω n = y ∧
      Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
  have hm := measurableSet_later A x y z n
  have hU : {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} =
      {ω | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)} ∪
        {ω | (zd d).walkPath x ω n = y ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
          (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_union, lt_hitTime_diff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h3 : (n : ℕ∞) < Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, not_lt.1 h3, h2⟩
    · rintro (⟨h1, h2, -⟩ | ⟨h1, -, h3⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h3⟩
  have hdisj : Disjoint
      {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧ (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)}
      {ω | (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
    Set.disjoint_left.2 fun ω h1 h2 =>
      absurd ((lt_hitTime_diff A z _ n).1 h1.2).2 (not_lt.2 h2.2.1)
  have e1 : kP d A n x y = driverLaw {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
      (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := rfl
  have e2 : kP d (A \ {z}) n x y = driverLaw {ω : ℕ → ℝ | (zd d).walkPath x ω n = y ∧
      (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)} := rfl
  rw [e1, e2, hU, measure_union hdisj hm]

/-- No visit to `z` before leaving `A ∖ {z}`. -/
theorem kP_diff_self (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) (n : ℕ) : kP d (A \ {z}) n x z = 0 := by
  have h : {ω : ℕ → ℝ | (zd d).walkPath x ω n = z ∧
      (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact (RotorAggregate.lt_hitTime_iff _ _ n).1 ((lt_hitTime_diff A z _ n).1 h2).2 n le_rfl (Set.mem_singleton_iff.2 h1)
  have e : kP d (A \ {z}) n x z = driverLaw {ω : ℕ → ℝ | (zd d).walkPath x ω n = z ∧
      (n : ℕ∞) < Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)} := rfl
  rw [e, h, measure_empty]

/-! ### The two sentences together -/

/-- Solution lines 2324-2328 in terms of the killed Green function:
`𝒢_A(x, y) = 𝒢_{A ∖ {z}}(x, y) + P_x{τ_z < τ_{A^c}} 𝒢_A(z, y)` (`kP_split` summed over `n`, with `tsum_later_prob`). -/
theorem killedGreen_split (A : Set (Fin d → ℤ)) (x y z : Fin d → ℤ) :
    zdKilledGreen d A x y = zdKilledGreen d (A \ {z}) x y +
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * zdKilledGreen d A z y := by
  have h : ∑' n : ℕ, kP d A n x y = ∑' n : ℕ, kP d (A \ {z}) n x y +
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * ∑' n : ℕ, kP d A n z y := by
    rw [← tsum_later_prob A x y z, ← ENNReal.tsum_add]
    exact tsum_congr fun n => kP_split A x y z n
  simp only [zdKilledGreen_eq_tsum]
  rw [h]
  ring

/-- Solution lines 2293-2302 (`x.extremeannular`), "by the strong Markov property at the first such visit": the
expected number of visits to `z` before `τ_{A^c}` from `x` is `P_x{τ_z < τ_{A^c}}` times the one from `z`, that is
`𝒢_A(x, z) = P_x{τ_z < τ_{A^c}} 𝒢_A(z, z)` (all visits to `z` are at times `n ≥ τ_z`: `kP_diff_self`). -/
theorem killedGreen_eq_hit_mul (A : Set (Fin d → ℤ)) (x z : Fin d → ℤ) :
    zdKilledGreen d A x z =
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * zdKilledGreen d A z z := by
  have h := killedGreen_split A x z z
  have h0 : zdKilledGreen d (A \ {z}) x z = 0 := by
    simp only [zdKilledGreen_eq_tsum, kP_diff_self, tsum_zero, mul_zero]
  rw [h0, zero_add] at h
  exact h

end LaplacianGrowth.ExercisesKilledSplit
