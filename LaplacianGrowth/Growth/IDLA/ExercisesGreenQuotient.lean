import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound
import LaplacianGrowth.Growth.RotorAggregate.RotorShapeFreezing
import LaplacianGrowth.Potential.ExitDistribution
import LaplacianGrowth.Potential.KilledGreen
import LaplacianGrowth.Walk.StrongMarkov

/-!
# The quotient of Green functions (`x.greensquotient`)

`chapter-solutions.tex`, lines 3280-3299 (the solution of `x.greensquotient`, `chapter-idla-single-source.tex` lines
911-923): for finite `B ⊂ ℤ^d` and `y, z ∈ B`, `P_y{τ_z < τ_{∂B}} = 𝒢_B(y, z) / 𝒢_B(z, z)`. The killed Green function
is the expected number of visits `(2d)⁻¹ E_y[∑_k 1{X_k = z, k < τ_{B^c}}]` (`RotorAggregate.killedVisits`,
`RotorAggregate.killedGreen_eq_lintegral_killedVisits`), and the strong Markov property is
`Digraph.lintegral_strongMarkov`, applied at `τ_z` as in `RotorAggregate.killedGreen_eq_setLIntegral`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.GreenQuotient

open LaplacianGrowth.RotorAggregate

variable {d : ℕ}

/-- The event `{τ_z < τ_{A^c}}` of paths is decided by the path up to `τ_z`. -/
theorem siteEvent_decided (z : Fin d → ℤ) (A : Set (Fin d → ℤ)) :
    ∀ (p p' : ℕ → Fin d → ℤ) (k : ℕ), Digraph.hitTime ({z} : Set (Fin d → ℤ)) p = k → (∀ j ≤ k, p j = p' j) →
      p ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} →
      p' ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} := by
  intro p p' k hk hpp' hp
  have hk' := Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ)) p p' k hk hpp'
  simp only [Set.mem_setOf_eq] at hp ⊢
  rw [hk] at hp
  rw [hk', lt_hitTime_iff]
  rw [lt_hitTime_iff] at hp
  intro j hj
  rw [← hpp' j hj]
  exact hp j hj

/-- The pathwise identity behind the solution's lines 3289-3291: every visit to `z` occurs at or after `τ_z`, so the
visits to `z` before `τ_{A^c}` are those of the path from the first visit onward on the event `{τ_z < τ_{A^c}}`, and
there are none on the complementary event. -/
theorem killedVisits_eq_indicator (A : Set (Fin d → ℤ)) (y z : Fin d → ℤ) (ω : ℕ → ℝ) :
    killedVisits A z ((zd d).walkPath y ω) =
      {ω | (zd d).walkPath y ω ∈
            {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤}.indicator
        (fun ω => killedVisits A z (fun n => (zd d).walkPath y ω
          ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat + n))) ω := by
  set p := (zd d).walkPath y ω with hp
  set T := Digraph.hitTime ({z} : Set (Fin d → ℤ)) p with hT
  have hvisit : ∀ n, p n = z → T ≤ n := fun n hn =>
    Digraph.hitT_le_of_mem _ p n (Set.mem_singleton_iff.2 hn)
  by_cases hS : T < Digraph.hitTime Aᶜ p ∧ T < ⊤
  · rw [Set.indicator_of_mem (show ω ∈ {ω | (zd d).walkPath y ω ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤} from hS)]
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hS.2.ne
    have hkT : T.toNat = k := by rw [← hk, ENat.toNat_coe]
    have hkA : (k : ℕ∞) < Digraph.hitTime Aᶜ p := hk ▸ hS.1
    show killedVisits A z p = killedVisits A z (fun n => p (T.toNat + n))
    rw [hkT]
    unfold killedVisits
    rw [← (add_right_injective k).tsum_eq (f := fun n =>
      {q : ℕ → Fin d → ℤ | q n = z ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q}.indicator 1 p)]
    · refine tsum_congr fun n => ?_
      simp only [Set.indicator_apply, Set.mem_setOf_eq, lt_hitTime_shift_iff Aᶜ p hkA n, Pi.one_apply]
    · intro n hn
      have hn' : p n = z := by
        by_contra h
        exact hn (Set.indicator_of_notMem (fun h' => h h'.1) _)
      have h1 : (k : ℕ∞) ≤ n := hk ▸ hvisit n hn'
      have h2 : k ≤ n := by exact_mod_cast h1
      exact ⟨n - k, by simp only; omega⟩
  · rw [Set.indicator_of_notMem (show ω ∉ {ω | (zd d).walkPath y ω ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤} from hS)]
    unfold killedVisits
    refine ENNReal.tsum_eq_zero.2 fun n => Set.indicator_of_notMem ?_ _
    rintro ⟨hn, hlt⟩
    exact hS ⟨lt_of_le_of_lt (hvisit n hn) hlt, lt_of_le_of_lt (hvisit n hn) (ENat.coe_lt_top n)⟩

/-- The event `{τ_z < τ_{A^c}}` of the walk from `y` is measurable. -/
theorem measurableSet_hit_before_exit (A : Set (Fin d → ℤ)) (y z : Fin d → ℤ) :
    MeasurableSet {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
      Digraph.hitTime Aᶜ ((zd d).walkPath y ω)} := by
  have hSeq : {ω | (zd d).walkPath y ω ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤} =
      {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath y ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le h le_top⟩⟩
  rw [← hSeq]
  exact (zd d).walkSM_measurableSet_stopFinite y
    (Digraph.isPathStoppingTimeENat_hitTime (V := Fin d → ℤ) {z}) _ (siteEvent_decided z A)

/-- The strong Markov property at `τ_z` (solution lines 3289-3291): `𝒢_A(y, z)` is the expectation of
`𝒢_A(X_{τ_z}, z)` restricted to the event `{τ_z < τ_{A^c}}`. -/
theorem killedGreen_eq_setLIntegral (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (y z : Fin d → ℤ) :
    zdKilledGreen d A y z =
      ∫⁻ ω in {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
          Digraph.hitTime Aᶜ ((zd d).walkPath y ω)},
        zdKilledGreen d A ((zd d).walkPath y ω
          (Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat) z ∂driverLaw := by
  set E := {q : ℕ → Fin d → ℤ | Digraph.hitTime ({z} : Set (Fin d → ℤ)) q < Digraph.hitTime Aᶜ q} with hE
  have hT := Digraph.isPathStoppingTimeENat_hitTime (V := Fin d → ℤ) {z}
  have hEd := siteEvent_decided z A
  have hSm := (zd d).walkSM_measurableSet_stopFinite y hT E hEd
  have hSeq : {ω | (zd d).walkPath y ω ∈ E ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) < ⊤} =
      {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath y ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, hE]
    exact ⟨fun h => h.1, fun h => ⟨h, lt_of_lt_of_le h le_top⟩⟩
  have hinv : (2 * d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.2 (mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : d ≠ 0)))
  rw [killedGreen_eq_lintegral_killedVisits,
    lintegral_congr fun ω => killedVisits_eq_indicator A y z ω, lintegral_indicator hSm,
    (zd d).lintegral_strongMarkov y hT E hEd _ (measurable_killedVisits A z), ← lintegral_const_mul' _ _ hinv,
    hSeq]
  exact lintegral_congr fun ω => (killedGreen_eq_lintegral_killedVisits A _ z).symm

/-- On `{τ_z < τ_{A^c}}` the walk is at `z` at time `τ_z`. -/
theorem walk_stop_eq (A : Set (Fin d → ℤ)) (z : Fin d → ℤ) (p : ℕ → Fin d → ℤ)
    (h : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p) :
    p (Digraph.hitTime ({z} : Set (Fin d → ℤ)) p).toNat = z := by
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ p (lt_of_lt_of_le h le_top).ne
  rw [hjeq, ENat.toNat_coe]
  exact Set.mem_singleton_iff.1 hj

/-- Solution lines 3289-3295: `𝒢_A(y, z) = P_y{τ_z < τ_{A^c}} 𝒢_A(z, z)`; the expected contribution from the first
visit to `z` onward is `𝒢_A(z, z)` on the event `{τ_z < τ_{A^c}}`, and zero on the complementary event. -/
theorem killedGreen_eq_mul (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (y z : Fin d → ℤ) :
    zdKilledGreen d A y z =
      driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath y ω)} * zdKilledGreen d A z z := by
  have hcongr : ∀ ω ∈ {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath y ω)},
      zdKilledGreen d A ((zd d).walkPath y ω
        (Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat) z = zdKilledGreen d A z z :=
    fun ω hω => by rw [walk_stop_eq A z _ hω]
  rw [killedGreen_eq_setLIntegral hd A y z,
    setLIntegral_congr_fun (measurableSet_hit_before_exit A y z) hcongr, setLIntegral_const, mul_comm]

/-- `x.greensquotient` (solution lines 3280-3299): for finite `B` and `y, z ∈ B`,
`P_y{τ_z < τ_{∂B}} = 𝒢_B(y, z) / 𝒢_B(z, z)`. For the walk from `y ∈ B`, `τ_{∂B} = τ_{B^c}`
(`ExitDistribution.hitTime_bdry_eq_compl`), the time in `eq:thegreenkernel`; divide `killedGreen_eq_mul` by
`𝒢_B(z, z) ≥ 1/(2d)` (`RotorAggregate.inv_le_killedGreen_self`). -/
theorem hitProb_eq_div (hd : 1 ≤ d) (B : Set (Fin d → ℤ)) (hB : B.Finite) {y z : Fin d → ℤ} (hy : y ∈ B)
    (hz : z ∈ B) :
    (driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath y ω)}).toReal =
      (zdKilledGreen d B y z).toReal / (zdKilledGreen d B z z).toReal := by
  have hset : {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime ((zd d).outerBoundary B) ((zd d).walkPath y ω)} =
      {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath y ω) <
        Digraph.hitTime Bᶜ ((zd d).walkPath y ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [ExitDistribution.hitTime_bdry_eq_compl hd B hy ω]
  have hpos : (0 : ℝ) < (zdKilledGreen d B z z).toReal :=
    lt_of_lt_of_le (inv_pos.2 (mul_pos two_pos (Nat.cast_pos.2 (by omega))))
      (inv_le_killedGreen_self hd hB hz)
  rw [hset, killedGreen_eq_mul hd B y z, ENNReal.toReal_mul, mul_div_assoc, div_self hpos.ne', mul_one]

end LaplacianGrowth.IDLA.GreenQuotient
