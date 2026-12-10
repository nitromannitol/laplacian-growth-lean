import LaplacianGrowth.Potential.ExercisesKilledSplit
import LaplacianGrowth.Potential.BallGreens

/-!
# Hitting a site before the exit, and the Green function of a set with one site removed

`chapter-solutions.tex` (pin `65beea4`), solutions of `x.extremeannular` (lines 2292-2321) and `x.green-one-site`
(lines 2323-2331), in real form, from `LaplacianGrowth.Potential.ExercisesKilledSplit`.

* `hitProb_eq_div` (lines 2293-2304): `P_x{τ_z < τ_{A^c}} = 𝒢_A(z, x) / 𝒢_A(z, z)`; `hit_before_exit` with `τ_{∂A}`.
* `extremeannular_two`, `extremeannular_ge_three` (lines 2304-2320): the two displays, by `l.ballgreens`.
* `killedGreen_diff_toReal` (lines 2324-2328): the first formula of `x.green-one-site`; `later_visits_toReal`: its last
  term as an expected number of visits.
* `exitProb_diff_toReal` (lines 2328-2330): the second formula, "splitting `{X_{τ_{∂A}} = b}` at `τ_z` in the same way".
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.ExercisesKilledSite

open BallExit KilledGreen ExitDistribution KilledGreenFacts ExercisesKilledSplit

variable {d : ℕ}

/-! ### `x.extremeannular` -/

/-- `𝒢_A(z, z) ≥ 1/(2d) > 0` for `z ∈ A` (the visit at time `0`). FILL: the solution divides by
`2d 𝒢_B(0, 0)` (line 2303). -/
theorem killedGreen_self_ne_zero (A : Set (Fin d → ℤ)) {z : Fin d → ℤ} (hz : z ∈ A) :
    zdKilledGreen d A z z ≠ 0 := by
  rw [zdKilledGreen_eq_tsum]
  have h0 : kP d A 0 z z = 1 := by rw [kP_zero A z z hz, if_pos rfl]
  have h1 : (1 : ℝ≥0∞) ≤ ∑' n : ℕ, kP d A n z z :=
    calc (1 : ℝ≥0∞) = kP d A 0 z z := h0.symm
      _ ≤ ∑' n : ℕ, kP d A n z z := ENNReal.le_tsum (f := fun n : ℕ => kP d A n z z) 0
  have hinv : (2 * d : ℝ≥0∞)⁻¹ ≠ 0 := by
    refine ENNReal.inv_ne_zero.2 ?_
    exact ENNReal.mul_ne_top (by simp) (by simp)
  refine mul_ne_zero hinv fun h => ?_
  rw [h] at h1
  simp at h1

/-- Solution lines 2293-2304 (`x.extremeannular`): by symmetry `2d 𝒢_A(z, x)` is the expected number of visits to `z`
before the exit for the walk from `x`; by the strong Markov property at the first such visit it is
`P_x{τ_z < τ_{A^c}} · 2d 𝒢_A(z, z)` (`killedGreen_eq_hit_mul`); dividing,
`P_x{τ_z < τ_{A^c}} = 𝒢_A(z, x) / 𝒢_A(z, z)`. -/
theorem hitProb_eq_div (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z : Fin d → ℤ} (hz : z ∈ A)
    (x : Fin d → ℤ) :
    (driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}).toReal =
      (zdKilledGreen d A z x).toReal / (zdKilledGreen d A z z).toReal := by
  have h := congrArg ENNReal.toReal (killedGreen_eq_hit_mul A x z)
  rw [ENNReal.toReal_mul, killedGreen_symm hd A x z] at h
  have hne : (zdKilledGreen d A z z).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨killedGreen_self_ne_zero A hz, (killedGreen_lt_top hd A hA z z).ne⟩
  exact eq_div_of_mul_eq hne h.symm

/-- `hitProb_eq_div` with the exit time `τ_{∂A}` of the book, for a walk started in `A` (the library's FILL
`τ_{∂A} = τ_{A^c}`, `ExitDistribution.hitTime_bdry_eq_compl`). -/
theorem hit_before_exit (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z : Fin d → ℤ} (hz : z ∈ A)
    {x : Fin d → ℤ} (hx : x ∈ A) :
    (driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)}).toReal =
      (zdKilledGreen d A z x).toReal / (zdKilledGreen d A z z).toReal := by
  simp only [hitTime_bdry_eq_compl hd A hx]
  exact hitProb_eq_div hd A hA hz x

/-- The identity of `x.extremeannular` (solution lines 2292-2304): for `B = 𝔹^∙(0, R)` and `x ∈ B`,
`P_x{τ_0 < τ_{∂B}} = 𝒢_B(0, x) / 𝒢_B(0, 0)`. -/
theorem extremeannular (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) {x : Fin d → ℤ} (hx : x ∈ zdBall d R) :
    (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)}).toReal =
      (zdKilledGreen d (zdBall d R) 0 x).toReal / (zdKilledGreen d (zdBall d R) 0 0).toReal :=
  hit_before_exit hd (zdBall d R) (PolynomialGrowth.finite_zdBall (d := d) R) (BallGreens.zero_mem_zdBall hR) hx

theorem killedGreen_center_pos (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) :
    0 < (zdKilledGreen d (zdBall d R) 0 0).toReal :=
  ENNReal.toReal_pos (killedGreen_self_ne_zero (zdBall d R) (BallGreens.zero_mem_zdBall hR))
    (killedGreen_lt_top hd (zdBall d R) (PolynomialGrowth.finite_zdBall (d := d) R) 0 0).ne

/-- A quotient `g₁ / g₀` written with main terms `m₁`, `m₀` and the error terms `g₁ - m₁`, `g₀ - m₀`. -/
theorem quotient_form {P g1 g0 : ℝ} (m1 m0 : ℝ) (h : P = g1 / g0) (hpos : 0 < g0) :
    0 < m0 + (g0 - m0) ∧ P = (m1 + (g1 - m1)) / (m0 + (g0 - m0)) := by
  have e0 : m0 + (g0 - m0) = g0 := by ring
  have e1 : m1 + (g1 - m1) = g1 := by ring
  rw [e0, e1]
  exact ⟨hpos, h⟩

/-- Solution lines 2304-2312: the estimate of `P_x{τ_0 < τ_{∂B}}` in dimension two, by `l.ballgreens`
(`BallGreens.ballgreens_two`) in the numerator and the denominator of `extremeannular`. -/
theorem extremeannular_two :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ x ∈ zdBall 2 R, x ≠ 0 → ∃ e₁ e₂ : ℝ,
      |e₁| ≤ C * (R⁻¹ + zdNorm x ^ (-(2 : ℝ))) ∧ |e₂| ≤ C * R⁻¹ ∧
      0 < (1 / (2 * Real.pi)) * Real.log R + potentialKappa + e₂ ∧
      (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin 2 → ℤ)) ((zd 2).walkPath x ω) <
          Digraph.hitTime ((zd 2).outerBoundary (zdBall 2 R)) ((zd 2).walkPath x ω)}).toReal =
        ((1 / (2 * Real.pi)) * Real.log (R / zdNorm x) + e₁) /
          ((1 / (2 * Real.pi)) * Real.log R + potentialKappa + e₂) := by
  obtain ⟨C, hC⟩ := BallGreens.ballgreens_two
  refine ⟨C, fun R hR x hx hx0 => ?_⟩
  obtain ⟨h1, h2⟩ := hC R hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hq := quotient_form ((1 / (2 * Real.pi)) * Real.log (R / zdNorm x))
    ((1 / (2 * Real.pi)) * Real.log R + potentialKappa)
    (extremeannular (d := 2) (by norm_num) hR0 hx) (killedGreen_center_pos (d := 2) (by norm_num) hR0)
  exact ⟨_, _, h1 x hx hx0, h2, hq.1, hq.2⟩

/-- Solution lines 2313-2320: the estimate of `P_x{τ_0 < τ_{∂B}}` in dimensions `d ≥ 3`, by `l.ballgreens`
(`BallGreens.ballgreens_ge_three`) in the numerator and the denominator of `extremeannular`. -/
theorem extremeannular_ge_three (hd : 3 ≤ d) :
    ∃ C : ℝ, ∀ R : ℝ, 2 ≤ R → ∀ x ∈ zdBall d R, x ≠ 0 → ∃ e₁ e₂ : ℝ,
      |e₁| ≤ C * (R ^ (1 - (d : ℝ)) + zdNorm x ^ (-(d : ℝ))) ∧ |e₂| ≤ C * R ^ (1 - (d : ℝ)) ∧
      0 < zdGreen d 0 - greenConstAd d * R ^ (2 - (d : ℝ)) + e₂ ∧
      (driverLaw {ω | Digraph.hitTime ({0} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
          Digraph.hitTime ((zd d).outerBoundary (zdBall d R)) ((zd d).walkPath x ω)}).toReal =
        (greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - R ^ (2 - (d : ℝ))) + e₁) /
          (zdGreen d 0 - greenConstAd d * R ^ (2 - (d : ℝ)) + e₂) := by
  obtain ⟨C, hC⟩ := BallGreens.ballgreens_ge_three hd
  refine ⟨C, fun R hR x hx hx0 => ?_⟩
  obtain ⟨h1, h2⟩ := hC R hR
  have hR0 : (0 : ℝ) < R := by linarith
  have hq := quotient_form (greenConstAd d * (zdNorm x ^ (2 - (d : ℝ)) - R ^ (2 - (d : ℝ))))
    (zdGreen d 0 - greenConstAd d * R ^ (2 - (d : ℝ)))
    (extremeannular (d := d) (by omega) hR0 hx) (killedGreen_center_pos (d := d) (by omega) hR0)
  exact ⟨_, _, h1 x hx hx0, h2, hq.1, hq.2⟩

/-! ### `x.green-one-site`: the first formula and its last term -/

/-- Solution lines 2324-2328 (`x.green-one-site`): the visits to `y` before `τ_{∂A}` split at `τ_z` into the visits
before the walk leaves `A ∖ {z}` and the later ones, of expected number `2d` times
`P_x{τ_z < τ} 𝒢_A(z, y)` (`killedGreen_split`), with `P_x{τ_z < τ} = 𝒢_A(x, z) / 𝒢_A(z, z)` "as in the solution of
`x.extremeannular`" (`hitProb_eq_div`):
`𝒢_{A ∖ {z}}(x, y) = 𝒢_A(x, y) - 𝒢_A(x, z) 𝒢_A(z, y) / 𝒢_A(z, z)`. -/
theorem killedGreen_diff_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z : Fin d → ℤ} (hz : z ∈ A)
    (x y : Fin d → ℤ) :
    (zdKilledGreen d (A \ {z}) x y).toReal =
      (zdKilledGreen d A x y).toReal -
        (zdKilledGreen d A x z).toReal * (zdKilledGreen d A z y).toReal / (zdKilledGreen d A z z).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hfin1 : zdKilledGreen d (A \ {z}) x y ≠ ⊤ :=
    (killedGreen_lt_top hd (A \ {z}) (hA.subset Set.sdiff_subset) x y).ne
  have hfin2 : driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
      Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} * zdKilledGreen d A z y ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (killedGreen_lt_top hd A hA z y).ne
  have h := congrArg ENNReal.toReal (killedGreen_split A x y z)
  rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, hitProb_eq_div hd A hA hz x,
    killedGreen_symm hd A z x] at h
  rw [h]
  ring

/-- `∑_n P_x{X_n = y, n < τ_{A^c}} = 2d 𝒢_A(x, y)` in real form (`eq:thegreenkernel`). -/
theorem tsum_kP_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (x y : Fin d → ℤ) :
    (∑' n : ℕ, kP d A n x y).toReal = 2 * d * (zdKilledGreen d A x y).toReal := by
  rw [zdKilledGreen_eq_tsum, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have h2 : (2 * d : ℝ≥0∞).toReal = 2 * d := by simp
  rw [h2]
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    positivity
  exact (mul_inv_cancel_left₀ hd0 _).symm

/-- Solution lines 2326-2328, the interpretation of the last term of `x.green-one-site`: "by the strong Markov
property at `τ_z`, as in the solution of `x.extremeannular`, the later ones have expected number `2d` times the last
term" (`tsum_later_prob`, `hitProb_eq_div`), for the walk from `x ∈ A` and the exit time `τ_{∂A}`. -/
theorem later_visits_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z : Fin d → ℤ} (hz : z ∈ A)
    {x : Fin d → ℤ} (hx : x ∈ A) (y : Fin d → ℤ) :
    (∑' n : ℕ, driverLaw {ω | (zd d).walkPath x ω n = y ∧
        Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) ≤ (n : ℕ∞) ∧
        (n : ℕ∞) < Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)}).toReal =
      2 * d * ((zdKilledGreen d A x z).toReal * (zdKilledGreen d A z y).toReal / (zdKilledGreen d A z z).toReal) := by
  simp only [hitTime_bdry_eq_compl hd A hx]
  rw [tsum_later_prob A x y z, ENNReal.toReal_mul, hitProb_eq_div hd A hA hz x, killedGreen_symm hd A z x,
    tsum_kP_toReal hd A z y]
  ring

/-! ### `x.green-one-site`: the exit point -/

/-- The paths whose last step before leaving `A` goes to `b`. -/
def exitAt (A : Set (Fin d → ℤ)) (b : Fin d → ℤ) : Set (ℕ → Fin d → ℤ) :=
  {q | ∃ n : ℕ, q (n + 1) = b ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q}

theorem measurableSet_exitAt (A : Set (Fin d → ℤ)) (b : Fin d → ℤ) : MeasurableSet (exitAt A b) := by
  have h : exitAt A b = ⋃ n : ℕ, {q : ℕ → Fin d → ℤ | q (n + 1) = b ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ q} := by
    ext q
    exact ⟨fun ⟨n, hn⟩ => Set.mem_iUnion.2 ⟨n, hn⟩, fun h => Set.mem_iUnion.1 h⟩
  rw [h]
  refine MeasurableSet.iUnion fun n => ?_
  have h1 : MeasurableSet {q : ℕ → Fin d → ℤ | q (n + 1) = b} := by
    have h0 : MeasurableSet ((fun q : ℕ → Fin d → ℤ => q (n + 1)) ⁻¹' ({b} : Set (Fin d → ℤ))) :=
      measurableSet_preimage (measurable_pi_apply (n + 1)) (measurableSet_singleton b)
    exact h0
  have h2 : MeasurableSet {q : ℕ → Fin d → ℤ | (n : ℕ∞) < Digraph.hitTime Aᶜ q} :=
    (Digraph.measurable_hitTime Aᶜ) (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet
  exact h1.inter h2

/-- For a path started in `S` and a site `b ∉ S`: the path is at `b` at the time `τ_{S^c}` exactly when for some `n` it
is in `S` up to time `n` and at `b` at time `n + 1` (the path form of `ExitDistribution.exitPoint_eq_iff`). -/
theorem exit_eq_iff (S : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) (b : Fin d → ℤ) (h0 : p 0 ∈ S) (hb : b ∉ S) :
    p (Digraph.hitTime Sᶜ p).toNat = b ↔ ∃ n : ℕ, p (n + 1) = b ∧ (n : ℕ∞) < Digraph.hitTime Sᶜ p := by
  constructor
  · intro h
    by_cases htop : Digraph.hitTime Sᶜ p = ⊤
    · rw [htop, ENat.toNat_top] at h
      exact absurd (by rw [← h]; exact h0) hb
    · obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ htop
      cases j with
      | zero => exact absurd h0 hj
      | succ n =>
        rw [hjeq, ENat.toNat_coe] at h
        refine ⟨n, h, ?_⟩
        rw [hjeq]
        exact_mod_cast Nat.lt_succ_self n
  · rintro ⟨n, h1, h2⟩
    have h1' : p (n + 1) ∉ S := by rw [h1]; exact hb
    rw [hitTime_compl_eq_succ S p n h1' h2, ENat.toNat_coe]
    exact h1

/-- Solution lines 2328-2330, "Splitting `{X_{τ_{∂A}} = b}` at `τ_z` in the same way", along a path started in
`A ∖ {z}`, for `b ∉ A`: the path leaves `A` at `b` exactly when it leaves `A ∖ {z}` at `b`, or it hits `z` before
leaving `A` and the path after `τ_z` leaves `A` at `b`. -/
theorem exit_split (A : Set (Fin d → ℤ)) {z b : Fin d → ℤ} (hb : b ∉ A) (p : ℕ → Fin d → ℤ)
    (h0 : p 0 ∈ A \ {z}) :
    p (Digraph.hitTime Aᶜ p).toNat = b ↔
      p (Digraph.hitTime (A \ {z})ᶜ p).toNat = b ∨
        ((fun n => p ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) p).toNat + n)) ∈ exitAt A b ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p) := by
  have hb' : b ∉ A \ {z} := fun h => hb h.1
  rw [exit_eq_iff A p b h0.1 hb, exit_eq_iff (A \ {z}) p b h0 hb']
  constructor
  · rintro ⟨n, h1, h2⟩
    by_cases h3 : (n : ℕ∞) < Digraph.hitTime ({z} : Set (Fin d → ℤ)) p
    · exact Or.inl ⟨n, h1, (lt_hitTime_diff A z p n).2 ⟨h2, h3⟩⟩
    · have h4 : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p ≤ (n : ℕ∞) := not_lt.1 h3
      have hlt : Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p := lt_of_le_of_lt h4 h2
      refine Or.inr ⟨?_, hlt⟩
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← hk] at h4 hlt ⊢
      rw [ENat.toNat_coe]
      have hkn : k ≤ n := by exact_mod_cast h4
      show ∃ m : ℕ, p (k + (m + 1)) = b ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ (fun j => p (k + j))
      refine ⟨n - k, ?_, ?_⟩
      · rw [show k + (n - k + 1) = n + 1 by omega]
        exact h1
      · rw [lt_hitTime_shift Aᶜ p k (n - k) hlt, show k + (n - k) = n by omega]
        exact h2
  · rintro (⟨n, h1, h2⟩ | ⟨hq, hlt⟩)
    · exact ⟨n, h1, ((lt_hitTime_diff A z p n).1 h2).1⟩
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
      rw [← hk] at hq hlt
      rw [ENat.toNat_coe] at hq
      have hq' : ∃ m : ℕ, p (k + (m + 1)) = b ∧ (m : ℕ∞) < Digraph.hitTime Aᶜ (fun j => p (k + j)) := hq
      obtain ⟨m, hm1, hm2⟩ := hq'
      rw [lt_hitTime_shift Aᶜ p k m hlt] at hm2
      exact ⟨k + m, hm1, hm2⟩

/-- The two cases of `exit_split` exclude each other: a path that leaves `A ∖ {z}` at `b ∉ A` leaves `A` at that time,
so it does not hit `z` before leaving `A`. -/
theorem exit_split_disjoint (A : Set (Fin d → ℤ)) {z b : Fin d → ℤ} (hb : b ∉ A) (p : ℕ → Fin d → ℤ)
    (h0 : p 0 ∈ A \ {z}) :
    ¬ (p (Digraph.hitTime (A \ {z})ᶜ p).toNat = b ∧
      Digraph.hitTime ({z} : Set (Fin d → ℤ)) p < Digraph.hitTime Aᶜ p) := by
  have hb' : b ∉ A \ {z} := fun h => hb h.1
  rintro ⟨h1, hlt⟩
  rw [exit_eq_iff (A \ {z}) p b h0 hb'] at h1
  obtain ⟨n, h1, h2⟩ := h1
  obtain ⟨h2a, h2z⟩ := (lt_hitTime_diff A z p n).1 h2
  have h1' : p (n + 1) ∉ A := by rw [h1]; exact hb
  rw [hitTime_compl_eq_succ A p n h1' h2a] at hlt
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_lt hlt)
  rw [← hk] at hlt
  have hkn : k ≤ n := by
    have : k < n + 1 := by exact_mod_cast hlt
    omega
  exact (RotorAggregate.lt_hitTime_iff _ p n).1 h2z k hkn ((Digraph.hitT_eq_nat_iff _ p k).1 hk.symm).1

/-- Solution lines 2328-2330: splitting `{X_{τ_{∂A}} = b}` at `τ_z` (`exit_split`) and the strong Markov property at
`τ_z` (`prob_shift_hit`): for `x ∈ A ∖ {z}` and `b ∉ A`,
`P_x{X_τ = b} = P_x{X_{τ'} = b} + P_x{τ_z < τ} P_z{X_τ = b}`, `τ = τ_{A^c}` and `τ' = τ_{(A ∖ {z})^c}`. -/
theorem exitProb_split (A : Set (Fin d → ℤ)) {z b x : Fin d → ℤ} (hz : z ∈ A) (hb : b ∉ A) (hx : x ∈ A)
    (hxz : x ≠ z) :
    driverLaw {ω | (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = b} =
      driverLaw {ω | (zd d).walkPath x ω (Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)).toNat = b} +
        driverLaw {ω | Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
            Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} *
          driverLaw {ω' | (zd d).walkPath z ω' (Digraph.hitTime Aᶜ ((zd d).walkPath z ω')).toNat = b} := by
  have hB := measurableSet_exitAt A b
  have hm2 : MeasurableSet {ω : ℕ → ℝ | (fun n => (zd d).walkPath x ω
        ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ exitAt A b ∧
      Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
        Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
    ((zd d).walkSM_measurable_shift x (Digraph.isPathStoppingTimeENat_hitTime ({z} : Set (Fin d → ℤ))) hB).inter
      (measurableSet_hit_lt A x z)
  have h0 : ∀ ω : ℕ → ℝ, (zd d).walkPath x ω 0 ∈ A \ {z} := fun ω => ⟨hx, hxz⟩
  have hU : {ω : ℕ → ℝ | (zd d).walkPath x ω (Digraph.hitTime Aᶜ ((zd d).walkPath x ω)).toNat = b} =
      {ω | (zd d).walkPath x ω (Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)).toNat = b} ∪
        {ω | (fun n => (zd d).walkPath x ω
            ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ exitAt A b ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
            Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} := by
    ext ω
    exact exit_split A hb _ (h0 ω)
  have key : driverLaw
      ({ω : ℕ → ℝ | (zd d).walkPath x ω (Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)).toNat = b} ∪
        {ω | (fun n => (zd d).walkPath x ω
            ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ exitAt A b ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
            Digraph.hitTime Aᶜ ((zd d).walkPath x ω)}) =
      driverLaw {ω : ℕ → ℝ | (zd d).walkPath x ω (Digraph.hitTime (A \ {z})ᶜ ((zd d).walkPath x ω)).toNat = b} +
        driverLaw {ω | (fun n => (zd d).walkPath x ω
            ((Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat + n)) ∈ exitAt A b ∧
          Digraph.hitTime ({z} : Set (Fin d → ℤ)) ((zd d).walkPath x ω) <
            Digraph.hitTime Aᶜ ((zd d).walkPath x ω)} :=
    measure_union (Set.disjoint_left.2 fun ω h1 h2 => exit_split_disjoint A hb _ (h0 ω) ⟨h1, h2.2⟩) hm2
  have hz' : {ω' : ℕ → ℝ | (zd d).walkPath z ω' ∈ exitAt A b} =
      {ω' | (zd d).walkPath z ω' (Digraph.hitTime Aᶜ ((zd d).walkPath z ω')).toNat = b} := by
    ext ω'
    exact (exit_eq_iff A ((zd d).walkPath z ω') b hz hb).symm
  rw [hU, key, prob_shift_hit A x z (exitAt A b) hB, hz']

/-- The second formula of `x.green-one-site` (solution lines 2328-2330): for `x ∈ A ∖ {z}` and `b ∈ ∂A`, the walk
from `x` leaves `A ∖ {z}` at `b` with probability
`P_x{X_{τ_{∂A}} = b} - P_z{X_{τ_{∂A}} = b} 𝒢_A(x, z) / 𝒢_A(z, z)` (`exitProb_split`, `hitProb_eq_div`, and the
library's FILL `τ_{∂S} = τ_{S^c}` for walks started in `S`). -/
theorem exitProb_diff_toReal (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) (hA : A.Finite) {z b x : Fin d → ℤ} (hz : z ∈ A)
    (hb : b ∈ (zd d).outerBoundary A) (hx : x ∈ A) (hxz : x ≠ z) :
    (driverLaw {ω | (zd d).walkPath x ω
        (Digraph.hitTime ((zd d).outerBoundary (A \ {z})) ((zd d).walkPath x ω)).toNat = b}).toReal =
      (driverLaw {ω | (zd d).walkPath x ω
        (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath x ω)).toNat = b}).toReal -
        (driverLaw {ω | (zd d).walkPath z ω
          (Digraph.hitTime ((zd d).outerBoundary A) ((zd d).walkPath z ω)).toNat = b}).toReal *
          (zdKilledGreen d A x z).toReal / (zdKilledGreen d A z z).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hx' : x ∈ A \ {z} := ⟨hx, hxz⟩
  simp only [hitTime_bdry_eq_compl hd A hx, hitTime_bdry_eq_compl hd A hz, hitTime_bdry_eq_compl hd (A \ {z}) hx']
  have h := congrArg ENNReal.toReal (exitProb_split A hz hb.1 hx hxz)
  rw [ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul, hitProb_eq_div hd A hA hz x, killedGreen_symm hd A z x] at h
  rw [h]
  ring

end LaplacianGrowth.ExercisesKilledSite
