import LaplacianGrowth.Walk.FirstStepIntegral
import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Lattice.Properties
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The generating function of a hitting time of simple random walk on `ℤ`

`chapter-discrete-potential-theory.tex` (pin `65beea4`), exercise `x.hitting-generating-function`, on the route of
its hint: `u(j) = E_j[s^{τ_b}]` satisfies `u(j) = s (u(j-1) + u(j+1)) / 2` for `j ≠ b` (FILL: first step), `u(b) = 1`
and `|u| ≤ 1`. The steps of the solution are in `ExercisesStoppingGeneratingRoots`.
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesStopping

/-- `s^t` for a time `t` with values in `ℕ∞`, with `s^∞ = 0`. -/
noncomputable def powENat (s : ℝ) (t : ℕ∞) : ℝ := if t = ⊤ then 0 else s ^ t.toNat

theorem powENat_add_one (s : ℝ) (t : ℕ∞) : powENat s (t + 1) = s * powENat s t := by
  unfold powENat
  by_cases h : t = ⊤
  · rw [h, top_add]
    simp
  · obtain ⟨k, rfl⟩ := ENat.ne_top_iff_exists.1 h
    rw [← Nat.cast_succ, if_neg (ENat.coe_ne_top _), if_neg (ENat.coe_ne_top _), ENat.toNat_coe, ENat.toNat_coe,
      pow_succ]
    ring

/-- `s^{τ_b}` as a function of the path. -/
noncomputable def genF (s : ℝ) (b : ℤ) (p : ℕ → Fin 1 → ℤ) : ℝ :=
  powENat s (Digraph.hitTime ({fun _ => b} : Set (Fin 1 → ℤ)) p)

theorem measurable_genF (s : ℝ) (b : ℤ) : Measurable (genF s b) :=
  (measurable_of_countable (powENat s)).comp (Digraph.measurable_hitTime _)

theorem abs_genF_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b : ℤ) (p : ℕ → Fin 1 → ℤ) : |genF s b p| ≤ 1 := by
  unfold genF powENat
  split_ifs
  · simp
  · rw [abs_of_nonneg (pow_nonneg hs0 _)]
    exact pow_le_one₀ hs0 hs1

/-- A first step from a site other than `b` multiplies `s^{τ_b}` by `s`. -/
theorem genF_seqCons (s : ℝ) (b : ℤ) (x : Fin 1 → ℤ) (hx : x ∉ ({fun _ => b} : Set (Fin 1 → ℤ)))
    (p : ℕ → Fin 1 → ℤ) : genF s b (seqCons x p) = s * genF s b p := by
  unfold genF
  rw [Digraph.hitTime_seqCons_of_not_mem _ x p hx, powENat_add_one]

/-- `u(j) = E_j[s^{τ_b}]` (the function of the hint). -/
noncomputable def genU (s : ℝ) (b j : ℤ) : ℝ := (zd 1).walkExp (fun _ => j) (genF s b)

theorem genU_self (s : ℝ) (b : ℤ) : genU s b b = 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold genU Digraph.walkExp
  have h : ∀ ω : ℕ → ℝ, genF s b ((zd 1).walkPath (fun _ => b) ω) = 1 := fun ω => by
    unfold genF
    rw [Digraph.hitTime_of_mem _ _
      (show (zd 1).walkPath (fun _ => b) ω 0 ∈ ({fun _ => b} : Set (Fin 1 → ℤ)) from rfl)]
    simp [powENat]
  simp_rw [h]
  simp

theorem abs_genU_le {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b j : ℤ) : |genU s b j| ≤ 1 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h := norm_integral_le_of_norm_le_const (μ := driverLaw)
    (f := fun ω => genF s b ((zd 1).walkPath (fun _ => j) ω)) (C := 1)
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact abs_genF_le hs0 hs1 b _)
  have h2 : (1 : ℝ) * driverLaw.real Set.univ = 1 := by simp
  rw [h2, Real.norm_eq_abs] at h
  exact h

theorem const_add_single (j : ℤ) (k : Fin 1) : (fun _ : Fin 1 => j) + Pi.single k 1 = fun _ => j + 1 := by
  funext i
  rw [Subsingleton.elim i k]
  simp

theorem const_sub_single (j : ℤ) (k : Fin 1) : (fun _ : Fin 1 => j) - Pi.single k 1 = fun _ => j - 1 := by
  funext i
  rw [Subsingleton.elim i k]
  simp

/-- The recurrence of the hint: `u(j) = s (u(j+1) + u(j-1)) / 2` for `j ≠ b`. -/
theorem genU_step {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (b j : ℤ) (hj : j ≠ b) :
    genU s b j = s * (genU s b (j + 1) + genU s b (j - 1)) / 2 := by
  have hx : (fun _ : Fin 1 => j) ∉ ({fun _ => b} : Set (Fin 1 → ℤ)) := fun h => hj (congrFun h 0)
  have hmul : ∀ y : Fin 1 → ℤ, (zd 1).walkExp y (fun p => genF s b (seqCons (fun _ => j) p)) =
      s * (zd 1).walkExp y (genF s b) := fun y => by
    unfold Digraph.walkExp
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => genF_seqCons s b _ hx _)
  have h1 := Digraph.walkExp_firstStep (zd 1) (fun _ : Fin 1 => j) (by show 0 < 2 * 1; norm_num) (genF s b)
    (measurable_genF s b) 1 (abs_genF_le hs0 hs1 b)
  rw [zdAux_sum_two 1 ((zd 1).deg fun _ => j) rfl, Fin.sum_univ_one] at h1
  simp only [hmul] at h1
  have e0 : (zd 1).head (fun _ : Fin 1 => j) ⟨0, show 0 < 2 * 1 by norm_num⟩ = fun _ => j + 1 := by
    rw [zdAux_head_lt (fun _ : Fin 1 => j) 0 (show 0 < 2 * 1 by norm_num) (by norm_num), const_add_single]
  have e1 : (zd 1).head (fun _ : Fin 1 => j) ⟨1, show 1 < 2 * 1 by norm_num⟩ = fun _ => j - 1 := by
    rw [zdAux_head_ge (fun _ : Fin 1 => j) 1 (show 1 < 2 * 1 by norm_num) (by norm_num), const_sub_single]
  have h2 : genU s b j = ((2 * 1 : ℕ) : ℝ)⁻¹ * (s * (zd 1).walkExp (fun _ => j + 1) (genF s b) +
      s * (zd 1).walkExp (fun _ => j - 1) (genF s b)) := by
    rw [← e0, ← e1]
    exact h1
  rw [h2]
  unfold genU
  push_cast
  ring

/-- The root `λ_- = (1 - √(1 - s²)) / s` of the characteristic equation. -/
noncomputable def lam (s : ℝ) : ℝ := (1 - Real.sqrt (1 - s ^ 2)) / s

end LaplacianGrowth.ExercisesStopping
