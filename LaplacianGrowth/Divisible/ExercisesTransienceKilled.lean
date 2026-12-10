import LaplacianGrowth.Divisible.ExercisesTransience
import LaplacianGrowth.Divisible.FiniteVolume
import LaplacianGrowth.Potential.FiniteMaximum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Stabilization of `1 + β δ_o` implies transience, by killed Green functions

`chapter-divisible-sandpile.tex`, exercise `x.greennest` (line 1721); solution in `chapter-solutions.tex`, lines
4914-4941. For a finite set `A ∋ o`, the killed Green function `𝒢_A(o, ·)` vanishes outside `A` and has Laplacian
`-δ_o` on `A` (`eq:gAlaplacian`), while `Δ(β⁻¹ u) ≤ -δ_o` for the odometer `u` of `1 + β δ_o`; by the maximum principle
on `A`, `𝒢_A(o, v) ≤ β⁻¹ u(v)` on `A`. At `v = o`, on the balls `B_m` about `o`, the expected number of visits to `o`
before leaving `B_m` is at most `deg(o) β⁻¹ u(o)`; by monotone convergence its limit is the expected total number of
visits, which is therefore finite, and the walk is transient.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.ExercisesTransience

open Digraph DiracPlusOne

variable {V : Type u} (G : Digraph V)

/-- `Δ(g - c f) = Δg - c Δf`. -/
theorem laplacian_sub_mul (g f : V → ℝ) (c : ℝ) (x : V) :
    G.laplacian (fun y => g y - c * f y) x = G.laplacian g x - c * G.laplacian f x := by
  unfold Digraph.laplacian
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Solution lines 4915-4935: for a finite set `A ∋ o` and `f ≥ 0` with `1 + β δ_o + Δf ≤ 1`, `Δ(β⁻¹ f) ≤ -δ_o` on
`A`; `𝒢_A(o, ·)` vanishes outside `A` (`killedGreen_of_notMem_right`) and has Laplacian `-δ_o` on `A`
(`eq:gAlaplacian`, `green_laplacian`), so the difference `β⁻¹ f - 𝒢_A(o, ·)` is nonnegative outside `A` and
superharmonic on `A`, so by the maximum principle (`l.finite-graph-maximum`, `exists_mem_outerBoundary_le`, applied to
`𝒢_A(o, ·) - β⁻¹ f`) it has no negative value in `A`: `𝒢_A(o, v) ≤ β⁻¹ f(v)` for `v ∈ A`. -/
theorem killedGreen_le_of_mem_divF [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    [Nontrivial V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) {A : Set V}
    (hA : A.Finite) (hAu : A ≠ Set.univ) (o : V) (ho : o ∈ A) (β : ℝ) (hβ : 0 < β) (f : V → ℝ)
    (hf : f ∈ G.divF (diracPlusOne o β)) (v : V) (hv : v ∈ A) :
    (G.killedGreen A o v).toReal ≤ β⁻¹ * f v := by
  have hβi : 0 ≤ β⁻¹ := inv_nonneg.2 hβ.le
  have hsub : ∀ x ∈ A, 0 ≤ G.laplacian (fun y => (G.killedGreen A o y).toReal - β⁻¹ * f y) x := by
    intro x hx
    rw [laplacian_sub_mul G (fun y => (G.killedGreen A o y).toReal) f β⁻¹ x,
      FiniteVolume.green_laplacian G hs hsym hc hA hAu ho hx]
    have h1 : diracPlusOne o β x + G.laplacian f x ≤ 1 := hf.2 x
    have h0 : diracPlusOne o β x = 1 + if x = o then β else 0 := rfl
    by_cases hxo : x = o
    · rw [if_pos hxo] at h0 ⊢
      have h3 : G.laplacian f x ≤ -β := by linarith
      have h4 : β⁻¹ * G.laplacian f x ≤ β⁻¹ * (-β) := mul_le_mul_of_nonneg_left h3 hβi
      rw [mul_neg, inv_mul_cancel₀ hβ.ne'] at h4
      linarith
    · rw [if_neg hxo] at h0 ⊢
      have h3 : G.laplacian f x ≤ 0 := by linarith
      have h4 : β⁻¹ * G.laplacian f x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβi h3
      linarith
  obtain ⟨y, hy, hle⟩ := G.exists_mem_outerBoundary_le hs hsym hc A hA ⟨o, ho⟩ hAu _ hsub v hv
  have hy0 : G.killedGreen A o y = 0 := FiniteVolume.killedGreen_of_notMem_right G hy.1 o
  have hfy : 0 ≤ β⁻¹ * f y := mul_nonneg hβi (hf.1 y)
  have hle' : (G.killedGreen A o v).toReal - β⁻¹ * f v ≤ (G.killedGreen A o y).toReal - β⁻¹ * f y := hle
  rw [hy0, ENNReal.toReal_zero] at hle'
  linarith

/-- The expected number of visits to `o` before leaving the ball `B_m` of radius `m` about `o` (in the graph metric):
`∑_k P_o{X_k = o, k < τ_{B_m^c}}`. -/
noncomputable def visitsBefore (o : V) (m : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, driverLaw {ω | G.walkPath o ω k = o ∧ (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)}

/-- Solution lines 4936-4938: applying the comparison at `v = o` to the ball `B_m`, the expected number of visits to
`o` before leaving `B_m`, which is `deg(o) 𝒢_{B_m}(o, o)`, is at most `deg(o) β⁻¹ f(o)`. -/
theorem visitsBefore_le_of_mem_divF [DecidableEq V] [Nontrivial V] [Infinite V] (hs : G.IsSimple)
    (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (o : V) (β : ℝ) (hβ : 0 < β) (f : V → ℝ)
    (hf : f ∈ G.divF (diracPlusOne o β)) (m : ℕ) :
    visitsBefore G o m ≤ (G.deg o : ℝ≥0∞) * ENNReal.ofReal (β⁻¹ * f o) := by
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hdeg : ∀ x, 1 ≤ G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have hA : (G.ballOut o m).Finite := G.rwRep_ball_finite o m
  have hAu : G.ballOut o m ≠ Set.univ := by
    intro h
    have hA' := hA
    rw [h] at hA'
    exact Set.infinite_univ hA'
  have ho : o ∈ G.ballOut o m := G.rwRep_mem_ball_self o m
  have hT := FiniteVolume.tsum_killed_ne_top G hc hA hAu o o
  have hd0 : (G.deg o : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by have := hdeg o; omega)
  have hdT : (G.deg o : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hkG : G.killedGreen (G.ballOut o m) o o ≠ ⊤ := by
    unfold Digraph.killedGreen
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hd0) hT
  have hle : G.killedGreen (G.ballOut o m) o o ≤ ENNReal.ofReal (β⁻¹ * f o) :=
    (ENNReal.le_ofReal_iff_toReal_le hkG (mul_nonneg (inv_nonneg.2 hβ.le) (hf.1 o))).2
      (killedGreen_le_of_mem_divF G hs hsym hc hA hAu o ho β hβ f hf o ho)
  have hsum : visitsBefore G o m = (G.deg o : ℝ≥0∞) * G.killedGreen (G.ballOut o m) o o := by
    unfold visitsBefore Digraph.killedGreen
    rw [← mul_assoc, ENNReal.mul_inv_cancel hd0 hdT, one_mul]
  rw [hsum]
  exact mul_le_mul' le_rfl hle

/-- A path from `o` stays in the ball `B_m` up to time `m`, so for `k < m` a visit at time `k` is a visit before
leaving `B_m` (FILL for the limit of solution lines 4938-4940). -/
theorem pj_eq_killed (hdeg : ∀ x, 1 ≤ G.deg x) (o : V) (m k : ℕ) (hk : k < m) :
    pj G k o o = driverLaw {ω | G.walkPath o ω k = o ∧
      (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)} := by
  unfold pj
  congr 1
  ext ω
  refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
  have hge : ((k + 1 : ℕ) : ℕ∞) ≤ Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω) := by
    refine Digraph.hitT_ge_of_forall _ _ (k + 1) fun j hj => ?_
    by_contra hlt
    exact hj (G.rwRep_walkPath_mem_ball hdeg o ω (by omega))
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hge

/-- The balls about `o` increase with the radius. -/
theorem rwRepBall_mono (o : V) {m n : ℕ} (h : m ≤ n) : G.ballOut o m ⊆ G.ballOut o n :=
  fun _ ⟨k, hk, hy⟩ => ⟨k, hk.trans h, hy⟩

/-- Solution lines 4938-4940: the events `{X_k = o, k < τ_{B_m^c}}` increase with `m` (the balls increase, so the
exit times increase). -/
theorem killedEvent_mono [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    [Nontrivial V] (o : V) (k : ℕ) : Monotone fun m : ℕ => driverLaw {ω | G.walkPath o ω k = o ∧
      (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)} := by
  intro m n hmn
  refine measure_mono fun ω h => ⟨h.1, lt_of_lt_of_le h.2 ?_⟩
  exact FiniteVolume.hitTime_mono (Set.compl_subset_compl.2 (rwRepBall_mono G o hmn)) _

/-- Solution lines 4938-4940: `P_o{X_k = o, k < τ_{B_m^c}} ↑ P_o{X_k = o}` as `m → ∞` (equal once `m > k`). -/
theorem iSup_killedEvent (hdeg : ∀ x, 1 ≤ G.deg x) (o : V) (k : ℕ) :
    ⨆ m : ℕ, driverLaw {ω | G.walkPath o ω k = o ∧
      (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)} = pj G k o o := by
  apply le_antisymm
  · refine iSup_le fun m => ?_
    unfold pj
    exact measure_mono fun ω h => h.1
  · rw [pj_eq_killed G hdeg o (k + 1) k (Nat.lt_succ_self k)]
    exact le_iSup (fun m : ℕ => driverLaw {ω | G.walkPath o ω k = o ∧
      (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)}) (k + 1)

/-- Monotone convergence for series in `[0, ∞]` (the Lebesgue integral for the counting measure on `ℕ`): the sum of
the limits of increasing terms is the limit of the sums. -/
theorem tsum_iSup_of_monotone (a : ℕ → ℕ → ℝ≥0∞) (ha : Monotone a) :
    ∑' k, ⨆ m, a m k = ⨆ m, ∑' k, a m k := by
  have h := lintegral_iSup (μ := Measure.count) (f := a) (fun _ => Measurable.of_discrete) ha
  simpa only [lintegral_count] using h

/-- Solution lines 4938-4940: by monotone convergence, the expected number of visits to `o` before leaving the ball
`B_m` increases to the expected total number of visits to `o`. -/
theorem iSup_visitsBefore [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]
    [Nontrivial V] (hdeg : ∀ x, 1 ≤ G.deg x) (o : V) :
    ⨆ m : ℕ, visitsBefore G o m = ∑' k, pj G k o o := by
  have h := tsum_iSup_of_monotone (fun m k => driverLaw {ω | G.walkPath o ω k = o ∧
      (k : ℕ∞) < Digraph.hitTime (G.ballOut o m)ᶜ (G.walkPath o ω)})
    (by intro m n hmn k; exact killedEvent_mono G o k hmn)
  simp only [iSup_killedEvent G hdeg o] at h
  exact h.symm

/-- Exercise `x.greennest` (solution lines 4914-4941): if `1 + β δ_o` stabilizes on an infinite graph, the expected
number of visits to `o` before leaving the balls about `o` is at most `deg(o) β⁻¹ u_∞(o)`; its limit, the expected
total number of visits to `o`, is therefore finite, so the walk is transient. -/
theorem not_isRecurrentAt_of_divStabilizes_killedGreen [DecidableEq V] [Nontrivial V] [Infinite V]
    (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) (o : V) (β : ℝ) (hβ : 0 < β)
    (hσ : G.DivStabilizes (diracPlusOne o β)) : ¬ G.IsRecurrentAt o := by
  intro hr
  haveI := G.countable_of_isStronglyConnected hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  obtain ⟨v, hv, -⟩ := id hσ
  have hdeg : ∀ x, 1 ≤ G.deg x := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨-, hmem, -⟩ := G.divOdometerLim_isLeast hs hdeg _ hσ v hv
  have htop := tsum_pj_eq_top_of_eq_one G o hr
  have hbound : ∑' n, pj G n o o
      ≤ (G.deg o : ℝ≥0∞) * ENNReal.ofReal (β⁻¹ * (G.divOdometerLim (diracPlusOne o β) v o).toReal) := by
    rw [← iSup_visitsBefore G hdeg o]
    exact iSup_le fun m => visitsBefore_le_of_mem_divF G hs hsym hc o β hβ _ hmem m
  rw [htop, top_le_iff] at hbound
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top hbound

end LaplacianGrowth.ExercisesTransience
