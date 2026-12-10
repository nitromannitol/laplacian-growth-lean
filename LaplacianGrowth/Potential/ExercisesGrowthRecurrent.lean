import LaplacianGrowth.Walk.HitTime
import LaplacianGrowth.Potential.ExercisesGrowthMartingale
import LaplacianGrowth.Walk.Green
import LaplacianGrowth.Graph.Laplacian
import LaplacianGrowth.Graph.Eulerian
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# `x.vanishing-sum-recurrent` (a): bounded functions harmonic off one vertex of a recurrent graph

`chapter-discrete-potential-theory.tex` (65beea4), line 3265; solution `chapter-solutions.tex`, lines 2623-2680. This file has part (a), lines 2624-2632,
and the optional stopping at the hitting time of a set that part (b) uses (lines 2635-2637).

Solution-line map for part (a).
* line 2624 (`u ∈ V`, `τ_v = inf {n ≥ 0 : X_n = v}`): `Digraph.hitTime {v}` of the walk from `u`.
* lines 2624-2626 (since `h` is harmonic away from `v`, the stopped process `h(X_{n ∧ τ_v})` is a bounded martingale): `stopAt`,
  `martingale_stopped` (the martingale for the filtration of the instructions) and `walkExp_stopAt` (its expectation), in
  `ExercisesGrowthMartingale.lean`.
* lines 2625-2626 (`τ_v < ∞` almost surely by recurrence): `hit_ae`, `hitTime_ne_top_ae` (FILL: the solution does not say how recurrence at one vertex
  gives hitting from another vertex).
* lines 2627-2631 (by bounded convergence, `h(u) = E_u[h(X_{τ_v})] = h(v)`): `walkExp_hit`, `const_of_harmonic_off_vertex`.
* line 2632 (since `u` was arbitrary, `h` is constant): `const_of_harmonic_off_vertex`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth

variable {V : Type*} (G : Digraph V)

/-! ### The walk hits every vertex almost surely (FILL for solution lines 2626-2627 and 2633) -/

theorem measurableSet_seqCons_eq (x y v : V) (j : ℕ) : MeasurableSet {ω : ℕ → ℝ | seqCons x (G.walkPath y ω) j = v} := by
  cases j with
  | zero =>
    show MeasurableSet {_ω : ℕ → ℝ | x = v}
    exact MeasurableSet.const _
  | succ k =>
    obtain ⟨-, -, hm⟩ := G.walkPath_finite_measurable_fibers y k
    exact hm v

/-- The event that the walk from `y` visits `v` is measurable. -/
theorem measurableSet_exists_walkPath_eq (y v : V) : MeasurableSet {ω : ℕ → ℝ | ∃ j, G.walkPath y ω j = v} := by
  have hset : {ω : ℕ → ℝ | ∃ j, G.walkPath y ω j = v} = ⋃ j, {ω : ℕ → ℝ | G.walkPath y ω j = v} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  rw [hset]
  exact MeasurableSet.iUnion fun j => Digraph.schr_meas_walk G y v j

/-- FILL (solution lines 2626-2627, "by recurrence"), one step: if the walk from `x` visits `v` almost surely, and the walk from `v` returns to `v` almost
surely, then the walk from every neighbour of `x` visits `v` almost surely. The first step of the walk from `x` writes the probability of visiting `v` at a
positive time, which is one, as the average over the neighbours of their probabilities of visiting `v`, each at most one. -/
theorem hit_step {v : V} (hrec : G.IsRecurrentAt v) (x : V) (hx : driverLaw {ω | ∃ j, G.walkPath x ω j = v} = 1) (i : Fin (G.deg x)) :
    driverLaw {ω | ∃ j, G.walkPath (G.head x i) ω j = v} = 1 := by
  have hdeg : 0 < G.deg x := Fin.pos i
  have hdegR : (G.deg x : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
  -- the walk from `x` visits `v` at a positive time, almost surely
  have hpos : driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath x ω k = v} = 1 := by
    by_cases hxv : x = v
    · rw [hxv]
      exact hrec
    · refine le_antisymm prob_le_one ?_
      rw [← hx]
      refine measure_mono fun ω hω => ?_
      obtain ⟨j, hj⟩ := hω
      refine ⟨j, ?_, hj⟩
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0] at hj
        exact absurd hj hxv
      · exact h0
  -- the first step
  have hP : ∀ y, MeasurableSet {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ seqCons x (G.walkPath y ω) k = v} := fun y => by
    have hset : {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ seqCons x (G.walkPath y ω) k = v} =
        ⋃ k, ⋃ (_ : 1 ≤ k), {ω : ℕ → ℝ | seqCons x (G.walkPath y ω) k = v} := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
    rw [hset]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_seqCons_eq G x y v k
  have hcons : ∀ y, {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ seqCons x (G.walkPath y ω) k = v} = {ω | ∃ j, G.walkPath y ω j = v} := fun y => by
    ext ω
    constructor
    · rintro ⟨k, hk, hkv⟩
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨j, hkv⟩
    · rintro ⟨j, hj⟩
      exact ⟨j + 1, by omega, hj⟩
  have hsplit := G.driverLaw_walkPath_firstStep x hdeg (fun p => ∃ k, 1 ≤ k ∧ p k = v) hP
  simp only [hcons] at hsplit
  rw [hpos] at hsplit
  -- as an identity of real numbers
  have hle : ∀ y, (driverLaw {ω | ∃ j, G.walkPath y ω j = v}).toReal ≤ 1 := fun y => by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := driverLaw) (s := {ω | ∃ j, G.walkPath y ω j = v}))
    simpa using h
  have hreal : (1 : ℝ) = ∑ l : Fin (G.deg x), (G.deg x : ℝ)⁻¹ * (driverLaw {ω | ∃ j, G.walkPath (G.head x l) ω j = v}).toReal := by
    have h := congrArg ENNReal.toReal hsplit
    rw [ENNReal.toReal_one, ENNReal.toReal_sum (fun l _ =>
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')) (measure_ne_top _ _))] at h
    refine h.trans (Finset.sum_congr rfl fun l _ => ?_)
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hsum0 : ∑ l : Fin (G.deg x), (G.deg x : ℝ)⁻¹ * (1 - (driverLaw {ω | ∃ j, G.walkPath (G.head x l) ω j = v}).toReal) = 0 := by
    simp only [mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← hreal, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hdegR,
      sub_self]
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (G.deg x))) (sub_nonneg.2 (hle (G.head x l)))).1 hsum0 i (Finset.mem_univ i)
  have h1 : (driverLaw {ω | ∃ j, G.walkPath (G.head x i) ω j = v}).toReal = 1 := by
    rcases mul_eq_zero.1 hzero with h | h
    · exact absurd h (inv_ne_zero hdegR)
    · linarith
  exact (ENNReal.toReal_eq_one_iff _).1 h1

/-- FILL (solution lines 2626-2627, "`τ_v < ∞` almost surely by recurrence"): if simple random walk from `v` is recurrent and `u` can be reached from `v`,
then the walk from `u` visits `v` almost surely. Along a path from `v` to `u`, by `hit_step`. -/
theorem hit_ae {v : V} (hrec : G.IsRecurrentAt v) {u : V} (hr : G.Reaches v u) :
    driverLaw {ω | ∃ j, G.walkPath u ω j = v} = 1 := by
  have hr' : Relation.ReflTransGen G.Adj v u := hr
  clear hr
  induction hr' with
  | refl =>
    have hall : {ω : ℕ → ℝ | ∃ j, G.walkPath v ω j = v} = Set.univ := Set.eq_univ_of_forall fun ω => ⟨0, rfl⟩
    rw [hall, measure_univ]
  | tail _ hadj ih =>
    obtain ⟨i, rfl⟩ := hadj
    exact hit_step G hrec _ ih i

/-- Solution lines 2626-2627 and 2634: `τ_K < ∞` almost surely, for the walk from any `u`, when `K` contains a vertex `v` at which the walk is recurrent and
from which `u` can be reached. -/
theorem hitTime_ne_top_ae {v : V} (hrec : G.IsRecurrentAt v) {u : V} (hr : G.Reaches v u) (K : Set V) (hv : v ∈ K) :
    ∀ᵐ ω ∂driverLaw, Digraph.hitTime K (G.walkPath u ω) ≠ ⊤ := by
  have h1 := hit_ae G hrec hr
  have hcompl : driverLaw {ω : ℕ → ℝ | ∃ j, G.walkPath u ω j = v}ᶜ = 0 := by
    rw [measure_compl (measurableSet_exists_walkPath_eq G u v) (measure_ne_top _ _), h1, measure_univ, tsub_self]
  have hae : ∀ᵐ ω ∂driverLaw, ∃ j, G.walkPath u ω j = v := by
    rw [ae_iff]
    exact hcompl
  filter_upwards [hae] with ω hω
  obtain ⟨j, hj⟩ := hω
  intro htop
  have hle : Digraph.hitTime K (G.walkPath u ω) ≤ (j : ℕ∞) := Digraph.hitT_le_of_mem K _ j (by rw [hj]; exact hv)
  rw [htop] at hle
  exact ENat.coe_ne_top j (top_le_iff.1 hle)

/-! ### Optional stopping (solution lines 2624-2631 and 2635-2636) -/

/-- Solution lines 2626-2629 and 2635-2636 (optional stopping at `τ_K`, by bounded convergence): for `h` bounded and harmonic off `K`, if `τ_K < ∞` almost
surely for the walk from `u`, then `E_u[h(X_{τ_K})] = h(u)`. The stopped values `h(X_{n ∧ τ_K})` are bounded, have expectation `h(u)` (`walkExp_stopAt`) and
are eventually equal to `h(X_{τ_K})`: bounded convergence. -/
theorem walkExp_hit (K : Set V) (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (hh : ∀ x, x ∉ K → G.laplacian h x = 0) (u : V)
    (hfin : ∀ᵐ ω ∂driverLaw, Digraph.hitTime K (G.walkPath u ω) ≠ ⊤) :
    ∫ ω, h (G.walkPath u ω (Digraph.hitTime K (G.walkPath u ω)).toNat) ∂driverLaw = h u := by
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hhm : Measurable h := fun s _ => hV _
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (fun ω : ℕ → ℝ => h (stopAt K n (G.walkPath u ω))) driverLaw := fun n =>
    (hhm.comp ((measurable_stopAt hV K n).comp (G.measurable_walkPath u))).aestronglyMeasurable
  have hbound : ∀ n : ℕ, ∀ᵐ ω ∂driverLaw, ‖h (stopAt K n (G.walkPath u ω))‖ ≤ C := fun n =>
    ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _
  have hlim : ∀ᵐ ω ∂driverLaw, Tendsto (fun n : ℕ => h (stopAt K n (G.walkPath u ω))) atTop
      (𝓝 (h (G.walkPath u ω (Digraph.hitTime K (G.walkPath u ω)).toNat))) := by
    filter_upwards [hfin] with ω hω
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 hω
    refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
    rw [stopAt_of_le K n (G.walkPath u ω) (by rw [← hk]; exact_mod_cast hn)]
  have hT := tendsto_integral_of_dominated_convergence (fun _ => C) hmeas (integrable_const C) hbound hlim
  have hconst : ∀ n : ℕ, ∫ ω, h (stopAt K n (G.walkPath u ω)) ∂driverLaw = h u := fun n => walkExp_stopAt G K h hC hh n u
  exact tendsto_nhds_unique (hT.congr hconst) tendsto_const_nhds

/-! ### Part (a) -/

/-- `x.vanishing-sum-recurrent` (a) (solution lines 2624-2632): on a connected recurrent graph, a bounded function `h` harmonic off the vertex `v` has
`h(u) = E_u[h(X_{τ_v})] = h(v)` for every `u`: `τ_v < ∞` almost surely by recurrence (`hitTime_ne_top_ae`), optional stopping for the bounded martingale
`h(X_{n ∧ τ_v})` (`walkExp_hit`), and `X_{τ_v} = v`. -/
theorem const_of_harmonic_off_vertex (hconn : G.IsStronglyConnected) (hrec : ∀ o : V, G.IsRecurrentAt o) (v : V) (h : V → ℝ)
    (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C) (hh : ∀ x, x ≠ v → G.laplacian h x = 0) (u : V) : h u = h v := by
  obtain ⟨C, hC⟩ := hb
  have hfin := hitTime_ne_top_ae G (hrec v) (hconn v u) ({v} : Set V) rfl
  have h1 := walkExp_hit G ({v} : Set V) h hC (fun x hx => hh x hx) u hfin
  have h2 : ∫ ω, h (G.walkPath u ω (Digraph.hitTime ({v} : Set V) (G.walkPath u ω)).toNat) ∂driverLaw = ∫ _ω : ℕ → ℝ, h v ∂driverLaw := by
    refine integral_congr_ae ?_
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain ({v} : Set V) _ hω
    rw [hjeq, ENat.toNat_coe]
    exact congrArg h hj
  rw [h2] at h1
  rw [← h1]
  simp

end LaplacianGrowth.ExercisesGrowth
