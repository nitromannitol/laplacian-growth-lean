import LaplacianGrowth.Potential.ExercisesGrowthRecurrent
import LaplacianGrowth.Potential.ExercisesGrowthExcursion

/-!
# `x.vanishing-sum-recurrent` (b): the Laplacian of a bounded function harmonic off a finite set sums to zero

`chapter-discrete-potential-theory.tex` (65beea4), line 3265; solution `chapter-solutions.tex`, lines 2634-2679.

Solution-line map.
* line 2634 (by recurrence, `τ_K^+ < ∞` almost surely): `driverLaw_retPos_mem` (from `hitTime_ne_top_ae` at the neighbours and the first step).
* lines 2634-2637 (if the first step from `w ∈ K` lands at `u`, then `E_u[h(X_{τ_K})] = h(u)`, by optional stopping at `τ_K` if `u ∉ K`, and since
  `τ_K = 0` if `u ∈ K`): the two cases inside `walkExp_retPos`; the first is `walkExp_hit` of `ExercisesGrowthRecurrent.lean` (the
  martingale `martingale_stopped` of `ExercisesGrowthMartingale.lean` and bounded convergence).
* lines 2637-2643 (averaging over the first step): `walkExp_retPos`.
* lines 2644-2650 (`eq:solution-return-laplacian`): `laplacian_eq_return`.
* line 2652 (`p(w,x) = P_w{X_{τ_K^+} = x}`): `retProb`; `walkExp_eq_sum_retProb` (`E_w[h(X_{τ_K^+})] = ∑_{x ∈ K} p(w,x) h(x)`), `sum_retProb`
  (`∑_{x ∈ K} p(w,x) = 1`).
* lines 2652-2663 (excursions, their probabilities, reversal, summing over excursions, `eq:solution-return-reversal`): `retPos_eq_iff`,
  `retProb_eq_tsum`, `deg_mul_retProb`, with `ExercisesGrowthExcursion.lean`.
* lines 2663-2678 (the final computation): `sum_laplacian_eq_zero`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesGrowth

open LaplacianGrowth

variable {V : Type*}

/-! ### The position at the return time -/

/-- The position `X_{τ_K}` of a path at its hitting time of `K`. -/
noncomputable def hitPos (K : Set V) (q : ℕ → V) : V := q (Digraph.hitTime K q).toNat

/-- The position `X_{τ_K^+}` of a path at its first return time to `K`, `τ_K^+ = inf {n ≥ 1 : X_n ∈ K}`: the position at the hitting time of `K` of
the path after its first step. -/
noncomputable def retPos (K : Set V) (p : ℕ → V) : V := hitPos K fun k => p (k + 1)

theorem retPos_seqCons (K : Set V) (w : V) (q : ℕ → V) : retPos K (seqCons w q) = hitPos K q := rfl

theorem measurable_hitPos [MeasurableSpace V] (hV : ∀ s : Set V, MeasurableSet s) (K : Set V) : Measurable (hitPos K : (ℕ → V) → V) := by
  intro A _
  have hT : Measurable fun p : ℕ → V => (Digraph.hitTime K p).toNat :=
    (measurable_of_countable fun t : ℕ∞ => t.toNat).comp (Digraph.measurable_hitTime_of_measurableSet K (hV K))
  have hset : hitPos K ⁻¹' A = ⋃ j : ℕ, ({p : ℕ → V | (Digraph.hitTime K p).toNat = j} ∩ {p | p j ∈ A}) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_setOf_eq, hitPos]
    constructor
    · intro h
      exact ⟨_, rfl, h⟩
    · rintro ⟨j, hj, h⟩
      rw [hj]
      exact h
  rw [hset]
  exact MeasurableSet.iUnion fun j => (hT (measurableSet_singleton j)).inter (measurable_pi_apply j (hV A))

theorem measurable_retPos [MeasurableSpace V] (hV : ∀ s : Set V, MeasurableSet s) (K : Set V) : Measurable (retPos K : (ℕ → V) → V) :=
  (measurable_hitPos hV K).comp (measurable_pi_lambda _ fun k => measurable_pi_apply (k + 1))

/-- For `x ∈ K`, the path is at `x` at its hitting time of `K` exactly when it enters `K` for the first time at `x`. -/
theorem hitPos_eq_iff (K : Finset V) (x : V) (hx : x ∈ K) (q : ℕ → V) :
    hitPos (↑K : Set V) q = x ↔ ∃ m, q m = x ∧ ∀ j < m, q j ∉ K := by
  constructor
  · intro h
    have h' : q (Digraph.hitTime (↑K : Set V) q).toNat = x := h
    by_cases htop : Digraph.hitTime (↑K : Set V) q = ⊤
    · rw [htop, ENat.toNat_top] at h'
      have hle : Digraph.hitTime (↑K : Set V) q ≤ ((0 : ℕ) : ℕ∞) :=
        Digraph.hitT_le_of_mem (↑K : Set V) q 0 (by rw [h']; exact hx)
      rw [htop] at hle
      exact absurd (top_le_iff.1 hle) (ENat.coe_ne_top 0)
    · obtain ⟨j, -, hjeq⟩ := Digraph.hitT_attain (↑K : Set V) q htop
      rw [hjeq, ENat.toNat_coe] at h'
      exact ⟨j, h', ((Digraph.hitT_eq_nat_iff (↑K : Set V) q j).1 hjeq).2⟩
  · rintro ⟨m, hm, hlt⟩
    have hmem : q m ∈ (↑K : Set V) := by
      rw [hm]
      exact hx
    have hT : Digraph.hitTime (↑K : Set V) q = (m : ℕ∞) := (Digraph.hitT_eq_nat_iff (↑K : Set V) q m).2 ⟨hmem, hlt⟩
    show q (Digraph.hitTime (↑K : Set V) q).toNat = x
    rw [hT, ENat.toNat_coe]
    exact hm

/-- Solution lines 2652-2653: for `x ∈ K`, `X_{τ_K^+} = x` exactly when the path makes an excursion from `K` that ends at `x`. -/
theorem retPos_eq_iff (K : Finset V) (x : V) (hx : x ∈ K) (p : ℕ → V) : retPos (↑K : Set V) p = x ↔ ∃ m, IsExc K m x p := by
  refine (hitPos_eq_iff K x hx _).trans ⟨?_, ?_⟩
  · rintro ⟨m, hm, hlt⟩
    refine ⟨m, hm, fun j hj1 hjm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact hlt k (by omega)
  · rintro ⟨m, hm, hlt⟩
    exact ⟨m, hm, fun j hj => hlt (j + 1) (by omega) (by omega)⟩

/-! ### The first step from `w` (solution lines 2634-2650) -/

/-- Solution lines 2634-2643: for `h` bounded and harmonic off `K`, averaging over the first step, `E_w[h(X_{τ_K^+})] = (1/deg w) ∑_{u ∼ w} h(u)`:
if the first step lands at `u`, then `E_u[h(X_{τ_K})] = h(u)`, by optional stopping at `τ_K` (`walkExp_hit`, through the martingale
`martingale_stopped`) if `u ∉ K`, and since `τ_K = 0` if `u ∈ K`. -/
theorem walkExp_retPos (G : Digraph V) (K : Set V) (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (hh : ∀ x, x ∉ K → G.laplacian h x = 0) (w : V)
    (hdeg : 0 < G.deg w) (hfin : ∀ i : Fin (G.deg w), ∀ᵐ ω ∂driverLaw, Digraph.hitTime K (G.walkPath (G.head w i) ω) ≠ ⊤) :
    G.walkExp w (fun p => h (retPos K p)) = (G.deg w : ℝ)⁻¹ * ∑ i : Fin (G.deg w), h (G.head w i) := by
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hhm : Measurable h := fun s _ => hV _
  rw [G.walkExp_firstStep w hdeg (fun p => h (retPos K p)) (hhm.comp (measurable_retPos hV K)) C (fun p => hC _)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [retPos_seqCons]
  by_cases hu : G.head w i ∈ K
  · -- `u ∈ K`: `τ_K = 0`
    haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
    have h0 : ∀ ω : ℕ → ℝ, h (hitPos K (G.walkPath (G.head w i) ω)) = h (G.head w i) := fun ω => by
      unfold hitPos
      rw [Digraph.hitTime_of_mem K (G.walkPath (G.head w i) ω) hu, ENat.toNat_zero]
      rfl
    show ∫ ω, h (hitPos K (G.walkPath (G.head w i) ω)) ∂driverLaw = h (G.head w i)
    simp only [h0]
    simp
  · -- `u ∉ K`: optional stopping at `τ_K`
    exact walkExp_hit G K h hC hh (G.head w i) (hfin i)

/-- Solution lines 2644-2650, `eq:solution-return-laplacian`: `Δh(w) = deg(w) (E_w[h(X_{τ_K^+})] - h(w))`. -/
theorem laplacian_eq_return (G : Digraph V) (K : Set V) (h : V → ℝ) {C : ℝ} (hC : ∀ x, |h x| ≤ C) (hh : ∀ x, x ∉ K → G.laplacian h x = 0) (w : V)
    (hdeg : 0 < G.deg w) (hfin : ∀ i : Fin (G.deg w), ∀ᵐ ω ∂driverLaw, Digraph.hitTime K (G.walkPath (G.head w i) ω) ≠ ⊤) :
    G.laplacian h w = (G.deg w : ℝ) * (G.walkExp w (fun p => h (retPos K p)) - h w) := by
  rw [walkExp_retPos G K h hC hh w hdeg hfin]
  have hdegR : (G.deg w : ℝ) ≠ 0 := by exact_mod_cast hdeg.ne'
  unfold Digraph.laplacian
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hdegR, one_mul]

/-! ### The law of the return position (solution line 2652) -/

/-- Solution line 2652: `p(w,x) = P_w{X_{τ_K^+} = x}`. -/
noncomputable def retProb (G : Digraph V) (K : Set V) (w x : V) : ℝ≥0∞ := driverLaw {ω | retPos K (G.walkPath w ω) = x}

theorem measurableSet_retPos_eq (G : Digraph V) (K : Set V) (w x : V) : MeasurableSet {ω : ℕ → ℝ | retPos K (G.walkPath w ω) = x} := by
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  exact ((measurable_retPos hV K).comp (G.measurable_walkPath w)) (hV {x})

/-- Solution line 2634 (by recurrence, `τ_K^+ < ∞` almost surely), in the form used: the walk from `w` is in `K` at its return time almost surely, when
the walks from the neighbours of `w` hit `K` almost surely. By the first step. -/
theorem driverLaw_retPos_mem (G : Digraph V) (K : Finset V) (w : V) (hdeg : 0 < G.deg w)
    (hfin : ∀ i : Fin (G.deg w), ∀ᵐ ω ∂driverLaw, Digraph.hitTime (↑K : Set V) (G.walkPath (G.head w i) ω) ≠ ⊤) :
    driverLaw {ω | retPos (↑K : Set V) (G.walkPath w ω) ∈ K} = 1 := by
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hP : ∀ y : V, MeasurableSet {ω : ℕ → ℝ | retPos (↑K : Set V) (seqCons w (G.walkPath y ω)) ∈ K} := fun y =>
    ((measurable_retPos hV (↑K : Set V)).comp ((Digraph.measurable_seqCons_path w).comp (G.measurable_walkPath y))) (hV (↑K : Set V))
  have hone : ∀ i : Fin (G.deg w), driverLaw {ω : ℕ → ℝ | retPos (↑K : Set V) (seqCons w (G.walkPath (G.head w i) ω)) ∈ K} = 1 := fun i => by
    have hae : ∀ᵐ ω ∂driverLaw, retPos (↑K : Set V) (seqCons w (G.walkPath (G.head w i) ω)) ∈ K := by
      filter_upwards [hfin i] with ω hω
      obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain (↑K : Set V) _ hω
      show G.walkPath (G.head w i) ω (Digraph.hitTime (↑K : Set V) (G.walkPath (G.head w i) ω)).toNat ∈ K
      rw [hjeq, ENat.toNat_coe]
      exact hj
    have hS : {ω : ℕ → ℝ | retPos (↑K : Set V) (seqCons w (G.walkPath (G.head w i) ω)) ∈ K} =ᵐ[driverLaw] Set.univ :=
      Filter.eventuallyEq_univ.2 hae
    rw [measure_congr hS, measure_univ]
  rw [G.driverLaw_walkPath_firstStep w hdeg (fun p => retPos (↑K : Set V) p ∈ K) hP]
  simp only [hone, mul_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (by exact_mod_cast hdeg.ne') (ENNReal.natCast_ne_top _)]

/-- Solution line 2665: `∑_{x ∈ K} p(w,x) = 1`. -/
theorem sum_retProb (G : Digraph V) (K : Finset V) (w : V) (hdeg : 0 < G.deg w)
    (hfin : ∀ i : Fin (G.deg w), ∀ᵐ ω ∂driverLaw, Digraph.hitTime (↑K : Set V) (G.walkPath (G.head w i) ω) ≠ ⊤) :
    ∑ x ∈ K, retProb G (↑K : Set V) w x = 1 := by
  have hU : (⋃ x ∈ K, {ω : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω) = x}) = {ω | retPos (↑K : Set V) (G.walkPath w ω) ∈ K} := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, exists_prop]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro h
      exact ⟨_, h, rfl⟩
  have hd : Set.PairwiseDisjoint (↑K : Set V) fun x => {ω : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω) = x} := by
    intro x _ y _ hxy
    refine Set.disjoint_left.2 fun ω (h1 : retPos (↑K : Set V) (G.walkPath w ω) = x) (h2 : retPos (↑K : Set V) (G.walkPath w ω) = y) => ?_
    exact hxy (h1.symm.trans h2)
  unfold retProb
  rw [← measure_biUnion_finset hd fun x _ => measurableSet_retPos_eq G (↑K : Set V) w x, hU]
  exact driverLaw_retPos_mem G K w hdeg hfin

/-- Solution lines 2652 and 2670: `E_w[h(X_{τ_K^+})] = ∑_{x ∈ K} p(w,x) h(x)`. -/
theorem walkExp_eq_sum_retProb (G : Digraph V) (K : Finset V) (h : V → ℝ) (w : V) (hdeg : 0 < G.deg w)
    (hfin : ∀ i : Fin (G.deg w), ∀ᵐ ω ∂driverLaw, Digraph.hitTime (↑K : Set V) (G.walkPath (G.head w i) ω) ≠ ⊤) :
    G.walkExp w (fun p => h (retPos (↑K : Set V) p)) = ∑ x ∈ K, (retProb G (↑K : Set V) w x).toReal * h x := by
  have hmeasx := measurableSet_retPos_eq G (↑K : Set V) w
  have hSm : MeasurableSet {ω : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω) ∈ K} := by
    letI : MeasurableSpace V := ⊤
    have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
    exact ((measurable_retPos hV (↑K : Set V)).comp (G.measurable_walkPath w)) (hV (↑K : Set V))
  have hae : ∀ᵐ ω ∂driverLaw, retPos (↑K : Set V) (G.walkPath w ω) ∈ K := by
    rw [ae_iff]
    have hc : {ω : ℕ → ℝ | ¬ retPos (↑K : Set V) (G.walkPath w ω) ∈ K} = {ω | retPos (↑K : Set V) (G.walkPath w ω) ∈ K}ᶜ := rfl
    rw [hc, measure_compl hSm (measure_ne_top _ _), driverLaw_retPos_mem G K w hdeg hfin, measure_univ, tsub_self]
  have hcongr : ∀ᵐ ω ∂driverLaw, h (retPos (↑K : Set V) (G.walkPath w ω)) =
      ∑ x ∈ K, Set.indicator {ω : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω) = x} (fun _ => h x) ω := by
    filter_upwards [hae] with ω hω
    rw [Finset.sum_eq_single (retPos (↑K : Set V) (G.walkPath w ω))]
    · symm
      exact Set.indicator_of_mem
        (show ω ∈ {ω' : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω') = retPos (↑K : Set V) (G.walkPath w ω)} from rfl)
        (fun _ : ℕ → ℝ => h (retPos (↑K : Set V) (G.walkPath w ω)))
    · intro x _ hx
      have hnot : ω ∉ {ω' : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω') = x} :=
        fun (hmem : retPos (↑K : Set V) (G.walkPath w ω) = x) => hx hmem.symm
      exact Set.indicator_of_notMem hnot (fun _ : ℕ → ℝ => h x)
    · intro hnot
      exact absurd hω hnot
  unfold Digraph.walkExp retProb
  rw [integral_congr_ae hcongr, integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hmeasx x), measureReal_def, smul_eq_mul]
  · intro x _
    exact (integrable_const _).indicator (hmeasx x)

/-! ### Reversal (solution lines 2652-2663) -/

/-- Solution lines 2652-2659: for `x ∈ K`, `p(w,x)` is the sum over the excursions from `w` to `x` of their probabilities (the excursions sorted by
their number `m` of interior vertices). -/
theorem retProb_eq_tsum [DecidableEq V] (G : Digraph V) (hsimp : G.IsSimple) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V) (w x : V) (hx : x ∈ K) :
    retProb G (↑K : Set V) w x = ∑' m : ℕ, ∑ l ∈ paths G m w, excW G K w x l := by
  letI : MeasurableSpace V := ⊤
  have hV : ∀ s : Set V, MeasurableSet s := fun s => MeasurableSpace.measurableSet_top
  have hset : {ω : ℕ → ℝ | retPos (↑K : Set V) (G.walkPath w ω) = x} = ⋃ m : ℕ, {ω : ℕ → ℝ | IsExc K m x (G.walkPath w ω)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact retPos_eq_iff K x hx _
  have hdisj : Pairwise (Function.onFun Disjoint fun m : ℕ => {ω : ℕ → ℝ | IsExc K m x (G.walkPath w ω)}) := by
    intro m n hmn
    exact Set.disjoint_left.2 fun ω hm hn => hmn (isExc_unique K x hx _ hm hn)
  have hmeas : ∀ m : ℕ, MeasurableSet {ω : ℕ → ℝ | IsExc K m x (G.walkPath w ω)} := fun m =>
    (G.measurable_walkPath w) (measurableSet_isExc hV K m x)
  unfold retProb
  rw [hset, measure_iUnion hdisj hmeas]
  exact tsum_congr fun m => driverLaw_isExc G hsimp hdeg K x m w

/-- Solution lines 2658-2663, `eq:solution-return-reversal`: `deg(w) p(w,x) = deg(x) p(x,w)` for `w, x ∈ K`, summing over excursions the identity
for an excursion and its reversal. -/
theorem deg_mul_retProb [DecidableEq V] (G : Digraph V) (hsimp : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 0 < G.deg v) (K : Finset V)
    (w x : V) (hw : w ∈ K) (hx : x ∈ K) :
    (G.deg w : ℝ≥0∞) * retProb G (↑K : Set V) w x = (G.deg x : ℝ≥0∞) * retProb G (↑K : Set V) x w := by
  rw [retProb_eq_tsum G hsimp hdeg K w x hx, retProb_eq_tsum G hsimp hdeg K x w hw, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun m => deg_mul_sum_excW G hsym hdeg K m w x

/-! ### Part (b) (solution lines 2664-2679) -/

/-- `x.vanishing-sum-recurrent` (b) (solution lines 2634-2679): on a connected recurrent graph, if `h` is bounded and harmonic off the finite set `K`,
then `∑_{w ∈ K} Δh(w) = 0`. By `eq:solution-return-laplacian` (`laplacian_eq_return`), `eq:solution-return-reversal` (`deg_mul_retProb`) and
`∑_{w ∈ K} p(x,w) = 1` (`sum_retProb`). On a graph with a vertex without neighbours (one vertex, by connectedness) every Laplacian is an empty sum. -/
theorem sum_laplacian_eq_zero [DecidableEq V] (G : Digraph V) (hsimp : G.IsSimple) (hsym : G.IsSymmetric) (hconn : G.IsStronglyConnected)
    (hrec : ∀ o : V, G.IsRecurrentAt o) (K : Finset V) (hK : K.Nonempty) (h : V → ℝ) (hb : ∃ C : ℝ, ∀ x, |h x| ≤ C)
    (hh : ∀ x, x ∉ K → G.laplacian h x = 0) : ∑ w ∈ K, G.laplacian h w = 0 := by
  obtain ⟨C, hC⟩ := hb
  by_cases hdeg : ∀ v, 0 < G.deg v
  · obtain ⟨v, hv⟩ := hK
    have hfin : ∀ u : V, ∀ᵐ ω ∂driverLaw, Digraph.hitTime (↑K : Set V) (G.walkPath u ω) ≠ ⊤ := fun u =>
      hitTime_ne_top_ae G (hrec v) (hconn v u) (↑K : Set V) hv
    have hh' : ∀ x, x ∉ (↑K : Set V) → G.laplacian h x = 0 := fun x hx => hh x hx
    have hlap : ∀ w ∈ K, G.laplacian h w =
        ∑ x ∈ K, (G.deg w : ℝ) * (retProb G (↑K : Set V) w x).toReal * h x - (G.deg w : ℝ) * h w := fun w _ => by
      rw [laplacian_eq_return G (↑K : Set V) h hC hh' w (hdeg w) (fun _ => hfin _),
        walkExp_eq_sum_retProb G K h w (hdeg w) (fun _ => hfin _), mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ => (mul_assoc _ _ _).symm
    have hrev : ∀ w ∈ K, ∀ x ∈ K, (G.deg w : ℝ) * (retProb G (↑K : Set V) w x).toReal =
        (G.deg x : ℝ) * (retProb G (↑K : Set V) x w).toReal := fun w hw x hx => by
      have hE := congrArg ENNReal.toReal (deg_mul_retProb G hsimp hsym hdeg K w x hw hx)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hE
      exact hE
    have hone : ∀ x ∈ K, ∑ w ∈ K, (retProb G (↑K : Set V) x w).toReal = 1 := fun x _ => by
      have hE := congrArg ENNReal.toReal (sum_retProb G K x (hdeg x) (fun _ => hfin _))
      have hne : ∀ w ∈ K, retProb G (↑K : Set V) x w ≠ ⊤ := fun w _ => measure_ne_top _ _
      rw [ENNReal.toReal_sum hne, ENNReal.toReal_one] at hE
      exact hE
    calc ∑ w ∈ K, G.laplacian h w
        = ∑ w ∈ K, (∑ x ∈ K, (G.deg w : ℝ) * (retProb G (↑K : Set V) w x).toReal * h x - (G.deg w : ℝ) * h w) :=
          Finset.sum_congr rfl hlap
      _ = ∑ w ∈ K, ∑ x ∈ K, (G.deg w : ℝ) * (retProb G (↑K : Set V) w x).toReal * h x - ∑ w ∈ K, (G.deg w : ℝ) * h w := by
          rw [Finset.sum_sub_distrib]
      _ = ∑ x ∈ K, ∑ w ∈ K, (G.deg x : ℝ) * (retProb G (↑K : Set V) x w).toReal * h x - ∑ x ∈ K, (G.deg x : ℝ) * h x := by
          rw [Finset.sum_comm]
          congr 1
          exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun w hw => by rw [hrev w hw x hx]
      _ = 0 := by
          rw [sub_eq_zero]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, hone x hx, mul_one]
  · have hex : ∃ v0, G.deg v0 = 0 := by
      by_contra hne
      exact hdeg fun v => Nat.pos_of_ne_zero fun h0 => hne ⟨v, h0⟩
    obtain ⟨v0, hv0⟩ := hex
    have hall : ∀ u, G.deg u = 0 := fun u => by
      have hr : Relation.ReflTransGen G.Adj v0 u := hconn v0 u
      rcases Relation.ReflTransGen.cases_head hr with h1 | ⟨c, hc, -⟩
      · rw [← h1]
        exact hv0
      · obtain ⟨i, -⟩ := hc
        exact absurd (Fin.pos i) (by omega)
    refine Finset.sum_eq_zero fun w _ => ?_
    unfold Digraph.laplacian
    refine Finset.sum_eq_zero fun i _ => ?_
    have hw := hall w
    exact absurd (Fin.pos i) (by omega)

end LaplacianGrowth.ExercisesGrowth
