import LaplacianGrowth.Continuum.NewtonShell
import LaplacianGrowth.Continuum.MinimumPrinciple
import LaplacianGrowth.Continuum.HarmonicSmooth
import LaplacianGrowth.Potential.BallGreenContinuous
import LaplacianGrowth.Potential.ContGreenCalculus
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Earnshaw's theorem (Exercise `x.earnshaw` of the chapter on continuous potential theory)

Book: `chapter-continuous-potential-theory.tex`, Exercise `x.earnshaw` (line 2654); solution in
`chapter-solutions.tex`, lines 1108-1127 (book pin `65beea4`).

The function of the solution is `W(x) = a ∑_{j ∈ s} c_j 𝒢(x - p_j)` for a finite set `s` of indices, real numbers
`a`, `c_j` and points `p_j` (in the exercise: `a = q_i`, `s = {j ≠ i}`, `c = q`, `p = y`); its set of poles is
`P = {p_j : j ∈ s}`. Map to the solution:

* lines 1109-1114, "which is harmonic in a neighborhood of `y_i`": `isMVHarmonicOn_sum_contGreen` (`W` is harmonic on
  `ℝ^d ∖ P`), from the harmonicity of `𝒢` off its pole (`NewtonShell.isMVHarmonicOn_contGreen_sub`) and
  `isMVHarmonicAt_const_mul_sum` (FILL: a finite linear combination of harmonic functions is harmonic).
* lines 1114-1116, "if it had a local minimum at `y_i`, then by the strong minimum principle (`l.strongmin`) it would
  be constant in a ball about `y_i`", and lines 1116-1120, "since the kernels are real analytic away from their
  poles, `W` is real analytic on the connected open set `ℝ^d ∖ {y_j : j ≠ i}`, so by the identity theorem `W` would
  be constant on this set": `eqOn_const_of_isLocalMin`, with `analyticOnNhd_sum_contGreen` and
  `isPreconnected_compl_image` (FILL: the complement of a finite set is connected for `d ≥ 2`, from Mathlib).
* lines 1120-1126, "`W(x) = q_i q_k 𝒢(x - y_k) + O(1)` as `x → y_k`, which is unbounded since `q_i q_k ≠ 0`,
  contradicting constancy": `not_eqOn_const_sum_contGreen`.
* `not_isLocalMin_sum_contGreen` is the exercise.
-/

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace LaplacianGrowth.Continuum.ExercisesElementary

open LaplacianGrowth.ContGreenCalculus LaplacianGrowth.BallGreenContinuous LaplacianGrowth.Continuum.NewtonShell

/-- FILL (solution of `x.earnshaw`, line 1114, "which is harmonic"): a finite linear combination
`a ∑_{j ∈ s} c_j u_j` of functions harmonic at `x` (`d.harmonic`, line 37) is harmonic at `x`: in the intersection of
the neighbourhoods of the definition, each `u_j` is integrable and has the mean value property, and the ball average
is linear. -/
theorem isMVHarmonicAt_const_mul_sum {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] {ι : Type*}
    (s : Finset ι) (a : ℝ) (c : ι → ℝ) (u : ι → E → ℝ) {x : E} (h : ∀ j ∈ s, IsMVHarmonicAt (u j) x) :
    IsMVHarmonicAt (fun z => a * ∑ j ∈ s, c j * u j z) x := by
  have h' : ∀ j ∈ s, ∃ U ∈ 𝓝 x, IntegrableOn (u j) U ∧
      ∀ y : E, ∀ r : ℝ, 0 < r → Metric.ball y r ⊆ U → u j y = ⨍ z in Metric.ball y r, u j z := h
  choose! U hU hint hmv using h'
  refine ⟨⋂ j ∈ s, U j, (Filter.biInter_finset_mem s).2 hU, ?_, fun y r hr hsub => ?_⟩
  · have hmono : ∀ j ∈ s, IntegrableOn (fun z => c j * u j z) (⋂ j ∈ s, U j) := fun j hj =>
      ((hint j hj).mono_set (Set.biInter_subset_of_mem hj)).const_mul (c j)
    exact (integrable_finsetSum s hmono).const_mul a
  · have hsubj : ∀ j ∈ s, Metric.ball y r ⊆ U j := fun j hj => hsub.trans (Set.biInter_subset_of_mem hj)
    have hintj : ∀ j ∈ s, IntegrableOn (fun z => c j * u j z) (Metric.ball y r) := fun j hj =>
      ((hint j hj).mono_set (hsubj j hj)).const_mul (c j)
    have hy : ∀ j ∈ s, c j * u j y = c j * ⨍ z in Metric.ball y r, u j z := fun j hj => by
      rw [← hmv j hj y r hr (hsubj j hj)]
    show a * ∑ j ∈ s, c j * u j y = ⨍ z in Metric.ball y r, a * ∑ j ∈ s, c j * u j z
    rw [Finset.sum_congr rfl hy]
    simp only [setAverage_eq, smul_eq_mul]
    rw [integral_const_mul, integral_finsetSum s hintj]
    simp only [integral_const_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

variable {d : ℕ}

/-- The profile of the Green kernel is real analytic (`C^ω`) on `(0, ∞)` (solution of `x.earnshaw`, lines 1116-1117,
"the kernels in `eq:greenkernel` are real analytic away from their poles"): it is a logarithm for `d = 2` and a power
otherwise. -/
theorem greenProfile_contDiffOn_omega (d : ℕ) : ContDiffOn ℝ ω (greenProfile d) (Ioi 0) := by
  by_cases h : d = 2
  · have : greenProfile d = fun s => -(1 / (4 * Real.pi)) * Real.log s := by
      funext s; simp [greenProfile, h]
    rw [this]
    exact contDiffOn_const.mul (Real.contDiffOn_log.mono fun s hs => ne_of_gt hs)
  · have : greenProfile d = fun s => greenConstAd d * s ^ ((2 - (d : ℝ)) / 2) := by
      funext s; simp [greenProfile, h]
    rw [this]
    exact contDiffOn_const.mul (contDiffOn_id.rpow_const_of_ne fun s hs => ne_of_gt hs)

/-- `x ↦ 𝒢(x - c)` is real analytic (`C^ω`) at every `x ≠ c` (solution of `x.earnshaw`, lines 1116-1117): it is the
profile at `|x - c|² > 0` (`contGreen_eq_profile`). -/
theorem contDiffAt_contGreen_sub (d : ℕ) (c : EucSpace d) {x : EucSpace d} (hx : x ≠ c) :
    ContDiffAt ℝ ω (fun w : EucSpace d => contGreen d (w - c)) x := by
  have hfun : (fun w : EucSpace d => contGreen d (w - c)) = fun w => greenProfile d (‖w - c‖ ^ 2) :=
    funext fun w => contGreen_eq_profile d (w - c)
  rw [hfun]
  have hpos : ‖x - c‖ ^ 2 ∈ Ioi (0 : ℝ) := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hx)) 2
  have h1 : ContDiffAt ℝ ω (greenProfile d) (‖x - c‖ ^ 2) :=
    (greenProfile_contDiffOn_omega d).contDiffAt (isOpen_Ioi.mem_nhds hpos)
  have h2 : ContDiffAt ℝ ω (fun w : EucSpace d => ‖w - c‖ ^ 2) x :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
  exact h1.comp x h2

section Sum

variable {ι : Type*} (s : Finset ι) (a : ℝ) (c : ι → ℝ) (p : ι → EucSpace d)

/-- `W(x) = a ∑_{j ∈ s} c_j 𝒢(x - p_j)` is harmonic on the complement of its poles (solution of `x.earnshaw`, lines
1109-1114). -/
theorem isMVHarmonicOn_sum_contGreen (hd : 2 ≤ d) :
    IsMVHarmonicOn (p '' ↑s)ᶜ (fun x : EucSpace d => a * ∑ j ∈ s, c j * contGreen d (x - p j)) := by
  intro x hx
  refine isMVHarmonicAt_const_mul_sum s a c (fun j w => contGreen d (w - p j)) fun j hj => ?_
  show IsMVHarmonicAt (fun w : EucSpace d => contGreen d (w - p j)) x
  have hxj : x ∈ ({p j}ᶜ : Set (EucSpace d)) := fun h => hx ⟨j, hj, (mem_singleton_iff.1 h).symm⟩
  have hfun : (fun w : EucSpace d => contGreen d (w - p j)) = fun w => contGreen d (p j - w) :=
    funext fun w => contGreen_congr_norm (norm_sub_rev _ _)
  rw [hfun]
  exact isMVHarmonicOn_contGreen_sub hd (p j) x hxj

/-- `W(x) = a ∑_{j ∈ s} c_j 𝒢(x - p_j)` is real analytic on the complement of its poles (solution of `x.earnshaw`,
lines 1116-1119). -/
theorem analyticOnNhd_sum_contGreen :
    AnalyticOnNhd ℝ (fun x : EucSpace d => a * ∑ j ∈ s, c j * contGreen d (x - p j)) (p '' ↑s)ᶜ := by
  intro x hx
  have h : ContDiffAt ℝ ω (fun w : EucSpace d => a * ∑ j ∈ s, c j * contGreen d (w - p j)) x :=
    contDiffAt_const.mul (ContDiffAt.sum fun j hj => contDiffAt_const.mul
      (contDiffAt_contGreen_sub d (p j) fun h => hx ⟨j, hj, h.symm⟩))
  exact h.analyticAt

/-- FILL (solution of `x.earnshaw`, line 1118, "the connected open set `ℝ^d ∖ {y_j : j ≠ i}`"): for `d ≥ 2` the
complement of a finite set of points of `ℝ^d` is connected (Mathlib: the complement of a countable set in a real
vector space of dimension `> 1` is path connected). -/
theorem isPreconnected_compl_image (hd : 2 ≤ d) : IsPreconnected ((p '' ↑s)ᶜ : Set (EucSpace d)) := by
  have hrank : 1 < Module.rank ℝ (EucSpace d) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast hd
  have hcount : (p '' ↑s).Countable := (s.finite_toSet.image p).countable
  exact (hcount.isPathConnected_compl_of_one_lt_rank hrank).isConnected.isPreconnected

end Sum

/-- Solution of `x.earnshaw`, lines 1114-1120: a function `W` that is harmonic and real analytic on a connected open
set `U` and has a local minimum at a point `x₀ ∈ U` is constant on `U`. "By the strong minimum principle
(`l.strongmin`) it would be constant in a ball about `y_i`": `strongMin` on a ball `𝔹(x₀, ε) ⊂ U` on which
`W ≥ W(x₀)`, where the harmonic function `W` is superharmonic and continuous. "By the identity theorem `W` would be
constant on this set": Mathlib's `AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq`. -/
theorem eqOn_const_of_isLocalMin (hd : 1 ≤ d) {U : Set (EucSpace d)} (hU : IsOpen U) (hconn : IsPreconnected U)
    {W : EucSpace d → ℝ} (hW : IsMVHarmonicOn U W) (han : AnalyticOnNhd ℝ W U) {x₀ : EucSpace d} (hx₀ : x₀ ∈ U)
    (hmin : IsLocalMin W x₀) : ∀ x ∈ U, W x = W x₀ := by
  have hev : ∀ᶠ x in 𝓝 x₀, x ∈ U ∧ W x₀ ≤ W x :=
    Filter.Eventually.and (hU.eventually_mem hx₀) (show ∀ᶠ x in 𝓝 x₀, W x₀ ≤ W x from hmin)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hBU : Metric.ball x₀ ε ⊆ U := fun z hz => (hball z hz).1
  have hWB : IsMVHarmonicOn (Metric.ball x₀ ε) W := fun z hz => hW z (hBU hz)
  have hcont : ContinuousOn W (Metric.ball x₀ ε) := ((hW.contDiffOn hd).continuousOn).mono hBU
  have hlsc : LowerSemicontinuousOn (fun z => (W z : EReal)) (Metric.ball x₀ ε) :=
    (continuous_coe_real_ereal.comp_continuousOn hcont).lowerSemicontinuousOn
  have hall := strongMin Metric.isOpen_ball (convex_ball x₀ ε).isPreconnected hWB.isSuperharmonicOn hlsc
    (x₀ := x₀) (Metric.mem_ball_self hε) fun z hz => EReal.coe_le_coe_iff.2 (hball z hz).2
  have hloc : W =ᶠ[𝓝 x₀] fun _ => W x₀ := by
    filter_upwards [Metric.ball_mem_nhds x₀ hε] with z hz
    exact EReal.coe_eq_coe_iff.1 (hall z hz)
  exact fun x hx => han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hconn hx₀ hloc hx

/-- Solution of `x.earnshaw`, lines 1120-1126: `W(x) = a ∑_{j ∈ s} c_j 𝒢(x - p_j)`, with distinct poles `p_j`, `a ≠ 0`
and `c_k ≠ 0` for some `k ∈ s`, is not constant on the complement of its poles. "`W(x) = q_i q_k 𝒢(x - y_k) + O(1)` as
`x → y_k`, which is unbounded": if `W = C` off the poles, then for `x ≠ p_k` near `p_k`,
`𝒢(x - p_k) = (C/a - ∑_{j ≠ k} c_j 𝒢(x - p_j))/c_k`, whose right side has a finite limit at `p_k` (the other terms are
continuous there), while `𝒢(x - p_k) → +∞` (`tendsto_contGreen_nhdsNE_zero`). -/
theorem not_eqOn_const_sum_contGreen (hd : 2 ≤ d) {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ℝ} (ha : a ≠ 0)
    (c : ι → ℝ) (p : ι → EucSpace d) (hinj : Set.InjOn p ↑s) {k : ι} (hk : k ∈ s) (hck : c k ≠ 0) (C : ℝ) :
    ¬ ∀ x ∈ ((p '' ↑s)ᶜ : Set (EucSpace d)), a * ∑ j ∈ s, c j * contGreen d (x - p j) = C := by
  intro hC
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  -- the other terms are continuous at `p k`
  have hcj : ∀ j ∈ s.erase k, Tendsto (fun x : EucSpace d => c j * contGreen d (x - p j)) (𝓝 (p k))
      (𝓝 (c j * contGreen d (p k - p j))) := by
    intro j hj
    have hj' := Finset.mem_erase.1 hj
    have hne : p k - p j ∈ ({0}ᶜ : Set (EucSpace d)) := by
      intro h0
      exact hj'.1 (hinj (Finset.mem_coe.2 hj'.2) (Finset.mem_coe.2 hk) (sub_eq_zero.1 h0).symm)
    have hcg : ContinuousAt (contGreen d) (p k - p j) :=
      continuousOn_contGreen.continuousAt (isOpen_compl_singleton.mem_nhds hne)
    have hsubc : Tendsto (fun x : EucSpace d => x - p j) (𝓝 (p k)) (𝓝 (p k - p j)) :=
      (continuous_id.sub continuous_const).tendsto (p k)
    exact (hcg.tendsto.comp hsubc).const_mul (c j)
  have hlimR : Tendsto (fun x : EucSpace d => ∑ j ∈ s.erase k, c j * contGreen d (x - p j)) (𝓝 (p k))
      (𝓝 (∑ j ∈ s.erase k, c j * contGreen d (p k - p j))) := tendsto_finsetSum _ hcj
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (C / a - ∑ j ∈ s.erase k, c j * contGreen d (p k - p j)) / c k := ⟨_, rfl⟩
  have hlim : Tendsto (fun x : EucSpace d => (C / a - ∑ j ∈ s.erase k, c j * contGreen d (x - p j)) / c k)
      (𝓝 (p k)) (𝓝 L) := by
    rw [hL]
    exact (tendsto_const_nhds.sub hlimR).div_const (c k)
  have hlt : ∀ᶠ x in 𝓝 (p k), (C / a - ∑ j ∈ s.erase k, c j * contGreen d (x - p j)) / c k < L + 1 :=
    hlim.eventually (gt_mem_nhds (lt_add_one L))
  -- the term of `k` tends to `+∞`
  have hsub : Tendsto (fun x : EucSpace d => x - p k) (𝓝[≠] (p k)) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : EucSpace d => x - p k) (𝓝 (p k)) (𝓝 (p k - p k)) :=
        (continuous_id.sub continuous_const).tendsto (p k)
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx using sub_ne_zero.2 hx
  have hbig : ∀ᶠ x in 𝓝[≠] (p k), L + 1 ≤ contGreen d (x - p k) :=
    tendsto_atTop.1 ((tendsto_contGreen_nhdsNE_zero hd).comp hsub) _
  -- near `p k` there is no other pole
  have hpk : p k ∈ ((p '' ↑(s.erase k))ᶜ : Set (EucSpace d)) := by
    rintro ⟨j, hj, hjk⟩
    have hj' := Finset.mem_erase.1 (Finset.mem_coe.1 hj)
    exact hj'.1 (hinj (Finset.mem_coe.2 hj'.2) (Finset.mem_coe.2 hk) hjk)
  have hQ : ∀ᶠ x in 𝓝 (p k), x ∈ ((p '' ↑(s.erase k))ᶜ : Set (EucSpace d)) :=
    ((s.erase k).finite_toSet.image p).isClosed.isOpen_compl.eventually_mem hpk
  have hev : ∀ᶠ x in 𝓝[≠] (p k), False := by
    filter_upwards [hbig, nhdsWithin_le_nhds hlt, nhdsWithin_le_nhds hQ, self_mem_nhdsWithin] with x h1 h2 h3 h4
    have hxP : x ∈ ((p '' ↑s)ᶜ : Set (EucSpace d)) := by
      rintro ⟨j, hj, hjx⟩
      by_cases hjk : j = k
      · exact h4 (by rw [← hjx, hjk]; exact mem_singleton _)
      · exact h3 ⟨j, Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hjk, Finset.mem_coe.1 hj⟩), hjx⟩
    have heq := hC x hxP
    rw [← Finset.add_sum_erase s (fun j => c j * contGreen d (x - p j)) hk] at heq
    have hG : contGreen d (x - p k) = (C / a - ∑ j ∈ s.erase k, c j * contGreen d (x - p j)) / c k := by
      rw [eq_div_iff hck, eq_sub_iff_add_eq, eq_div_iff ha]
      linear_combination heq
    rw [hG] at h1
    exact absurd h2 (not_lt.2 h1)
  obtain ⟨_, hfalse⟩ := hev.exists
  exact hfalse

/-- `x.earnshaw` (solution lines 1108-1127), Earnshaw's theorem: for `d ≥ 2`, charges `q_1, …, q_n` at distinct points
`y_1, …, y_n` of `ℝ^d`, an index `i` with `q_i ≠ 0` and an index `k ≠ i` with `q_k ≠ 0`, the function
`W(x) = q_i ∑_{j ≠ i} q_j 𝒢(x - y_j)` has no local minimum at `y_i`. If it had one, `W` would be constant on
`ℝ^d ∖ {y_j : j ≠ i}` (`eqOn_const_of_isLocalMin`), which it is not (`not_eqOn_const_sum_contGreen`). -/
theorem not_isLocalMin_sum_contGreen (hd : 2 ≤ d) {n : ℕ} (q : Fin n → ℝ) (y : Fin n → EucSpace d)
    (hy : Function.Injective y) (i : Fin n) (hqi : q i ≠ 0) {k : Fin n} (hki : k ≠ i) (hqk : q k ≠ 0) :
    ¬ IsLocalMin (fun x => q i * ∑ j ∈ Finset.univ.erase i, q j * contGreen d (x - y j)) (y i) := by
  intro hmin
  have hyi : y i ∈ ((y '' ↑(Finset.univ.erase i))ᶜ : Set (EucSpace d)) := by
    rintro ⟨j, hj, hji⟩
    exact (Finset.mem_erase.1 (Finset.mem_coe.1 hj)).1 (hy hji)
  have hopen : IsOpen ((y '' ↑(Finset.univ.erase i))ᶜ : Set (EucSpace d)) :=
    ((Finset.univ.erase i).finite_toSet.image y).isClosed.isOpen_compl
  have hconst := eqOn_const_of_isLocalMin (by omega) hopen (isPreconnected_compl_image (Finset.univ.erase i) y hd)
    (isMVHarmonicOn_sum_contGreen (Finset.univ.erase i) (q i) q y hd)
    (analyticOnNhd_sum_contGreen (Finset.univ.erase i) (q i) q y) hyi hmin
  exact not_eqOn_const_sum_contGreen hd (Finset.univ.erase i) hqi q y hy.injOn
    (Finset.mem_erase.2 ⟨hki, Finset.mem_univ k⟩) hqk _ hconst

end LaplacianGrowth.Continuum.ExercisesElementary
