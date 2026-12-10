import LaplacianGrowth.Divisible.PoissonClocksOrder
import LaplacianGrowth.Divisible.Procedure

/-!
# Poisson clocks (`E.poisson2`): the toppling procedure

`chapter-divisible-sandpile.tex` at pin 65beea4, lines 467-503, for clocks as in `IsGoodClocks` (which holds almost
surely, `ae_isGoodClocks`). The mass of a ring at `v` at the time `t` is `(σ^U_{t^-}(v) - 1)_+`, which depends on the
masses of the earlier rings at `v` and its neighbors; "only finitely many rings are needed, and the masses are defined
recursively from the earliest ones" (lines 496-497, `ringMass`). The displayed formula of lines 472-478 then defines
`U` (`poissonClockProc`), a toppling procedure (lines 498-503, `isTopplingProcedure_poissonClockProc`), and it is the
only function that satisfies the displayed formula (`poissonClockProc_unique`; the reading of "defines" in the
statement `E_poisson2`).
-/

namespace LaplacianGrowth.PoissonClocks

open Filter Topology Set
open scoped NNReal

universe u

variable {V : Type u} (G : Digraph V) {ω : V × ℕ → ℝ}

/-! ### The masses of the rings -/

/-- The odometer just before the time `τ`, for masses `m` of the rings:
`U_{τ^-}(x) = (1/deg x) ∑_j m(x, j) 1{t_{j+1}^x < τ}` (`E.poisson2`, 65beea4 lines 472-478). -/
noncomputable def odometerBefore (ω : V × ℕ → ℝ) (m : V × ℕ → ℝ) (τ : ℝ) (x : V) : ℝ :=
  ringSumBefore (fun j => ringTime ω x (j + 1)) (fun j => m (x, j)) τ / G.deg x

/-- The mass `(σ^U_{t^-}(v) - 1)_+` of the ring `r` at `v` at the time `t`, for masses `m` of the earlier rings
(`E.poisson2`, 65beea4 lines 473-476, with `σ^U_{t^-} = σ + ΔU_{t^-}`). -/
noncomputable def ringMassOf (ω : V × ℕ → ℝ) (m : V × ℕ → ℝ) (σ : V → ℝ) (r : V × ℕ) : ℝ :=
  max (σ r.1 + G.laplacian (odometerBefore G ω m (ringTime ω r.1 (r.2 + 1))) r.1 - 1) 0

lemma odometerBefore_congr {m m' : V × ℕ → ℝ} {r : V × ℕ} {x : V} (hx : x = r.1 ∨ G.Adj r.1 x)
    (h : ∀ r', ringBefore G ω r' r → m r' = m' r') :
    odometerBefore G ω m (ringTime ω r.1 (r.2 + 1)) x = odometerBefore G ω m' (ringTime ω r.1 (r.2 + 1)) x := by
  unfold odometerBefore ringSumBefore
  congr 1
  refine tsum_congr fun j => ?_
  by_cases hc : ringTime ω x (j + 1) < ringTime ω r.1 (r.2 + 1)
  · rw [if_pos hc, if_pos hc]
    exact h (x, j) ⟨hc, hx⟩
  · rw [if_neg hc, if_neg hc]

/-- `E.poisson2`, 65beea4 lines 491-494: the mass of a ring depends only on the masses of the earlier rings at its vertex and its
neighbors. -/
lemma ringMassOf_congr {m m' : V × ℕ → ℝ} (σ : V → ℝ) (r : V × ℕ)
    (h : ∀ r', ringBefore G ω r' r → m r' = m' r') : ringMassOf G ω m σ r = ringMassOf G ω m' σ r := by
  unfold ringMassOf
  rw [laplacian_congr_at G (odometerBefore_congr G (Or.inl rfl) h)
    fun i => odometerBefore_congr G (Or.inr ⟨i, rfl⟩) h]

open Classical in
/-- `E.poisson2`, 65beea4 lines 496-497: "the masses are defined recursively from the earliest ones". -/
noncomputable def ringMass (hwf : WellFounded (ringBefore G ω)) (σ : V → ℝ) : V × ℕ → ℝ :=
  hwf.fix fun r F => ringMassOf G ω (fun r' => if h : ringBefore G ω r' r then F r' h else 0) σ r

open Classical in
/-- The mass of a ring at `v` at the time `t` is `(σ^U_{t^-}(v) - 1)_+` (`E.poisson2`, 65beea4 lines 473-476). -/
theorem ringMass_eq (hwf : WellFounded (ringBefore G ω)) (σ : V → ℝ) (r : V × ℕ) :
    ringMass G hwf σ r = ringMassOf G ω (ringMass G hwf σ) σ r := by
  have h := WellFounded.fix_eq hwf (C := fun _ => ℝ)
    (fun r F => ringMassOf G ω (fun r' => if h : ringBefore G ω r' r then F r' h else 0) σ r) r
  refine h.trans (ringMassOf_congr G σ r fun r' hr' => ?_)
  exact dif_pos hr'

/-- FILL (the reading of "defines" in the statement `E_poisson2`; `E.poisson2`, 65beea4 lines 496-497): the masses of
the rings are determined by the recursion (induction along the rings). -/
theorem ringMass_unique (hwf : WellFounded (ringBefore G ω)) (σ : V → ℝ) (m' : V × ℕ → ℝ)
    (hm' : ∀ r, m' r = ringMassOf G ω m' σ r) : m' = ringMass G hwf σ := by
  funext r
  refine hwf.induction (C := fun r => m' r = ringMass G hwf σ r) r ?_
  intro r ih
  rw [hm' r, ringMass_eq G hwf σ r]
  exact ringMassOf_congr G σ r fun r' hr' => ih r' hr'

/-- FILL: the masses `(σ^U_{t^-}(v) - 1)_+` are nonnegative (`E.poisson2`, 65beea4 lines 473-476). -/
theorem ringMass_nonneg (hwf : WellFounded (ringBefore G ω)) (σ : V → ℝ) (r : V × ℕ) :
    0 ≤ ringMass G hwf σ r := by
  rw [ringMass_eq]
  exact le_max_right _ _

/-- `E.poisson2`, 65beea4 lines 499-502: "each value is obtained from finitely many coordinates of the initial configuration by
finitely many sums and positive-part operations, so the resulting map is Borel". -/
theorem measurable_ringMass (h : IsGoodClocks G ω) (r : V × ℕ) :
    Measurable fun σ : V → ℝ => ringMass G h.wellFounded_ringBefore σ r := by
  refine h.wellFounded_ringBefore.induction
    (C := fun r => Measurable fun σ : V → ℝ => ringMass G h.wellFounded_ringBefore σ r) r ?_
  intro r ih
  have hod : ∀ x, (x = r.1 ∨ G.Adj r.1 x) → Measurable fun σ : V → ℝ =>
      odometerBefore G ω (ringMass G h.wellFounded_ringBefore σ) (ringTime ω r.1 (r.2 + 1)) x := by
    intro x hx
    obtain ⟨n, hn⟩ := (h.isRingTimes x).exists_lt_iff (ringTime ω r.1 (r.2 + 1))
    have he : (fun σ : V → ℝ =>
        odometerBefore G ω (ringMass G h.wellFounded_ringBefore σ) (ringTime ω r.1 (r.2 + 1)) x) =
        fun σ => (∑ j ∈ Finset.range n, ringMass G h.wellFounded_ringBefore σ (x, j)) / G.deg x := by
      funext σ
      rw [odometerBefore, ringSumBefore_eq_of_iff _ hn]
    rw [he]
    exact (Finset.measurable_sum _ fun j hj =>
      ih (x, j) ⟨(hn j).2 (Finset.mem_range.1 hj), hx⟩).div_const _
  have he : (fun σ : V → ℝ => ringMass G h.wellFounded_ringBefore σ r) = fun σ =>
      max (σ r.1 + ∑ i : Fin (G.deg r.1),
        (odometerBefore G ω (ringMass G h.wellFounded_ringBefore σ) (ringTime ω r.1 (r.2 + 1)) (G.head r.1 i) -
          odometerBefore G ω (ringMass G h.wellFounded_ringBefore σ) (ringTime ω r.1 (r.2 + 1)) r.1) - 1) 0 := by
    funext σ
    rw [ringMass_eq]
    rfl
  rw [he]
  exact (((measurable_pi_apply r.1).add (Finset.measurable_sum _ fun i _ =>
    (hod _ (Or.inr ⟨i, rfl⟩)).sub (hod _ (Or.inl rfl)))).sub_const 1).max measurable_const

/-! ### The procedure -/

/-- `E.poisson2`, the display of 65beea4 lines 472-478:
`U^σ_t(v) = (1/deg v) ∑_{k ≥ 1} (σ^U_{(t_k^v)^-}(v) - 1)_+ 1{t_k^v ≤ t}`, with the masses of the rings defined
recursively (`ringMass`). -/
noncomputable def poissonClockProc (hwf : WellFounded (ringBefore G ω)) : ℝ≥0 → V → (V → ℝ) → ℝ :=
  fun t v σ => ringSum (fun j => ringTime ω v (j + 1)) (fun j => ringMass G hwf σ (v, j)) t / G.deg v

/-- FILL: the odometer is constant on a right neighbourhood of every time. -/
lemma poissonClockProc_eventually_right (h : IsGoodClocks G ω) (v : V) (σ : V → ℝ) (t : ℝ≥0) :
    ∀ᶠ u in 𝓝[≥] t, poissonClockProc G h.wellFounded_ringBefore u v σ =
      poissonClockProc G h.wellFounded_ringBefore t v σ :=
  (ringSum_eventually_right (h.isRingTimes v) _ t).mono fun u hu => by
    show ringSum _ _ u / (G.deg v : ℝ) = ringSum _ _ t / (G.deg v : ℝ)
    rw [hu]

/-- `E.poisson2`, 65beea4 lines 498-503: "Each clock rings only finitely often in a bounded interval, so conditions (i) and (ii)
of Definition `d.toppling` hold", the map is Borel, and condition (iii) holds (lines 489-491): "the displayed formula
defines a toppling procedure". -/
theorem isTopplingProcedure_poissonClockProc (h : IsGoodClocks G ω) :
    G.IsTopplingProcedure (poissonClockProc G h.wellFounded_ringBefore) where
  measurable v := (measurable_ringSum (h.isRingTimes v)
    (fun j σ => ringMass G h.wellFounded_ringBefore σ (v, j)) fun j => measurable_ringMass G h (v, j)).div_const _
  nonneg t v σ := div_nonneg (ringSum_nonneg (h.isRingTimes v) (fun j => ringMass_nonneg G _ σ (v, j)) t)
    (Nat.cast_nonneg _)
  zero v σ := by
    show ringSum _ _ 0 / (G.deg v : ℝ) = 0
    rw [ringSum_zero (h.isRingTimes v), zero_div]
  mono v σ t t' htt' := div_le_div_of_nonneg_right
    (ringSum_mono (h.isRingTimes v) (fun j => ringMass_nonneg G _ σ (v, j)) htt') (Nat.cast_nonneg _)
  rightCont v σ t := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [poissonClockProc_eventually_right G h v σ t] with u hu
    exact hu.symm
  jump v σ s r hsr hlt := by
    by_contra hcon
    push Not at hcon
    have heq := Digraph.Nest.eq_of_continuousAt_Ioc (fun t => poissonClockProc G h.wellFounded_ringBefore t v σ)
      (poissonClockProc_eventually_right G h v σ) hsr.le hcon
    exact hlt.ne' heq
  noBackwardChain σ := by
    rintro ⟨w, τ, hanti, hdisc, hstep⟩
    have hring : ∀ i, ∃ j, (τ i : ℝ) = ringTime ω (w i) (j + 1) := fun i => by
      by_contra hne
      push Not at hne
      exact hdisc i ((ringSum_continuousAt (h.isRingTimes (w i)) _ hne).div_const _)
    choose k hk using hring
    exact h.not_descending w (fun i => k i + 1) (fun i => Nat.succ_le_succ (Nat.zero_le _))
      (fun i => by
        rw [← hk, ← hk]
        exact NNReal.coe_lt_coe.2 (hanti (Nat.lt_succ_self i))) hstep

/-! ### The displayed formula and uniqueness -/

/-- FILL: for masses `m` of the rings, the left limit at a time `τ > 0` of `(1/deg x) ∑_j m(x, j) 1{t_{j+1}^x ≤ t}`
is the sum over the rings before `τ`. -/
lemma leftLim_ringSum_div (h : IsGoodClocks G ω) (m : V × ℕ → ℝ) (x : V) {τ : ℝ} (hτ : 0 < τ) :
    Function.leftLim (fun s : ℝ≥0 => ringSum (fun j => ringTime ω x (j + 1)) (fun j => m (x, j)) s / G.deg x)
      (Real.toNNReal τ) = odometerBefore G ω m τ x := by
  haveI : NeBot (𝓝[<] (Real.toNNReal τ)) := nhdsLT_neBot_of_exists_lt ⟨0, Real.toNNReal_pos.2 hτ⟩
  exact leftLim_eq_of_tendsto ((ringSum_tendsto_left (h.isRingTimes x) _ hτ).div_const _)

/-- FILL: `(σ^U_{t^-}(v) - 1)_+` at a ring, written with the left limit of `U` as in the statement, for `U` given
by masses `m` of the rings. -/
lemma max_leftLim_eq_ringMassOf (h : IsGoodClocks G ω) (m : V × ℕ → ℝ) (σ : V → ℝ) (r : V × ℕ) :
    max (σ r.1 + G.laplacian (fun x => Function.leftLim
      (fun s : ℝ≥0 => ringSum (fun j => ringTime ω x (j + 1)) (fun j => m (x, j)) s / G.deg x)
      (Real.toNNReal (ringTime ω r.1 (r.2 + 1)))) r.1 - 1) 0 = ringMassOf G ω m σ r := by
  have hτ : 0 < ringTime ω r.1 (r.2 + 1) := ringTime_pos h.1 r.1 (Nat.succ_le_succ (Nat.zero_le r.2))
  have he : (fun x => Function.leftLim
      (fun s : ℝ≥0 => ringSum (fun j => ringTime ω x (j + 1)) (fun j => m (x, j)) s / G.deg x)
      (Real.toNNReal (ringTime ω r.1 (r.2 + 1)))) = odometerBefore G ω m (ringTime ω r.1 (r.2 + 1)) :=
    funext fun x => leftLim_ringSum_div G h m x hτ
  rw [he]
  rfl

/-- `E.poisson2`, the display of 65beea4 lines 472-478, as in the statement `E_poisson2`. -/
theorem poissonClockProc_formula (h : IsGoodClocks G ω) (σ : V → ℝ) (v : V) (t : ℝ≥0) :
    poissonClockProc G h.wellFounded_ringBefore t v σ =
      (∑' k : ℕ, if ringTime ω v (k + 1) ≤ t then
        max (σ v + G.laplacian (fun x => Function.leftLim
          (fun s : ℝ≥0 => poissonClockProc G h.wellFounded_ringBefore s x σ)
          (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0 else 0) / G.deg v := by
  have hm : ∀ k : ℕ, max (σ v + G.laplacian (fun x => Function.leftLim
      (fun s : ℝ≥0 => poissonClockProc G h.wellFounded_ringBefore s x σ)
      (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0 = ringMass G h.wellFounded_ringBefore σ (v, k) := fun k =>
    (max_leftLim_eq_ringMassOf G h (ringMass G h.wellFounded_ringBefore σ) σ (v, k)).trans
      (ringMass_eq G h.wellFounded_ringBefore σ (v, k)).symm
  simp only [hm]
  rfl

/-- The displayed formula of `E.poisson2`, 65beea4 lines 472-478 has only one solution (induction along the rings): the reading
of "defines" in the statement `E_poisson2`. -/
theorem poissonClockProc_unique (h : IsGoodClocks G ω) (U : ℝ≥0 → V → (V → ℝ) → ℝ)
    (hU : ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
      (∑' k : ℕ, if ringTime ω v (k + 1) ≤ t then
        max (σ v + G.laplacian (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ)
          (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0 else 0) / G.deg v) :
    U = poissonClockProc G h.wellFounded_ringBefore := by
  funext t v σ
  set m' : V × ℕ → ℝ := fun r => max (σ r.1 + G.laplacian (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ)
    (Real.toNNReal (ringTime ω r.1 (r.2 + 1)))) r.1 - 1) 0 with hm'
  have hUm : ∀ (x : V) (s : ℝ≥0),
      U s x σ = ringSum (fun j => ringTime ω x (j + 1)) (fun j => m' (x, j)) s / G.deg x := fun x s => hU σ x s
  have hfun : ∀ x : V, (fun s : ℝ≥0 => U s x σ) =
      fun s : ℝ≥0 => ringSum (fun j => ringTime ω x (j + 1)) (fun j => m' (x, j)) s / G.deg x := fun x =>
    funext fun s => hUm x s
  have hrec : ∀ r, m' r = ringMassOf G ω m' σ r := fun r => by
    rw [← max_leftLim_eq_ringMassOf G h m' σ r]
    show max (σ r.1 + G.laplacian (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ)
      (Real.toNNReal (ringTime ω r.1 (r.2 + 1)))) r.1 - 1) 0 = _
    simp only [hfun]
  have hmass := ringMass_unique G h.wellFounded_ringBefore σ m' hrec
  rw [hUm v t, hmass]
  rfl

/-- `E.poisson2` (2), for clocks as in `IsGoodClocks`: there is exactly one toppling procedure that satisfies the
displayed formula of `E.poisson2`, 65beea4 lines 472-478. -/
theorem existsUnique_poissonClockProc (h : IsGoodClocks G ω) :
    ∃! U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ∧
      ∀ (σ : V → ℝ) (v : V) (t : ℝ≥0), U t v σ =
        (∑' k : ℕ, if ringTime ω v (k + 1) ≤ t then
          max (σ v + G.laplacian (fun x => Function.leftLim (fun s : ℝ≥0 => U s x σ)
            (Real.toNNReal (ringTime ω v (k + 1)))) v - 1) 0 else 0) / G.deg v :=
  ⟨poissonClockProc G h.wellFounded_ringBefore,
    ⟨isTopplingProcedure_poissonClockProc G h, poissonClockProc_formula G h⟩,
    fun U hU => poissonClockProc_unique G h U hU.2⟩

end LaplacianGrowth.PoissonClocks
