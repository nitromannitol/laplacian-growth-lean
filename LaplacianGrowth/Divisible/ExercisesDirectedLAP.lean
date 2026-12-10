import LaplacianGrowth.Divisible.ExercisesDirectedDefs
import LaplacianGrowth.Divisible.GeneralLAP

/-!
# The least action principle on a directed graph (`x.directed`)

`chapter-solutions.tex`, lines 4800-4858 (the solution of `x.directed`, chapter lines 1670-1685). The proof is the
proof of `p.generalLAP` (`LaplacianGrowth/Divisible/GeneralLAP.lean`) with the Laplacian of the hint; the neighbour
found at a first exceedance time is an incoming neighbour, so the chain of jump times runs backward along incoming
edges.
-/

open scoped ENNReal NNReal
open Filter Topology

namespace LaplacianGrowth.Digraph.DirectedLAP

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- Condition (iii) at one vertex: jump times of `L(v)` can not accumulate from above at `T` (solution line 4834,
"otherwise there would be jump times decreasing to `t_v`"). -/
theorem no_accum (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (σ : V → ℝ) (v : V) (T : ℝ≥0)
    (hstep : ∀ y, T < y → ∃ d, T < d ∧ d < y ∧ ¬ ContinuousAt (fun t => L t v σ) d) : False := by
  choose! Φ h1 h2 h3 using hstep
  have hgt : ∀ n : ℕ, T < Φ^[n] (T + 1) := by
    intro n
    induction n with
    | zero => exact lt_add_one T
    | succ n ih => rw [Function.iterate_succ_apply']; exact h1 _ ih
  have hanti : StrictAnti (fun n : ℕ => Φ^[n + 1] (T + 1)) := by
    refine strictAnti_nat_of_succ_lt fun n => ?_
    show Φ^[n + 1 + 1] (T + 1) < Φ^[n + 1] (T + 1)
    rw [Function.iterate_succ_apply' Φ (n + 1)]
    exact h2 _ (hgt (n + 1))
  exact hL.noBackwardChain σ ⟨fun _ => v, fun n => Φ^[n + 1] (T + 1), hanti,
    fun n => by
      show ¬ ContinuousAt (fun t => L t v σ) (Φ^[n + 1] (T + 1))
      rw [Function.iterate_succ_apply']
      exact h3 _ (hgt n),
    fun n => Or.inl rfl⟩

omit [DecidableEq V] in
/-- At the time `t_v = inf {t : L_t(v) > c}` the procedure is above `c` (solution lines 4833-4834, by conditions (ii)
and (iii)). -/
theorem sInf_mem (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ}
    (hbad : ∃ t, c < L t v σ) : c < L (sInf {s : ℝ≥0 | c < L s v σ}) v σ := by
  by_contra hcon
  push Not at hcon
  refine no_accum G L hL σ v (sInf {s : ℝ≥0 | c < L s v σ}) (fun y hy => ?_)
  obtain ⟨c', hc1, hc2⟩ := exists_between hy
  obtain ⟨s, hs, hsc⟩ :=
    exists_lt_of_csInf_lt (show ({s : ℝ≥0 | c < L s v σ}).Nonempty from hbad) hc1
  have hs' : c < L s v σ := hs
  have hlt : L (sInf {s : ℝ≥0 | c < L s v σ}) v σ < L c' v σ :=
    lt_of_le_of_lt hcon (lt_of_lt_of_le hs' (hL.mono v σ hsc.le))
  obtain ⟨d, hd, hdisc⟩ := hL.jump v σ _ c' hc1 hlt
  exact ⟨d, hd.1, lt_of_le_of_lt hd.2 hc2, hdisc⟩

omit [DecidableEq V] in
/-- The time `t_v` is positive, since `L_0 = 0 ≤ c`. -/
theorem sInf_pos (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ} (hc : 0 ≤ c)
    (hbad : ∃ t, c < L t v σ) : 0 < sInf {s : ℝ≥0 | c < L s v σ} := by
  refine lt_of_le_of_ne zero_le fun h0 => ?_
  have h := sInf_mem G L hL σ v hbad
  rw [← h0, hL.zero] at h
  linarith

omit [DecidableEq V] in
/-- `L(v)` jumps across `c` at `t_v` (solution lines 4833-4834): it is not continuous there. -/
theorem sInf_discont (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (σ : V → ℝ) (v : V) {c : ℝ}
    (hc : 0 ≤ c) (hbad : ∃ t, c < L t v σ) :
    ¬ ContinuousAt (fun t => L t v σ) (sInf {s : ℝ≥0 | c < L s v σ}) := by
  have hT := sInf_mem G L hL σ v hbad
  have hpos := sInf_pos G L hL σ v hc hbad
  have hlim : Function.leftLim (fun t => L t v σ) (sInf {s : ℝ≥0 | c < L s v σ}) ≤ c :=
    genLAP_leftLim_le (hL.mono v σ) hpos fun s hs => genLAP_before L σ v c hs
  intro hcont
  haveI : NeBot (𝓝[<] (sInf {s : ℝ≥0 | c < L s v σ})) := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
  have h1 : Tendsto (fun t => L t v σ) (𝓝[<] (sInf {s : ℝ≥0 | c < L s v σ}))
      (𝓝 (L (sInf {s : ℝ≥0 | c < L s v σ}) v σ)) :=
    hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_nhds_unique ((hL.mono v σ).tendsto_leftLim (sInf {s : ℝ≥0 | c < L s v σ})) h1
  linarith

/-- The algebra of one legal step at `v` (solution lines 4834-4846), with `ℓ = L_{t_v^-}` and `g = f - ℓ`: by
legality `σ^L_{t_v^-}(v) > 1 + deg(v) g(v)`, while `σ + Δf ≤ 1` gives
`σ^L_{t_v^-}(v) ≤ 1 + deg(v) g(v) - ∑_{(y,v) ∈ E} g(y)`; so `∑_{(y,v) ∈ E} g(y) < 0` and `g(y) < 0` for an incoming
neighbour `y` of `v`. -/
theorem alg_nbr (hin : ∀ x, {y | G.Adj y x}.Finite) (σ f ℓ : V → ℝ) (v : V) (Lt : ℝ) (hdeg : 0 < G.deg v)
    (hf : σ + G.dirLaplacian f ≤ 1) (hleg : Lt - ℓ v ≤ max (σ v + G.dirLaplacian ℓ v - 1) 0 / G.deg v)
    (hlt : f v < Lt) (hle : ℓ v ≤ f v) : ∃ y, G.Adj y v ∧ f y < ℓ y := by
  have hD : (0 : ℝ) < G.deg v := Nat.cast_pos.mpr hdeg
  have hsum : ∀ h : V → ℝ, G.dirLaplacian h v =
      ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * h y - (G.deg v : ℝ) * h v := fun h => by
    unfold dirLaplacian
    rw [finsum_eq_sum_of_support_subset_of_finite _ (G.support_adj_mul_subset h v) (hin v)]
  have hf' : σ v + G.dirLaplacian f v ≤ 1 := hf v
  rw [hsum f] at hf'
  rw [hsum ℓ, le_div_iff₀ hD] at hleg
  have hpos : 0 < (Lt - ℓ v) * (G.deg v : ℝ) := mul_pos (by linarith) hD
  have hm : 0 < (Lt - f v) * (G.deg v : ℝ) := mul_pos (by linarith) hD
  -- by legality, `σ^L_{t_v^-}(v) > 1 + deg(v) g(v)`
  have hX : 1 + (G.deg v : ℝ) * (f v - ℓ v) <
      σ v + (∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * ℓ y - (G.deg v : ℝ) * ℓ v) := by
    rcases le_max_iff.1 hleg with h | h
    · linarith
    · linarith
  -- since `σ + Δf ≤ 1`, `σ^L_{t_v^-}(v) ≤ 1 + deg(v) g(v) - ∑_{(y,v) ∈ E} g(y)`
  have hY : σ v + (∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * ℓ y - (G.deg v : ℝ) * ℓ v) ≤
      1 + (G.deg v : ℝ) * (f v - ℓ v) - ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * (f y - ℓ y) := by
    have e : ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * (f y - ℓ y) =
        ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * f y - ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * ℓ y := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [e]
    linarith
  -- so `∑_{(y,v) ∈ E} g(y) < 0`
  have hneg : ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * (f y - ℓ y) < 0 := by linarith
  -- hence `g(y) < 0` for an incoming neighbour `y` of `v`
  by_contra hcon
  push Not at hcon
  have hnn : 0 ≤ ∑ y ∈ (hin v).toFinset, (G.adj y v : ℝ) * (f y - ℓ y) :=
    Finset.sum_nonneg fun y hy =>
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (hcon y ((hin v).mem_toFinset.1 hy)))
  linarith

/-- The incoming neighbour supplied by `alg_nbr` at a legal jump (solution line 4846): `L_{t_v^-}(y) > f(y)` for a
`y` with `(y, v) ∈ E`. -/
theorem exists_nbr (hin : ∀ x, {y | G.Adj y x}.Finite) (L : ℝ≥0 → V → (V → ℝ) → ℝ) (σ : V → ℝ)
    (hleg : G.IsDirLegalProc L σ) (hdeg : ∀ x, 0 < G.deg x) (f : V → ℝ) (hf : σ + G.dirLaplacian f ≤ 1) (v : V)
    {T : ℝ≥0} (hT : 0 < T) (hLT : f v < L T v σ) (hlow : Function.leftLim (fun s => L s v σ) T ≤ f v) :
    ∃ w, G.Adj w v ∧ f w < Function.leftLim (fun s => L s w σ) T :=
  alg_nbr G hin σ f (fun w => Function.leftLim (fun s => L s w σ) T) v (L T v σ) (hdeg v) hf (hleg v T hT) hLT hlow

/-- One step of the iteration (solution lines 4846-4847): if `L(w)` exceeds `f(w)` at some time, then for an incoming
neighbour `u` of `w`, `L(u)` exceeds `f(u)` and `t_u < t_w`. -/
theorem exists_earlier (hin : ∀ x, {y | G.Adj y x}.Finite) (hdeg : ∀ x, 0 < G.deg x) (σ : V → ℝ)
    (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (hleg : G.IsDirLegalProc L σ) (f : V → ℝ)
    (hf0 : 0 ≤ f) (hfσ : σ + G.dirLaplacian f ≤ 1) (w : V) (hw : ∃ t, f w < L t w σ) :
    ∃ u, (∃ t, f u < L t u σ) ∧
      sInf {s : ℝ≥0 | f u < L s u σ} < sInf {s : ℝ≥0 | f w < L s w σ} ∧ G.Adj u w := by
  have hpos := sInf_pos G L hL σ w (hf0 w) hw
  have hlow : Function.leftLim (fun t => L t w σ) (sInf {s : ℝ≥0 | f w < L s w σ}) ≤ f w :=
    genLAP_leftLim_le (hL.mono w σ) hpos fun s hs => genLAP_before L σ w (f w) hs
  have hLT := sInf_mem G L hL σ w hw
  obtain ⟨u, hadj, hu⟩ := exists_nbr G hin L σ hleg hdeg f hfσ w hpos hLT hlow
  obtain ⟨s, hs, hsu⟩ : ∃ s < sInf {s : ℝ≥0 | f w < L s w σ}, f u < L s u σ := by
    by_contra hc
    push Not at hc
    exact absurd (genLAP_leftLim_le (hL.mono u σ) hpos hc) (not_le.2 hu)
  exact ⟨u, ⟨s, hsu⟩, lt_of_le_of_lt (genLAP_sInf_le L σ u (f u) hsu) hs, hadj⟩

/-- Part (i) of the least action principle on a directed graph (solution of `x.directed`, lines 4825-4848): a legal
procedure `L` has `L_∞^σ ≤ f` for every `f ≥ 0` with `σ + Δf ≤ 1`. Iterating `exists_earlier` produces jump times
decreasing along incoming edges, contrary to condition (iii). -/
theorem procOdometer_le_of_mem_dirDivF (hin : ∀ x, {y | G.Adj y x}.Finite) (hdeg : ∀ x, 0 < G.deg x) (σ : V → ℝ)
    (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (hleg : G.IsDirLegalProc L σ) (f : V → ℝ)
    (hf : f ∈ G.dirDivF σ) (v : V) : procOdometer L σ v ≤ ENNReal.ofReal (f v) := by
  obtain ⟨hf0, hfσ⟩ := hf
  have hall : ∀ w t, L t w σ ≤ f w := by
    by_contra hcon
    push Not at hcon
    obtain ⟨w0, t0, h0⟩ := hcon
    have hnext : ∀ w, (∃ t, f w < L t w σ) → ∃ u, (∃ t, f u < L t u σ) ∧
        sInf {s : ℝ≥0 | f u < L s u σ} < sInf {s : ℝ≥0 | f w < L s w σ} ∧ G.Adj u w :=
      fun w hw => exists_earlier G hin hdeg σ L hL hleg f hf0 hfσ w hw
    haveI : Nonempty V := ⟨w0⟩
    choose! next hnb hnlt hnadj using hnext
    have hiter : ∀ n : ℕ, ∃ t, f (next^[n] w0) < L t (next^[n] w0) σ := by
      intro n
      induction n with
      | zero => exact ⟨t0, h0⟩
      | succ n ih => rw [Function.iterate_succ_apply']; exact hnb _ ih
    obtain ⟨w, hw⟩ : ∃ w : ℕ → V, ∀ n, w n = next^[n] w0 := ⟨_, fun n => rfl⟩
    have hbad : ∀ n, ∃ t, f (w n) < L t (w n) σ := fun n => by rw [hw]; exact hiter n
    have hsucc : ∀ n, w (n + 1) = next (w n) := fun n => by
      rw [hw, hw, Function.iterate_succ_apply']
    obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ≥0, ∀ n, τ n = sInf {s : ℝ≥0 | f (w n) < L s (w n) σ} :=
      ⟨_, fun n => rfl⟩
    have hanti : StrictAnti τ := by
      refine strictAnti_nat_of_succ_lt fun n => ?_
      rw [hτ, hτ, hsucc]
      exact hnlt _ (hbad n)
    exact hL.noBackwardChain σ ⟨w, τ, hanti,
      fun n => by rw [hτ]; exact sInf_discont G L hL σ (w n) (hf0 (w n)) (hbad n),
      fun n => by rw [hsucc]; exact Or.inr (hnadj _ (hbad n))⟩
  unfold procOdometer
  exact iSup_le fun t => ENNReal.ofReal_le_ofReal (hall v t)

/-- Part (ii) of the least action principle on a directed graph (solution of `x.directed`, lines 4850-4852): if the
legal procedure `L` stabilizes `σ`, its odometer is itself an `f ≥ 0` with `σ + Δf ≤ 1`, so by part (i) it is
`u_∞^σ`. -/
theorem procOdometer_eq_dirDivOdometerInf (hin : ∀ x, {y | G.Adj y x}.Finite) (hdeg : ∀ x, 0 < G.deg x) (σ : V → ℝ)
    (L : ℝ≥0 → V → (V → ℝ) → ℝ) (hL : G.IsDirTopplingProcedure L) (hleg : G.IsDirLegalProc L σ)
    (hstab : G.IsDirStabilizing L σ) (v : V) : procOdometer L σ v = G.dirDivOdometerInf σ v := by
  obtain ⟨hfin, hsub⟩ := hstab
  have hmem : (fun x => (procOdometer L σ x).toReal) ∈ G.dirDivF σ :=
    ⟨fun x => ENNReal.toReal_nonneg, hsub⟩
  have heq : ENNReal.ofReal ((procOdometer L σ v).toReal) = procOdometer L σ v :=
    ENNReal.ofReal_toReal (hfin v).ne
  unfold dirDivOdometerInf
  refine le_antisymm (le_iInf₂ fun f hf => procOdometer_le_of_mem_dirDivF G hin hdeg σ L hL hleg f hf v) ?_
  exact (iInf₂_le (fun x => (procOdometer L σ x).toReal) hmem).trans heq.le

end LaplacianGrowth.Digraph.DirectedLAP
