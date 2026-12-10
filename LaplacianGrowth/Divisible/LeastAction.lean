import LaplacianGrowth.Divisible.Toppling
import LaplacianGrowth.Divisible.Thorough
import LaplacianGrowth.Rotor.Recurrence

/-!
# The least action principle and the odometer dichotomy (`t.LAP`, `l.dichot-odometer`)

`divisible-foundations.tex` (book pins `65beea4` and `65beea4`, the same lines), lines 84-192.
-/

open Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- With at least two vertices and strong connectivity, every vertex has a neighbour. -/
theorem one_le_deg_of_isStronglyConnected [Nontrivial V] (hc : G.IsStronglyConnected) (x : V) : 1 ≤ G.deg x := by
  obtain ⟨y, hy⟩ := exists_ne x
  have hr : Relation.ReflTransGen G.Adj x y := hc x y
  rcases Relation.ReflTransGen.cases_head hr with h | ⟨c, ⟨i, _⟩, _⟩
  · exact absurd h hy.symm
  · have := i.isLt
    omega

/-- Helper: an upper bound `c` on every `u_k(x)` bounds the odometer limit by `ofReal c` (book lines 72-73). -/
theorem divLAP_lim_le (σ : V → ℝ) (v : ℕ → V) (x : V) (c : ℝ) (h : ∀ k, G.divOdometer σ v k x ≤ c) :
    G.divOdometerLim σ v x ≤ ENNReal.ofReal c := by
  unfold divOdometerLim
  exact iSup_le fun k => ENNReal.ofReal_le_ofReal (h k)

/-- `t.LAP` (i), induction step (book lines 156-170): `u_k ≤ f` for every `k`. -/
theorem divOdometer_le_of_mem_divF (hdeg : ∀ x, 1 ≤ G.deg x) (σ f : V → ℝ) (hf : f ∈ G.divF σ) (v : ℕ → V) (k : ℕ) :
    G.divOdometer σ v k ≤ f := by
  obtain ⟨hf0, hf1⟩ := hf
  induction k with
  | zero =>
    have h0 : G.divOdometer σ v 0 = 0 := by simp [divOdometer]
    rw [h0]
    exact hf0
  | succ k ih =>
    refine Pi.le_def.2 fun y => ?_
    by_cases hy : y = v k
    · subst hy
      rw [divOdometer_succ_self G σ v k (hdeg (v k))]
      calc G.divUpdate σ (G.divOdometer σ v k) (v k) ≤ G.divUpdate σ f (v k) := divUpdate_mono G σ ih (v k)
        _ = f (v k) := (divUpdate_eq_iff G σ f (v k) (hdeg (v k))).2 (Pi.le_def.1 hf1 (v k))
    · rw [divOdometer_succ_of_ne G σ v k y hy]
      exact Pi.le_def.1 ih y

/-- `t.LAP` (i): `u_∞ ≤ f`. -/
theorem divOdometerLim_le_of_mem_divF (hdeg : ∀ x, 1 ≤ G.deg x) (σ f : V → ℝ) (hf : f ∈ G.divF σ) (v : ℕ → V)
    (x : V) : G.divOdometerLim σ v x ≤ ENNReal.ofReal (f x) :=
  divLAP_lim_le G σ v x (f x) fun k => Pi.le_def.1 (G.divOdometer_le_of_mem_divF hdeg σ f hf v k) x

/-- Helper: with a finite odometer limit, each `u_k(y)` converges to `(u_∞ y).toReal` (monotone, bounded). -/
theorem divLAP_tendsto_odometer (σ : V → ℝ) (v : ℕ → V) (hfin : ∀ x, G.divOdometerLim σ v x < ⊤) (y : V) :
    Tendsto (fun k => G.divOdometer σ v k y) atTop (𝓝 (G.divOdometerLim σ v y).toReal) := by
  have hmono : Monotone (fun k => ENNReal.ofReal (G.divOdometer σ v k y)) := fun a b hab =>
    ENNReal.ofReal_le_ofReal (Pi.le_def.1 (G.divOdometer_mono σ v hab) y)
  have hsup : G.divOdometerLim σ v y = ⨆ k, ENNReal.ofReal (G.divOdometer σ v k y) := rfl
  have h1 : Tendsto (fun k => ENNReal.ofReal (G.divOdometer σ v k y)) atTop (𝓝 (G.divOdometerLim σ v y)) := by
    rw [hsup]
    exact tendsto_atTop_iSup hmono
  have h2 := (ENNReal.tendsto_toReal (hfin y).ne).comp h1
  refine h2.congr fun k => ?_
  exact ENNReal.toReal_ofReal (Pi.le_def.1 (G.divOdometer_nonneg σ v k) y)

/-- With a finite odometer, `σ_k → σ + Δu_∞` pointwise (book lines 113-118, by local finiteness). -/
theorem tendsto_divConfig (σ : V → ℝ) (v : ℕ → V) (hfin : ∀ x, G.divOdometerLim σ v x < ⊤) (x : V) :
    Tendsto (fun k => G.divConfig σ v k x) atTop (𝓝 (G.divFinal σ v x)) := by
  have key : Tendsto (fun k => σ x + ((∑ i : Fin (G.deg x), G.divOdometer σ v k (G.head x i))
      - (G.deg x : ℝ) * G.divOdometer σ v k x)) atTop
      (𝓝 (σ x + ((∑ i : Fin (G.deg x), (G.divOdometerLim σ v (G.head x i)).toReal)
        - (G.deg x : ℝ) * (G.divOdometerLim σ v x).toReal))) :=
    tendsto_const_nhds.add
      ((tendsto_finsetSum Finset.univ fun i _ => divLAP_tendsto_odometer G σ v hfin (G.head x i)).sub
        ((divLAP_tendsto_odometer G σ v hfin x).const_mul (G.deg x : ℝ)))
  have e : (fun k => G.divConfig σ v k x) = fun k => σ x + ((∑ i : Fin (G.deg x), G.divOdometer σ v k (G.head x i))
      - (G.deg x : ℝ) * G.divOdometer σ v k x) := by
    funext k
    rw [divConfig_eq, Pi.add_apply, laplacian_apply_eq]
  have e' : G.divFinal σ v x = σ x + ((∑ i : Fin (G.deg x), (G.divOdometerLim σ v (G.head x i)).toReal)
      - (G.deg x : ℝ) * (G.divOdometerLim σ v x).toReal) := by
    unfold divFinal
    rw [Pi.add_apply, laplacian_apply_eq]
  rw [e, e']
  exact key

/-- A thorough sequence with finite odometer ends with `σ_∞ ≤ 1` (book lines 119-120), so `u_∞ ∈ 𝓕_σ`. -/
theorem toReal_divOdometerLim_mem_divF (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V)
    (hv : IsThorough v) (hfin : ∀ x, G.divOdometerLim σ v x < ⊤) :
    (fun x => (G.divOdometerLim σ v x).toReal) ∈ G.divF σ := by
  have hfinal : ∀ x, G.divFinal σ v x ≤ 1 := by
    intro x
    have hfreq : ∃ᶠ k in atTop, G.divConfig σ v k x ∈ Set.Iic (1 : ℝ) := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨m, hm, hNm⟩ := (hv x).exists_gt N
      have hm' : v m = x := hm
      refine ⟨m + 1, by omega, ?_⟩
      have h1 := G.divConfig_succ_self_le hsimple σ v m (by rw [hm']; exact hdeg x)
      rw [hm'] at h1
      exact h1
    exact isClosed_Iic.mem_of_frequently_of_tendsto hfreq (G.tendsto_divConfig σ v hfin x)
  refine ⟨Pi.le_def.2 fun x => ENNReal.toReal_nonneg, ?_⟩
  exact Pi.le_def.2 fun x => hfinal x

/-- `l.dichot-odometer`, proof lines 91-92 (book `65beea4`): if `u_∞(x) = ∞`, then `x` "emits an infinite amount of mass
to each of its neighbors": `u_k(x)`, the mass emitted from `x` to each of its neighbours during the first `k` topplings
(lines 42-43), tends to infinity. FILL: `u_k(x)` is nondecreasing (`divOdometer_mono`) and not bounded, since a bound on
it would bound `u_∞(x)` (`divLAP_lim_le`). -/
theorem tendsto_divOdometer_of_eq_top (σ : V → ℝ) (v : ℕ → V) {x : V} (hx : G.divOdometerLim σ v x = ⊤) :
    Tendsto (fun k => G.divOdometer σ v k x) atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun a b hab => G.divOdometer_mono σ v hab x) fun c => ?_
  by_contra hcon
  push Not at hcon
  have h := divLAP_lim_le G σ v x c fun k => (hcon k).le
  rw [hx] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.1 h)

/-- `l.dichot-odometer`, proof lines 94-98 (book `65beea4`): let `w` have an edge to `x` (the book's `v`), with
`u_k(x) → ∞` and `u_∞(w) < ∞`. Then `Δu_k(w) = ∑_{y ∼ w} (u_k(y) - u_k(w)) → ∞` (the library's `laplacian` is this
sum), "since the contribution from `x` tends to `+∞`, while every other term is bounded below by `-u_∞(w)`". The term
of the edge to `x` is `u_k(x) - u_k(w) ≥ u_k(x) - u_∞(w)`, each of the other `deg(w) - 1` terms is `≥ -u_∞(w)`
(`u_k(y) ≥ 0` and `u_k(w) ≤ u_∞(w)`), so `Δu_k(w) ≥ u_k(x) - deg(w) u_∞(w)`, which tends to infinity. -/
theorem tendsto_laplacian_divOdometer (σ : V → ℝ) (v : ℕ → V) {w x : V} (hwx : G.Adj w x)
    (hx : Tendsto (fun k => G.divOdometer σ v k x) atTop atTop) (hw : G.divOdometerLim σ v w ≠ ⊤) :
    Tendsto (fun k => G.laplacian (G.divOdometer σ v k) w) atTop atTop := by
  set M : ℝ := (G.divOdometerLim σ v w).toReal with hMdef
  -- `u_k(w) ≤ u_∞(w)`
  have hM : ∀ k, G.divOdometer σ v k w ≤ M := fun k =>
    (ENNReal.ofReal_le_iff_le_toReal hw).1 (le_iSup (fun k => ENNReal.ofReal (G.divOdometer σ v k w)) k)
  obtain ⟨j, hj⟩ := hwx
  have hbound : ∀ k, G.divOdometer σ v k x - (G.deg w : ℝ) * M ≤ G.laplacian (G.divOdometer σ v k) w := by
    intro k
    -- every term other than the one of the edge to `x` is at least `-u_∞(w)`
    have hother : ∑ _i ∈ Finset.univ.erase j, (-M) ≤
        ∑ i ∈ Finset.univ.erase j, (G.divOdometer σ v k (G.head w i) - G.divOdometer σ v k w) :=
      Finset.sum_le_sum fun i _ => by
        have h0 := Pi.le_def.1 (G.divOdometer_nonneg σ v k) (G.head w i)
        have h1 := hM k
        simp only [Pi.zero_apply] at h0
        linarith
    have hcard : ((Finset.univ : Finset (Fin (G.deg w))).erase j).card = G.deg w - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    have hdeg : ((G.deg w - 1 : ℕ) : ℝ) = (G.deg w : ℝ) - 1 := by
      have := j.isLt
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [Finset.sum_const, hcard, nsmul_eq_mul, hdeg] at hother
    -- the term of the edge to `x`
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin (G.deg w)))
      (fun i => G.divOdometer σ v k (G.head w i) - G.divOdometer σ v k w) (Finset.mem_univ j)
    show _ ≤ ∑ i : Fin (G.deg w), (G.divOdometer σ v k (G.head w i) - G.divOdometer σ v k w)
    rw [← hsplit, hj]
    have h1 := hM k
    nlinarith
  have hlow : Tendsto (fun k => G.divOdometer σ v k x - (G.deg w : ℝ) * M) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-((G.deg w : ℝ) * M)) hx).congr fun k => (sub_eq_add_neg _ _).symm
  exact tendsto_atTop_mono hbound hlow

/-- `l.dichot-odometer`, proof line 99 (book `65beea4`): "Hence `σ_k(w) = σ(w) + Δu_k(w) → ∞`" (`σ_k = σ + Δu_k`,
lines 47-50, `divConfig_eq`). -/
theorem tendsto_divConfig_atTop (σ : V → ℝ) (v : ℕ → V) {w : V}
    (h : Tendsto (fun k => G.laplacian (G.divOdometer σ v k) w) atTop atTop) :
    Tendsto (fun k => G.divConfig σ v k w) atTop atTop :=
  (tendsto_atTop_add_const_left atTop (σ w) h).congr fun k => by rw [divConfig_eq, Pi.add_apply]

/-- `l.dichot-odometer`, proof lines 91-101 (book `65beea4`): if `u_∞(x) = ∞` and `w` has an edge to `x` (the book's
`v` and its neighbour `w`), then `u_∞(w) = ∞`. Suppose for contradiction that `u_∞(w) < ∞` (lines 92-93). `x` emits
an infinite amount of mass to each of its neighbours (`tendsto_divOdometer_of_eq_top`, lines 91-92), so
`Δu_k(w) → ∞` (`tendsto_laplacian_divOdometer`, lines 94-98) and `σ_k(w) → ∞` (`tendsto_divConfig_atTop`, line 99).
But the sequence is thorough, so `w` topples infinitely often, and its mass is at most `1` after each such toppling
(`divConfig_succ_self_le`; FILL: the book states it), a contradiction (lines 99-101): `σ_k(w) > 1` for all large `k`,
and `w` topples at some such time. -/
theorem divLAP_top_of_adj (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V)
    (hv : IsThorough v) {w x : V} (hwx : G.Adj w x) (hx : G.divOdometerLim σ v x = ⊤) :
    G.divOdometerLim σ v w = ⊤ := by
  by_contra hw
  -- lines 91-99: `σ_k(w) → ∞`
  have hσ : Tendsto (fun k => G.divConfig σ v k w) atTop atTop :=
    tendsto_divConfig_atTop G σ v
      (tendsto_laplacian_divOdometer G σ v hwx (tendsto_divOdometer_of_eq_top G σ v hx) hw)
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1 (hσ.eventually_gt_atTop 1)
  -- lines 99-101: `w` topples at some time `m ≥ k₀`, after which `σ_{m+1}(w) ≤ 1`
  obtain ⟨m, hm, hmk⟩ := (hv w).exists_gt k₀
  have hm' : v m = w := hm
  have h1 := G.divConfig_succ_self_le hsimple σ v m (by rw [hm']; exact hdeg w)
  rw [hm'] at h1
  have h2 := hk₀ (m + 1) (by omega)
  linarith

/-- `l.dichot-odometer` (line 84; proof lines 90-103, book `65beea4`): either `u_∞ < ∞` everywhere or `u_∞ ≡ ∞`. If
`u_∞(x₀) = ∞`, then `u_∞ = ∞` at every neighbour (`divLAP_top_of_adj`, lines 91-101), and "since `G` is connected,
`u_∞ ≡ ∞`" (lines 101-102): induction along a path from `x₀`, each edge taken backwards (`IsSymmetric`). -/
theorem divOdometerLim_lt_top_or_eq_top (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (v : ℕ → V) (hv : IsThorough v) :
    (∀ x, G.divOdometerLim σ v x < ⊤) ∨ ∀ x, G.divOdometerLim σ v x = ⊤ := by
  by_cases hall : ∀ x, G.divOdometerLim σ v x < ⊤
  · exact Or.inl hall
  · right
    obtain ⟨x₀, hx₀⟩ := not_forall.1 hall
    have htop : G.divOdometerLim σ v x₀ = ⊤ := top_le_iff.1 (not_lt.1 hx₀)
    intro y
    have hr : Relation.ReflTransGen G.Adj x₀ y := hc x₀ y
    induction hr with
    | refl => exact htop
    | tail _ hab ih => exact divLAP_top_of_adj G hsimple hdeg σ v hv ((hsymm _ _).1 hab) ih

/-- `t.LAP` (ii) (line 145). -/
theorem divOdometerLim_isLeast (hsimple : G.IsSimple) (hdeg : ∀ x, 1 ≤ G.deg x) (σ : V → ℝ) (hσ : G.DivStabilizes σ)
    (v : ℕ → V) (hv : IsThorough v) :
    (∀ x, G.divOdometerLim σ v x < ⊤) ∧ (fun x => (G.divOdometerLim σ v x).toReal) ∈ G.divF σ ∧
      ∀ f ∈ G.divF σ, ∀ x, (G.divOdometerLim σ v x).toReal ≤ f x := by
  obtain ⟨g, hgthor, hgfin⟩ := hσ
  have hgF : (fun x => (G.divOdometerLim σ g x).toReal) ∈ G.divF σ :=
    G.toReal_divOdometerLim_mem_divF hsimple hdeg σ g hgthor hgfin
  -- Part (i) with `f = g` gives a finite odometer for `v`.
  have hfin : ∀ x, G.divOdometerLim σ v x < ⊤ := fun x =>
    lt_of_le_of_lt (G.divOdometerLim_le_of_mem_divF hdeg σ _ hgF v x) ENNReal.ofReal_lt_top
  refine ⟨hfin, G.toReal_divOdometerLim_mem_divF hsimple hdeg σ v hv hfin, fun f hf x => ?_⟩
  have h1 := G.divOdometerLim_le_of_mem_divF hdeg σ f hf v x
  exact ENNReal.toReal_le_of_le_ofReal (Pi.le_def.1 hf.1 x) h1

/-- `t.LAP` (iii) (line 151). -/
theorem divStabilizes_iff_nonempty (hsimple : G.IsSimple) (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) :
    G.DivStabilizes σ ↔ (G.divF σ).Nonempty := by
  have hdeg := one_le_deg_of_isStronglyConnected G hc
  constructor
  · intro hσ
    obtain ⟨v, hv, -⟩ := id hσ
    exact ⟨_, (G.divOdometerLim_isLeast hsimple hdeg σ hσ v hv).2.1⟩
  · rintro ⟨f, hf⟩
    haveI : Countable V := countable_of_isStronglyConnected G hc
    obtain ⟨v, hv⟩ := exists_isThorough (V := V)
    refine ⟨v, hv, fun x => ?_⟩
    exact lt_of_le_of_lt (G.divOdometerLim_le_of_mem_divF hdeg σ f hf v x) ENNReal.ofReal_lt_top

end LaplacianGrowth.Digraph
