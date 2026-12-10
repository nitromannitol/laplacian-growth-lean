import LaplacianGrowth.Divisible.RandomWalkRep
import LaplacianGrowth.Walk.StrongMarkov

/-!
# An optimal stopping time in the random walk representation (`x.rwrep-optimalstopping`)

`chapter-divisible-sandpile.tex` (book `65beea4`), exercise lines 1701-1719; solution `chapter-solutions.tex` lines
4883-4912. For `σ : V → ℝ`, `n ≥ 0` and simple random walk `(X_k)` from `x`, with `U_m = U_m^σ` the odometer of
parallel toppling and `B_k = ∑_{j < k} (σ(X_j) - 1) / deg(X_j)`, the time
`T_n^* = min {0 ≤ k ≤ n : U_{n-k}(X_k) = 0}` attains `max_{T ≤ n} E_x[B_T]`.

The solution's steps:
* `T_n^*` is a stopping time, at most `n` since `U_0 = 0` (lines 4884-4885): `optStop_exists`, `optStop_mem`,
  `optStop_isPathStoppingTime`.
* `M_k = B_k + U_{n-k}(X_k)` (lines 4886-4889): `optStopM`; for every `0 ≤ k < n`,
  `E_x[M_{k+1} | X_0, …, X_k] = B_k + (σ(X_k) - 1)/deg(X_k) + (1/deg(X_k)) ∑_{y∼X_k} U_{n-k-1}(y) ≤ M_k`
  (lines 4890-4899), in set-integral form over every event of `X_0, …, X_k`: `optStop_display`, from the Markov
  property at time `k` (`optStop_drift`) and the recursion of `l.recursion`; for `k < T_n^*` the positive part is
  positive and the inequality is an equality (lines 4900-4901): `optStop_mart_succ`, `optStop_rec`.
* hence `(M_{k ∧ T_n^*})_{k ≤ n}` is a martingale for the natural filtration `σ(X_0, …, X_k)` (lines 4901-4902):
  `optStopFiltration`, `optStop_martingale`; optional stopping gives `E_x[B_{T_n^*}] = M_0 = U_n(x)`
  (lines 4902-4910): `optStop_walkExp_mart` (the martingale property on the whole space) and `optStop_walkExp_eq`
  (at the bounded time `n`, `M_{T_n^*} = B_{T_n^*}` since `U_{n - T_n^*}(X_{T_n^*}) = 0`).
* `U_n(x) = max_{T ≤ n} E_x[B_T]` by `t.rwrep` (line 4911): `parallelOdometer_eq_max_walkExp`; `optStopTime_optimal`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} (G : Digraph V)

/-- The time `T_n^* = min {0 ≤ k ≤ n : U_{n-k}^σ(p_k) = 0}` of a path `p` (exercise lines 1713-1715). -/
noncomputable def optStopTime (σ : V → ℝ) (n : ℕ) (p : ℕ → V) : ℕ :=
  sInf {k | k ≤ n ∧ G.parallelOdometer σ (n - k) (p k) = 0}

/-- The payoff `B_k = ∑_{j < k} (σ(p_j) - 1) / deg(p_j)` (exercise line 1708). -/
noncomputable def optStopPayoff (σ : V → ℝ) (k : ℕ) (p : ℕ → V) : ℝ :=
  ∑ j ∈ Finset.range k, (σ (p j) - 1) / G.deg (p j)

/-- The stopped process `M_{k ∧ T_n^*}`, with `M_k = B_k + U_{n-k}^σ(p_k)` (solution line 4887). -/
noncomputable def optStopMart (σ : V → ℝ) (n k : ℕ) (p : ℕ → V) : ℝ :=
  G.optStopPayoff σ (min k (G.optStopTime σ n p)) p +
    G.parallelOdometer σ (n - min k (G.optStopTime σ n p)) (p (min k (G.optStopTime σ n p)))

/-- `U_0^σ = 0`, so `k = n` is in the set defining `T_n^*` (solution line 4885). -/
theorem optStop_exists (σ : V → ℝ) (n : ℕ) (p : ℕ → V) : ∃ k ≤ n, G.parallelOdometer σ (n - k) (p k) = 0 :=
  ⟨n, le_rfl, by simp [parallelOdometer]⟩

/-- `T_n^* ≤ n` and `U_{n - T_n^*}(p_{T_n^*}) = 0` (solution line 4885). -/
theorem optStop_mem (σ : V → ℝ) (n : ℕ) (p : ℕ → V) :
    G.optStopTime σ n p ≤ n ∧ G.parallelOdometer σ (n - G.optStopTime σ n p) (p (G.optStopTime σ n p)) = 0 := by
  obtain ⟨k, hk, h⟩ := G.optStop_exists σ n p
  have hne : Set.Nonempty {k | k ≤ n ∧ G.parallelOdometer σ (n - k) (p k) = 0} := ⟨k, hk, h⟩
  exact Nat.sInf_mem hne

theorem optStop_le_of (σ : V → ℝ) (n : ℕ) (p : ℕ → V) {k : ℕ} (hk : k ≤ n)
    (h : G.parallelOdometer σ (n - k) (p k) = 0) : G.optStopTime σ n p ≤ k := by
  unfold optStopTime
  exact Nat.sInf_le ⟨hk, h⟩

/-- Before `T_n^*` the odometer `U_{n-k}(p_k)` is positive. -/
theorem optStop_pos_of_lt (σ : V → ℝ) (n : ℕ) (p : ℕ → V) {k : ℕ} (hk : k < G.optStopTime σ n p) :
    0 < G.parallelOdometer σ (n - k) (p k) := by
  have hkn : k ≤ n := (hk.trans_le (G.optStop_mem σ n p).1).le
  have hne : G.parallelOdometer σ (n - k) (p k) ≠ 0 := fun h => Nat.notMem_of_lt_sInf hk ⟨hkn, h⟩
  have h0 : (0 : ℝ) ≤ G.parallelOdometer σ (n - k) (p k) := G.parallelOdometer_nonneg σ (n - k) (p k)
  exact lt_of_le_of_ne h0 (Ne.symm hne)

/-- `T_n^*` is a stopping time for the natural filtration of the walk (solution line 4884). -/
theorem optStop_isPathStoppingTime (σ : V → ℝ) (n : ℕ) : IsPathStoppingTime (G.optStopTime σ n) := by
  intro p p' k hk hpp
  have hmem := G.optStop_mem σ n p
  rw [hk] at hmem
  refine le_antisymm (G.optStop_le_of σ n p' hmem.1 (by rw [← hpp k le_rfl]; exact hmem.2)) ?_
  by_contra hlt
  push Not at hlt
  have hmem' := G.optStop_mem σ n p'
  have hle : G.optStopTime σ n p ≤ G.optStopTime σ n p' :=
    G.optStop_le_of σ n p (hlt.le.trans hmem.1) (by rw [hpp _ hlt.le]; exact hmem'.2)
  omega

/-- `T_n^*` is decided by the first `n + 1` positions. -/
theorem optStop_eq_of_prefix (σ : V → ℝ) (n : ℕ) (p p' : ℕ → V) (h : ∀ j ≤ n, p j = p' j) :
    G.optStopTime σ n p = G.optStopTime σ n p' :=
  (G.optStop_isPathStoppingTime σ n p p' _ rfl fun j hj => h j (hj.trans (G.optStop_mem σ n p).1)).symm

/-- The increment of the stopped process: `M_{(k+1) ∧ T} - M_{k ∧ T} = 1_{k < T} (M_{k+1} - M_k)`. -/
theorem optStop_mart_succ (σ : V → ℝ) (n k : ℕ) (p : ℕ → V) :
    G.optStopMart σ n (k + 1) p = G.optStopMart σ n k p +
      if k < G.optStopTime σ n p then
        (σ (p k) - 1) / G.deg (p k) + G.parallelOdometer σ (n - (k + 1)) (p (k + 1)) -
          G.parallelOdometer σ (n - k) (p k)
      else 0 := by
  unfold optStopMart
  split_ifs with h
  · rw [min_eq_left (Nat.succ_le_of_lt h), min_eq_left h.le]
    unfold optStopPayoff
    rw [Finset.sum_range_succ]
    ring
  · push Not at h
    rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ k))]
    ring

/-- The process `M_k = B_k + U_{n-k}^σ(p_k)` of solution lines 4886-4889 (book `65beea4`), not stopped. -/
noncomputable def optStopM (σ : V → ℝ) (n k : ℕ) (p : ℕ → V) : ℝ :=
  G.optStopPayoff σ k p + G.parallelOdometer σ (n - k) (p k)

/-- `B_k` is decided by `p_0, …, p_{k-1}`. -/
theorem optStopPayoff_eq_of_prefix (σ : V → ℝ) (k : ℕ) (p p' : ℕ → V) (h : ∀ j < k, p j = p' j) :
    G.optStopPayoff σ k p = G.optStopPayoff σ k p' :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.1 hj)]

/-- The recursion `eq:bellman0` of `l.recursion` with a positive positive part, for `k < T_n^*` (solution lines
4890-4899): `B_{k+1} - B_k - U_{n-k}(X_k) = -(1 / deg X_k) ∑_{y ∼ X_k} U_{n-k-1}(y)`. -/
theorem optStop_rec (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n k : ℕ) (p : ℕ → V)
    (hk : k < G.optStopTime σ n p) (hkn : k < n) :
    (σ (p k) - 1) / G.deg (p k) - G.parallelOdometer σ (n - k) (p k) =
      -((∑ i : Fin (G.deg (p k)), G.parallelOdometer σ (n - (k + 1)) (G.head (p k) i)) / G.deg (p k)) := by
  have hpos := G.optStop_pos_of_lt σ n p hk
  have hnk : n - (k + 1) + 1 = n - k := by omega
  have hrec := G.parallelOdometer_succ_eq_posPart hdeg σ (n - (k + 1)) (p k)
  rw [hnk] at hrec
  rw [hrec] at hpos ⊢
  rw [max_eq_left (lt_max_iff.1 hpos |>.resolve_right (lt_irrefl 0)).le]
  ring

/-- Appending an edge to a path of `k` steps. -/
theorem optStop_reachesIn_snoc : ∀ {k : ℕ} {x y w : V}, G.ReachesIn k x y → G.Adj y w → G.ReachesIn (k + 1) x w := by
  intro k x y w h hyw
  induction h with
  | refl v => exact Digraph.ReachesIn.step hyw (Digraph.ReachesIn.refl w)
  | step hvw _ ih => exact Digraph.ReachesIn.step hvw (ih hyw)

section Expect

variable [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V]

/-- A function of the first `N + 1` positions of the walk from `x` is integrable: these positions take finitely many
values. -/
theorem optStop_integrable (hdeg : ∀ v, 1 ≤ G.deg v) (x : V) (N : ℕ) (Φ : (ℕ → V) → ℝ)
    (hΦ : ∀ p p', (∀ j ≤ N, p j = p' j) → Φ p = Φ p') :
    Integrable (fun ω => Φ (G.walkPath x ω)) driverLaw := by
  classical
  let pre : (ℕ → V) → (Fin (N + 1) → V) := fun p j => p j
  let extd : (Fin (N + 1) → V) → (ℕ → V) := fun q j => if h : j < N + 1 then q ⟨j, h⟩ else x
  have hpe : ∀ p, Φ p = Φ (extd (pre p)) := fun p => hΦ _ _ fun j hj => by
    have hj' : j < N + 1 := by omega
    show p j = (if h : j < N + 1 then pre p ⟨j, h⟩ else x)
    rw [dif_pos hj']
  have hpre : Measurable pre := measurable_pi_lambda _ fun j => measurable_pi_apply _
  have hm : Measurable fun ω => Φ (G.walkPath x ω) := by
    have : (fun ω => Φ (G.walkPath x ω)) = (fun q => Φ (extd q)) ∘ pre ∘ G.walkPath x :=
      funext fun ω => hpe _
    rw [this]
    exact (measurable_of_countable _).comp (hpre.comp (measurable_walkPath G x))
  have hQ : (Set.pi Set.univ fun _ : Fin (N + 1) => G.ballOut x N).Finite :=
    Set.Finite.pi fun _ => G.rwRep_ball_finite x N
  obtain ⟨C, hC⟩ := (hQ.image fun q => |Φ (extd q)|).bddAbove
  refine Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, hpe]
  exact hC ⟨pre (G.walkPath x ω), fun j _ => G.rwRep_walkPath_mem_ball hdeg x ω (Nat.le_of_lt_succ j.2), rfl⟩

/-- The Markov property at time `k` on an event `{(X_0, …, X_k) ∈ E}`: there the expectation of `U_{n-k-1}(X_{k+1})`
is that of the average of `U_{n-k-1}` over the neighbours of `X_k` (solution lines 4893-4896, book `65beea4`, the
conditional expectation given `X_0, …, X_k`, in its set-integral form). -/
theorem optStop_drift (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n k : ℕ) (hkn : k < n) (x : V) (E : Set (ℕ → V))
    (hE : ∀ p p', (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E) (hEm : MeasurableSet {ω | G.walkPath x ω ∈ E}) :
    ∫ ω in {ω | G.walkPath x ω ∈ E}, G.parallelOdometer σ (n - (k + 1)) (G.walkPath x ω (k + 1)) ∂driverLaw =
      ∫ ω in {ω | G.walkPath x ω ∈ E}, (∑ i : Fin (G.deg (G.walkPath x ω k)),
        G.parallelOdometer σ (n - (k + 1)) (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k) ∂driverLaw := by
  classical
  set U' := G.parallelOdometer σ (n - (k + 1)) with hU'
  set S := G.ballOut x n with hS
  have hSf : S.Finite := G.rwRep_ball_finite x n
  set g : V → ℝ := S.indicator U' with hg
  have hgC : ∀ v, |g v| ≤ ∑ z ∈ hSf.toFinset, |U' z| := by
    intro v
    by_cases hv : v ∈ S
    · rw [hg, Set.indicator_of_mem hv]
      exact Finset.single_le_sum (f := fun z => |U' z|) (fun z _ => abs_nonneg _) (hSf.mem_toFinset.2 hv)
    · rw [hg, Set.indicator_of_notMem hv, abs_zero]
      exact Finset.sum_nonneg fun z _ => abs_nonneg _
  let F : (ℕ → V) → ℝ := fun p => g (p 1)
  have hFm : Measurable F := (measurable_of_countable g).comp (measurable_pi_apply 1)
  have hFC : ∀ p, |F p| ≤ ∑ z ∈ hSf.toFinset, |U' z| := fun p => hgC _
  -- the event `{(X_0, …, X_k) ∈ E}` is decided by the first `k + 1` positions
  have hE' : ∀ p p' (m : ℕ), ((fun _ => (k : ℕ∞)) p : ℕ∞) = m → (∀ j ≤ m, p j = p' j) → p ∈ E → p' ∈ E := by
    intro p p' m hm hpp hp
    have hm' : (k : ℕ∞) = m := hm
    have hkm : k = m := by exact_mod_cast hm'
    subst hkm
    exact hE p p' hpp hp
  have hT : IsPathStoppingTimeENat (fun _ : ℕ → V => (k : ℕ∞)) := fun _ _ _ h _ => h
  have hSM := G.integral_strongMarkov x hT E hE' F hFm _ hFC
  simp only [ENat.coe_lt_top, and_true, ENat.toNat_coe] at hSM
  set A : Set (ℕ → ℝ) := {ω | G.walkPath x ω ∈ E} with hA
  have hAm : MeasurableSet A := hEm
  -- `E_y[F] = (1 / deg y) ∑_{w ∼ y} g(w)`
  have hwalk : ∀ y : V, G.walkExp y F = (G.deg y : ℝ)⁻¹ * ∑ i : Fin (G.deg y), g (G.head y i) := by
    intro y
    rw [G.walkExp_firstStep y (hdeg y) F hFm _ hFC]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [walkExp, F, seqCons, walkPath]
  -- the average over the neighbours of `X_k`, which lie within `n` steps of `x`
  have havg : ∀ ω, G.walkExp (G.walkPath x ω k) F =
      (∑ i : Fin (G.deg (G.walkPath x ω k)), U' (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k) := by
    intro ω
    rw [hwalk, div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Set.indicator_of_mem ?_ U'
    exact ⟨k + 1, hkn, G.optStop_reachesIn_snoc (G.rwRep_reachesIn_walkPath hdeg k x ω) ⟨i, rfl⟩⟩
  have hnext : ∀ ω, F (fun i => G.walkPath x ω (k + i)) = U' (G.walkPath x ω (k + 1)) := fun ω =>
    Set.indicator_of_mem (G.rwRep_walkPath_mem_ball hdeg x ω hkn) U'
  calc ∫ ω in A, U' (G.walkPath x ω (k + 1)) ∂driverLaw
      = ∫ ω in A, F (fun i => G.walkPath x ω (k + i)) ∂driverLaw :=
        setIntegral_congr_fun hAm fun ω _ => (hnext ω).symm
    _ = ∫ ω in A, G.walkExp (G.walkPath x ω k) F ∂driverLaw := hSM
    _ = _ := setIntegral_congr_fun hAm fun ω _ => havg ω

/-- Solution lines 4890-4899 (book `65beea4`), for every `0 ≤ k < n`:
`E_x[M_{k+1} | X_0, …, X_k] = B_k + (σ(X_k) - 1)/deg(X_k) + (1/deg(X_k)) ∑_{y∼X_k} U_{n-k-1}(y) ≤ M_k`, with the
conditional expectation in its set-integral form: over every event `{(X_0, …, X_k) ∈ E}` the integral of `M_{k+1}`
equals that of the middle term (the Markov property, `optStop_drift`), which is at most that of `M_k` (the recursion
`eq:bellman0` of `l.recursion`, `parallelOdometer_succ_eq_posPart`: a positive part is at least its argument). -/
theorem optStop_display (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n k : ℕ) (hkn : k < n) (x : V) (E : Set (ℕ → V))
    (hE : ∀ p p', (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E) (hEm : MeasurableSet {ω | G.walkPath x ω ∈ E}) :
    ∫ ω in {ω | G.walkPath x ω ∈ E}, G.optStopM σ n (k + 1) (G.walkPath x ω) ∂driverLaw =
        ∫ ω in {ω | G.walkPath x ω ∈ E}, (G.optStopPayoff σ k (G.walkPath x ω) +
          (σ (G.walkPath x ω k) - 1) / G.deg (G.walkPath x ω k) +
          (∑ i : Fin (G.deg (G.walkPath x ω k)),
            G.parallelOdometer σ (n - (k + 1)) (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k)) ∂driverLaw ∧
      ∫ ω in {ω | G.walkPath x ω ∈ E}, (G.optStopPayoff σ k (G.walkPath x ω) +
          (σ (G.walkPath x ω k) - 1) / G.deg (G.walkPath x ω k) +
          (∑ i : Fin (G.deg (G.walkPath x ω k)),
            G.parallelOdometer σ (n - (k + 1)) (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k)) ∂driverLaw ≤
        ∫ ω in {ω | G.walkPath x ω ∈ E}, G.optStopM σ n k (G.walkPath x ω) ∂driverLaw := by
  have hC : Integrable (fun ω => G.optStopPayoff σ k (G.walkPath x ω) +
      (σ (G.walkPath x ω k) - 1) / G.deg (G.walkPath x ω k)) driverLaw :=
    G.optStop_integrable hdeg x n (fun p => G.optStopPayoff σ k p + (σ (p k) - 1) / G.deg (p k)) fun p p' h => by
      rw [G.optStopPayoff_eq_of_prefix σ k p p' fun j hj => h j (by omega), h k hkn.le]
  have hA : Integrable (fun ω => (∑ i : Fin (G.deg (G.walkPath x ω k)),
      G.parallelOdometer σ (n - (k + 1)) (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k)) driverLaw :=
    G.optStop_integrable hdeg x n (fun p => (∑ i : Fin (G.deg (p k)),
      G.parallelOdometer σ (n - (k + 1)) (G.head (p k) i)) / G.deg (p k)) fun p p' h => by rw [h k hkn.le]
  have hU : Integrable (fun ω => G.parallelOdometer σ (n - (k + 1)) (G.walkPath x ω (k + 1))) driverLaw :=
    G.optStop_integrable hdeg x n (fun p => G.parallelOdometer σ (n - (k + 1)) (p (k + 1))) fun p p' h => by
      rw [h (k + 1) hkn]
  have hM0 : Integrable (fun ω => G.optStopM σ n k (G.walkPath x ω)) driverLaw :=
    G.optStop_integrable hdeg x n (G.optStopM σ n k) fun p p' h => by
      unfold optStopM
      rw [G.optStopPayoff_eq_of_prefix σ k p p' fun j hj => h j (by omega), h k hkn.le]
  constructor
  · have hpt : ∀ ω, G.optStopM σ n (k + 1) (G.walkPath x ω) = (G.optStopPayoff σ k (G.walkPath x ω) +
        (σ (G.walkPath x ω k) - 1) / G.deg (G.walkPath x ω k)) +
          G.parallelOdometer σ (n - (k + 1)) (G.walkPath x ω (k + 1)) := fun ω => by
      unfold optStopM optStopPayoff
      rw [Finset.sum_range_succ]
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add hC.integrableOn hU.integrableOn,
      G.optStop_drift hdeg σ n k hkn x E hE hEm, integral_add hC.integrableOn hA.integrableOn]
  · refine setIntegral_mono_on (hC.add hA).integrableOn hM0.integrableOn hEm fun ω _ => ?_
    have hnk : n - (k + 1) + 1 = n - k := by omega
    have hrec := G.parallelOdometer_succ_eq_posPart hdeg σ (n - (k + 1)) (G.walkPath x ω k)
    rw [hnk] at hrec
    have := le_max_left ((∑ i : Fin (G.deg (G.walkPath x ω k)),
      G.parallelOdometer σ (n - (k + 1)) (G.head (G.walkPath x ω k) i)) / G.deg (G.walkPath x ω k) +
        (σ (G.walkPath x ω k) - 1) / G.deg (G.walkPath x ω k)) 0
    show _ ≤ G.optStopPayoff σ k (G.walkPath x ω) + G.parallelOdometer σ (n - k) (G.walkPath x ω k)
    rw [hrec]
    linarith

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The stopped process at time `k` is decided by `X_0, …, X_k`, since `T_n^*` is a stopping time. -/
theorem optStopMart_eq_of_prefix (σ : V → ℝ) (n k : ℕ) (p p' : ℕ → V) (h : ∀ j ≤ k, p j = p' j) :
    G.optStopMart σ n k p = G.optStopMart σ n k p' := by
  have hT : min k (G.optStopTime σ n p) = min k (G.optStopTime σ n p') := by
    rcases le_or_gt (G.optStopTime σ n p) k with h1 | h1
    · rw [G.optStop_isPathStoppingTime σ n p p' _ rfl fun j hj => h j (hj.trans h1)]
    · rcases le_or_gt (G.optStopTime σ n p') k with h2 | h2
      · have := G.optStop_isPathStoppingTime σ n p' p _ rfl fun j hj => (h j (hj.trans h2)).symm
        omega
      · rw [min_eq_left h1.le, min_eq_left h2.le]
  have hm : min k (G.optStopTime σ n p) ≤ k := min_le_left _ _
  unfold optStopMart optStopPayoff
  rw [← hT, h _ hm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [h j (le_of_lt ((Finset.mem_range.1 hj).trans_le hm))]

/-- The positions `(X_0, …, X_k)` of the walk from `x`. -/
noncomputable def optStopPrefix (x : V) (k : ℕ) (ω : ℕ → ℝ) : Fin (k + 1) → V := fun j => G.walkPath x ω j

omit [MeasurableSingletonClass V] [Countable V] in
theorem measurable_optStopPrefix (x : V) (k : ℕ) : Measurable (G.optStopPrefix x k) :=
  measurable_pi_lambda _ fun j => (measurable_pi_apply (j : ℕ)).comp (measurable_walkPath G x)

/-- The natural filtration `σ(X_0, …, X_k)` of the walk from `x` (solution line 4893, book `65beea4`: the conditioning
on `X_0, …, X_k`). -/
noncomputable def optStopFiltration (x : V) : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) where
  seq k := MeasurableSpace.comap (G.optStopPrefix x k) inferInstance
  mono' := fun k j hkj => by
    have hm : Measurable[MeasurableSpace.comap (G.optStopPrefix x j) inferInstance] (G.optStopPrefix x k) := by
      have h : G.optStopPrefix x k = (fun q : Fin (j + 1) → V => fun i : Fin (k + 1) =>
          q ⟨i, lt_of_lt_of_le i.2 (Nat.succ_le_succ hkj)⟩) ∘ G.optStopPrefix x j := by
        funext ω i
        rfl
      rw [h]
      exact (measurable_pi_lambda _ fun i => measurable_pi_apply _).comp (comap_measurable _)
    exact hm.comap_le
  le' := fun k => (G.measurable_optStopPrefix x k).comap_le

/-- Solution lines 4890-4902 (book `65beea4`): "Hence `(M_{k∧T_n^*})_{0≤k≤n}` is a martingale", for the natural
filtration `σ(X_0, …, X_k)` of the walk (`optStopFiltration`); after time `n` the process is constant (`T_n^* ≤ n`).
For an event `s` of `X_0, …, X_k` with `k < n`, `∫_s M_{(k+1)∧T} - ∫_s M_{k∧T} = ∫_{s ∩ {k<T}} (M_{k+1} - M_k)`;
by the display of lines 4893-4899 (`optStop_display`, on the event `s ∩ {k < T}` of `X_0, …, X_k`) this is
`∫_{s ∩ {k<T}}` of the middle term minus `M_k`, which vanishes since for `k < T_n^*` the positive part in the recursion
is positive and the inequality is an equality (lines 4900-4901, `optStop_rec`). -/
theorem optStop_martingale (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ) (x : V) :
    Martingale (fun k ω => G.optStopMart σ n k (G.walkPath x ω)) (G.optStopFiltration x) driverLaw := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  classical
  let ext : ∀ k : ℕ, (Fin (k + 1) → V) → (ℕ → V) := fun k q j => if h : j < k + 1 then q ⟨j, h⟩ else x
  have hext : ∀ k ω, G.optStopMart σ n k (G.walkPath x ω) =
      G.optStopMart σ n k (ext k (G.optStopPrefix x k ω)) := fun k ω =>
    G.optStopMart_eq_of_prefix σ n k _ _ fun j hj => by
      show G.walkPath x ω j = (if h : j < k + 1 then G.walkPath x ω j else x)
      rw [dif_pos (by omega)]
  have hint : ∀ k, Integrable (fun ω => G.optStopMart σ n k (G.walkPath x ω)) driverLaw := fun k =>
    G.optStop_integrable hdeg x k (G.optStopMart σ n k) fun p p' h => G.optStopMart_eq_of_prefix σ n k p p' h
  refine martingale_of_setIntegral_eq_succ (fun k => ?_) hint (fun k s hs => ?_)
  · have hm : Measurable[G.optStopFiltration x k] (fun ω => G.optStopMart σ n k (G.walkPath x ω)) := by
      have : (fun ω => G.optStopMart σ n k (G.walkPath x ω)) =
          (fun q => G.optStopMart σ n k (ext k q)) ∘ G.optStopPrefix x k := funext (hext k)
      rw [this]
      exact (measurable_of_countable _).comp (comap_measurable _)
    exact hm.stronglyMeasurable
  · obtain ⟨B, hB, rfl⟩ := hs
    set E : Set (ℕ → V) := {p | (fun j : Fin (k + 1) => p j) ∈ B} with hEdef
    have hsE : G.optStopPrefix x k ⁻¹' B = {ω | G.walkPath x ω ∈ E} := rfl
    have hEm : MeasurableSet {ω | G.walkPath x ω ∈ E} := G.measurable_optStopPrefix x k hB
    have hE : ∀ p p', (∀ j ≤ k, p j = p' j) → p ∈ E → p' ∈ E := fun p p' h hp => by
      have e : (fun j : Fin (k + 1) => p' j) = (fun j : Fin (k + 1) => p j) :=
        funext fun j => (h j (Nat.le_of_lt_succ j.2)).symm
      show (fun j : Fin (k + 1) => p' j) ∈ B
      rw [e]
      exact hp
    rw [hsE]
    show ∫ ω in {ω | G.walkPath x ω ∈ E}, G.optStopMart σ n k (G.walkPath x ω) ∂driverLaw =
      ∫ ω in {ω | G.walkPath x ω ∈ E}, G.optStopMart σ n (k + 1) (G.walkPath x ω) ∂driverLaw
    by_cases hkn : k < n
    · set incr : (ℕ → ℝ) → ℝ := fun ω => if k < G.optStopTime σ n (G.walkPath x ω) then
          G.optStopM σ n (k + 1) (G.walkPath x ω) - G.optStopM σ n k (G.walkPath x ω) else 0 with hincr
      have hpt : ∀ ω, G.optStopMart σ n (k + 1) (G.walkPath x ω) =
          G.optStopMart σ n k (G.walkPath x ω) + incr ω := by
        intro ω
        rw [G.optStop_mart_succ σ n k]
        simp only [hincr]
        congr 1
        split_ifs
        · unfold optStopM optStopPayoff
          rw [Finset.sum_range_succ]
          ring
        · rfl
      have hiM : ∀ m ≤ n, Integrable (fun ω => G.optStopM σ n m (G.walkPath x ω)) driverLaw := fun m hm =>
        G.optStop_integrable hdeg x n (G.optStopM σ n m) fun p p' h => by
          unfold optStopM
          rw [G.optStopPayoff_eq_of_prefix σ m p p' fun j hj => h j (by omega), h m hm]
      have hi2 : Integrable incr driverLaw :=
        G.optStop_integrable hdeg x n (fun p => if k < G.optStopTime σ n p then
            G.optStopM σ n (k + 1) p - G.optStopM σ n k p else 0) fun p p' h => by
          unfold optStopM
          rw [G.optStop_eq_of_prefix σ n p p' h, h (k + 1) hkn, h k hkn.le,
            G.optStopPayoff_eq_of_prefix σ k p p' fun j hj => h j (by omega),
            G.optStopPayoff_eq_of_prefix σ (k + 1) p p' fun j hj => h j (by omega)]
      -- the event `{(X_0, …, X_k) ∈ E} ∩ {k < T_n^*}` is decided by `X_0, …, X_k`
      set E' : Set (ℕ → V) := {p | p ∈ E ∧ k < G.optStopTime σ n p} with hE'def
      have hE' : ∀ p p', (∀ j ≤ k, p j = p' j) → p ∈ E' → p' ∈ E' := fun p p' hpp hp => by
        refine ⟨hE p p' hpp hp.1, ?_⟩
        show k < G.optStopTime σ n p'
        by_contra hle
        push Not at hle
        have := G.optStop_isPathStoppingTime σ n p' p _ rfl fun j hj => (hpp j (hj.trans hle)).symm
        exact absurd hp.2 (by show ¬ k < G.optStopTime σ n p; omega)
      have hEm' : MeasurableSet {ω | G.walkPath x ω ∈ E'} :=
        hEm.inter (measurableSet_lt measurable_const
          ((rwRep_measurable_stopping (G.optStop_isPathStoppingTime σ n)).comp (measurable_walkPath G x)))
      -- the display of lines 4893-4899 on that event, where its inequality is an equality (lines 4900-4901)
      have h0 : ∫ ω in {ω | G.walkPath x ω ∈ E}, incr ω ∂driverLaw = 0 := by
        rw [← integral_indicator hEm]
        have e : {ω | G.walkPath x ω ∈ E}.indicator incr = {ω | G.walkPath x ω ∈ E'}.indicator
            fun ω => G.optStopM σ n (k + 1) (G.walkPath x ω) - G.optStopM σ n k (G.walkPath x ω) := by
          funext ω
          by_cases h1 : G.walkPath x ω ∈ E
          · rw [Set.indicator_of_mem (show ω ∈ {ω | G.walkPath x ω ∈ E} from h1), hincr]
            beta_reduce
            by_cases h2 : k < G.optStopTime σ n (G.walkPath x ω)
            · rw [if_pos h2, Set.indicator_of_mem (show ω ∈ {ω | G.walkPath x ω ∈ E'} from ⟨h1, h2⟩)]
            · rw [if_neg h2, Set.indicator_of_notMem (show ω ∉ {ω | G.walkPath x ω ∈ E'} from
                fun h => h2 h.2)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | G.walkPath x ω ∈ E} from h1),
              Set.indicator_of_notMem (show ω ∉ {ω | G.walkPath x ω ∈ E'} from fun h => h1 h.1)]
        rw [e, integral_indicator hEm', integral_sub (hiM (k + 1) hkn).integrableOn (hiM k hkn.le).integrableOn,
          (G.optStop_display hdeg σ n k hkn x E' hE' hEm').1, sub_eq_zero]
        refine setIntegral_congr_fun hEm' fun ω hω => ?_
        have := G.optStop_rec hdeg σ n k (G.walkPath x ω) hω.2 hkn
        show _ = G.optStopPayoff σ k (G.walkPath x ω) + G.parallelOdometer σ (n - k) (G.walkPath x ω k)
        linarith
      rw [integral_congr_ae (ae_of_all _ hpt), integral_add (hint k).integrableOn hi2.integrableOn, h0, add_zero]
    · -- after time `n`: `T_n^* ≤ n ≤ k`, so the process is constant
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      have hT := (G.optStop_mem σ n (G.walkPath x ω)).1
      show G.optStopMart σ n k (G.walkPath x ω) = G.optStopMart σ n (k + 1) (G.walkPath x ω)
      rw [G.optStop_mart_succ σ n k, if_neg (by omega), add_zero]

/-- The stopped process `M_{k ∧ T_n^*}` has constant expectation `M_0 = U_n(x)`: the martingale property
(`optStop_martingale`) on the whole space. -/
theorem optStop_walkExp_mart (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ) (x : V) :
    ∀ k ≤ n, G.walkExp x (G.optStopMart σ n k) = G.parallelOdometer σ n x := by
  intro k _
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have h0 : G.walkExp x (G.optStopMart σ n 0) = G.parallelOdometer σ n x := by
    simp [walkExp, optStopMart, optStopPayoff, walkPath]
  have h := (G.optStop_martingale hdeg σ n x).setIntegral_eq (Nat.zero_le k) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  unfold walkExp at h0 ⊢
  rw [← h]
  exact h0

/-- Optional stopping (solution lines 4902-4910, book `65beea4`): for the martingale `M_{k ∧ T_n^*}` at the bounded
time `n` (`optStop_walkExp_mart`), and since `U_{n-T_n^*}(X_{T_n^*}) = 0`,
`E_x[B_{T_n^*}] = E_x[M_{T_n^*}] = M_0 = U_n^σ(x)`. -/
theorem optStop_walkExp_eq (hdeg : ∀ v, 1 ≤ G.deg v) (σ : V → ℝ) (n : ℕ) (x : V) :
    G.walkExp x (fun p => ∑ k ∈ Finset.range (G.optStopTime σ n p), (σ (p k) - 1) / G.deg (p k)) =
      G.parallelOdometer σ n x := by
  rw [← G.optStop_walkExp_mart hdeg σ n x n le_rfl]
  congr 1
  funext p
  unfold optStopMart optStopPayoff
  have h := G.optStop_mem σ n p
  rw [min_eq_right h.1, h.2, add_zero]

end Expect

/-- `x.rwrep-optimalstopping`: `T_n^*` is a stopping time bounded by `n`, and `E_x[B_T] ≤ E_x[B_{T_n^*}]` for every
stopping time `T ≤ n`, since `E_x[B_{T_n^*}] = U_n^σ(x) = max_{T ≤ n} E_x[B_T]` (solution line 4911, `t.rwrep`). -/
theorem optStopTime_optimal (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ) (x : V) (n : ℕ) :
    (∀ p : ℕ → V, ∃ k ≤ n, G.parallelOdometer σ (n - k) (p k) = 0) ∧
      IsPathStoppingTime (G.optStopTime σ n) ∧ (∀ p, G.optStopTime σ n p ≤ n) ∧
      ∀ T : (ℕ → V) → ℕ, IsPathStoppingTime T → (∀ p, T p ≤ n) →
        G.walkExp x (fun p => ∑ k ∈ Finset.range (T p), (σ (p k) - 1) / G.deg (p k)) ≤
          G.walkExp x (fun p => ∑ k ∈ Finset.range (G.optStopTime σ n p), (σ (p k) - 1) / G.deg (p k)) := by
  have hdeg : ∀ v, 1 ≤ G.deg v := one_le_deg_of_isStronglyConnected G hc
  haveI := countable_of_isStronglyConnected G hc
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  refine ⟨G.optStop_exists σ n, G.optStop_isPathStoppingTime σ n, fun p => (G.optStop_mem σ n p).1,
    fun T hT hTn => ?_⟩
  rw [G.optStop_walkExp_eq hdeg σ n x]
  exact (G.parallelOdometer_eq_max_walkExp hc σ x n).2 T hT hTn


end LaplacianGrowth.Digraph
