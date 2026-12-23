import LaplacianGrowth.Growth.IDLA.CubeDeathShell
import LaplacianGrowth.Growth.IDLA.Log.Defs

/-!
Pieces IL8 (the product of the trials) and IL9a (the trials and the settling site), cut into lemmas.

The lemmas are statements only (`def ... : Prop`). The theorems at the end of each part derive IL8 and IL9a from
them. Library files are named relative to `LaplacianGrowth/`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLALog

variable {d : ℕ}

/-! ## IL8: the product of the trials has mean at most one -/

/-- **A1.** One step and the whole product are measurable in the path. -/
def LogMeasurableTrials (d : ℕ) : Prop :=
  ∀ (k : ℕ) (O : Set (Fin d → ℤ)),
    (∀ (s : ℕ × ℕ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞), Measurable F → Measurable (logStep d k O s F)) ∧
    ∀ L : List (ℕ × ℕ), Measurable (logTrials d k O L)
/-
Route: `logAfter A` is measurable, because `(hitTime A p).toNat` takes countably many values
(`measurable_from_prod_countable_left`, as in `measurable_exitSite`). The set of `logSuccess` is measurable as a
comparison of two hitting times. So `logStep` preserves measurability. Then induction on `L` with `logTrials_cons`;
the set of `logReached` is measurable in the same way.
Library: `Digraph.measurable_hitTime` (Walk/HitTime.lean:139), `measurable_exitSite` as a model
(Growth/IDLA/Defs.lean:209), `Measurable.ite`, Mathlib.
Size 60.
-/

/-- **A2.** From a site of the middle level of a sparse shell, a trial succeeds with probability at most `1/16`. -/
def LogSuccessBound (d : ℕ) : Prop :=
  ∀ h₀ : ℕ, LogShellBound d h₀ → ∀ (k : ℕ) (s : ℕ × ℕ), h₀ ≤ s.2 → s.1 + s.2 ≤ k → ∀ O : Set (Fin d → ℤ),
    ((O ∩ logShellAt d k s).ncard : ℝ) ≤ unitBallVolume d / 4 ^ (d + 2) * (s.2 : ℝ) ^ d → ∀ y ∈ logMid d k s,
      driverLaw {ω | logSuccess d k O s ((zd d).walkPath y ω)} ≤ 16⁻¹
/-
Route: `S := logShellAt d k s` is finite, so `O ∩ S` is a `Finset`. On success, `p n ∈ S` and `p n ∉ S \ O` for
`n < τ_{Sᶜ}`, so `p n ∈ O ∩ S`, and `p (τ_{Sᶜ}) ∉ S`. Hence `exitSite (O ∩ S) p ∉ S` (this holds for every path).
Apply `LogShellBound` with `L = 3k - j` and go from `toReal ≤ 1/16` to `ℝ≥0∞` (the measure is finite).
Library: `exitSite` (Growth/IDLA/Defs.lean:46), lemmas on `hitTime` (Walk/HitTime.lean), `ENNReal.ofReal_toReal`,
`measure_mono`, Mathlib.
Size 60.
-/

/-- **A3.** One trial from a given site, followed by a product `F` with mean at most one from every site. -/
def LogMiddleStep (d : ℕ) : Prop :=
  ∀ (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (y : Fin d → ℤ) (F : (ℕ → Fin d → ℤ) → ℝ≥0∞), Measurable F →
    (∀ z : Fin d → ℤ, ∫⁻ ω, F ((zd d).walkPath z ω) ∂driverLaw ≤ 1) →
      ∫⁻ ω, logStep d k O s F ((zd d).walkPath y ω) ∂driverLaw
        ≤ 4 * driverLaw {ω | logSuccess d k O s ((zd d).walkPath y ω)} + 2⁻¹
/-
Route: split the integral over the success set and its complement. On the complement the integrand is `1/2`. On the
success set use the strong Markov property with `T = hitTime Sᶜ` and `E = {q | logSuccess d k O s q}`: success
implies `T < ⊤`, and whether `q ∈ E` is decided by `q 0, …, q (T q)`. The inner integral is at most 1.
Library: `Digraph.lintegral_strongMarkov` (Walk/StrongMarkov.lean:213), `Digraph.isPathStoppingTimeENat_hitTime`
(Walk/StrongMarkov.lean:89), `lintegral_add_compl`, Mathlib.
Size 90.
-/

open Classical in
/-- **A4.** The walk up to the first visit of the middle level. -/
def LogFirstVisit (d : ℕ) : Prop :=
  ∀ (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ) (x : Fin d → ℤ) (G : (ℕ → Fin d → ℤ) → ℝ≥0∞), Measurable G →
    (∀ y ∈ logMid d k s, ∫⁻ ω, G ((zd d).walkPath y ω) ∂driverLaw ≤ 1) →
      ∫⁻ ω, (if logReached d k O s ((zd d).walkPath x ω)
        then G (logAfter (logMid d k s) ((zd d).walkPath x ω)) else 1) ∂driverLaw ≤ 1
/-
Route: strong Markov property with `T = hitTime (logMid d k s)` and `E = {p | T p ≤ hitTime Oᶜ p}`. `E` is decided
by the path up to `T p` (if `p` and `p'` agree up to `T p = n`, then `p' m ∈ O` for all `m < n`). The set
`{p ∈ E, T p < ⊤}` is the set of `logReached`, and `p (T p) ∈ logMid d k s` there. Off this set the integrand is 1,
and `driverLaw` is a probability measure.
Library: as for A3, and `Digraph.measurable_walkPath` (Walk/FirstStepIntegral.lean:28).
Size 80.
-/

/-- **A5.** The particles one after another: the walk of particle `i` is independent of the occupied set that it
finds. `Φ O' p` is the factor of a walk `p` when the occupied set is `O'`. -/
def LogParticles (d : ℕ) : Prop :=
  ∀ (O : Set (Fin d → ℤ)) (x : ℕ → Fin d → ℤ) (Φ : Set (Fin d → ℤ) → (ℕ → Fin d → ℤ) → ℝ≥0∞),
    (∀ F : Finset (Fin d → ℤ), Measurable (Φ (O ∪ ↑F))) → ∀ N : ℕ,
      Measurable (fun ω => ∏ i ∈ Finset.range N, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i))) ∧
      ((∀ (F : Finset (Fin d → ℤ)) (y : Fin d → ℤ), ∫⁻ u, Φ (O ∪ ↑F) ((zd d).walkPath y u) ∂driverLaw ≤ 1) →
        ∫⁻ ω, ∏ i ∈ Finset.range N, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) ∂walksLaw ≤ 1)
/-
Route: measurability: `releaseRun d O x ω i = O ∪ addedRun d O x ω i`, and `addedRun` is measurable with values in
the finite sets. The bound: induction on `N`; write the integral as an integral over the other walks of the integral
over the walk `u` of particle `N`. The first `N` factors and the occupied set do not depend on `u`.
Library: `IDLA.releaseRun_eq_union`, `IDLA.measurable_addedRun` (Growth/IDLA/Measurable.lean:41, 49),
`IDLA.lintegral_walksLaw_eq_update` (Growth/IDLA/CubeDeathShell.lean:404), `IDLA.releaseRun_congr`
(CubeDeathShell.lean:330), `Finset.prod_range_succ`.
Size 90.
-/

/-! ### Derivation of IL8 -/

theorem measurable_logTrials_of (h1 : LogMeasurableTrials d) (k : ℕ) (O : Set (Fin d → ℤ)) (L : List (ℕ × ℕ)) :
    Measurable (logTrials d k O L) :=
  (h1 k O).2 L

theorem measurable_logProd_of (h1 : LogMeasurableTrials d) (h5 : LogParticles d) (k : ℕ) (a : ℝ)
    (O : Set (Fin d → ℤ)) (x : ℕ → Fin d → ℤ) (L : List (ℕ × ℕ)) (N : ℕ) : Measurable (logProd d k a O x L N) := by
  classical
  let Φ : Set (Fin d → ℤ) → (ℕ → Fin d → ℤ) → ℝ≥0∞ := fun O' p =>
    if logGate d k a O' L then logTrials d k O' L p else 1
  have hΦ : ∀ F : Finset (Fin d → ℤ), Measurable (Φ (O ∪ ↑F)) := fun F => by
    by_cases hg : logGate d k a (O ∪ ↑F) L
    · simp only [Φ, if_pos hg]
      exact (h1 k _).2 L
    · simp only [Φ, if_neg hg]
      exact measurable_const
  have e : logProd d k a O x L N
      = fun ω => ∏ i ∈ Finset.range N, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) := by
    funext ω
    exact Finset.prod_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  rw [e]
  exact (h5 O x Φ hΦ N).1

/-- One walk, with the occupied set fixed and no shell too full: induction on the list. -/
theorem log_oneWalk_of (h1 : LogMeasurableTrials d) (h2 : LogSuccessBound d) (h3 : LogMiddleStep d)
    (h4 : LogFirstVisit d) (h₀ : ℕ) (hsh : LogShellBound d h₀) (k : ℕ) (O : Set (Fin d → ℤ)) (L : List (ℕ × ℕ))
    (hL : ∀ s ∈ L, h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k) (hg : logGate d k (unitBallVolume d / 4 ^ (d + 2)) O L)
    (x : Fin d → ℤ) : ∫⁻ ω, logTrials d k O L ((zd d).walkPath x ω) ∂driverLaw ≤ 1 := by
  classical
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  induction L generalizing x with
  | nil => simp [logTrials]
  | cons s rest ih =>
    have hs := hL s List.mem_cons_self
    have hrec : ∀ z, ∫⁻ ω, logTrials d k O rest ((zd d).walkPath z ω) ∂driverLaw ≤ 1 := fun z =>
      ih (fun t ht => hL t (List.mem_cons_of_mem _ ht)) (fun t ht => hg t (List.mem_cons_of_mem _ ht)) z
    have hm := (h1 k O).2 rest
    have hG := (h1 k O).1 s _ hm
    simp_rw [logTrials_cons]
    refine h4 k O s x (logStep d k O s (logTrials d k O rest)) hG (fun y hy => ?_)
    refine (h3 k O s y _ hm hrec).trans ?_
    have hP := h2 h₀ hsh k s hs.1 hs.2 O (hg s List.mem_cons_self) y hy
    calc 4 * driverLaw {ω | logSuccess d k O s ((zd d).walkPath y ω)} + 2⁻¹
        ≤ 4 * 16⁻¹ + 2⁻¹ := by gcongr
      _ ≤ 1 := by
          have h16 : (16 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by norm_num)
          have h2' : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by norm_num)
          have h4' : 4 * (16 : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) h16
          rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.2 ⟨h4', h2'⟩) ENNReal.one_ne_top,
            ENNReal.toReal_add h4' h2', ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_inv]
          norm_num

/-- **IL8** from A1-A5 and the statement of IL6. -/
theorem log_trials_of (h1 : LogMeasurableTrials d) (h2 : LogSuccessBound d) (h3 : LogMiddleStep d)
    (h4 : LogFirstVisit d) (h5 : LogParticles d) (_hd : 2 ≤ d) (h₀ : ℕ) (hsh : LogShellBound d h₀) (k : ℕ)
    (L : List (ℕ × ℕ)) (hL : ∀ s ∈ L, h₀ ≤ s.2 ∧ s.1 + s.2 ≤ k) (O : Set (Fin d → ℤ)) (_hO : O.Finite)
    (x : ℕ → Fin d → ℤ) (N : ℕ) :
    ∫⁻ ω, logProd d k (unitBallVolume d / 4 ^ (d + 2)) O x L N ω ∂walksLaw ≤ 1 := by
  classical
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set a : ℝ := unitBallVolume d / 4 ^ (d + 2) with ha
  let Φ : Set (Fin d → ℤ) → (ℕ → Fin d → ℤ) → ℝ≥0∞ := fun O' p =>
    if logGate d k a O' L then logTrials d k O' L p else 1
  have hΦ : ∀ F : Finset (Fin d → ℤ), Measurable (Φ (O ∪ ↑F)) := fun F => by
    by_cases hg : logGate d k a (O ∪ ↑F) L
    · simp only [Φ, if_pos hg]
      exact (h1 k _).2 L
    · simp only [Φ, if_neg hg]
      exact measurable_const
  have e : logProd d k a O x L N
      = fun ω => ∏ i ∈ Finset.range N, Φ (releaseRun d O x ω i) ((zd d).walkPath (x i) (ω i)) := by
    funext ω
    exact Finset.prod_congr rfl fun i _ => if_congr Iff.rfl rfl rfl
  rw [e]
  refine (h5 O x Φ hΦ N).2 fun F y => ?_
  by_cases hg : logGate d k a (O ∪ ↑F) L
  · simp only [Φ, if_pos hg]
    exact log_oneWalk_of h1 h2 h3 h4 h₀ hsh k _ L hL hg y
  · simp only [Φ, if_neg hg]
    simp

/-! ## IL9a: the trials and the settling site -/

/-- **B1.** A walk that starts no deeper than the shell `s` and settles at time `t`: if it settles past the shell,
the trial takes place; if the trial takes place and the walk does not settle in the shell, the trial succeeds. -/
def LogReach (d : ℕ) : Prop :=
  ∀ (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ), s.1 + s.2 ≤ k → ∀ p : ℕ → Fin d → ℤ,
    (∀ n, (zd d).Adj (p n) (p (n + 1))) → (∃ i, (3 * k - s.1 : ℤ) ≤ |p 0 i|) → ∀ t : ℕ,
      Digraph.hitTime Oᶜ p = t →
        (p t ∈ zdCube d 0 (3 * k - s.1 - s.2) → logReached d k O s p) ∧
        (logReached d k O s p → p t ∉ logShellAt d k s → logSuccess d k O s (logAfter (logMid d k s) p))
/-
Route: first part: one step changes each coordinate by at most 1, so the largest `|p n i|` changes by at most 1. It
is at least `3k - j` at time 0 and at most `3k - j - h` at time `t`, so at some `n ≤ t` it equals
`3k - j - h/2`, and `p n` is in the middle level. Second part: let `M` be the time of the first visit (`M ≤ t`) and
`q` the path after it. `q (t - M) = p t` is outside the shell, so `τ_{Sᶜ} q ≤ t - M`. Before that time `q` is in the
shell and, since `M + n < t`, in `O`; at that time it is outside the shell. So `τ_{S \ O} q > τ_{Sᶜ} q`.
Library: `zd` (Lattice/Basic.lean), `mem_zdCube` (Growth/DivisibleScaling/Defs.lean:149), lemmas on `hitTime`
(Walk/HitTime.lean). No probability.
Size 90.
-/

/-- **B2.** After a successful trial: the rest of the path is again a walk, starts no deeper than the depth
`j + h`, and settles at the same site. -/
def LogAfterExit (d : ℕ) : Prop :=
  ∀ (k : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ × ℕ), 1 ≤ s.2 → s.1 + s.2 ≤ k → ∀ p : ℕ → Fin d → ℤ,
    (∀ n, (zd d).Adj (p n) (p (n + 1))) → ∀ t : ℕ, Digraph.hitTime Oᶜ p = t → logReached d k O s p →
      logSuccess d k O s (logAfter (logMid d k s) p) →
        ∀ p' : ℕ → Fin d → ℤ, p' = logAfter (logShellAt d k s)ᶜ (logAfter (logMid d k s) p) →
          (∀ n, (zd d).Adj (p' n) (p' (n + 1))) ∧ (∃ i, (3 * k - s.1 - s.2 : ℤ) ≤ |p' 0 i|) ∧
            ∃ t' : ℕ, Digraph.hitTime Oᶜ p' = t' ∧ p' t' = p t
/-
Route: with `M` as in B1 and `e = τ_{Sᶜ} q` (finite on success), `p' n = p (M + e + n)`. `M + e ≤ t`: otherwise
`q (t - M)` is in `S` and not in `O`, so `τ_{S \ O} q ≤ t - M < e`. Hence `t' = t - M - e`. For the depth: `q 0` is
in the middle level, which lies in `S` since `h ≥ 1`, so `e ≥ 1`; `q (e - 1) ∈ S` has a coordinate with
`|.| > 3k - j - h`, and one step lowers it by at most 1.
Library: lemmas on `hitTime` (Walk/HitTime.lean). No probability.
Size 80.
-/

/-! ### Derivation of IL9a -/

open Classical in
/-- **IL9a** from B1 and B2. -/
theorem log_link_of (h1' : LogReach d) (h2' : LogAfterExit d) (k : ℕ) (_hd : 2 ≤ d) (O : Set (Fin d → ℤ))
    (L : List (ℕ × ℕ)) (hL : L.Pairwise fun s t => s.1 + s.2 ≤ t.1) (h1 : ∀ s ∈ L, 1 ≤ s.2 ∧ s.1 + s.2 ≤ k)
    (p : ℕ → Fin d → ℤ) (hstep : ∀ t, (zd d).Adj (p t) (p (t + 1))) (h0 : p 0 ∉ zdCube d 0 (3 * k)) (t : ℕ)
    (ht : Digraph.hitTime Oᶜ p = t) :
    (4 : ℝ≥0∞) ^ (L.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) *
        (if ∃ s ∈ L, p t ∈ logShellAt d k s then 2⁻¹ else 1)
      ≤ logTrials d k O L p := by
  -- the statement with the weaker assumption on the start, which the induction keeps
  have claim : ∀ L : List (ℕ × ℕ), L.Pairwise (fun s t => s.1 + s.2 ≤ t.1) →
      (∀ s ∈ L, 1 ≤ s.2 ∧ s.1 + s.2 ≤ k) → ∀ p : ℕ → Fin d → ℤ, (∀ n, (zd d).Adj (p n) (p (n + 1))) →
      (∀ s ∈ L, ∃ i, (3 * k - s.1 : ℤ) ≤ |p 0 i|) → ∀ t : ℕ, Digraph.hitTime Oᶜ p = t →
      (4 : ℝ≥0∞) ^ (L.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) *
          (if ∃ s ∈ L, p t ∈ logShellAt d k s then 2⁻¹ else 1)
        ≤ logTrials d k O L p := by
    intro L
    induction L with
    | nil => intro _ _ p _ _ t _; simp [logTrials]
    | cons s rest ih =>
      intro hL h1 p hstep h0 t ht
      obtain ⟨hs, hrest⟩ := List.pairwise_cons.1 hL
      have hs1 := h1 s List.mem_cons_self
      have h1r : ∀ s' ∈ rest, 1 ≤ s'.2 ∧ s'.1 + s'.2 ≤ k := fun s' h => h1 s' (List.mem_cons_of_mem _ h)
      -- if `p t` is not past the shell `s`, no later shell is passed or contains `p t`
      have later : p t ∉ zdCube d 0 (3 * k - s.1 - s.2) → ∀ s' ∈ rest,
          p t ∉ zdCube d 0 (3 * k - s'.1 - s'.2) ∧ p t ∉ logShellAt d k s' := by
        intro hz s' hs'
        have hle := hs s' hs'
        have hk := (h1r s' hs').2
        rw [mem_zdCube] at hz
        push Not at hz
        obtain ⟨i, hi⟩ := hz
        simp only [Pi.zero_apply, sub_zero] at hi
        constructor
        · intro hc
          have := (mem_zdCube.1 hc) i
          simp only [Pi.zero_apply, sub_zero] at this
          omega
        · intro hc
          have : |p t i| ≤ (3 * k - s'.1 : ℤ) := hc.1 i
          omega
      have inShell : p t ∈ logShellAt d k s → p t ∉ zdCube d 0 (3 * k - s.1 - s.2) := by
        intro hz hc
        obtain ⟨i, hi⟩ := hz.2
        have := (mem_zdCube.1 hc) i
        simp only [Pi.zero_apply, sub_zero] at this
        omega
      have zero : p t ∉ zdCube d 0 (3 * k - s.1 - s.2) →
          ((s :: rest).countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) = 0 ∧
          (rest.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) = 0 := by
        intro hz
        have hr : (rest.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) = 0 :=
          List.countP_eq_zero.2 fun s' hs' => by simpa using (later hz s' hs').1
        refine ⟨?_, hr⟩
        rw [List.countP_cons, hr]
        simp [hz]
      have half : (2 : ℝ≥0∞)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 one_le_two
      have hreach := h1' k O s hs1.2 p hstep (h0 s List.mem_cons_self) t ht
      rw [logTrials_cons]
      by_cases hr : logReached d k O s p
      · rw [if_pos hr]
        unfold logStep
        by_cases hsu : logSuccess d k O s (logAfter (logMid d k s) p)
        · rw [if_pos hsu]
          obtain ⟨hst', h0', t', ht', hpt⟩ := h2' k O s hs1.1 hs1.2 p hstep t ht hr hsu _ rfl
          have IH := ih hrest h1r _ hst' (fun s' hs' => by
            obtain ⟨i, hi⟩ := h0'
            have := hs s' hs'
            exact ⟨i, by omega⟩) t' ht'
          rw [hpt] at IH
          refine le_trans ?_ (mul_le_mul' le_rfl IH)
          by_cases hz : p t ∈ logShellAt d k s
          · have hnp := inShell hz
            have hno : ¬ ∃ s' ∈ rest, p t ∈ logShellAt d k s' := fun ⟨s', hs', h⟩ => (later hnp s' hs').2 h
            rw [(zero hnp).1, (zero hnp).2, if_pos ⟨s, List.mem_cons_self, hz⟩, if_neg hno]
            simp only [pow_zero, one_mul, mul_one]
            exact half.trans (by norm_num)
          · have hind : (∃ s' ∈ s :: rest, p t ∈ logShellAt d k s') ↔ ∃ s' ∈ rest, p t ∈ logShellAt d k s' := by
              simp [hz]
            have hc : ((s :: rest).countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2)))
                ≤ (rest.countP fun s => decide (p t ∈ zdCube d 0 (3 * k - s.1 - s.2))) + 1 := by
              rw [List.countP_cons]; split <;> omega
            simp only [hind]
            rw [← mul_assoc, ← pow_succ']
            exact mul_le_mul' (pow_le_pow_right₀ (by norm_num) hc) le_rfl
        · rw [if_neg hsu]
          have hz : p t ∈ logShellAt d k s := by
            by_contra hz
            exact hsu (hreach.2 hr hz)
          rw [(zero (inShell hz)).1, if_pos ⟨s, List.mem_cons_self, hz⟩, pow_zero, one_mul]
      · rw [if_neg hr]
        have hnp : p t ∉ zdCube d 0 (3 * k - s.1 - s.2) := fun h => hr (hreach.1 h)
        rw [(zero hnp).1, pow_zero, one_mul]
        split
        · exact half
        · exact le_rfl
  refine claim L hL h1 p hstep (fun s hs => ?_) t ht
  have hk := (h1 s hs).2
  rw [mem_zdCube] at h0
  push Not at h0
  obtain ⟨i, hi⟩ := h0
  simp only [Pi.zero_apply, sub_zero] at hi
  exact ⟨i, by omega⟩

end LaplacianGrowth.IDLALog
