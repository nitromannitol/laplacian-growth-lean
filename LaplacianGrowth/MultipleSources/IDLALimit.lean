import LaplacianGrowth.MultipleSources.IDLALimitInner
import LaplacianGrowth.MultipleSources.RotorLimit
import LaplacianGrowth.MultipleSources.DomainContinuityL1
import LaplacianGrowth.Growth.IDLA.CubeDeath
import LaplacianGrowth.Growth.IDLA.Measurable
import LaplacianGrowth.Growth.IDLA.BoxShells
import LaplacianGrowth.Growth.IDLA.Trenches
import LaplacianGrowth.Growth.IDLA.StackWalkRestart
import LaplacianGrowth.Growth.IDLA.Weak

/-!
# `t.multiple-sources` (iii), Step 3: restarting the paused particles

Theorem `t.multiple-sources` (iii) of `chapter-multiple-sources.tex` (book pin `65beea4`; statement lines 79-81 and
95-100, proof lines 827-911). Line numbers below are lines of that file. Steps 1 and 2 (lines 830-873) are in
`MultipleSources/IDLALimitInner.lean`; this file covers Step 3 (lines 875-911).

## Book-line map (Step 3)

* Lines 899-900, "a newly occupied site is a source or adjacent to an earlier occupied site":
  `exitSite_walkPath_eq_or_near`; lines 898-901, "Hence `A_n ⊂ 𝔹^∙(0, Cn)`": `releaseRun_subset_zdCube` (in the cube
  `𝒬(0, R + k)`, for `k` particles released on an occupied set in `𝒬(0, R)`).
* Lines 894-896, "By Lemma `l.cubedeath`, translated to `x`": `hitTime_translate`, `releaseRun_translate`,
  `mem_cubedeath_event_of_mem_releaseRun` (FILL: the translation, and a particle that settles at `x` visits `x` by its
  settling time, `exists_visit_of_mem_releaseRun`).
* Lines 835 and 892-894, the stack/walk equivalence ("Restarting the paused walks and completing aggregation gives
  `A_n`"; "Conditionally on the paused walks, their continuations are independent simple random walks"): the theorems
  `IDLA.walksLaw_map_restartRun`, `IDLA.coe_restartRun_eq_releaseRun` and `IDLA.walksLaw_restartWalks_mem_le` of
  `Growth/IDLA/StackWalkRestart.lean`; `idlaLaw_apply`.
* Lines 878-882 and 892, the choice of `δ` and the count of paused particles on `G_n`: `exists_paused_count_le`.
* Line 885, `ρ = ⌊ε√n/10⌋`: `rho`. Lines 885-891, the cube `𝒬(x, 3ρ)` contains neither settled nor paused particles:
  `exists_cube_misses_toppled` (`pausedRunExit_near`, `pausedSites_near`).
* Lines 892-897, `l.cubedeath` translated to `x`: `prob_restart_reaches_le`.
* Lines 898-906, `A_n ⊂ 𝔹^∙(0, Cn)` and the union bound: `restartRun_subset_zdCube`,
  `exists_toppled_subset_zdCube`, `prob_restart_far_le`, `exists_prob_outer_le`.
* Lines 872-873 and 907, summability: `summable_sq_mul_exp_neg_sqrt`, `exists_idla_inner_le`,
  `summable_idlaLaw_not_bothInclusions` (the first layer: the failure probabilities are summable).
* Lines 907-911, Borel-Cantelli and the intersection over `ε = 1/j`: `t_multiple_sources_iii` (every coupling),
  `t_multiple_sources_iii_walks` (the canonical coupling).

The ball of the book is replaced by a cube in one place, where the book's constant is not used: `A_n` lies in a
cube `𝒬(0, Cn)` (lines 898-901).
-/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace LaplacianGrowth.MultipleSources

open LaplacianGrowth Digraph

namespace IDLALimit

/-! ### Released particles: where they settle (lines 894-896, 898-901) -/

/-- `t.multiple-sources` (iii), lines 899-900, "a newly occupied site is a source or adjacent to an earlier occupied
site": the site where the walk from `x` leaves `A` is `x`, or it is one step from a site of `A` (each coordinate
differs by at most one, `IDLA.zd_stepTo_sub_le`). -/
theorem exitSite_walkPath_eq_or_near (A : Set (Fin 2 → ℤ)) (x : Fin 2 → ℤ) (ω : ℕ → ℝ) :
    exitSite A ((zd 2).walkPath x ω) = x ∨
      ∃ w ∈ A, ∀ i, |exitSite A ((zd 2).walkPath x ω) i - w i| ≤ 1 := by
  by_cases hT : Digraph.hitTime Aᶜ ((zd 2).walkPath x ω) = ⊤
  · left
    rw [exitSite, hT, ENat.toNat_top]
    rfl
  · obtain ⟨j, -, hjH⟩ := Digraph.hitT_attain _ _ hT
    cases j with
    | zero =>
      left
      rw [exitSite, hjH, ENat.toNat_coe]
      rfl
    | succ t =>
      right
      refine ⟨(zd 2).walkPath x ω t, mem_of_lt_hitTime (by rw [hjH]; exact_mod_cast Nat.lt_succ_self t), fun i => ?_⟩
      have h : exitSite A ((zd 2).walkPath x ω) = (zd 2).stepTo ((zd 2).walkPath x ω t) (ω t) := by
        rw [exitSite, hjH, ENat.toNat_coe]
        rfl
      rw [h]
      exact IDLA.zd_stepTo_sub_le _ _ i

/-- `t.multiple-sources` (iii), lines 898-901, "Every occupied site is joined to a source by a path of at most `2n`
occupied sites, since a newly occupied site is a source or adjacent to an earlier occupied site. Hence
`A_n ⊂ 𝔹^∙(0, Cn)`", for particles released on an occupied set: if `O` and the first `k` starting sites lie in the cube
`𝒬(0, R)`, the occupied set after `j ≤ k` particles lies in `𝒬(0, R + j)` (`exitSite_walkPath_eq_or_near`). -/
theorem releaseRun_subset_zdCube {O : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} {R k : ℕ}
    (hO : O ⊆ ↑(zdCube 2 0 R)) (hs : ∀ j < k, s j ∈ zdCube 2 0 R) (ω : ℕ → ℕ → ℝ) :
    ∀ j ≤ k, releaseRun 2 O s ω j ⊆ ↑(zdCube 2 0 (R + j)) := by
  intro j
  induction j with
  | zero => exact fun _ => hO
  | succ j ih =>
    intro hj
    have ih' := ih (by omega)
    refine Set.insert_subset ?_ (ih'.trans (Finset.coe_subset.2 (IDLA.zdCube_zero_mono (by omega))))
    rcases exitSite_walkPath_eq_or_near (releaseRun 2 O s ω j) (s j) (ω j) with h | ⟨w, hw, hnear⟩
    · rw [h]
      exact Finset.mem_coe.2 (IDLA.zdCube_zero_mono (by omega) (hs j (by omega)))
    · have hw' := mem_zdCube.1 (Finset.mem_coe.1 (ih' hw))
      rw [Finset.mem_coe, mem_zdCube]
      intro i
      have h1 := hnear i
      have h2 := hw' i
      simp only [Pi.zero_apply, sub_zero] at h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      push_cast at h2 ⊢
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- FILL (`t.multiple-sources` (iii), lines 894-896, "the probability that a restarted particle reaches `x`"): a site `x`
occupied after `k` particles are released on `O`, and not in `O`, is visited by one of the `k` particles by its settling
time (the particle that settles at `x`). -/
theorem exists_visit_of_mem_releaseRun {O : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} {ω : ℕ → ℕ → ℝ} {x : Fin 2 → ℤ}
    (hxO : x ∉ O) : ∀ k, x ∈ releaseRun 2 O s ω k →
      ∃ j < k, ∃ t : ℕ, (t : ℕ∞) ≤ Digraph.hitTime (releaseRun 2 O s ω j)ᶜ ((zd 2).walkPath (s j) (ω j)) ∧
        (zd 2).walkPath (s j) (ω j) t = x := by
  intro k
  induction k with
  | zero => exact fun hx => absurd hx hxO
  | succ k ih =>
    intro hx
    rcases Set.mem_insert_iff.1 hx with h | h
    · exact ⟨k, Nat.lt_succ_self k, _, ENat.coe_toNat_le_self _, h.symm⟩
    · obtain ⟨j, hj, r⟩ := ih h
      exact ⟨j, by omega, r⟩

/-- FILL (lines 894-896, "translated to `x`"): the hitting times of a translated path. -/
theorem hitTime_translate (A : Set (Fin 2 → ℤ)) (x : Fin 2 → ℤ) (p : ℕ → Fin 2 → ℤ) :
    Digraph.hitTime {w | w + x ∈ A}ᶜ (fun t => p t - x) = Digraph.hitTime Aᶜ p := by
  unfold Digraph.hitTime
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, sub_add_cancel]

/-- FILL (lines 894-896, "translated to `x`"): the walk from `y - x` is the walk from `y`, translated by `-x`
(`KilledGreenFacts.walkPath_add`). -/
theorem walkPath_sub (y x : Fin 2 → ℤ) (ω : ℕ → ℝ) :
    (zd 2).walkPath (y - x) ω = fun t => (zd 2).walkPath y ω t - x := by
  funext t
  rw [sub_eq_add_neg, KilledGreenFacts.walkPath_add, ← sub_eq_add_neg]

/-- FILL (lines 894-896, "translated to `x`"): releasing the particles from the translated starting sites on the translated
occupied set gives the translated occupied sets, with the same walks. -/
theorem releaseRun_translate (O : Set (Fin 2 → ℤ)) (s : ℕ → Fin 2 → ℤ) (x : Fin 2 → ℤ) (ω : ℕ → ℕ → ℝ) (j : ℕ) :
    releaseRun 2 {w | w + x ∈ O} (fun i => s i - x) ω j = {w | w + x ∈ releaseRun 2 O s ω j} := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : exitSite (releaseRun 2 {w | w + x ∈ O} (fun i => s i - x) ω j) ((zd 2).walkPath (s j - x) (ω j)) =
        exitSite (releaseRun 2 O s ω j) ((zd 2).walkPath (s j) (ω j)) - x := by
      rw [ih, walkPath_sub, exitSite, hitTime_translate, exitSite]
    show insert _ _ = {w | w + x ∈ insert _ _}
    rw [h, ih]
    ext w
    simp only [Set.mem_insert_iff, Set.mem_setOf_eq, eq_sub_iff_add_eq]

/-- `t.multiple-sources` (iii), lines 894-896, "By Lemma `l.cubedeath`, translated to `x`": if `x ∉ O` is occupied after `k`
particles are released on `O`, then the event of `l.cubedeath` (an additional particle visits `𝒬(0, ρ)` by its settling
time) holds for the configuration translated by `-x` (`exists_visit_of_mem_releaseRun`, `releaseRun_translate`). -/
theorem mem_cubedeath_event_of_mem_releaseRun {O : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} {ω : ℕ → ℕ → ℝ}
    {x : Fin 2 → ℤ} (hxO : x ∉ O) {k : ℕ} (hx : x ∈ releaseRun 2 O s ω k) (ρ : ℕ) :
    ∃ j < k, ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun 2 {w | w + x ∈ O} (fun i => s i - x) ω j)ᶜ
        ((zd 2).walkPath (s j - x) (ω j)) ∧
      (zd 2).walkPath (s j - x) (ω j) t ∈ zdCube 2 0 ρ := by
  obtain ⟨j, hj, t, ht, htx⟩ := exists_visit_of_mem_releaseRun hxO k hx
  refine ⟨j, hj, t, ?_, ?_⟩
  · rw [releaseRun_translate, walkPath_sub, hitTime_translate]
    exact ht
  · rw [walkPath_sub]
    show (zd 2).walkPath (s j) (ω j) t - x ∈ zdCube 2 0 ρ
    rw [htx, sub_self, mem_zdCube]
    intro i
    simp

/-! ### The restart of the paused particles (lines 835, 892-895) -/

/-- FILL (`t.multiple-sources` (iii), lines 890-891, "this cube contains neither settled nor paused particles"): when
the starting sites lie in `B`, a particle of the paused process stops in `B` or one step from a site of `B`: it stops at
its starting site or one step from a settled site (`exitSite_walkPath_eq_or_near`), and `I ⊂ B`. -/
theorem pausedRunExit_near {B : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} (hs : ∀ i, s i ∈ B) (ω : ℕ → ℕ → ℝ) (k : ℕ) :
    ∃ w ∈ B, ∀ i, |pausedRunExit 2 B s ω k i - w i| ≤ 1 := by
  rcases exitSite_walkPath_eq_or_near (↑(pausedRun 2 B s ω k)) (s k) (ω k) with h | ⟨w, hw, hn⟩
  · refine ⟨s k, hs k, fun i => ?_⟩
    show |exitSite _ _ i - _| ≤ 1
    rw [h]
    simp
  · exact ⟨w, pausedRun_subset B s ω k hw, hn⟩

theorem zero_mem_zdCube (ρ : ℕ) : (0 : Fin 2 → ℤ) ∈ zdCube 2 0 ρ := by
  rw [mem_zdCube]
  intro i
  simp

/-- The cube `𝒬(0, M)` of `ℤ²` has `(2M + 1)²` sites. -/
theorem card_zdCube (M : ℕ) : (zdCube 2 0 M).card = (2 * M + 1) ^ 2 := by
  have h : ∀ i : Fin 2, (Finset.Icc ((0 : Fin 2 → ℤ) i - (M : ℤ)) ((0 : Fin 2 → ℤ) i + M)).card = 2 * M + 1 := by
    intro i
    rw [Int.card_Icc]
    simp only [Pi.zero_apply]
    omega
  rw [zdCube, Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- FILL (lines 890-891): the paused particles are in `B` or one step from a site of `B`, in the numbering of the
restart (`pausedRunExit_near`). -/
theorem pausedSites_near
    {B : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} (hs : ∀ i, s i ∈ B) (N : ℕ) (ω : ℕ → ℕ → ℝ) {i : ℕ}
    (hi : i < IDLA.pausedCount B N (IDLA.pausedExits 2 B s N ω)) :
    ∃ w ∈ B, ∀ j, |IDLA.pausedSites B N (IDLA.pausedExits 2 B s N ω) i j - w j| ≤ 1 := by
  obtain ⟨hlt, -⟩ := IDLA.pausedIdx_of_lt hi
  rw [show IDLA.pausedSites B N (IDLA.pausedExits 2 B s N ω) i =
      IDLA.pausedExits 2 B s N ω (IDLA.pausedIdx B N (IDLA.pausedExits 2 B s N ω) i) from rfl, IDLA.pausedExits_of_lt B s hlt ω]
  exact pausedRunExit_near hs ω _

/-- `t.multiple-sources` (iii), lines 898-901, "Hence `A_n ⊂ 𝔹^∙(0, Cn)`", in the coupling of Step 1: if the sites of
`B` and the sites one step from `B` lie in the cube `𝒬(0, R)`, the occupied set after the restart of the `N` particles
lies in `𝒬(0, R + N)` (`releaseRun_subset_zdCube`; at most `N` particles are paused). -/
theorem restartRun_subset_zdCube
    {B : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} (hs : ∀ i, s i ∈ B) {R : ℕ}
    (hR : ∀ w ∈ B, ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' ∈ zdCube 2 0 R) (N : ℕ) (ω : ℕ → ℕ → ℝ) :
    restartRun 2 B s ω N ⊆ zdCube 2 0 (R + N) := by
  have hy : ∀ k < N, pausedRunExit 2 B s ω k = IDLA.pausedExits 2 B s N ω k := fun k hk =>
    (IDLA.pausedExits_of_lt B s hk ω).symm
  have hcount := IDLA.pausedCount_add_card_le B s N ω _ hy
  have hO : (↑(pausedRun 2 B s ω N) : Set (Fin 2 → ℤ)) ⊆ ↑(zdCube 2 0 R) := fun w hw =>
    Finset.mem_coe.2 (hR w (pausedRun_subset B s ω N hw) w fun i => by simp)
  have h := releaseRun_subset_zdCube hO (fun j hj => by
    obtain ⟨w, hw, hn⟩ := pausedSites_near hs N ω hj
    exact hR w hw _ hn) (IDLA.restartWalks 2 B s N (IDLA.pausedExits 2 B s N ω) ω) _ le_rfl
  rw [← IDLA.coe_restartRun_eq_releaseRun B s N ω _ hy] at h
  exact Finset.coe_subset.1 (h.trans (Finset.coe_subset.2 (IDLA.zdCube_zero_mono (by omega))))

/-- `t.multiple-sources` (iii), lines 892-897: "Conditionally on the paused walks, their continuations are independent
simple random walks. By Lemma `l.cubedeath`, translated to `x`, the probability that a restarted particle reaches `x` is
therefore at most `c₀ e^{-c₁ρ}`. If there are no paused particles, the probability is zero." Here `hcd` is the
conclusion of `l.cubedeath` for `d = 2`; `D ⊂ I_N` is the event `G_n`, on which at most `bρ²` particles are paused
(`hcount`, line 892); `hfar`: the cube `𝒬(x, 3ρ)` contains no site of `B` and no site one step from `B`, hence
"neither settled nor paused particles" (lines 890-891). -/
theorem prob_restart_reaches_le {b c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcd : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ 2 →
      ∀ O : Set (Fin 2 → ℤ), (∀ y ∈ O, y ∉ zdCube 2 0 (3 * ρ)) →
      ∀ s : ℕ → Fin 2 → ℤ, (∀ j < k, s j ∉ zdCube 2 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun 2 O s ω j)ᶜ ((zd 2).walkPath (s j) (ω j)) ∧
              (zd 2).walkPath (s j) (ω j) t ∈ zdCube 2 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    {B : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} (hs : ∀ i, s i ∈ B) (N : ℕ) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (D : Set (Fin 2 → ℤ))
    (hcount : ∀ I : Finset (Fin 2 → ℤ), D ⊆ ↑I → ∀ k : ℕ, k + I.card ≤ N → (k : ℝ) ≤ b * (ρ : ℝ) ^ 2)
    {x : Fin 2 → ℤ}
    (hfar : ∀ w ∈ B, ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' - x ∉ zdCube 2 0 (3 * ρ)) :
    walksLaw {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} ≤
      ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) := by
  have hxB : x ∉ B := fun hxB => hfar x hxB x (fun i => by simp) (by rw [sub_self]; exact zero_mem_zdCube _)
  -- the property of the settled set and the paused particles under which `l.cubedeath` applies
  set G : Finset (Fin 2 → ℤ) → (ℕ → Fin 2 → ℤ) → Prop := fun I y =>
    D ⊆ ↑I ∧ (↑I : Set (Fin 2 → ℤ)) ⊆ B ∧ IDLA.pausedCount B N y + I.card ≤ N ∧
      ∀ i < IDLA.pausedCount B N y, ∃ w ∈ B, ∀ j, |IDLA.pausedSites B N y i j - w j| ≤ 1 with hG
  -- the event of `l.cubedeath`, translated to `x`
  set E : Finset (Fin 2 → ℤ) → (ℕ → Fin 2 → ℤ) → Set (ℕ → ℕ → ℝ) := fun I y =>
    {ω' | ∃ j < IDLA.pausedCount B N y, ∃ t : ℕ,
      (t : ℕ∞) ≤ Digraph.hitTime (releaseRun 2 {w | w + x ∈ (↑I : Set (Fin 2 → ℤ))}
          (fun i => IDLA.pausedSites B N y i - x) ω' j)ᶜ ((zd 2).walkPath (IDLA.pausedSites B N y j - x) (ω' j)) ∧
        (zd 2).walkPath (IDLA.pausedSites B N y j - x) (ω' j) t ∈ zdCube 2 0 ρ} with hE
  have hEm : ∀ I y, MeasurableSet (E I y) := fun I y =>
    IDLA.measurableSet_cubedeath_event {w | w + x ∈ (↑I : Set (Fin 2 → ℤ))} (fun i => IDLA.pausedSites B N y i - x)
      (IDLA.pausedCount B N y) ρ
  have hc : ∀ I y, G I y → walksLaw (E I y) ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) := by
    intro I y hGI
    obtain ⟨hD, hIB, hcard, hnear⟩ := hGI
    by_cases hk : IDLA.pausedCount B N y = 0
    · have he : E I y = ∅ := Set.eq_empty_of_forall_notMem fun ω' ⟨j, hj, _⟩ => by omega
      rw [he, measure_empty]
      exact zero_le
    · have h := hcd ρ (IDLA.pausedCount B N y) hρ (by omega) (hcount I hD _ hcard)
        {w | w + x ∈ (↑I : Set (Fin 2 → ℤ))}
        (fun w hw => by
          have := hfar (w + x) (hIB hw) (w + x) (fun i => by simp)
          rwa [add_sub_cancel_right] at this)
        (fun i => IDLA.pausedSites B N y i - x)
        (fun j hj => by
          obtain ⟨w, hw, hn⟩ := hnear j hj
          exact hfar w hw _ hn)
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h
  have hsub : {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} ⊆
      {ω | G (pausedRun 2 B s ω N) (IDLA.pausedExits 2 B s N ω) ∧
        IDLA.restartWalks 2 B s N (IDLA.pausedExits 2 B s N ω) ω ∈ E (pausedRun 2 B s ω N) (IDLA.pausedExits 2 B s N ω)} := by
    rintro ω ⟨hD, hx⟩
    have hy : ∀ k < N, pausedRunExit 2 B s ω k = IDLA.pausedExits 2 B s N ω k := fun k hk =>
      (IDLA.pausedExits_of_lt B s hk ω).symm
    refine ⟨⟨hD, pausedRun_subset B s ω N, IDLA.pausedCount_add_card_le B s N ω _ hy,
      fun i hi => pausedSites_near hs N ω hi⟩, ?_⟩
    have hx' : x ∈ releaseRun 2 ↑(pausedRun 2 B s ω N) (IDLA.pausedSites B N (IDLA.pausedExits 2 B s N ω))
        (IDLA.restartWalks 2 B s N (IDLA.pausedExits 2 B s N ω) ω) (IDLA.pausedCount B N (IDLA.pausedExits 2 B s N ω)) := by
      rw [← IDLA.coe_restartRun_eq_releaseRun B s N ω _ hy]
      exact Finset.mem_coe.2 hx
    exact mem_cubedeath_event_of_mem_releaseRun (fun hxI => hxB (pausedRun_subset B s ω N hxI)) hx' ρ
  calc walksLaw {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N}
      ≤ walksLaw {ω | G (pausedRun 2 B s ω N) (IDLA.pausedExits 2 B s N ω) ∧
          IDLA.restartWalks 2 B s N (IDLA.pausedExits 2 B s N ω) ω ∈ E (pausedRun 2 B s ω N) (IDLA.pausedExits 2 B s N ω)} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) *
          walksLaw {ω | G (pausedRun 2 B s ω N) (IDLA.pausedExits 2 B s N ω)} :=
        IDLA.walksLaw_restartWalks_mem_le one_le_two B s N G E hEm _ hc
    _ ≤ ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) * 1 := mul_le_mul_right prob_le_one _
    _ = ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) := mul_one _

/-- `t.multiple-sources` (iii), lines 898-906, the union bound "over the at most `Cn²` sites of `𝔹^∙(0, Cn)`": on the
event `D ⊂ I_N` (the event `G_n`), the probability that the restart occupies a site `x` with the property `Far` (whose
cube `𝒬(x, 3ρ)` contains no site of `B` and no site one step from `B`) is at most `(2(R + N) + 1)² c₀ e^{-c₁ρ}`
(`restartRun_subset_zdCube`, `prob_restart_reaches_le`). -/
theorem prob_restart_far_le {b c₀ c₁ : ℝ} (hc₀ : 0 < c₀)
    (hcd : ∀ ρ k : ℕ, 1 ≤ ρ → 1 ≤ k → (k : ℝ) ≤ b * (ρ : ℝ) ^ 2 →
      ∀ O : Set (Fin 2 → ℤ), (∀ y ∈ O, y ∉ zdCube 2 0 (3 * ρ)) →
      ∀ s : ℕ → Fin 2 → ℤ, (∀ j < k, s j ∉ zdCube 2 0 (3 * ρ)) →
        (walksLaw {ω | ∃ j < k, ∃ t : ℕ,
            (t : ℕ∞) ≤ Digraph.hitTime (releaseRun 2 O s ω j)ᶜ ((zd 2).walkPath (s j) (ω j)) ∧
              (zd 2).walkPath (s j) (ω j) t ∈ zdCube 2 0 ρ}).toReal ≤
          c₀ * Real.exp (-c₁ * ρ))
    {B : Set (Fin 2 → ℤ)} {s : ℕ → Fin 2 → ℤ} (hs : ∀ i, s i ∈ B) (N : ℕ) {ρ : ℕ} (hρ : 1 ≤ ρ)
    (D : Set (Fin 2 → ℤ))
    (hcount : ∀ I : Finset (Fin 2 → ℤ), D ⊆ ↑I → ∀ k : ℕ, k + I.card ≤ N → (k : ℝ) ≤ b * (ρ : ℝ) ^ 2)
    {R : ℕ} (hR : ∀ w ∈ B, ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' ∈ zdCube 2 0 R)
    (Far : (Fin 2 → ℤ) → Prop)
    (hfar : ∀ x, Far x → ∀ w ∈ B, ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) → w' - x ∉ zdCube 2 0 (3 * ρ)) :
    (walksLaw {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ ∃ x ∈ restartRun 2 B s ω N, Far x}).toReal ≤
      (2 * ((R : ℝ) + N) + 1) ^ 2 * (c₀ * Real.exp (-c₁ * ρ)) := by
  have hsub : {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ ∃ x ∈ restartRun 2 B s ω N, Far x} ⊆
      ⋃ x ∈ zdCube 2 0 (R + N), {ω | Far x ∧ D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} := by
    rintro ω ⟨hD, x, hx, hFar⟩
    exact Set.mem_iUnion₂.2 ⟨x, restartRun_subset_zdCube hs hR N ω hx, hFar, hD, hx⟩
  have hbound : ∀ x ∈ zdCube 2 0 (R + N),
      walksLaw {ω | Far x ∧ D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} ≤
        ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) := by
    intro x _
    by_cases hx : Far x
    · exact (measure_mono fun ω hω => hω.2).trans (prob_restart_reaches_le hc₀ hcd hs N hρ D hcount (hfar x hx))
    · have he : {ω : ℕ → ℕ → ℝ | Far x ∧ D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω => hx hω.1
      rw [he, measure_empty]
      exact zero_le
  have h1 : walksLaw {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ ∃ x ∈ restartRun 2 B s ω N, Far x} ≤
      ENNReal.ofReal ((2 * ((R : ℝ) + N) + 1) ^ 2 * (c₀ * Real.exp (-c₁ * ρ))) :=
    calc walksLaw {ω | D ⊆ ↑(pausedRun 2 B s ω N) ∧ ∃ x ∈ restartRun 2 B s ω N, Far x}
        ≤ ∑ x ∈ zdCube 2 0 (R + N),
            walksLaw {ω | Far x ∧ D ⊆ ↑(pausedRun 2 B s ω N) ∧ x ∈ restartRun 2 B s ω N} :=
          (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ _x ∈ zdCube 2 0 (R + N), ENNReal.ofReal (c₀ * Real.exp (-c₁ * ρ)) := Finset.sum_le_sum hbound
      _ = ENNReal.ofReal ((2 * ((R : ℝ) + N) + 1) ^ 2 * (c₀ * Real.exp (-c₁ * ρ))) := by
          have hcast : (((2 * (R + N) + 1) ^ 2 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((2 * ((R : ℝ) + N) + 1) ^ 2) := by
            rw [← ENNReal.ofReal_natCast]
            congr 1
            push_cast
            ring
          rw [Finset.sum_const, card_zdCube, nsmul_eq_mul, hcast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1


/-! ### Step 3 for large `n` (lines 875-892) -/

/-- `ρ = ⌊ε√n/10⌋` (`t.multiple-sources` (iii), line 885). -/
noncomputable def rho (ε : ℝ) (n : ℕ) : ℕ := ⌊ε * Real.sqrt n / 10⌋₊

/-- `t.multiple-sources` (iii), lines 878-882 and 892: "Choose `δ > 0` with `|Ω(p)_{2δ}| > 2 - bε²/400`. On the event
`G_n = {√n Ω(p)_δ ∩ ℤ² ⊂ I_{2n}}`, counting as in the proof of part (ii) shows that at most `bε²n/400` particles are
paused", and "On `G_n` there are at most `bρ²` paused particles": for large `n`, if the settled set `I` contains the
sites of `√n Ω(p)_δ` and `k` paused particles and the settled particles are at most `2n`, then `k ≤ bρ²`. The count of
part (ii) is `RotorLimit.mul_volume_innerNbhd_le_ncard`, the area two is `t.ms-oval`. FILL: `ρ ≥ ε√n/20` for
`ε√n ≥ 20`, so `bε²n/400 ≤ bρ²`. -/
theorem exists_paused_count_le {b' : ℝ} (hb : 0 < b') (p : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₁ : ℕ, ∀ n ≥ N₁, 1 ≤ rho ε n ∧
      ∀ I : Finset (Fin 2 → ℤ), {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd (limitShape p) δ} ⊆ ↑I →
        ∀ k : ℕ, k + I.card ≤ 2 * n → (k : ℝ) ≤ b' * (rho ε n : ℝ) ^ 2 := by
  set Ω := limitShape p with hΩ
  have hvol : volume Ω = 2 := Comparison.volume_limitShape (fun a ha => OvalTheorem.volume_oval ha) p
  have hvol' : 2 - b' * ε ^ 2 / 400 < (volume Ω).toReal := by
    rw [hvol]
    have : 0 < b' * ε ^ 2 / 400 := by positivity
    simp only [ENNReal.toReal_ofNat]
    linarith
  obtain ⟨δ, hδ, hδvol⟩ :=
    RotorLimit.exists_volume_innerNbhd_gt (RotorLimit.isOpen_limitShape p) (by rw [hvol]; simp) hvol'
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hsq.eventually_gt_atTop (max (1 / δ) (20 / ε)))
  refine ⟨δ, hδ, N₁, fun n hn => ?_⟩
  have h1 := (le_max_left (1 / δ) (20 / ε)).trans_lt (hN₁ n hn)
  have h2 := (le_max_right (1 / δ) (20 / ε)).trans_lt (hN₁ n hn)
  rw [div_lt_iff₀ hδ] at h1
  rw [div_lt_iff₀ hε] at h2
  have hδn : 1 < δ * Real.sqrt n := by linarith
  have hfl : ε * Real.sqrt n / 10 < (rho ε n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hρ : ε * Real.sqrt n / 20 ≤ (rho ε n : ℝ) := by linarith
  refine ⟨(Nat.one_le_floor_iff _).2 (by linarith), fun I hI k hk => ?_⟩
  have hSfin : {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ}.Finite := I.finite_toSet.subset hI
  have hScard := RotorLimit.mul_volume_innerNbhd_le_ncard (Ω := Ω) hδ.le hδn hSfin
  have hle : ({y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd Ω δ}.ncard : ℝ) ≤ I.card := by
    have := Set.ncard_le_ncard hI I.finite_toSet
    rw [Set.ncard_coe_finset] at this
    exact_mod_cast this
  have hk' : (k : ℝ) + I.card ≤ 2 * n := by exact_mod_cast hk
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hmul : (n : ℝ) * (2 - b' * ε ^ 2 / 400) ≤ n * (volume (innerNbhd Ω (2 * δ))).toReal :=
    mul_le_mul_of_nonneg_left hδvol.le hn0
  have hsq2 : (ε * Real.sqrt n / 20) ^ 2 = ε ^ 2 * n / 400 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hn0]
    norm_num
  have hρ2 : ε ^ 2 * n / 400 ≤ (rho ε n : ℝ) ^ 2 := by
    rw [← hsq2]
    exact pow_le_pow_left₀ (by positivity) hρ 2
  have hb2 : b' * (ε ^ 2 * n / 400) ≤ b' * (rho ε n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hρ2 hb.le
  linarith

/-- FILL: `|z| ≤ 2a` for a site `z ∈ ℤ²` whose coordinates are at most `a` in absolute value. -/
theorem zdNorm_le_two_mul {z : Fin 2 → ℤ} {a : ℝ} (h : ∀ i, |((z i : ℤ) : ℝ)| ≤ a) : zdNorm z ≤ 2 * a := by
  rw [← norm_latticeToPlane]
  have h0 := Complex.norm_le_abs_re_add_abs_im (latticeToPlane z)
  have hre : (latticeToPlane z).re = z 0 := by simp [latticeToPlane]
  have him : (latticeToPlane z).im = z 1 := by simp [latticeToPlane]
  rw [hre, him] at h0
  linarith [h 0, h 1]

/-- `t.multiple-sources` (iii), lines 885-891: "For a site `x` at distance at least `ε√n` from `√n Ω(p)`, the cube
`𝒬(x, 3ρ)` of sites `y` with `|y - x|_∞ ≤ 3ρ` lies within distance `ε√n/2` of `x`. By `eq:ms-toppled-outer` and the
convergence of `Ω(p_n)` to `Ω(p)` from Lemma `l.ms-domain-continuity`(i), this cube contains neither settled nor
paused particles for large `n`": for large `n` the cube contains no site of `S_n` and no site one step from `S_n`
(`toppled_outer`, `DomainContinuityL1.domain_continuity_i`; the settled and the paused particles are at such sites,
`pausedRun_subset`, `pausedRunExit_near`). FILL: the distances; the cube lies within `3√2 ρ ≤ ε√n/2` of `x`
(`IDLA.Weak.zdNorm_le_sqrt_mul`). -/
theorem exists_cube_misses_toppled {p : ℂ} {b : ℕ → Fin 2 → ℤ}
    (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ n ≥ N₂, ∀ x : Fin 2 → ℤ, scaledSite n x ∉ outerNbhd (limitShape p) ε →
      ∀ w ∈ toppled n (b n), ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) →
        w' - x ∉ zdCube 2 0 (3 * rho ε n) := by
  obtain ⟨C, -, hC⟩ := toppled_outer hp
  obtain ⟨Nd, hNd⟩ :=
    (DomainContinuityL1.domain_continuity_i p (fun n => pn n (b n)) hp).1 (ε / 16) (by positivity)
  have hsq : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_ge_atTop Nd).and
    (((hsq.eventually_gt_atTop (32 / ε)).and (hq.eventually_gt_atTop (16 * C / ε))).and (eventually_ge_atTop 1)))
  refine ⟨N, fun n hn x hx w hw w' hnear hmem => ?_⟩
  obtain ⟨hnd, ⟨hs32, hq16⟩, hn1⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hsqpos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hq0 : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn0 _
  have hqq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt n := by
    rw [← Real.rpow_add hn0, Real.sqrt_eq_rpow]
    norm_num
  rw [div_lt_iff₀ hε] at hs32 hq16
  -- a point `u` of `Ω(p_n)` and a point `v` of `Ω(p)` near `w/√n`
  have h1 := (hC n hn1 w hw).1
  have hinf : infDist (scaledSite n w) (limitShape (pn n (b n))) < ε / 16 := by
    by_contra hcon
    have h3 : Real.sqrt n * (ε / 16) ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_left (not_lt.1 hcon) hsqpos.le).trans h1
    rw [← hqq] at h3
    nlinarith [mul_lt_mul_of_pos_right hq16 hq0]
  obtain ⟨u, hu, hwu⟩ := (Metric.infDist_lt_iff ⟨0, (zero_mem_limitShape_and_mem _).1⟩).1 hinf
  obtain ⟨v, hv, huv⟩ := mem_outerNbhd_iff.1 ((hNd n hnd).2 hu)
  -- `w'` is one step from `w`
  have hw'w : dist (scaledSite n w') (scaledSite n w) ≤ ε / 16 := by
    rw [RotorLimit.dist_scaledSite, div_le_iff₀ hsqpos]
    have h3 : zdNorm (w' - w) ≤ 2 * 1 := zdNorm_le_two_mul fun i => by
      have h4 : ((|w' i - w i| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hnear i
      rw [Pi.sub_apply, ← Int.cast_abs]
      exact h4
    linarith
  -- `x` is within `ε√n/2` of `w'`
  have hfl : (rho ε n : ℝ) ≤ ε * Real.sqrt n / 10 := Nat.floor_le (by positivity)
  have hxw' : dist (scaledSite n x) (scaledSite n w') ≤ ε / 2 := by
    rw [RotorLimit.dist_scaledSite, div_le_iff₀ hsqpos]
    have hs2 : Real.sqrt ((2 : ℕ) : ℝ) ≤ 3 / 2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
    have h3 : zdNorm (x - w') ≤ Real.sqrt ((2 : ℕ) : ℝ) * (3 * (rho ε n : ℝ)) :=
        IDLA.Weak.zdNorm_le_sqrt_mul (by positivity) fun i => by
      have h4 := (mem_zdCube.1 hmem) i
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero] at h4
      rw [abs_sub_comm] at h4
      have h5 : ((|x i - w' i| : ℤ) : ℝ) ≤ ((3 * rho ε n : ℕ) : ℝ) := by exact_mod_cast h4
      rw [Pi.sub_apply, ← Int.cast_abs]
      refine h5.trans (le_of_eq ?_)
      push_cast
      rfl
    have h6 := h3.trans (mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ 3 * (rho ε n : ℝ)))
    have h7 := mul_nonneg hε.le hsqpos.le
    clear h3 hs2
    calc zdNorm (x - w') ≤ 3 / 2 * (3 * (rho ε n : ℝ)) := h6
      _ ≤ 3 / 2 * (3 * (ε * Real.sqrt n / 10)) := by linarith
      _ ≤ ε / 2 * Real.sqrt n := by linarith
  apply hx
  refine mem_outerNbhd_iff.2 ⟨v, hv, ?_⟩
  have htri := dist_triangle4 (scaledSite n x) (scaledSite n w') (scaledSite n w) v
  have htri2 := dist_triangle (scaledSite n w) u v
  linarith

/-- `eq:ms-toppled-outer` (lines 575-579) as used at lines 898-901 ("Hence `A_n ⊂ 𝔹^∙(0, Cn)`"): the sites of `S_n`
and the sites one step from `S_n` lie in the cube `𝒬(0, ⌈C√n⌉ + 1)` (`toppled_outer`). -/
theorem exists_toppled_subset_zdCube {p : ℂ} {b : ℕ → Fin 2 → ℤ}
    (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ w ∈ toppled n (b n), ∀ w' : Fin 2 → ℤ, (∀ i, |w' i - w i| ≤ 1) →
      w' ∈ zdCube 2 0 (⌈C * Real.sqrt n⌉₊ + 1) := by
  obtain ⟨C, hC1, hC⟩ := toppled_outer hp
  refine ⟨C, hC1, fun n hn w hw w' hnear => ?_⟩
  rw [mem_zdCube]
  intro i
  have h1 := (hC n hn w hw).2
  have h2 : |((w i : ℤ) : ℝ)| ≤ zdNorm w :=
    Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => ((w j : ℤ) : ℝ) ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))
  have h3 : ((|w i| : ℤ) : ℝ) ≤ ((⌈C * Real.sqrt n⌉₊ : ℕ) : ℝ) := by
    rw [Int.cast_abs]
    exact (h2.trans h1.le).trans (Nat.le_ceil _)
  have h4 : |w i| ≤ ((⌈C * Real.sqrt n⌉₊ : ℕ) : ℤ) := by exact_mod_cast h3
  have h5 := hnear i
  simp only [Pi.zero_apply, sub_zero]
  rw [abs_le] at h4 h5 ⊢
  push_cast
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-! ### Summability (lines 872-873, 907) -/

/-- FILL (lines 872-873 and 907, "The bound is summable"): `∑_n n² e^{-a√n} < ∞` for `a > 0`, since
`e^{a√n} ≥ (a√n)⁸/8!`. -/
theorem summable_sq_mul_exp_neg_sqrt {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-(a * Real.sqrt n)) := by
  have hf : (0 : ℝ) < (Nat.factorial 8 : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos 8)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((Real.summable_nat_pow_inv.2 (by norm_num : 1 < 2)).mul_left ((Nat.factorial 8 : ℝ) / a ^ 8))
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    simp
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hpos
    have hx := Real.pow_div_factorial_le_exp (x := a * Real.sqrt n) (by positivity) 8
    have h8 : (a * Real.sqrt n) ^ 8 = a ^ 8 * (n : ℝ) ^ 4 := by
      rw [mul_pow]
      congr 1
      calc Real.sqrt n ^ 8 = (Real.sqrt n ^ 2) ^ 4 := by ring
        _ = (n : ℝ) ^ 4 := by rw [Real.sq_sqrt hn0.le]
    rw [h8] at hx
    have hpos' : 0 < a ^ 8 * (n : ℝ) ^ 4 / (Nat.factorial 8 : ℝ) := by positivity
    have hinv : Real.exp (-(a * Real.sqrt n)) ≤ (a ^ 8 * (n : ℝ) ^ 4 / (Nat.factorial 8 : ℝ))⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ hpos' hx
    calc (n : ℝ) ^ 2 * Real.exp (-(a * Real.sqrt n))
        ≤ (n : ℝ) ^ 2 * (a ^ 8 * (n : ℝ) ^ 4 / (Nat.factorial 8 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (Nat.factorial 8 : ℝ) / a ^ 8 * ((n : ℝ) ^ 2)⁻¹ := by
          field_simp

/-! ### The two bounds in summable form (lines 867-873, 902-906) -/

/-- `eq:ms-idla-inner` (lines 867-873) with "The bound is summable": for a compact `K ⊂ Ω(p)` the probability
`P{√n K ∩ ℤ² ⊄ I_{2n}}` is at most `M n² e^{-a√n}` for large `n` (`idla_inner`). FILL: `log n ≤ 2√n`, so
`c_K² n/(4C log n) ≥ (c_K²/(8C)) √n`, and `n ≤ n²`. -/
theorem exists_idla_inner_le {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {K : Set ℂ} (hK : IsCompact K) (hKΩ : K ⊆ limitShape p) :
    ∃ M a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (walksLaw {ω | ∃ x : Fin 2 → ℤ, scaledSite n x ∈ K ∧ x ∉ settledSet n (b n) ω}).toReal ≤
        M * ((n : ℝ) ^ 2 * Real.exp (-(a * Real.sqrt n))) := by
  obtain ⟨C, c, hC, hc, N₀, hN₀⟩ := idla_inner hp hK hKΩ
  refine ⟨C, c ^ 2 / (8 * C), by positivity, max N₀ 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hsq0 : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn0.le
  have hlog0 : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog : Real.log n ≤ 2 * Real.sqrt n := by
    have h1 := Real.log_le_sub_one_of_pos hsq0
    rw [Real.log_sqrt hn0.le] at h1
    linarith
  have hexp : c ^ 2 / (8 * C) * Real.sqrt n ≤ c ^ 2 * n / (4 * C * Real.log n) := by
    rw [le_div_iff₀ (by positivity)]
    calc c ^ 2 / (8 * C) * Real.sqrt n * (4 * C * Real.log n) = c ^ 2 / 2 * (Real.sqrt n * Real.log n) := by
          field_simp
          ring
      _ ≤ c ^ 2 / 2 * (Real.sqrt n * (2 * Real.sqrt n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog hsq0.le) (by positivity)
      _ = c ^ 2 * n := by
          rw [show c ^ 2 / 2 * (Real.sqrt n * (2 * Real.sqrt n)) = c ^ 2 * (Real.sqrt n * Real.sqrt n) by ring,
            hss]
  have hnn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  refine (hN₀ n (le_of_max_le_left hn)).trans ?_
  calc C * n * Real.exp (-(c ^ 2 * n / (4 * C * Real.log n)))
      ≤ C * (n : ℝ) ^ 2 * Real.exp (-(c ^ 2 / (8 * C) * Real.sqrt n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnn hC.le) (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le
          (by positivity)
    _ = C * ((n : ℝ) ^ 2 * Real.exp (-(c ^ 2 / (8 * C) * Real.sqrt n))) := by ring

/-- `t.multiple-sources` (iii), the second term of the display of lines 902-906 with "This bound is summable as well"
(line 907): there is `δ > 0` such that, for large `n`, on the event `G_n = {√n Ω(p)_δ ∩ ℤ² ⊂ I_{2n}}` the probability
that the restart occupies a site outside `√n Ω(p)^ε` is at most `Cn² c₀ e^{-c₁ρ} ≤ M n² e^{-a√n}`
(`prob_restart_far_le` with `exists_paused_count_le`, `exists_cube_misses_toppled`, `exists_toppled_subset_zdCube`;
`l.cubedeath` is `IDLA.cubedeath` with `IDLA.thetrenches` and `IDLA.boxshells`). FILL:
`2(⌈C√n⌉ + 1 + 2n) + 1 ≤ (2C + 9) n` and `ρ > ε√n/10 - 1`. -/
theorem exists_prob_outer_le
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ M a : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (walksLaw {ω | {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd (limitShape p) δ} ⊆ ↑(settledSet n (b n) ω) ∧
          ∃ x ∈ restartRun 2 ↑(toppled n (b n)) (startingSites n (b n)) ω (2 * n),
            scaledSite n x ∉ outerNbhd (limitShape p) ε}).toReal ≤
        M * ((n : ℝ) ^ 2 * Real.exp (-(a * Real.sqrt n))) := by
  obtain ⟨b', c₀, c₁, hb', hc₀, hc₁, hcd⟩ := IDLA.cubedeath (IDLA.thetrenches IDLA.boxshells) 2 le_rfl
  obtain ⟨δ, hδ, N₁, hN₁⟩ := exists_paused_count_le hb' p hε
  obtain ⟨N₂, hN₂⟩ := exists_cube_misses_toppled hp hε
  obtain ⟨C, hC1, hCR⟩ := exists_toppled_subset_zdCube hp
  refine ⟨δ, hδ, (2 * C + 9) ^ 2 * (c₀ * Real.exp c₁), c₁ * ε / 10, by positivity, max (max N₁ N₂) 2,
    fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
  have hn3 : 1 < n := le_of_max_le_right hn
  have h := prob_restart_far_le hc₀ hcd (B := ↑(toppled n (b n))) (s := startingSites n (b n))
    (fun i => Finset.mem_coe.2 (startingSites_mem_toppled hn3 (b n) i)) (2 * n) (hN₁ n hn1).1
    {y : Fin 2 → ℤ | scaledSite n y ∈ innerNbhd (limitShape p) δ} (hN₁ n hn1).2
    (R := ⌈C * Real.sqrt n⌉₊ + 1) (fun w hw => hCR n (by omega) w (Finset.mem_coe.1 hw))
    (fun x => scaledSite n x ∉ outerNbhd (limitShape p) ε)
    (fun x hx w hw => hN₂ n hn2 x hx w (Finset.mem_coe.1 hw))
  refine h.trans ?_
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hsq1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 hnR
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (by linarith)
  have hsn : Real.sqrt n ≤ n := by nlinarith
  have hceil : (⌈C * Real.sqrt n⌉₊ : ℝ) < C * Real.sqrt n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hCs : C * Real.sqrt n ≤ C * n := mul_le_mul_of_nonneg_left hsn (by linarith)
  have hR : 2 * (((⌈C * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ)) + 1 ≤ (2 * C + 9) * n := by
    push_cast
    nlinarith
  have hR0 : (0 : ℝ) ≤ 2 * (((⌈C * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ)) + 1 := by positivity
  have hfl : ε * Real.sqrt n / 10 < (rho ε n : ℝ) + 1 := Nat.lt_floor_add_one _
  have hexp : Real.exp (-c₁ * (rho ε n : ℝ)) ≤ Real.exp c₁ * Real.exp (-(c₁ * ε / 10 * Real.sqrt n)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_lt_mul_of_pos_left hfl hc₁]
  calc (2 * (((⌈C * Real.sqrt n⌉₊ + 1 : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ)) + 1) ^ 2 *
        (c₀ * Real.exp (-c₁ * (rho ε n : ℝ)))
      ≤ ((2 * C + 9) * n) ^ 2 * (c₀ * (Real.exp c₁ * Real.exp (-(c₁ * ε / 10 * Real.sqrt n)))) :=
        mul_le_mul (pow_le_pow_left₀ hR0 hR 2) (mul_le_mul_of_nonneg_left hexp hc₀.le) (by positivity)
          (by positivity)
    _ = (2 * C + 9) ^ 2 * (c₀ * Real.exp c₁) * ((n : ℝ) ^ 2 * Real.exp (-(c₁ * ε / 10 * Real.sqrt n))) := by
        ring

/-- `t.multiple-sources` (iii), line 835, "Restarting the paused walks and completing aggregation gives `A_n`": the
law of the occupied set after the restart is the law of the cluster (`walksLaw_map_restartRun`), so
the probability of an event of the cluster is its probability for the restart. FILL: the restart is almost
everywhere measurable, since its law is a probability measure. -/
theorem idlaLaw_apply
    (B : Set (Fin 2 → ℤ)) (s : ℕ → Fin 2 → ℤ) (N : ℕ) {S : Set (Finset (Fin 2 → ℤ))} (hS : MeasurableSet S) :
    idlaLaw 2 s N S = walksLaw {ω | restartRun 2 B s ω N ∈ S} := by
  have hmap := IDLA.walksLaw_map_restartRun one_le_two B s N
  have hae : AEMeasurable (fun ω => restartRun 2 B s ω N) walksLaw := by
    by_contra h
    rw [Measure.map_of_not_aemeasurable h] at hmap
    have h1 : idlaLaw 2 s N Set.univ = 1 := by
      rw [idlaLaw, Measure.map_apply (measurable_idlaCluster s N) MeasurableSet.univ]
      simp
    rw [← hmap] at h1
    simp at h1
  rw [← hmap, Measure.map_apply_of_aemeasurable hae hS]
  rfl

/-! ### The theorem (lines 95-100, 902-911) -/

/-- Both inclusions of `t.multiple-sources` (iii) at `n` (lines 97-100), `√n Ω(p)_ε ∩ ℤ² ⊂ A ⊂ √n Ω(p)^ε`, for a
finite set `A ⊂ ℤ²` (a site `x` lies in `√n E` iff `scaledSite n x ∈ E`, as in part (ii)). -/
def BothInclusions (p : ℂ) (ε : ℝ) (n : ℕ) (A : Finset (Fin 2 → ℤ)) : Prop :=
  (∀ x : Fin 2 → ℤ, scaledSite n x ∈ innerNbhd (limitShape p) ε → x ∈ A) ∧
    ∀ x ∈ A, scaledSite n x ∈ outerNbhd (limitShape p) ε

/-- Line 910, "monotonicity of the neighborhoods": the inclusions for `ε'` give those for `ε ≥ ε'`. -/
theorem BothInclusions.mono {p : ℂ} {ε' ε : ℝ} (h : ε' ≤ ε) {n : ℕ} {A : Finset (Fin 2 → ℤ)}
    (hA : BothInclusions p ε' n A) : BothInclusions p ε n A :=
  ⟨fun x hx => hA.1 x (RotorLimit.innerNbhd_anti _ h hx), fun x hx => Metric.thickening_mono h _ (hA.2 x hx)⟩

/-- `t.multiple-sources` (iii), the display of lines 902-906 with its summability (lines 872-873, 907): for every
`ε > 0`, the probabilities that the inclusions `√n Ω(p)_ε ∩ ℤ² ⊂ A_n ⊂ √n Ω(p)^ε` fail at `n` are summable in `n`.
Here `A_n` is the internal DLA cluster of `2n` particles, `n` started at `0` and `n` at `b_n` (lines 65-75), and the
probability is that of its law `idlaLaw 2 (startingSites n (b n)) (2n)`, so the statement does not depend on a
coupling. As printed: the inner inclusion and `P(G_n^c)` from `eq:ms-idla-inner` with `K = closure Ω(p)_ε` and
`K = closure Ω(p)_δ` (`exists_idla_inner_le`), the outer inclusion on `G_n` from the restart
(`exists_prob_outer_le`), in the coupling `I_{2n} ⊂ A_n` of Step 1 (`idlaLaw_apply`,
`pausedRun_subset_restartRun`). -/
theorem summable_idlaLaw_not_bothInclusions
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ =>
      (idlaLaw 2 (startingSites n (b n)) (2 * n) {A | ¬ BothInclusions p ε n A}).toReal := by
  obtain ⟨δ, hδ, M₃, a₃, ha₃, N₃, hN₃⟩ := exists_prob_outer_le hp hε
  obtain ⟨M₁, a₁, ha₁, N₁, hN₁⟩ := exists_idla_inner_le hp (RotorLimit.isCompact_closure_innerNbhd p ε)
    (RotorLimit.closure_innerNbhd_subset _ hε)
  obtain ⟨M₂, a₂, ha₂, N₂, hN₂⟩ := exists_idla_inner_le hp (RotorLimit.isCompact_closure_innerNbhd p δ)
    (RotorLimit.closure_innerNbhd_subset _ hδ)
  have hsum := (((summable_sq_mul_exp_neg_sqrt ha₁).mul_left M₁).add
    ((summable_sq_mul_exp_neg_sqrt ha₂).mul_left M₂)).add ((summable_sq_mul_exp_neg_sqrt ha₃).mul_left M₃)
  set N₀ := max (max N₁ N₂) N₃ with hN₀
  refine (summable_nat_add_iff N₀).1 (Summable.of_nonneg_of_le (fun n => ENNReal.toReal_nonneg) (fun n => ?_)
    ((summable_nat_add_iff N₀).2 hsum))
  have hn1 : N₁ ≤ n + N₀ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.le_add_left _ _)
  have hn2 : N₂ ≤ n + N₀ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.le_add_left _ _)
  have hn3 : N₃ ≤ n + N₀ := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
  generalize n + N₀ = m at hn1 hn2 hn3 ⊢
  set B : Set (Fin 2 → ℤ) := ↑(toppled m (b m)) with hB
  set E₁ : Set (ℕ → ℕ → ℝ) := {ω | ∃ x : Fin 2 → ℤ,
    scaledSite m x ∈ closure (innerNbhd (limitShape p) ε) ∧ x ∉ settledSet m (b m) ω} with hE₁
  set E₂ : Set (ℕ → ℕ → ℝ) := {ω | ∃ x : Fin 2 → ℤ,
    scaledSite m x ∈ closure (innerNbhd (limitShape p) δ) ∧ x ∉ settledSet m (b m) ω} with hE₂
  set E₃ : Set (ℕ → ℕ → ℝ) :=
    {ω | {y : Fin 2 → ℤ | scaledSite m y ∈ innerNbhd (limitShape p) δ} ⊆ ↑(settledSet m (b m) ω) ∧
      ∃ x ∈ restartRun 2 B (startingSites m (b m)) ω (2 * m), scaledSite m x ∉ outerNbhd (limitShape p) ε}
    with hE₃
  have hsub : {ω | restartRun 2 B (startingSites m (b m)) ω (2 * m) ∈ {A | ¬ BothInclusions p ε m A}} ⊆
      E₁ ∪ E₂ ∪ E₃ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    apply hω
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_contra hxn
      exact h1 ⟨x, subset_closure hx, fun hxI => hxn (pausedRun_subset_restartRun _ _ ω _ hxI)⟩
    · by_contra hxn
      refine h3 ⟨fun y hy => ?_, x, hx, hxn⟩
      by_contra hyn
      exact h2 ⟨y, subset_closure hy, hyn⟩
  have hle : idlaLaw 2 (startingSites m (b m)) (2 * m) {A | ¬ BothInclusions p ε m A} ≤
      walksLaw E₁ + walksLaw E₂ + walksLaw E₃ := by
    rw [idlaLaw_apply B (startingSites m (b m)) (2 * m) MeasurableSet.of_discrete]
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  have h12 : walksLaw E₁ + walksLaw E₂ ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h12, measure_ne_top _ _⟩) hle
  rw [ENNReal.toReal_add h12 (measure_ne_top _ _), ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    at hreal
  exact hreal.trans (add_le_add (add_le_add (hN₁ m hn1) (hN₂ m hn2)) (hN₃ m hn3))

/-- `t.multiple-sources` (iii) (statement lines 95-100; lines 907-911): "the Borel-Cantelli lemma gives both
inclusions eventually almost surely for each fixed `ε`, without using independence between clusters with different
`n`. Intersecting these events of probability one for `ε = 1/j` with `j ≥ 1` and using monotonicity of the
neighborhoods gives both inclusions for every `ε > 0` simultaneously." Under every coupling of the clusters `(A_n)`
(random finite sets `A n` on one probability space, `A n` with the law of the internal DLA cluster of `n` particles
started at `0` and `n` at `b_n`), almost surely, for every `ε > 0` and all sufficiently large `n`,
`√n Ω(p)_ε ∩ ℤ² ⊂ A_n ⊂ √n Ω(p)^ε` (`summable_idlaLaw_not_bothInclusions`, Mathlib's
`measure_setOf_frequently_eq_zero`). -/
theorem t_multiple_sources_iii
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} {A : ℕ → Ω' → Finset (Fin 2 → ℤ)}
    (hA : IsIDLACoupling μ A fun n => idlaLaw 2 (startingSites n (b n)) (2 * n)) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, BothInclusions p ε n (A n ω) := by
  haveI := hA.1
  have hj : ∀ j : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, BothInclusions p (1 / ((j : ℝ) + 1)) n (A n ω) := by
    intro j
    have hs := summable_idlaLaw_not_bothInclusions hp (ε := 1 / ((j : ℝ) + 1)) (by positivity)
    have hlaw : ∀ n, μ {ω | ¬ BothInclusions p (1 / ((j : ℝ) + 1)) n (A n ω)} =
        idlaLaw 2 (startingSites n (b n)) (2 * n) {A | ¬ BothInclusions p (1 / ((j : ℝ) + 1)) n A} := by
      intro n
      rw [show idlaLaw 2 (startingSites n (b n)) (2 * n) = μ.map (A n) from (hA.2 n).2.symm,
        Measure.map_apply (hA.2 n).1 MeasurableSet.of_discrete]
      rfl
    have htsum : ∑' n, μ {ω | ¬ BothInclusions p (1 / ((j : ℝ) + 1)) n (A n ω)} ≠ ∞ := by
      have he : ∀ n, μ {ω | ¬ BothInclusions p (1 / ((j : ℝ) + 1)) n (A n ω)} = ENNReal.ofReal
          (idlaLaw 2 (startingSites n (b n)) (2 * n) {A | ¬ BothInclusions p (1 / ((j : ℝ) + 1)) n A}).toReal :=
        fun n => by rw [← hlaw n, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [tsum_congr he, ← ENNReal.ofReal_tsum_of_nonneg (fun n => ENNReal.toReal_nonneg) hs]
      exact ENNReal.ofReal_ne_top
    have h0 := measure_setOf_frequently_eq_zero htsum
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
    exact not_frequently.1 hω |>.mono fun n hn => not_not.1 hn
  filter_upwards [ae_all_iff.2 hj] with ω hω ε hε
  obtain ⟨j, hj'⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  exact ⟨N, fun n hn => (hN n hn).mono hj'.le⟩

/-- `t.multiple-sources` (iii) for the canonical coupling (the clusters for every `n` built from the same family of
independent walks `ω`, as in `c.idla-hausdorff`): almost surely, for every `ε > 0` and all sufficiently large `n`,
`√n Ω(p)_ε ∩ ℤ² ⊂ A_n ⊂ √n Ω(p)^ε`. -/
theorem t_multiple_sources_iii_walks
    {p : ℂ} {b : ℕ → Fin 2 → ℤ} (hp : Tendsto (fun n : ℕ => pn n (b n)) atTop (𝓝 p)) :
    ∀ᵐ ω ∂walksLaw, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (∀ x : Fin 2 → ℤ, scaledSite n x ∈ innerNbhd (limitShape p) ε →
        x ∈ idlaCluster 2 (startingSites n (b n)) ω (2 * n)) ∧
      ∀ x ∈ idlaCluster 2 (startingSites n (b n)) ω (2 * n), scaledSite n x ∈ outerNbhd (limitShape p) ε :=
  t_multiple_sources_iii hp (A := fun n ω => idlaCluster 2 (startingSites n (b n)) ω (2 * n))
    ⟨inferInstance, fun _ => ⟨measurable_idlaCluster _ _, rfl⟩⟩

end IDLALimit

end LaplacianGrowth.MultipleSources
