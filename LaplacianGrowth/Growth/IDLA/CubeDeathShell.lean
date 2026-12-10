import LaplacianGrowth.Growth.IDLA.Measurable
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Walk.StrongMarkov

/-! # The lattice, visits, measurability, one particle, and Step 1 (one shell) of `l.cubedeath`

Part of `LaplacianGrowth.Growth.IDLA.CubeDeath` (split along its sections; the main results are in that module). -/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA

open LaplacianGrowth

variable {d : ℕ}

/-! ### The lattice: one step, cubes, entrance sites -/

/-- One step of the walk on `ℤ^d` changes each coordinate by at most one (lines 694-695: "each step changes `|x|_∞`
by at most one"). -/
theorem zd_stepTo_sub_le (x : Fin d → ℤ) (u : ℝ) (i : Fin d) : |(zd d).stepTo x u i - x i| ≤ 1 := by
  have hhead : ∀ k : Fin ((zd d).deg x), |(zd d).head x k i - x i| ≤ 1 := by
    intro k
    dsimp only [zd]
    split_ifs with hk
    · rw [Pi.add_apply, add_sub_cancel_left, Pi.single_apply]
      split_ifs <;> simp
    · rw [Pi.sub_apply, sub_sub_cancel_left, abs_neg, Pi.single_apply]
      split_ifs <;> simp
  unfold Digraph.stepTo
  split_ifs with h
  · exact hhead _
  · simp

/-- The cubes `𝒬(0, a)` are nested. -/
theorem zdCube_zero_mono {a b : ℕ} (hab : a ≤ b) : zdCube d 0 a ⊆ zdCube d 0 b := by
  intro y hy
  rw [mem_zdCube] at hy ⊢
  intro i
  exact (hy i).trans (by exact_mod_cast hab)

/-- The site where the walk first enters `𝒬(0, ℓ + 1)` from outside lies outside `𝒬(0, ℓ)` (lines 656-657: "the site
where it enters lies outside `𝒬(0, R_j - 1)`"; lines 694-696). FILL: one step changes each coordinate by at most one
(`zd_stepTo_sub_le`). -/
theorem walkPath_hitTime_zdCube_notMem {x : Fin d → ℤ} {ω : ℕ → ℝ} {ℓ u : ℕ} (hx : x ∉ zdCube d 0 (ℓ + 1))
    (hu : Digraph.hitTime (zdCube d 0 (ℓ + 1) : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = u) :
    (zd d).walkPath x ω u ∉ zdCube d 0 ℓ := by
  rw [Digraph.hitT_eq_nat_iff] at hu
  obtain ⟨hin, hbefore⟩ := hu
  cases u with
  | zero => exact absurd hin hx
  | succ u =>
    intro hmem
    apply hbefore u (Nat.lt_succ_self u)
    rw [Finset.mem_coe, mem_zdCube]
    intro i
    have h1 := zd_stepTo_sub_le ((zd d).walkPath x ω u) (ω u) i
    have h2 := (mem_zdCube.1 hmem) i
    have h3 : (zd d).walkPath x ω (u + 1) = (zd d).stepTo ((zd d).walkPath x ω u) (ω u) := rfl
    rw [h3] at h2
    simp only [Pi.zero_apply, sub_zero] at h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### Visits by the settling time -/

/-- The path `p` visits `Q` by its settling time, the hitting time of the unoccupied sites `Sᶜ` (`S` the occupied set):
lines 659-660, "visits `𝒬(0, R_i)` by its settling time (infinite if it never settles)", the settling time included. -/
def SettleVisit (S Q : Set (Fin d → ℤ)) (p : ℕ → Fin d → ℤ) : Prop :=
  ∃ t : ℕ, (t : ℕ∞) ≤ Digraph.hitTime Sᶜ p ∧ p t ∈ Q

theorem SettleVisit.mono {S Q Q' : Set (Fin d → ℤ)} {p : ℕ → Fin d → ℤ} (hQ : Q ⊆ Q') (h : SettleVisit S Q p) :
    SettleVisit S Q' p := by
  obtain ⟨t, ht, hp⟩ := h
  exact ⟨t, ht, hQ hp⟩

/-- The event that the walk from `x` visits `Q` by its settling time is measurable. -/
theorem measurableSet_settleVisit (S Q : Set (Fin d → ℤ)) (x : Fin d → ℤ) :
    MeasurableSet {u : ℕ → ℝ | SettleVisit S Q ((zd d).walkPath x u)} := by
  have hp := Digraph.measurable_walkPath (zd d) x
  have e : {u : ℕ → ℝ | SettleVisit S Q ((zd d).walkPath x u)} =
      ⋃ t : ℕ, {u | (t : ℕ∞) ≤ Digraph.hitTime Sᶜ ((zd d).walkPath x u) ∧ (zd d).walkPath x u t ∈ Q} := by
    ext u
    simp only [SettleVisit, Set.mem_setOf_eq, Set.mem_iUnion]
  rw [e]
  refine MeasurableSet.iUnion fun t => measurableSet_setOf.2 ?_
  exact ((measurable_of_countable fun e : ℕ∞ => (t : ℕ∞) ≤ e).comp ((Digraph.measurable_hitTime _).comp hp)).and
    ((measurable_of_countable fun y : Fin d → ℤ => y ∈ Q).comp ((measurable_pi_apply t).comp hp))

/-- Additional particle `j` visits `Q` (lines 619, 632, 659-660): its walk is in `Q` at some time up to its settling
time, the hitting time of the sites outside the occupied set `releaseRun d O s ω j` at its release. -/
def ParticleVisits (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (j : ℕ)
    (Q : Set (Fin d → ℤ)) : Prop :=
  SettleVisit (releaseRun d O s ω j) Q ((zd d).walkPath (s j) (ω j))

open Classical in
/-- The number of the particles `0, …, n - 1` that visit `Q`. With `n = k` and `Q = 𝒬(0, R_j)` it is `V_j` (lines
631-632). -/
noncomputable def visitCount (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ)
    (Q : Set (Fin d → ℤ)) : ℕ :=
  ((Finset.range n).filter fun m => ParticleVisits d O s ω m Q).card

open Classical in
/-- `M_t` (lines 663-665): the number of the first `t` particles entering `Qo` (lines 653-654: "the first `j` of them that
enter `𝒬(0, R_j)`") that visit `Qi`. Particle `m` is among the first `t` particles entering `Qo` when it enters `Qo` and
fewer than `t` earlier particles do; a particle that does not exist is not counted. -/
noncomputable def firstVisitCount (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (k : ℕ)
    (Qi Qo : Set (Fin d → ℤ)) (t : ℕ) : ℕ :=
  ((Finset.range k).filter fun m =>
    ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo < t ∧ ParticleVisits d O s ω m Qi).card

/-- The weight `2^{M_{t-1}}` (lines 665-667) on the event that `t - 1` particles before particle `n` enter `Qo`: there
`M_{t-1}` is the number of the particles before `n` that visit `Qi` (`firstVisitCount_eq_of_count_eq`). It depends only
on the walks of the particles before `n` (`shellWeight_update`). -/
noncomputable def shellWeight (d : ℕ) (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Qi Qo : Set (Fin d → ℤ)) (t n : ℕ)
    (ω : ℕ → ℕ → ℝ) : ℝ≥0∞ :=
  if visitCount d O s ω n Qo = t then 2 ^ visitCount d O s ω n Qi else 0

section Counting

open Classical

variable (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ)

theorem visitCount_succ (n : ℕ) (Q : Set (Fin d → ℤ)) :
    visitCount d O s ω (n + 1) Q = visitCount d O s ω n Q + if ParticleVisits d O s ω n Q then 1 else 0 := by
  unfold visitCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- `V_k ≤ k` (line 634). -/
theorem visitCount_le (n : ℕ) (Q : Set (Fin d → ℤ)) : visitCount d O s ω n Q ≤ n := by
  unfold visitCount
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem visitCount_mono (Q : Set (Fin d → ℤ)) {n n' : ℕ} (h : n ≤ n') :
    visitCount d O s ω n Q ≤ visitCount d O s ω n' Q := by
  unfold visitCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_subset_range.2 h))

/-- `V_j` is nondecreasing in `j` (line 634): a particle that visits a cube visits every larger cube. -/
theorem visitCount_mono_right (n : ℕ) {Q Q' : Set (Fin d → ℤ)} (hQ : Q ⊆ Q') :
    visitCount d O s ω n Q ≤ visitCount d O s ω n Q' := by
  unfold visitCount
  refine Finset.card_le_card fun m hm => ?_
  simp only [Finset.mem_filter] at hm ⊢
  exact ⟨hm.1, hm.2.mono hQ⟩

/-- The occupied sites of `Q` that are not sites of `O` were settled by earlier particles that visit `Q`, one site per
particle (lines 654-655, "only earlier particles among these `j` can have settled in it"; line 699, "`ρ` distinct
earlier particles settled at them"): a particle settles at the site where its walk is at its settling time. -/
theorem card_addedRun_inter_le (Q : Finset (Fin d → ℤ)) (n : ℕ) :
    (addedRun d O s ω n ∩ Q).card ≤ visitCount d O s ω n ↑Q := by
  induction n with
  | zero => simp [addedRun]
  | succ n ih =>
    rw [visitCount_succ]
    simp only [addedRun]
    by_cases heQ : exitSite (O ∪ ↑(addedRun d O s ω n)) ((zd d).walkPath (s n) (ω n)) ∈ Q
    · have hv : ParticleVisits d O s ω n ↑Q := by
        refine ⟨(Digraph.hitTime (releaseRun d O s ω n)ᶜ ((zd d).walkPath (s n) (ω n))).toNat,
          ENat.coe_toNat_le_self _, ?_⟩
        rw [releaseRun_eq_union]
        exact Finset.mem_coe.2 heQ
      rw [Finset.insert_inter_of_mem heQ, if_pos hv]
      exact (Finset.card_insert_le _ _).trans (by omega)
    · rw [Finset.insert_inter_of_notMem heQ]
      exact ih.trans (Nat.le_add_right _ _)

variable {O s ω}

variable (k : ℕ) {Qi Qo : Set (Fin d → ℤ)}

/-- `M_{t+1} = M_t + #{particles that are the (t+1)-th to enter `Qo` and visit `Qi`}`. -/
theorem firstVisitCount_succ (t : ℕ) :
    firstVisitCount d O s ω k Qi Qo (t + 1) = firstVisitCount d O s ω k Qi Qo t +
      ((Finset.range k).filter fun m =>
        ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo = t ∧ ParticleVisits d O s ω m Qi).card := by
  unfold firstVisitCount
  have hdisj : Disjoint ((Finset.range k).filter fun m =>
        ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo < t ∧ ParticleVisits d O s ω m Qi)
      ((Finset.range k).filter fun m =>
        ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo = t ∧ ParticleVisits d O s ω m Qi) := by
    rw [Finset.disjoint_filter]
    intro m _ h1 h2
    have := h1.2.1
    have := h2.2.1
    omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hm, he, hc, hv⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
    · exact Or.inl ⟨hm, he, hc, hv⟩
    · exact Or.inr ⟨hm, he, hc, hv⟩
  · rintro (⟨hm, he, hc, hv⟩ | ⟨hm, he, hc, hv⟩)
    · exact ⟨hm, he, by omega, hv⟩
    · exact ⟨hm, he, by omega, hv⟩

/-- At most one particle is the `(t+1)`-th to enter `Qo`. -/
theorem card_entering_eq_le_one (t : ℕ) :
    ((Finset.range k).filter fun m => ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo = t).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter] at ha hb
  by_contra hab
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have h1 := visitCount_mono O s ω Qo (show a + 1 ≤ b by omega)
    rw [visitCount_succ, if_pos ha.2.1] at h1
    omega
  · have h1 := visitCount_mono O s ω Qo (show b + 1 ≤ a by omega)
    rw [visitCount_succ, if_pos hb.2.1] at h1
    omega

/-- Given that `t` particles before particle `n` enter `Qo`, `M_t` is the number of the particles before `n` that visit
`Qi` (lines 665-666: "`M_{t-1}` is determined"). -/
theorem firstVisitCount_eq_of_count_eq (hQ : Qi ⊆ Qo) {n t : ℕ} (hn : n ≤ k)
    (hc : visitCount d O s ω n Qo = t) :
    firstVisitCount d O s ω k Qi Qo t = visitCount d O s ω n Qi := by
  unfold firstVisitCount visitCount
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hm, -, hc', hv⟩
    refine ⟨?_, hv⟩
    by_contra hmn
    have := visitCount_mono O s ω Qo (not_lt.1 hmn)
    unfold visitCount at this hc
    omega
  · rintro ⟨hm, hv⟩
    have he : ParticleVisits d O s ω m Qo := hv.mono hQ
    have h1 := visitCount_mono O s ω Qo (show m + 1 ≤ n by omega)
    rw [visitCount_succ, if_pos he] at h1
    unfold visitCount at h1 hc
    exact ⟨by omega, he, by omega, hv⟩

/-- On `{V_j ≤ j}`, every particle that visits `Qi` enters `Qo` and is among the first `j` that do, so `M_j = V_i`
(lines 668-670). -/
theorem firstVisitCount_eq_visitCount (hQ : Qi ⊆ Qo) {t : ℕ} (hV : visitCount d O s ω k Qo ≤ t) :
    firstVisitCount d O s ω k Qi Qo t = visitCount d O s ω k Qi := by
  unfold firstVisitCount
  rw [visitCount]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hm, -, -, hv⟩
    exact ⟨hm, hv⟩
  · rintro ⟨hm, hv⟩
    have he : ParticleVisits d O s ω m Qo := hv.mono hQ
    have h1 := visitCount_mono O s ω Qo (show m + 1 ≤ k by omega)
    rw [visitCount_succ, if_pos he] at h1
    exact ⟨hm, he, by omega, hv⟩

/-- Pointwise form of `2^{M_{t+1}} = 2^{M_t} (1 + (M_{t+1} - M_t))` (lines 665-667): if the `(t+1)`-th particle `n`
entering `Qo` visits `Qi`, then `M_{t+1} = M_t + 1` and `2^{M_t}` is the weight `shellWeight` of `n`. -/
theorem two_pow_firstVisitCount_succ_le (hQ : Qi ⊆ Qo) (t : ℕ) :
    (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo (t + 1) ≤ 2 ^ firstVisitCount d O s ω k Qi Qo t +
      ∑ n ∈ Finset.range k, {ω' | ParticleVisits d O s ω' n Qi}.indicator (shellWeight d O s Qi Qo t n) ω := by
  rw [firstVisitCount_succ]
  have hX : ((Finset.range k).filter fun m =>
      ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo = t ∧ ParticleVisits d O s ω m Qi).card ≤ 1 := by
    refine (Finset.card_le_card fun m hm => ?_).trans
      (card_entering_eq_le_one (O := O) (s := s) (ω := ω) (Qo := Qo) k t)
    simp only [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hX with h0 | h1
  · rw [h0, add_zero]
    exact le_self_add
  · obtain ⟨n, hn⟩ := Finset.card_eq_one.1 h1
    have hnX : n ∈ (Finset.range k).filter fun m =>
        ParticleVisits d O s ω m Qo ∧ visitCount d O s ω m Qo = t ∧ ParticleVisits d O s ω m Qi := by
      rw [hn]
      exact Finset.mem_singleton_self n
    simp only [Finset.mem_filter, Finset.mem_range] at hnX
    obtain ⟨hnk, -, hc, hv⟩ := hnX
    have hM := firstVisitCount_eq_of_count_eq k hQ hnk.le hc
    have hterm : {ω' | ParticleVisits d O s ω' n Qi}.indicator (shellWeight d O s Qi Qo t n) ω =
        2 ^ firstVisitCount d O s ω k Qi Qo t := by
      rw [Set.indicator_apply, if_pos (show ω ∈ {ω' | ParticleVisits d O s ω' n Qi} from hv), shellWeight,
        if_pos hc, hM]
    rw [h1, pow_add, pow_one, mul_two]
    gcongr
    rw [← hterm]
    exact Finset.single_le_sum (f := fun n =>
      {ω' | ParticleVisits d O s ω' n Qi}.indicator (shellWeight d O s Qi Qo t n) ω)
      (fun _ _ => zero_le) (Finset.mem_range.2 hnk)

/-- Summing the weights of the particles entering `Qo` gives at most `2^{M_t}`: at most one particle is the
`(t+1)`-th to enter. -/
theorem sum_indicator_shellWeight_le (hQ : Qi ⊆ Qo) (t : ℕ) :
    ∑ n ∈ Finset.range k, {ω' | ParticleVisits d O s ω' n Qo}.indicator (shellWeight d O s Qi Qo t n) ω ≤
      2 ^ firstVisitCount d O s ω k Qi Qo t := by
  have hzero : ∀ n ∈ Finset.range k, ¬ (ParticleVisits d O s ω n Qo ∧ visitCount d O s ω n Qo = t) →
      {ω' | ParticleVisits d O s ω' n Qo}.indicator (shellWeight d O s Qi Qo t n) ω = 0 := by
    intro n _ h
    by_cases he : ParticleVisits d O s ω n Qo
    · rw [Set.indicator_apply, if_pos (show ω ∈ {ω' | ParticleVisits d O s ω' n Qo} from he), shellWeight,
        if_neg fun hc => h ⟨he, hc⟩]
    · rw [Set.indicator_apply, if_neg (show ω ∉ {ω' | ParticleVisits d O s ω' n Qo} from he)]
  by_cases hex : ∃ n ∈ Finset.range k, ParticleVisits d O s ω n Qo ∧ visitCount d O s ω n Qo = t
  · obtain ⟨n, hn, he, hc⟩ := hex
    rw [Finset.sum_eq_single n]
    · rw [Set.indicator_apply, if_pos (show ω ∈ {ω' | ParticleVisits d O s ω' n Qo} from he), shellWeight,
        if_pos hc, firstVisitCount_eq_of_count_eq k hQ (Finset.mem_range.1 hn).le hc]
    · intro n' hn' hne
      refine hzero n' hn' fun h' => hne ?_
      refine Finset.card_le_one.1
        (card_entering_eq_le_one (O := O) (s := s) (ω := ω) (Qo := Qo) k t) n' ?_ n ?_
      · simp only [Finset.mem_filter]
        exact ⟨hn', h'⟩
      · simp only [Finset.mem_filter]
        exact ⟨hn, he, hc⟩
    · intro h
      exact absurd hn h
  · rw [Finset.sum_eq_zero fun n hn => hzero n hn fun h => hex ⟨n, hn, h⟩]
    exact zero_le

end Counting

/-! ### Dependence on the walks, measurability -/

theorem releaseRun_congr (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) {ω ω' : ℕ → ℕ → ℝ} {n : ℕ}
    (h : ∀ m < n, ω m = ω' m) : releaseRun d O s ω n = releaseRun d O s ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [releaseRun]
    rw [ih fun m hm => h m (by omega), h n (by omega)]

theorem particleVisits_congr (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ))
    {ω ω' : ℕ → ℕ → ℝ} {j : ℕ} (h : ∀ m ≤ j, ω m = ω' m) :
    ParticleVisits d O s ω j Q ↔ ParticleVisits d O s ω' j Q := by
  unfold ParticleVisits
  rw [releaseRun_congr O s fun m hm => h m hm.le, h j le_rfl]

open Classical in
theorem visitCount_congr (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ))
    {ω ω' : ℕ → ℕ → ℝ} {n : ℕ} (h : ∀ m < n, ω m = ω' m) :
    visitCount d O s ω n Q = visitCount d O s ω' n Q := by
  unfold visitCount
  refine congrArg Finset.card (Finset.filter_congr fun m hm => particleVisits_congr O s Q fun m' hm' => h m' ?_)
  have := Finset.mem_range.1 hm
  omega

/-- The weight of particle `n` depends only on the walks of the particles before `n`. -/
theorem shellWeight_update (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Qi Qo : Set (Fin d → ℤ)) (t n : ℕ)
    (ω : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    shellWeight d O s Qi Qo t n (Function.update ω n u) = shellWeight d O s Qi Qo t n ω := by
  have h : ∀ m < n, Function.update ω n u m = ω m := fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) u ω
  unfold shellWeight
  rw [visitCount_congr O s Qo h, visitCount_congr O s Qi h]

/-- With the walks of the particles before `n` fixed, particle `n` visits `Q` exactly when its own walk `u` visits `Q`
by its settling time for the occupied set left by the earlier particles. -/
theorem particleVisits_update_self (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ)) (n : ℕ)
    (ω : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    ParticleVisits d O s (Function.update ω n u) n Q ↔
      SettleVisit (releaseRun d O s ω n) Q ((zd d).walkPath (s n) u) := by
  unfold ParticleVisits
  rw [releaseRun_congr O s (fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) u ω), Function.update_self]

theorem measurableSet_particleVisits (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ)) (j : ℕ) :
    MeasurableSet {ω : ℕ → ℕ → ℝ | ParticleVisits d O s ω j Q} :=
  measurableSet_visit_releaseRun O s Q j

open Classical in
theorem measurable_visitCount (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Q : Set (Fin d → ℤ)) (n : ℕ) :
    Measurable fun ω => visitCount d O s ω n Q := by
  unfold visitCount
  simp only [Finset.card_filter]
  exact Finset.measurable_sum _ fun m _ =>
    Measurable.ite (measurableSet_particleVisits O s Q m) measurable_const measurable_const

open Classical in
theorem measurable_firstVisitCount (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k : ℕ) (Qi Qo : Set (Fin d → ℤ))
    (t : ℕ) : Measurable fun ω => firstVisitCount d O s ω k Qi Qo t := by
  unfold firstVisitCount
  simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
  refine (measurableSet_particleVisits O s Qo m).inter ((measurableSet_setOf.2 ?_).inter
    (measurableSet_particleVisits O s Qi m))
  exact (measurable_from_nat (f := fun c : ℕ => c < t)).comp (measurable_visitCount O s Qo m)

theorem measurable_shellWeight (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (Qi Qo : Set (Fin d → ℤ)) (t n : ℕ) :
    Measurable (shellWeight d O s Qi Qo t n) := by
  unfold shellWeight
  exact Measurable.ite ((measurable_visitCount O s Qo n) (measurableSet_singleton t))
    ((measurable_from_nat (f := fun c : ℕ => (2 : ℝ≥0∞) ^ c)).comp (measurable_visitCount O s Qi n))
    measurable_const

/-! ### One particle: the strong Markov property at the entrance time and `l.thetrenches` -/

/-- The independence of the walks (line 616) for nonnegative functions: the expectation of a function of the walks is
the expectation, over the other walks, of the integral over the walk `u` of particle `i`. FILL (the conditioning on
the earlier walks of lines 660-661 and 665-666). -/
theorem lintegral_walksLaw_eq_update (i : ℕ) {F : (ℕ → ℕ → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F ω ∂walksLaw = ∫⁻ ω, ∫⁻ u, F (Function.update ω i u) ∂driverLaw ∂walksLaw := by
  have hm : Measurable (fun p : (ℕ → ℕ → ℝ) × (ℕ → ℝ) => Function.update p.1 i p.2) := measurable_update'
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  conv_lhs => rw [← map_update_walksLaw i]
  rw [lintegral_map hF hm]
  exact lintegral_prod _ (hF.comp hm).aemeasurable

/-- The strong Markov property at the entrance time `T` of `Qo` (lines 657-661): if, from every entrance site `X_T`, the
walk visits `Qi` by its settling time with probability at most `c`, then the walk visits `Qi` by its settling time with
probability at most `c` times the probability that it enters `Qo` by its settling time. -/
theorem driverLaw_settleVisit_le_of_entrance {S Qi Qo : Set (Fin d → ℤ)} (hQ : Qi ⊆ Qo) (x : Fin d → ℤ)
    {c : ℝ≥0∞}
    (hent : ∀ ω : ℕ → ℝ, Digraph.hitTime Qo ((zd d).walkPath x ω) ≠ ⊤ →
      driverLaw {ω' | (zd d).walkPath ((zd d).walkPath x ω (Digraph.hitTime Qo ((zd d).walkPath x ω)).toNat) ω' ∈
        {q : ℕ → Fin d → ℤ | Digraph.hitTime Qi q ≠ ⊤ ∧ Digraph.hitTime Qi q ≤ Digraph.hitTime Sᶜ q}} ≤ c) :
    driverLaw {ω | SettleVisit S Qi ((zd d).walkPath x ω)} ≤
      c * driverLaw {ω | SettleVisit S Qo ((zd d).walkPath x ω)} := by
  have hT : IsPathStoppingTimeENat (Digraph.hitTime Qo : (ℕ → Fin d → ℤ) → ℕ∞) :=
    Digraph.isPathStoppingTimeENat_hitTime Qo
  -- the event "the walk enters `Qo` by its settling time" is decided by the path up to the entrance time
  have hE : ∀ q q' : ℕ → Fin d → ℤ, ∀ k : ℕ, Digraph.hitTime Qo q = k → (∀ j ≤ k, q j = q' j) →
      q ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime Qo q ≤ Digraph.hitTime Sᶜ q} →
      q' ∈ {q : ℕ → Fin d → ℤ | Digraph.hitTime Qo q ≤ Digraph.hitTime Sᶜ q} := by
    intro q q' k hk hqq' hq
    simp only [Set.mem_setOf_eq] at hq ⊢
    rw [hT q q' k hk hqq']
    have hkS : (k : ℕ∞) ≤ Digraph.hitTime Sᶜ q := by rw [← hk]; exact hq
    refine Digraph.hitT_ge_of_forall _ _ _ fun j hj => ?_
    by_contra hjk
    have hjk' : j < k := not_le.1 hjk
    have hqj : q j ∈ S := mem_of_lt_hitTime (lt_of_lt_of_le (by exact_mod_cast hjk') hkS)
    rw [hqq' j hjk'.le] at hqj
    exact hj hqj
  have hB : MeasurableSet
      {q : ℕ → Fin d → ℤ | Digraph.hitTime Qi q ≠ ⊤ ∧ Digraph.hitTime Qi q ≤ Digraph.hitTime Sᶜ q} := by
    have h12 : Measurable fun q : ℕ → Fin d → ℤ => (Digraph.hitTime Qi q, Digraph.hitTime Sᶜ q) :=
      (Digraph.measurable_hitTime Qi).prodMk (Digraph.measurable_hitTime Sᶜ)
    exact h12 (Set.to_countable {e : ℕ∞ × ℕ∞ | e.1 ≠ ⊤ ∧ e.1 ≤ e.2}).measurableSet
  have hSM := (zd d).driverLaw_strongMarkov x hT _ hE _ hB
  refine (measure_mono ?_).trans (hSM.le.trans ?_)
  · -- a visit to `Qi` by the settling time passes through the entrance into `Qo`, and continues from there
    rintro ω ⟨t, ht, hpt⟩
    have hpt' : (zd d).walkPath x ω t ∈ Qo := hQ hpt
    have hTt : Digraph.hitTime Qo ((zd d).walkPath x ω) ≤ t := Digraph.hitT_le_of_mem _ _ t hpt'
    obtain ⟨u, -, hTu⟩ := Digraph.hitT_attain _ _ (ne_top_of_le_ne_top (ENat.coe_ne_top t) hTt)
    have hut : u ≤ t := by
      rw [hTu] at hTt
      exact_mod_cast hTt
    refine ⟨?_, hTt.trans ht, lt_of_le_of_lt hTt (ENat.coe_lt_top t)⟩
    simp only [Set.mem_setOf_eq]
    rw [hTu, ENat.toNat_coe]
    have hin : Digraph.hitTime Qi (fun n => (zd d).walkPath x ω (u + n)) ≤ ((t - u : ℕ) : ℕ∞) := by
      refine Digraph.hitT_le_of_mem _ _ (t - u) ?_
      show (zd d).walkPath x ω (u + (t - u)) ∈ Qi
      rw [Nat.add_sub_cancel' hut]
      exact hpt
    refine ⟨ne_top_of_le_ne_top (ENat.coe_ne_top _) hin, hin.trans ?_⟩
    refine Digraph.hitT_ge_of_forall _ _ _ fun j hj => ?_
    by_contra hjt
    have hjt' : j < t - u := not_le.1 hjt
    have hlt : ((u + j : ℕ) : ℕ∞) < Digraph.hitTime Sᶜ ((zd d).walkPath x ω) :=
      lt_of_lt_of_le (by exact_mod_cast (show u + j < t by omega)) ht
    exact hj (mem_of_lt_hitTime hlt)
  · calc _ ≤ ∫⁻ _ in {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | Digraph.hitTime Qo q ≤ Digraph.hitTime Sᶜ q} ∧
            Digraph.hitTime Qo ((zd d).walkPath x ω) < ⊤}, c ∂driverLaw :=
          setLIntegral_mono measurable_const fun ω hω => hent ω hω.2.ne
      _ = c * driverLaw {ω | (zd d).walkPath x ω ∈
            {q : ℕ → Fin d → ℤ | Digraph.hitTime Qo q ≤ Digraph.hitTime Sᶜ q} ∧
            Digraph.hitTime Qo ((zd d).walkPath x ω) < ⊤} := setLIntegral_const _ _
      _ ≤ c * driverLaw {ω | SettleVisit S Qo ((zd d).walkPath x ω)} := by
          refine mul_le_mul_right (measure_mono ?_) c
          rintro ω ⟨hE', hT'⟩
          obtain ⟨u, hu, hTu⟩ := Digraph.hitT_attain _ _ hT'.ne
          refine ⟨u, ?_, hu⟩
          rw [← hTu]
          exact hE'

/-- Lines 653-661 for one particle: a walk from outside `𝒬(0, a + h + 1)`, with occupied set `S`, visits `𝒬(0, a)` by
its settling time with probability at most `p` times the probability that it enters `𝒬(0, a + h + 1)` by its settling
time, when `l.thetrenches` bounds the probability by `p` from every site outside `𝒬(0, a + h)` (the entrance site lies
there, `walkPath_hitTime_zdCube_notMem`). -/
theorem driverLaw_settleVisit_cube_le {S : Set (Fin d → ℤ)} {a h : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (htr : ∀ x : Fin d → ℤ, x ∉ zdCube d 0 (a + h) →
      (driverLaw {ω | Digraph.hitTime ↑(zdCube d 0 a) ((zd d).walkPath x ω) ≠ ⊤ ∧
          Digraph.hitTime ↑(zdCube d 0 a) ((zd d).walkPath x ω) ≤
            Digraph.hitTime Sᶜ ((zd d).walkPath x ω)}).toReal ≤ p)
    {x : Fin d → ℤ} (hx : x ∉ zdCube d 0 (a + h + 1)) :
    driverLaw {ω | SettleVisit S ↑(zdCube d 0 a) ((zd d).walkPath x ω)} ≤
      ENNReal.ofReal p * driverLaw {ω | SettleVisit S ↑(zdCube d 0 (a + h + 1)) ((zd d).walkPath x ω)} := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  refine driverLaw_settleVisit_le_of_entrance (Finset.coe_subset.2 (zdCube_zero_mono (by omega))) x
    fun ω hω => ?_
  obtain ⟨u, -, hu⟩ := Digraph.hitT_attain _ _ hω
  rw [hu, ENat.toNat_coe]
  have hy : (zd d).walkPath x ω u ∉ zdCube d 0 (a + h) := walkPath_hitTime_zdCube_notMem hx hu
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hp).2 (htr _ hy)

/-! ### Step 1: one shell -/

section Shell

variable (O : Set (Fin d → ℤ)) (s : ℕ → Fin d → ℤ) (k : ℕ) {Qi Qo : Set (Fin d → ℤ)}

/-- Lines 657-661 and 665-667 for the `t`-th particle `n` entering `Qo`: with the earlier walks fixed, particle `n`
visits `Qi` with at most `p` times the probability that it enters `Qo`, on the event that fewer than `j` earlier
particles entered `Qo`. Integrating out the walk of `n` (`lintegral_walksLaw_eq_update`). -/
theorem lintegral_indicator_shellWeight_le {p : ℝ} {j t : ℕ} (ht : t < j)
    (H1 : ∀ n < k, ∀ ω, visitCount d O s ω n Qo < j →
      driverLaw {u | SettleVisit (releaseRun d O s ω n) Qi ((zd d).walkPath (s n) u)} ≤
        ENNReal.ofReal p * driverLaw {u | SettleVisit (releaseRun d O s ω n) Qo ((zd d).walkPath (s n) u)})
    {n : ℕ} (hn : n < k) :
    ∫⁻ ω, {ω' | ParticleVisits d O s ω' n Qi}.indicator (shellWeight d O s Qi Qo t n) ω ∂walksLaw ≤
      ENNReal.ofReal p *
        ∫⁻ ω, {ω' | ParticleVisits d O s ω' n Qo}.indicator (shellWeight d O s Qi Qo t n) ω ∂walksLaw := by
  classical
  have key : ∀ (Q : Set (Fin d → ℤ)) (ω : ℕ → ℕ → ℝ) (u : ℕ → ℝ),
      {ω' | ParticleVisits d O s ω' n Q}.indicator (shellWeight d O s Qi Qo t n) (Function.update ω n u) =
        shellWeight d O s Qi Qo t n ω *
          {u' | SettleVisit (releaseRun d O s ω n) Q ((zd d).walkPath (s n) u')}.indicator 1 u := by
    intro Q ω u
    simp only [Set.indicator_apply, Set.mem_setOf_eq, particleVisits_update_self, shellWeight_update,
      Pi.one_apply]
    split_ifs <;> simp
  have hint : ∀ (Q : Set (Fin d → ℤ)) (ω : ℕ → ℕ → ℝ),
      ∫⁻ u, {ω' | ParticleVisits d O s ω' n Q}.indicator (shellWeight d O s Qi Qo t n) (Function.update ω n u)
          ∂driverLaw =
        shellWeight d O s Qi Qo t n ω *
          driverLaw {u' | SettleVisit (releaseRun d O s ω n) Q ((zd d).walkPath (s n) u')} := by
    intro Q ω
    simp_rw [key Q ω]
    rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_settleVisit _ _ _)),
      lintegral_indicator_one (measurableSet_settleVisit _ _ _)]
  rw [lintegral_walksLaw_eq_update n
      ((measurable_shellWeight O s Qi Qo t n).indicator (measurableSet_particleVisits O s Qi n)),
    lintegral_walksLaw_eq_update n
      ((measurable_shellWeight O s Qi Qo t n).indicator (measurableSet_particleVisits O s Qo n))]
  simp_rw [hint]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω => ?_
  by_cases hc : visitCount d O s ω n Qo = t
  · rw [← mul_assoc, mul_comm (ENNReal.ofReal p), mul_assoc]
    exact mul_le_mul_right (H1 n hn ω (hc ▸ ht)) _
  · simp [shellWeight, hc]

/-- `E 2^{M_t} ≤ (1 + p) E 2^{M_{t-1}}` and hence `E 2^{M_t} ≤ (1 + p)^t` for `t ≤ j` (lines 663-668). -/
theorem lintegral_two_pow_firstVisitCount_le (hQ : Qi ⊆ Qo) {p : ℝ} {j : ℕ}
    (H1 : ∀ n < k, ∀ ω, visitCount d O s ω n Qo < j →
      driverLaw {u | SettleVisit (releaseRun d O s ω n) Qi ((zd d).walkPath (s n) u)} ≤
        ENNReal.ofReal p * driverLaw {u | SettleVisit (releaseRun d O s ω n) Qo ((zd d).walkPath (s n) u)}) :
    ∀ t ≤ j, ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw ≤ (1 + ENNReal.ofReal p) ^ t := by
  intro t
  induction t with
  | zero =>
    intro _
    have h0 : ∀ ω, firstVisitCount d O s ω k Qi Qo 0 = 0 := by
      intro ω
      unfold firstVisitCount
      simp
    simp [h0]
  | succ t ih =>
    intro ht
    have hmeas : ∀ t' : ℕ, Measurable fun ω => (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t' := fun t' =>
      (measurable_from_nat (f := fun c : ℕ => (2 : ℝ≥0∞) ^ c)).comp (measurable_firstVisitCount O s k Qi Qo t')
    have hGm : ∀ (n : ℕ) (Q : Set (Fin d → ℤ)),
        Measurable ({ω' | ParticleVisits d O s ω' n Q}.indicator (shellWeight d O s Qi Qo t n)) := fun n Q =>
      (measurable_shellWeight O s Qi Qo t n).indicator (measurableSet_particleVisits O s Q n)
    calc ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo (t + 1) ∂walksLaw
        ≤ ∫⁻ ω, ((2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t +
            ∑ n ∈ Finset.range k, {ω' | ParticleVisits d O s ω' n Qi}.indicator
              (shellWeight d O s Qi Qo t n) ω) ∂walksLaw :=
          lintegral_mono fun ω => two_pow_firstVisitCount_succ_le k hQ t
      _ = ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw +
            ∑ n ∈ Finset.range k, ∫⁻ ω, {ω' | ParticleVisits d O s ω' n Qi}.indicator
              (shellWeight d O s Qi Qo t n) ω ∂walksLaw := by
          rw [lintegral_add_left (hmeas t), lintegral_finsetSum _ fun n _ => hGm n Qi]
      _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw +
            ∑ n ∈ Finset.range k, ENNReal.ofReal p * ∫⁻ ω, {ω' | ParticleVisits d O s ω' n Qo}.indicator
              (shellWeight d O s Qi Qo t n) ω ∂walksLaw := by
          gcongr with n hn
          exact lintegral_indicator_shellWeight_le O s k (show t < j by omega) H1 (Finset.mem_range.1 hn)
      _ = ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw +
            ENNReal.ofReal p * ∫⁻ ω, ∑ n ∈ Finset.range k, {ω' | ParticleVisits d O s ω' n Qo}.indicator
              (shellWeight d O s Qi Qo t n) ω ∂walksLaw := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ fun n _ => hGm n Qo]
      _ ≤ ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw +
            ENNReal.ofReal p * ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw := by
          gcongr with ω
          exact sum_indicator_shellWeight_le k hQ t
      _ = (1 + ENNReal.ofReal p) * ∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo t ∂walksLaw := by
          ring
      _ ≤ (1 + ENNReal.ofReal p) * (1 + ENNReal.ofReal p) ^ t := by
          gcongr
          exact ih (by omega)
      _ = (1 + ENNReal.ofReal p) ^ (t + 1) := by ring

/-- Markov's inequality applied to `2^{M_j}` (lines 668-675): `P{V_j ≤ j and V_i > qj} ≤ 2^{-qj} (1 + p)^j`, with
`Qo = 𝒬(0, R_j)` and `Qi = 𝒬(0, R_i)`. -/
theorem walksLaw_shell_le (hQ : Qi ⊆ Qo) {p : ℝ} {j : ℕ}
    (H1 : ∀ n < k, ∀ ω, visitCount d O s ω n Qo < j →
      driverLaw {u | SettleVisit (releaseRun d O s ω n) Qi ((zd d).walkPath (s n) u)} ≤
        ENNReal.ofReal p * driverLaw {u | SettleVisit (releaseRun d O s ω n) Qo ((zd d).walkPath (s n) u)})
    (q : ℝ) :
    walksLaw {ω | visitCount d O s ω k Qo ≤ j ∧ q * j < visitCount d O s ω k Qi} ≤
      (1 + ENNReal.ofReal p) ^ j / ENNReal.ofReal (2 ^ (q * j)) := by
  have h2 : (0 : ℝ) < 2 ^ (q * j) := Real.rpow_pos_of_pos two_pos _
  have hsub : {ω | visitCount d O s ω k Qo ≤ j ∧ q * j < visitCount d O s ω k Qi} ⊆
      {ω | ENNReal.ofReal (2 ^ (q * j)) ≤ (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo j} := by
    rintro ω ⟨hV, hq⟩
    simp only [Set.mem_setOf_eq]
    rw [firstVisitCount_eq_visitCount k hQ hV]
    have h2n : (2 : ℝ≥0∞) ^ visitCount d O s ω k Qi =
        ENNReal.ofReal ((2 : ℝ) ^ (visitCount d O s ω k Qi : ℝ)) := by
      rw [Real.rpow_natCast, ENNReal.ofReal_pow (by norm_num)]
      simp
    rw [h2n]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by norm_num) hq.le)
  have hmeas : Measurable fun ω => (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo j :=
    (measurable_from_nat (f := fun c : ℕ => (2 : ℝ≥0∞) ^ c)).comp (measurable_firstVisitCount O s k Qi Qo j)
  calc walksLaw {ω | visitCount d O s ω k Qo ≤ j ∧ q * j < visitCount d O s ω k Qi}
      ≤ walksLaw {ω | ENNReal.ofReal (2 ^ (q * j)) ≤ (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo j} :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, (2 : ℝ≥0∞) ^ firstVisitCount d O s ω k Qi Qo j ∂walksLaw) / ENNReal.ofReal (2 ^ (q * j)) :=
        meas_ge_le_lintegral_div hmeas.aemeasurable (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top
    _ ≤ (1 + ENNReal.ofReal p) ^ j / ENNReal.ofReal (2 ^ (q * j)) :=
        ENNReal.div_le_div_right (lintegral_two_pow_firstVisitCount_le O s k hQ H1 j le_rfl) _

/-- Step 1 for cubes (lines 650-675): with `Qo = 𝒬(0, a + h + 1)` (`a + h + 1 = R_j`), `Qi = 𝒬(0, a)` (`a = R_i`), `O`
and the starts outside `𝒬(0, a + h + 1)`, `h ≥ 16` and `j ≤ 2^{-2d-4} h^d`, `l.thetrenches` applies to every particle
among the first `j` entering `Qo`: fewer than `j` sites of the cube are occupied (lines 653-656). -/
theorem walksLaw_shell_cube_le {p : ℝ} (hp : 0 ≤ p)
    (htrd : ∀ h ρ : ℕ, 1 ≤ ρ → 16 ≤ h → ∀ O : Set (Fin d → ℤ),
      ((O ∩ ↑(zdCube d 0 (ρ + h))).ncard : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4) →
      ∀ x : Fin d → ℤ, x ∉ zdCube d 0 (ρ + h) →
        (driverLaw {ω | Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≠ ⊤ ∧
            Digraph.hitTime ↑(zdCube d 0 ρ) ((zd d).walkPath x ω) ≤
              Digraph.hitTime Oᶜ ((zd d).walkPath x ω)}).toReal ≤ p)
    {a h j : ℕ} (ha : 1 ≤ a) (hh : 16 ≤ h) (hjh : (j : ℝ) ≤ (h : ℝ) ^ d / 2 ^ (2 * d + 4))
    (hO : ∀ y ∈ O, y ∉ zdCube d 0 (a + h + 1)) (hs : ∀ n < k, s n ∉ zdCube d 0 (a + h + 1)) (q : ℝ) :
    walksLaw {ω | visitCount d O s ω k ↑(zdCube d 0 (a + h + 1)) ≤ j ∧
        q * j < visitCount d O s ω k ↑(zdCube d 0 a)} ≤
      (1 + ENNReal.ofReal p) ^ j / ENNReal.ofReal (2 ^ (q * j)) := by
  refine walksLaw_shell_le O s k (Finset.coe_subset.2 (zdCube_zero_mono (by omega))) ?_ q
  intro n hn ω hc
  refine driverLaw_settleVisit_cube_le hp (htrd h a ha hh _ ?_) (hs n hn)
  have hsub : releaseRun d O s ω n ∩ ↑(zdCube d 0 (a + h)) ⊆
      ↑(addedRun d O s ω n ∩ zdCube d 0 (a + h + 1)) := by
    rintro y ⟨hy, hyQ⟩
    rw [releaseRun_eq_union] at hy
    have hyQ' : y ∈ zdCube d 0 (a + h + 1) := zdCube_zero_mono (by omega) hyQ
    rcases hy with hyO | hyA
    · exact absurd hyQ' (hO y hyO)
    · rw [Finset.coe_inter]
      exact ⟨hyA, hyQ'⟩
  have h1 : (releaseRun d O s ω n ∩ ↑(zdCube d 0 (a + h))).ncard ≤
      (addedRun d O s ω n ∩ zdCube d 0 (a + h + 1)).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  have h2 := card_addedRun_inter_le O s ω (zdCube d 0 (a + h + 1)) n
  have h3 : (releaseRun d O s ω n ∩ ↑(zdCube d 0 (a + h))).ncard ≤ j := by omega
  exact (show ((releaseRun d O s ω n ∩ ↑(zdCube d 0 (a + h))).ncard : ℝ) ≤ j by exact_mod_cast h3).trans hjh

end Shell

end LaplacianGrowth.IDLA
