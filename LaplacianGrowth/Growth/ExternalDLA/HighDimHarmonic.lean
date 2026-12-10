import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonicGreen

/-!
# Harmonic measure from infinity in dimension `d ≥ 3` (`chapter-external-dla.tex`, book pin `65beea4`)

Subsection `ss.hd-capacity`, lines 702-773: `eq:hd-green-bounds` (lines 704-714) and `p.hd-harmonic` (statement lines
726-742, proof lines 744-773); `eq:hd-dla-law` (lines 785-798) is in `HighDimExistence.lean`. Simple random walk from
`y` is `(zd d).walkPath y` under `driverLaw`; `𝒢` is `zdGreen d`. The results (`hd_green_bounds`,
`zdHitFiniteProb_eq_sum`, `one_div_le_zdCap`, `tendsto_zdHitProb_div_zdHitFiniteProb`, `hd_harmonic`) are in
`LaplacianGrowth.ExternalDLA`; the steps of their proofs are in the namespace `HighDimHarmonic`.

* Lines 704-706: `2d 𝒢(v - w)` is the expected number of visits to `v` of a walk from `w` (`tsum_walk_prob_eq`, from
  `zdGreen_eq` and the law `F_k` of the walk), and `𝒢 ≤ 𝒢(0)` by the strong Markov property at the first visit
  (`zdGreen_le_zdGreen_zero`). The strong Markov property splits the visits at a stopping time
  (`tsum_walk_prob_split`, from `Digraph.lintegral_strongMarkov`).
* `eq:hd-green-bounds` (lines 706-714), FILL (the book derives it in one sentence): `𝒢` is even (`ExternalDLA.HighDimAncestral.zdGreen_neg`, from the
  lattice symmetries `GreenAsymptotics.zdGreen_symm`), the two bounds `c(1 + |x|)^{2-d} ≤ 𝒢(x) ≤ C(1 + |x|)^{2-d}`
  (`zdGreen_lower_bound`, `zdGreen_upper_bound`) and the limit `𝒢(y - v)/𝒢(y) → 1` (`tendsto_zdGreen_sub_div`), from the
  positivity of `𝒢` (`l.crude-potential`) and the expansion `𝒢(x) = a_d |x|^{2-d} + O(|x|^{-d})` of `t.greenasymp`
  (library form `BallGreens.green_asymp_ge_three_all`); together, in the form used downstream, `hd_green_bounds`.
* `p.hd-harmonic`(a) (lines 745-751): the last-exit decomposition (`zdHitFiniteProb_eq_sum`): almost surely the walk
  visits `K` finitely often (Borel-Cantelli, the expected number of visits being finite), so on `{τ_K < ∞}` it makes a
  last visit; the Markov property at the fixed time `j` gives `P_y{X_j = x, no return} = P_y{X_j = x} esc_K(x)`. Then
  `cap(K) ≥ 1/(2d 𝒢(0))` (`one_div_le_zdCap`).
* `p.hd-harmonic`(b) (lines 753-772): the reversal (`hitTime_reversal`, lines 753-756) through the library's path
  reversal at a fixed time `KilledGreen.kP_symm`; the visits to `y` split at `τ_K^+` (`zdHitProb_eq`, lines
  757-765); the limits (`tendsto_zdHitProb_div_zdHitFiniteProb`, lines 766-772).
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExternalDLA
variable {d : ℕ}

open HighDimHarmonic in
/-- `eq:hd-green-bounds` (display lines 709-714, derived in the sentence of lines 706-708), FILL: for every `d ≥ 3`
there are `c > 0` and `C` with `c (1 + |x|)^{2-d} ≤ 𝒢(x) ≤ C (1 + |x|)^{2-d}` for every `x`, and `𝒢(y - v)/𝒢(y) → 1` as
`|y| → ∞` for every `v` (`zdGreen_lower_bound`, `zdGreen_upper_bound`, `tendsto_zdGreen_sub_div`). The statement is,
word for word, the hypothesis `hgreen` of `hd_capacity_diameter` (`HighDimCapacity.lean`). -/
theorem hd_green_bounds : ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧
    (∀ x : Fin d → ℤ, c * (1 + zdNorm x) ^ (2 - (d : ℝ)) ≤ zdGreen d x ∧
      zdGreen d x ≤ C * (1 + zdNorm x) ^ (2 - (d : ℝ))) ∧
    ∀ v : Fin d → ℤ, Tendsto (fun y => zdGreen d (y - v) / zdGreen d y) cofinite (𝓝 1) := by
  intro d hd
  obtain ⟨c, hc, hlow⟩ := zdGreen_lower_bound hd
  obtain ⟨C, hup⟩ := zdGreen_upper_bound hd
  exact ⟨c, C, hc, fun x => ⟨hlow x, hup x⟩, tendsto_zdGreen_sub_div hd⟩

namespace HighDimHarmonic

/-! ### The return time; the reversal (lines 753-756) -/

/-- The return time `τ_K^+` (line 674) is a stopping time: `τ_K^+ = k + 1` is decided by the sites up to time
`k + 1`. -/
theorem isPathStoppingTimeENat_returnTime {V : Type*} (K : Set V) :
    IsPathStoppingTimeENat (Digraph.returnTime K : (ℕ → V) → ℕ∞) := by
  intro p p' k hk h
  unfold Digraph.returnTime at hk ⊢
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Digraph.hitTime K (fun n => p (n + 1)) = m := by
    refine ⟨(Digraph.hitTime K fun n => p (n + 1)).toNat, (ENat.coe_toNat fun htop => ?_).symm⟩
    rw [htop, top_add] at hk
    exact ENat.top_ne_coe k hk
  rw [hm] at hk
  have hkm : k = m + 1 := by
    have : ((m + 1 : ℕ) : ℕ∞) = k := by push_cast; exact hk
    exact_mod_cast this.symm
  subst hkm
  rw [Digraph.isPathStoppingTimeENat_hitTime K (fun n => p (n + 1)) (fun n => p' (n + 1)) m hm
    fun j hj => h (j + 1) (by omega)]
  push_cast
  rfl

/-- The return time is a measurable function of the path. -/
theorem measurable_returnTime (K : Set (Fin d → ℤ)) :
    Measurable (Digraph.returnTime K : (ℕ → Fin d → ℤ) → ℕ∞) := by
  have h1 : Measurable fun p : ℕ → Fin d → ℤ => fun n => p (n + 1) :=
    measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  exact (measurable_of_countable (fun t : ℕ∞ => t + 1)).comp ((Digraph.measurable_hitTime K).comp h1)

/-- A walk started in `A` is in `A` at time `0`, so `0 < τ_{A^c}`. -/
theorem zero_lt_hitTime_compl {A : Set (Fin d → ℤ)} {a : Fin d → ℤ} (ha : a ∈ A) (ω : ℕ → ℝ) :
    ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω) := by
  have h := Digraph.hitT_ge_of_forall Aᶜ ((zd d).walkPath a ω) 1 fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact absurd ha hj
    · exact hj0
  exact lt_of_lt_of_le (by norm_num) h

/-- The last step of a walk that stays in `A` up to time `n` (FILL, the last-step form needed for the reversal of
lines 753-756): `P_a{X_{n+1} = b, X_0, …, X_n ∈ A} = ∑_k (2d)⁻¹ P_a{X_n = b_k, X_0, …, X_n ∈ A}`, the sum over the `2d`
neighbours `b_k` of `b`. By induction on `n` with the first step, as `KilledGreen.kP_last` (which also asks
`X_{n+1} ∈ A`); the case `n = 0` is `KilledGreen.kP_last` for `A = ℤ^d`. -/
theorem walk_succ_eq_sum_kP (hd : 1 ≤ d) (A : Set (Fin d → ℤ)) : ∀ (n : ℕ) (a b : Fin d → ℤ),
    driverLaw {ω | (zd d).walkPath a ω (n + 1) = b ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} =
      ∑ k : Fin (2 * d), (2 * d : ℝ≥0∞)⁻¹ * KilledGreen.kP d A n a ((zd d).head b k) := by
  have hc : ∀ a : Fin d → ℤ, ((zd d).deg a : ℝ≥0∞)⁻¹ = (2 * d : ℝ≥0∞)⁻¹ := fun a => by
    show (((2 * d : ℕ) : ℝ≥0∞))⁻¹ = (2 * d : ℝ≥0∞)⁻¹
    push_cast
    rfl
  intro n
  induction n with
  | zero =>
    intro a b
    by_cases ha : a ∈ A
    · have hL : {ω | (zd d).walkPath a ω (0 + 1) = b ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} =
          {ω | (zd d).walkPath a ω (0 + 1) = b ∧
            ((0 + 1 : ℕ) : ℕ∞) < Digraph.hitTime (Set.univ : Set (Fin d → ℤ))ᶜ ((zd d).walkPath a ω)} := by
        ext ω
        have htop : Digraph.hitTime (Set.univ : Set (Fin d → ℤ))ᶜ ((zd d).walkPath a ω) = ⊤ := by
          simp [Digraph.hitTime]
        simp only [Set.mem_setOf_eq, htop, zero_lt_hitTime_compl ha ω, and_true]
        exact ⟨fun h => ⟨h, ENat.coe_lt_top _⟩, fun h => h.1⟩
      have hL' : driverLaw {ω | (zd d).walkPath a ω (0 + 1) = b ∧
          ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} = KilledGreen.kP d Set.univ (0 + 1) a b := by
        rw [hL]
        rfl
      rw [hL', KilledGreen.kP_last hd Set.univ 0 a b]
      simp only [KilledGreen.indA, Set.mem_univ, if_true, one_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [KilledGreen.kP_zero A a _ ha, KilledGreen.kP_zero Set.univ a _ (Set.mem_univ a)]
    · have hL : {ω | (zd d).walkPath a ω (0 + 1) = b ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} =
          ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [Digraph.hitTime_of_mem Aᶜ _ (show (zd d).walkPath a ω 0 ∈ Aᶜ from ha)]
        exact le_rfl
      rw [hL, measure_empty]
      symm
      exact Finset.sum_eq_zero fun k _ => by rw [KilledGreen.kP_of_not_mem A 0 a _ ha, mul_zero]
  | succ n ih =>
    intro a b
    by_cases ha : a ∈ A
    · have hdeg : 0 < (zd d).deg a := by show 0 < 2 * d; omega
      have hev : ∀ z : Fin d → ℤ, {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ =>
          p (n + 1 + 1) = b ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p) (seqCons a ((zd d).walkPath z ω))} =
          {ω | (zd d).walkPath z ω (n + 1) = b ∧ (n : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath z ω)} := by
        intro z
        ext ω
        simp only [Set.mem_setOf_eq]
        rw [Digraph.hitTime_seqCons_of_not_mem Aᶜ a _ (by simpa using ha)]
        show _ ∧ _ ↔ _ ∧ _
        have : ((n + 1 : ℕ) : ℕ∞) = (n : ℕ∞) + 1 := by push_cast; rfl
        rw [this, ENat.add_lt_add_iff_right (k := 1) (by simp)]
        rfl
      have hm : ∀ z : Fin d → ℤ, MeasurableSet {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ =>
          p (n + 1 + 1) = b ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p) (seqCons a ((zd d).walkPath z ω))} :=
        fun z => by
          rw [hev z]
          exact ((Digraph.measurable_walkPath_apply (zd d) z (n + 1)) (measurableSet_singleton b)).inter
            (((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) z))
              (Set.to_countable {t : ℕ∞ | (n : ℕ∞) < t}).measurableSet)
      have h1 := (zd d).driverLaw_walkPath_firstStep a hdeg
        (fun p : ℕ → Fin d → ℤ => p (n + 1 + 1) = b ∧ ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ p) hm
      rw [h1]
      simp_rw [KilledGreen.kP_succ hd A n a _ ha, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hev, ih, Finset.mul_sum, hc]
    · have hL : {ω | (zd d).walkPath a ω (n + 1 + 1) = b ∧
          ((n + 1 : ℕ) : ℕ∞) < Digraph.hitTime Aᶜ ((zd d).walkPath a ω)} = ∅ := by
        ext ω
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        rw [Digraph.hitTime_of_mem Aᶜ _ (show (zd d).walkPath a ω 0 ∈ Aᶜ from ha)]
        exact zero_le
      rw [hL, measure_empty]
      symm
      exact Finset.sum_eq_zero fun k _ => by rw [KilledGreen.kP_of_not_mem A _ a _ ha, mul_zero]

/-- The reversal of lines 753-756: `P_y{X_{j+1} = x, X_0, …, X_j ∉ K} = P_x{X_{j+1} = y, X_1, …, X_{j+1} ∉ K}`
("reversing a path from `y` that first enters `K` at `x`, at time `j`, gives a path from `x` that is at `y` at time `j`
and avoids `K` at the times `1, …, j`"), here at the time `j + 1`. The reversal of paths at a fixed time is the
library's `KilledGreen.kP_symm` (`P_a{X_n = b, X_0, …, X_n ∈ A} = P_b{X_n = a, X_0, …, X_n ∈ A}`, with `A = K^c`), and
the two sides reduce to it by the last step (`walk_succ_eq_sum_kP`) and the first step. -/
theorem hitTime_reversal (hd : 1 ≤ d) (K : Set (Fin d → ℤ)) (j : ℕ) (x y : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath y ω (j + 1) = x ∧ (j : ℕ∞) < Digraph.hitTime K ((zd d).walkPath y ω)} =
      driverLaw {ω | (zd d).walkPath x ω (j + 1) = y ∧
        ((j + 1 : ℕ) : ℕ∞) < Digraph.returnTime K ((zd d).walkPath x ω)} := by
  have hL := walk_succ_eq_sum_kP hd Kᶜ j y x
  rw [compl_compl] at hL
  rw [hL]
  have hdeg : 0 < (zd d).deg x := by show 0 < 2 * d; omega
  have hev : ∀ z : Fin d → ℤ, {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ =>
      p (j + 1) = y ∧ ((j + 1 : ℕ) : ℕ∞) < Digraph.returnTime K p) (seqCons x ((zd d).walkPath z ω))} =
      {ω | (zd d).walkPath z ω j = y ∧ (j : ℕ∞) < Digraph.hitTime Kᶜᶜ ((zd d).walkPath z ω)} := by
    intro z
    ext ω
    rw [compl_compl]
    show (zd d).walkPath z ω j = y ∧
        ((j + 1 : ℕ) : ℕ∞) < Digraph.hitTime K (fun n => seqCons x ((zd d).walkPath z ω) (n + 1)) + 1 ↔ _
    have : ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
    rw [this, ENat.add_lt_add_iff_right (k := 1) (by simp)]
    rfl
  have hm : ∀ z : Fin d → ℤ, MeasurableSet {ω : ℕ → ℝ | (fun p : ℕ → Fin d → ℤ =>
      p (j + 1) = y ∧ ((j + 1 : ℕ) : ℕ∞) < Digraph.returnTime K p) (seqCons x ((zd d).walkPath z ω))} :=
    fun z => by rw [hev z]; exact KilledGreen.measurableSet_kP Kᶜ j z y
  rw [(zd d).driverLaw_walkPath_firstStep x hdeg
    (fun p : ℕ → Fin d → ℤ => p (j + 1) = y ∧ ((j + 1 : ℕ) : ℕ∞) < Digraph.returnTime K p) hm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hev, KilledGreen.kP_symm hd Kᶜ j y]
  have hc : ((zd d).deg x : ℝ≥0∞)⁻¹ = (2 * d : ℝ≥0∞)⁻¹ := by
    show (((2 * d : ℕ) : ℝ≥0∞))⁻¹ = (2 * d : ℝ≥0∞)⁻¹
    push_cast
    rfl
  rw [hc]
  rfl

/-! ### `p.hd-harmonic`(a): the last-exit decomposition (lines 745-751) -/

/-- The Markov property at the fixed time `j` (lines 747-749): the walk from `y` is at `x` at time `j` and never
returns to `K` afterwards with probability `P_y{X_j = x} P_x{τ_K^+ = ∞}`. -/
theorem driverLaw_walk_eq_returnTime_eq_top (K : Set (Fin d → ℤ)) (j : ℕ) (x y : Fin d → ℤ) :
    driverLaw {ω | (zd d).walkPath y ω j = x ∧
        Digraph.returnTime K (fun n => (zd d).walkPath y ω (j + n)) = ⊤} =
      driverLaw {ω | (zd d).walkPath y ω j = x} *
        driverLaw {ω | Digraph.returnTime K ((zd d).walkPath x ω) = ⊤} := by
  have hpath : ∀ ω, (zd d).walkPath y ω j = x →
      (fun n => (zd d).walkPath y ω (j + n)) = (zd d).walkPath x (shiftDrivers j ω) := fun ω h => by
    funext n
    rw [Digraph.walkPath_add, h]
  have hset : {ω | (zd d).walkPath y ω j = x ∧
      Digraph.returnTime K (fun n => (zd d).walkPath y ω (j + n)) = ⊤} =
      {ω | (zd d).walkPath y ω j = x} ∩
        shiftDrivers j ⁻¹' {ω' | Digraph.returnTime K ((zd d).walkPath x ω') = ⊤} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [hpath ω h1] at h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [hpath ω h1]⟩
  rw [hset, driverLaw_inter_preimage_shiftDrivers j {ω | (zd d).walkPath y ω j = x}
    ((Digraph.measurable_walkPath_driverSigma (zd d) y j) (measurableSet_singleton x))
    {ω' | Digraph.returnTime K ((zd d).walkPath x ω') = ⊤}
    (((measurable_returnTime K).comp (Digraph.measurable_walkPath (zd d) x)) (measurableSet_singleton ⊤))]

end HighDimHarmonic

open HighDimHarmonic in
/-- `eq:hd-last-exit`, `p.hd-harmonic`(a) (lines 729-733, proof lines 745-750): for `d ≥ 3`, a finite `K` and every
`y`, `P_y{τ_K < ∞} = 2d ∑_{x ∈ K} 𝒢(x - y) esc_K(x)`. The expected number of visits to `K` is finite
(`tsum_walk_prob_eq`), so almost surely the walk visits `K` finitely often (Borel-Cantelli) and, on `{τ_K < ∞}`, makes
a last visit to `K`, at a time `j` and a site `x`; the events "at `x ∈ K` at time `j`, never in `K` afterwards" are
disjoint, of probabilities `P_y{X_j = x} esc_K(x)` (`driverLaw_walk_eq_returnTime_eq_top`); summing over `j` and `x`
gives the formula. -/
theorem zdHitFiniteProb_eq_sum (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (y : Fin d → ℤ) :
    zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x := by
  set X : (ℕ → ℝ) → ℕ → Fin d → ℤ := fun ω => (zd d).walkPath y ω with hXdef
  -- `E j`: in `K` at time `j`, never in `K` afterwards
  set E : ℕ → Set (ℕ → ℝ) := fun j =>
    {ω | X ω j ∈ (K : Set (Fin d → ℤ)) ∧ Digraph.returnTime (K : Set (Fin d → ℤ)) (fun n => X ω (j + n)) = ⊤}
    with hEdef
  have hEx : ∀ j, E j = ⋃ x ∈ K, {ω | X ω j = x ∧
      Digraph.returnTime (K : Set (Fin d → ℤ)) (fun n => X ω (j + n)) = ⊤} := fun j => by
    ext ω
    simp only [hEdef, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_coe, exists_prop]
    exact ⟨fun h => ⟨_, h.1, rfl, h.2⟩, fun ⟨x, hx, h1, h2⟩ => ⟨h1 ▸ hx, h2⟩⟩
  have hEjx : ∀ j (x : Fin d → ℤ), MeasurableSet {ω | X ω j = x ∧
      Digraph.returnTime (K : Set (Fin d → ℤ)) (fun n => X ω (j + n)) = ⊤} := fun j x =>
    ((Digraph.measurable_walkPath_apply (zd d) y j) (measurableSet_singleton x)).inter
      (((measurable_returnTime _).comp (measurable_pi_lambda _ fun n =>
        Digraph.measurable_walkPath_apply (zd d) y (j + n))) (measurableSet_singleton ⊤))
  have hEm : ∀ j, MeasurableSet (E j) := fun j => by
    rw [hEx j]
    exact Finset.measurableSet_biUnion K fun x _ => hEjx j x
  have hEprob : ∀ j, driverLaw (E j) = ∑ x ∈ K, driverLaw {ω | X ω j = x} *
      driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤} := fun j => by
    rw [hEx j, measure_biUnion_finset (f := fun x => {ω | X ω j = x ∧
        Digraph.returnTime (K : Set (Fin d → ℤ)) (fun n => X ω (j + n)) = ⊤})
      (fun x _ x' _ hxx' => Set.disjoint_left.2 fun ω h h' => hxx' (h.1.symm.trans h'.1)) fun x _ => hEjx j x]
    exact Finset.sum_congr rfl fun x _ => driverLaw_walk_eq_returnTime_eq_top _ j x y
  -- the events `E j` are disjoint: after the last visit there is no other visit
  have hEdisj : Pairwise (Function.onFun Disjoint E) := by
    have key : ∀ i j, i < j → Disjoint (E i) (E j) := fun i j hij => Set.disjoint_left.2 fun ω hi hj => by
      have h := (Digraph.returnTime_eq_top_iff.1 hi.2) (j - i) (by omega)
      rw [show i + (j - i) = j by omega] at h
      exact h hj.1
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  -- the walk visits `K` finitely often, almost surely (Borel-Cantelli)
  have hBC : driverLaw {ω | ∃ᶠ n in atTop, X ω n ∈ (K : Set (Fin d → ℤ))} = 0 := by
    apply measure_setOf_frequently_eq_zero
    have hn : ∀ n, driverLaw {ω | X ω n ∈ (K : Set (Fin d → ℤ))} = ∑ x ∈ K, driverLaw {ω | X ω n = x} := fun n => by
      have : {ω | X ω n ∈ (K : Set (Fin d → ℤ))} = ⋃ x ∈ K, {ω | X ω n = x} := by
        ext ω
        simp
      rw [this, measure_biUnion_finset (f := fun x => {ω | X ω n = x})
        (fun x _ x' _ hxx' => Set.disjoint_left.2 fun ω h h' => hxx' (h.symm.trans h'))
        fun x _ => (Digraph.measurable_walkPath_apply (zd d) y n) (measurableSet_singleton x)]
    rw [tsum_congr hn, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
    simp only [hXdef, tsum_walk_prob_eq hd]
    exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
  -- `{τ_K < ∞}` is, up to a null set, the disjoint union of the `E j`
  have hsub : {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) (X ω) ≠ ⊤} ⊆
      (⋃ j, E j) ∪ {ω | ∃ᶠ n in atTop, X ω n ∈ (K : Set (Fin d → ℤ))} := by
    intro ω hω
    by_cases hf : ∃ᶠ n in atTop, X ω n ∈ (K : Set (Fin d → ℤ))
    · exact Or.inr hf
    · left
      obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.1 hf)
      obtain ⟨j₀, hj₀, -⟩ := Digraph.hitT_attain _ _ hω
      have hj₀N : j₀ < N := by
        by_contra h
        exact hN j₀ (not_lt.1 h) hj₀
      classical
      set J := (Finset.range N).filter fun n => X ω n ∈ (K : Set (Fin d → ℤ))
      have hJ : J.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj₀N, hj₀⟩⟩
      have hL := Finset.mem_filter.1 (J.max'_mem hJ)
      refine Set.mem_iUnion.2 ⟨J.max' hJ, hL.2, Digraph.returnTime_eq_top_iff.2 fun n hn hmem => ?_⟩
      have hlt : J.max' hJ + n < N := by
        by_contra h
        exact hN _ (not_lt.1 h) hmem
      have := J.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hlt, hmem⟩)
      omega
  have hsup : (⋃ j, E j) ⊆ {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) (X ω) ≠ ⊤} := by
    intro ω hω
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hω
    exact ne_top_of_le_ne_top (ENat.coe_ne_top j) (Digraph.hitT_le_of_mem _ _ j hj.1)
  have hmeas : driverLaw {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) (X ω) ≠ ⊤} = ∑' j, driverLaw (E j) := by
    rw [← measure_iUnion hEdisj hEm]
    refine le_antisymm ?_ (measure_mono hsup)
    calc _ ≤ driverLaw ((⋃ j, E j) ∪ {ω | ∃ᶠ n in atTop, X ω n ∈ (K : Set (Fin d → ℤ))}) := measure_mono hsub
      _ ≤ driverLaw (⋃ j, E j) + driverLaw {ω | ∃ᶠ n in atTop, X ω n ∈ (K : Set (Fin d → ℤ))} :=
          measure_union_le _ _
      _ = driverLaw (⋃ j, E j) := by rw [hBC, add_zero]
  -- summing over `j` and `x`
  have hG : ∀ x, 0 ≤ 2 * d * zdGreen d (x - y) := fun x =>
    mul_nonneg (by positivity) ((KilledGreen.crude_potential d hd).1 _).le
  rw [zdHitFiniteProb, hmeas]
  simp only [hEprob]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [ENNReal.tsum_mul_right, hXdef, tsum_walk_prob_eq hd]
  rw [ENNReal.toReal_sum fun x _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG x), zdEsc_of_mem (Finset.mem_coe.2 hx)]
  ring

open HighDimHarmonic in
/-- `cap(K) ≥ 1/(2d 𝒢(0))` (line 734, proof lines 750-751): `eq:hd-last-exit` at `y ∈ K`, where the left side is `1`,
and `𝒢 ≤ 𝒢(0)`. -/
theorem one_div_le_zdCap (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) :
    1 / (2 * d * zdGreen d 0) ≤ zdCap d K := by
  obtain ⟨y, hy⟩ := hK
  have h := zdHitFiniteProb_eq_sum hd K y
  rw [zdHitFiniteProb_of_mem (Finset.mem_coe.2 hy)] at h
  have hG0 := (KilledGreen.crude_potential d hd).1 0
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  rw [zdCap_coe_finset, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x := h
    _ ≤ 2 * d * ∑ x ∈ K, zdGreen d 0 * zdEsc d K x :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_right (zdGreen_le_zdGreen_zero hd _) (zdEsc_nonneg _ _)) hdpos.le
    _ = (∑ x ∈ K, zdEsc d K x) * (2 * d * zdGreen d 0) := by
        rw [← Finset.mul_sum]
        ring

namespace HighDimHarmonic

/-! ### `p.hd-harmonic`(b) (lines 753-772) -/

/-- A path that returns to `K` is in `K` at the return time. -/
theorem mem_of_returnTime_lt_top {V : Type*} {K : Set V} {p : ℕ → V} (h : Digraph.returnTime K p < ⊤) :
    p (Digraph.returnTime K p).toNat ∈ K := by
  have hne : Digraph.hitTime K (fun n => p (n + 1)) ≠ ⊤ := by
    intro h'
    unfold Digraph.returnTime at h
    rw [h', top_add] at h
    exact lt_irrefl _ h
  obtain ⟨m, hm, hmeq⟩ := Digraph.hitT_attain K _ hne
  have hT : Digraph.returnTime K p = ((m + 1 : ℕ) : ℕ∞) := by
    unfold Digraph.returnTime
    rw [hmeq]
    push_cast
    rfl
  rw [hT, ENat.toNat_coe]
  exact hm

/-- The event `{τ_K^+ < ∞, X_{τ_K^+} = z}` of the walk from `x` is measurable. -/
theorem measurableSet_returnTime_lt_top_and (K : Set (Fin d → ℤ)) (x z : Fin d → ℤ) :
    MeasurableSet {ω | Digraph.returnTime K ((zd d).walkPath x ω) < ⊤ ∧
      (zd d).walkPath x ω (Digraph.returnTime K ((zd d).walkPath x ω)).toNat = z} := by
  have hT := isPathStoppingTimeENat_returnTime K
  have hXT : Measurable fun ω => (zd d).walkPath x ω (Digraph.returnTime K ((zd d).walkPath x ω)).toNat := by
    simpa using (zd d).walkSM_measurable_stopped x hT 0
  exact (((zd d).walkSM_measurable_stop x hT) (Set.to_countable {t : ℕ∞ | t < ⊤}).measurableSet).inter
    (hXT (measurableSet_singleton z))

/-- `{τ_K^+ < ∞}` is the disjoint union over `z ∈ K` of `{τ_K^+ < ∞, X_{τ_K^+} = z}`. -/
theorem setOf_returnTime_lt_top_eq (K : Finset (Fin d → ℤ)) (x : Fin d → ℤ) :
    {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} =
      ⋃ z ∈ K, {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z} := by
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion, exists_prop]
  exact ⟨fun h => ⟨_, Finset.mem_coe.1 (mem_of_returnTime_lt_top h), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩

/-- `∑_{z ∈ K} P_x{τ_K^+ < ∞, X_{τ_K^+} = z} = P_x{τ_K^+ < ∞} = 1 - esc_K(x)` for `x ∈ K` (line 769). -/
theorem sum_returnProb_eq (K : Finset (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ K) :
    ∑ z ∈ K, (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal =
      1 - zdEsc d K x := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  rw [← ENNReal.toReal_sum fun _ _ => measure_ne_top _ _, ← measure_biUnion_finset
    (f := fun z => {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
      (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z})
    (fun z _ z' _ hzz' => Set.disjoint_left.2 fun ω h h' => hzz' (h.2.symm.trans h'.2))
    fun z _ => measurableSet_returnTime_lt_top_and _ x z, ← setOf_returnTime_lt_top_eq]
  have hc : {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤} =
      {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤}ᶜ := by
    ext ω
    simp [lt_top_iff_ne_top]
  have hm : MeasurableSet {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) = ⊤} :=
    ((measurable_returnTime _).comp (Digraph.measurable_walkPath (zd d) x)) (measurableSet_singleton ⊤)
  rw [hc, prob_compl_eq_one_sub hm, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    zdEsc_of_mem (Finset.mem_coe.2 hx)]

/-- The first entrance into `K` at `x`, split by its time (lines 756-757, "summing over these paths"): for `x ∈ K` and
`y ∉ K`, `P_y{X_{τ_K} = x, τ_K < ∞} = ∑_j P_y{X_{j+1} = x, X_0, …, X_j ∉ K}`; on the `j`-th event `τ_K = j + 1`. -/
theorem driverLaw_hit_eq_tsum {K : Set (Fin d → ℤ)} {x y : Fin d → ℤ} (hx : x ∈ K) (hy : y ∉ K) :
    driverLaw {ω | Digraph.hitTime K ((zd d).walkPath y ω) ≠ ⊤ ∧
        (zd d).walkPath y ω (Digraph.hitTime K ((zd d).walkPath y ω)).toNat = x} =
      ∑' j : ℕ, driverLaw {ω | (zd d).walkPath y ω (j + 1) = x ∧
        (j : ℕ∞) < Digraph.hitTime K ((zd d).walkPath y ω)} := by
  have hiff : ∀ (ω : ℕ → ℝ) (j : ℕ), ((zd d).walkPath y ω (j + 1) = x ∧
      (j : ℕ∞) < Digraph.hitTime K ((zd d).walkPath y ω)) →
      Digraph.hitTime K ((zd d).walkPath y ω) = ((j + 1 : ℕ) : ℕ∞) := by
    rintro ω j ⟨h1, h2⟩
    refine le_antisymm (Digraph.hitT_le_of_mem _ _ _ (by rw [h1]; exact hx))
      (Digraph.hitT_ge_of_forall _ _ _ fun i hi => ?_)
    have h3 := lt_of_lt_of_le h2 (Digraph.hitT_le_of_mem K _ i hi)
    have h4 : j < i := by exact_mod_cast h3
    omega
  have hm : ∀ j : ℕ, MeasurableSet {ω | (zd d).walkPath y ω (j + 1) = x ∧
      (j : ℕ∞) < Digraph.hitTime K ((zd d).walkPath y ω)} := fun j =>
    ((Digraph.measurable_walkPath_apply (zd d) y (j + 1)) (measurableSet_singleton x)).inter
      (((Digraph.measurable_hitTime _).comp (Digraph.measurable_walkPath (zd d) y))
        (Set.to_countable {t : ℕ∞ | (j : ℕ∞) < t}).measurableSet)
  have hdisj : Pairwise (Function.onFun Disjoint fun j : ℕ => {ω | (zd d).walkPath y ω (j + 1) = x ∧
      (j : ℕ∞) < Digraph.hitTime K ((zd d).walkPath y ω)}) := fun i j hij =>
    Set.disjoint_left.2 fun ω hi hj => hij (by
      have h5 := (hiff ω i hi).symm.trans (hiff ω j hj)
      have h6 : i + 1 = j + 1 := by exact_mod_cast h5
      omega)
  rw [← measure_iUnion hdisj hm]
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, Set.mem_iUnion]
  constructor
  · rintro ⟨hne, hxeq⟩
    obtain ⟨m, hmK, hmeq⟩ := Digraph.hitT_attain _ _ hne
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := by
      rcases m with _ | j
      · exact absurd hmK hy
      · exact ⟨j, rfl⟩
    rw [hmeq, ENat.toNat_coe] at hxeq
    refine ⟨j, hxeq, ?_⟩
    rw [hmeq]
    exact_mod_cast Nat.lt_succ_self j
  · rintro ⟨j, hj⟩
    rw [hiff ω j hj, ENat.toNat_coe]
    exact ⟨ENat.coe_ne_top _, hj.1⟩

/-- The display of lines 759-765: for `x ∈ K` and `y ∉ K`,
`P_y{X_{τ_K} = x, τ_K < ∞} = E_x ∑_{0 ≤ j < τ_K^+} 1{X_j = y} = 2d 𝒢(y - x) - 2d E_x[𝒢(y - X_{τ_K^+}); τ_K^+ < ∞]`,
the last expectation written as the finite sum over the sites `z ∈ K` of `𝒢(y - z) P_x{τ_K^+ < ∞, X_{τ_K^+} = z}`
(lines 766-767). The first equality is the reversal (`hitTime_reversal`, lines 753-756) summed over the paths
(`driverLaw_hit_eq_tsum`, lines 756-757); the second splits the visits to `y` at `τ_K^+` by the strong Markov property
(`tsum_walk_prob_split`, lines 757-758). -/
theorem zdHitProb_eq (hd : 3 ≤ d) {K : Finset (Fin d → ℤ)} {x y : Fin d → ℤ} (hx : x ∈ K) (hy : y ∉ K) :
    zdHitProb d K y x = 2 * d * zdGreen d (y - x) - 2 * d * ∑ z ∈ K, zdGreen d (y - z) *
      (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal := by
  have hd1 : 1 ≤ d := by omega
  have hT := isPathStoppingTimeENat_returnTime (K : Set (Fin d → ℤ))
  have hxK : x ∈ (K : Set (Fin d → ℤ)) := Finset.mem_coe.2 hx
  have hyK : y ∉ (K : Set (Fin d → ℤ)) := fun h => hy (Finset.mem_coe.1 h)
  have hxy : x ≠ y := fun h => hy (h ▸ hx)
  -- lines 753-761: `P_y{X_{τ_K} = x, τ_K < ∞} = ∑_j P_x{X_j = y, j < τ_K^+}`
  have hfirst : driverLaw {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤ ∧
        (zd d).walkPath y ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat = x} =
      ∑' j, driverLaw {ω | (zd d).walkPath x ω j = y ∧
        (j : ℕ∞) < Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)} := by
    rw [driverLaw_hit_eq_tsum hxK hyK, tsum_eq_zero_add' (f := fun j => driverLaw {ω | (zd d).walkPath x ω j = y ∧
      (j : ℕ∞) < Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)}) ENNReal.summable]
    have h0 : driverLaw {ω | (zd d).walkPath x ω 0 = y ∧
        ((0 : ℕ) : ℕ∞) < Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)} = 0 := by
      convert measure_empty (μ := driverLaw)
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun h => absurd h hxy
    rw [h0, zero_add]
    exact tsum_congr fun j => hitTime_reversal hd1 _ j x y
  -- lines 757-763: the visits to `y` split at `τ_K^+` (strong Markov property)
  have hsplit := tsum_walk_prob_split x y hT
  simp only [tsum_walk_prob_eq hd, Set.mem_univ, true_and] at hsplit
  -- the last expectation is a finite sum over the sites of `K` (lines 766-767)
  have hint : ∫⁻ ω in {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤},
      ENNReal.ofReal (2 * d * zdGreen d (y - (zd d).walkPath x ω
        (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat)) ∂driverLaw =
      ∑ z ∈ K, ENNReal.ofReal (2 * d * zdGreen d (y - z)) *
        driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
          (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z} := by
    rw [setOf_returnTime_lt_top_eq K x, lintegral_biUnion_finset
      (t := fun z => {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z})
      (fun z _ z' _ hzz' => Set.disjoint_left.2 fun ω h h' => hzz' (h.2.symm.trans h'.2))
      fun z _ => measurableSet_returnTime_lt_top_and _ x z]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [setLIntegral_congr_fun (g := fun _ => ENNReal.ofReal (2 * d * zdGreen d (y - z)))
      (measurableSet_returnTime_lt_top_and _ x z) fun ω hω => by rw [hω.2], setLIntegral_const]
  rw [hint, ← hfirst] at hsplit
  -- the real form
  have hG : ∀ v, 0 ≤ 2 * d * zdGreen d v := fun v =>
    mul_nonneg (by positivity) ((KilledGreen.crude_potential d hd).1 _).le
  have hsum : ∑ z ∈ K, ENNReal.ofReal (2 * d * zdGreen d (y - z)) *
      driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z} ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun z _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hM : driverLaw {ω | Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω) ≠ ⊤ ∧
      (zd d).walkPath y ω (Digraph.hitTime (K : Set (Fin d → ℤ)) ((zd d).walkPath y ω)).toNat = x} ≠ ⊤ :=
    measure_ne_top _ _
  have hreal := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_ofReal (hG _), ENNReal.toReal_add hM hsum,
    ENNReal.toReal_sum fun z _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hG _)] at hreal
  rw [zdHitProb, Finset.mul_sum]
  have hterm : ∑ z ∈ K, 2 * d * zdGreen d (y - z) *
      (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal =
      ∑ z ∈ K, 2 * d * (zdGreen d (y - z) *
      (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
        (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal) :=
    Finset.sum_congr rfl fun z _ => by ring
  linarith

end HighDimHarmonic

open HighDimHarmonic in
/-- `p.hd-harmonic`(b) (lines 735-740, proof lines 753-772): for `d ≥ 3`, `K` finite nonempty and `x ∈ K`,
`P_y{X_{τ_K} = x | τ_K < ∞} → esc_K(x)/cap(K)` as `|y| → ∞`. Dividing the display of lines 759-765
(`zdHitProb_eq`) by `2d 𝒢(y)`, the right side tends to `1 - P_x{τ_K^+ < ∞} = esc_K(x)` by the limit of
`eq:hd-green-bounds` (`tendsto_zdGreen_sub_div`, the sum over `K` being finite); by `eq:hd-last-exit` and the same limit
(with `𝒢` even), `P_y{τ_K < ∞}/(2d 𝒢(y)) → cap(K) > 0` (`one_div_le_zdCap`); the ratio of the two limits is the
claim. -/
theorem tendsto_zdHitProb_div_zdHitFiniteProb (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty)
    {x : Fin d → ℤ} (hx : x ∈ K) :
    Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite (𝓝 (zdEsc d K x / zdCap d K)) := by
  have hd1 : 1 ≤ d := by omega
  set r : (Fin d → ℤ) → ℝ := fun z =>
    (driverLaw {ω | Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω) < ⊤ ∧
      (zd d).walkPath x ω (Digraph.returnTime (K : Set (Fin d → ℤ)) ((zd d).walkPath x ω)).toNat = z}).toReal
    with hr
  have hG0 := (KilledGreen.crude_potential d hd).1 0
  have hdpos : (0 : ℝ) < 2 * d := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hcap : 0 < zdCap d K := lt_of_lt_of_le (by positivity) (one_div_le_zdCap hd K hK)
  have hnum : Tendsto (fun y => zdGreen d (y - x) / zdGreen d y -
      ∑ z ∈ K, zdGreen d (y - z) / zdGreen d y * r z) cofinite (𝓝 (zdEsc d K x)) := by
    have h := (tendsto_zdGreen_sub_div hd x).sub
      (tendsto_finsetSum K fun z _ => (tendsto_zdGreen_sub_div hd z).mul_const (r z))
    simp only [one_mul] at h
    rwa [hr, sum_returnProb_eq K hx, sub_sub_cancel] at h
  have hden : Tendsto (fun y => ∑ x' ∈ K, zdGreen d (y - x') / zdGreen d y * zdEsc d K x') cofinite
      (𝓝 (zdCap d K)) := by
    have h := tendsto_finsetSum K fun x' _ => (tendsto_zdGreen_sub_div hd x').mul_const (zdEsc d K x')
    simp only [one_mul] at h
    rwa [zdCap_coe_finset]
  refine (hnum.div hden hcap.ne').congr' ?_
  filter_upwards [K.eventually_cofinite_notMem] with y hy
  have hG := (KilledGreen.crude_potential d hd).1 y
  have hG' : zdGreen d y ≠ 0 := hG.ne'
  have hc : 0 < 2 * d * zdGreen d y := mul_pos hdpos hG
  have h1 : zdHitProb d K y x = 2 * d * zdGreen d y *
      (zdGreen d (y - x) / zdGreen d y - ∑ z ∈ K, zdGreen d (y - z) / zdGreen d y * r z) := by
    rw [zdHitProb_eq hd hx hy, mul_sub, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · field_simp
    · exact Finset.sum_congr rfl fun z _ => by field_simp; rfl
  have h2 : zdHitFiniteProb d K y = 2 * d * zdGreen d y *
      ∑ x' ∈ K, zdGreen d (y - x') / zdGreen d y * zdEsc d K x' := by
    rw [zdHitFiniteProb_eq_sum hd K y, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x' _ => by rw [zdGreen_sub_comm hd1 x' y]; field_simp
  rw [h1, h2, mul_div_mul_left _ _ hc.ne']
  rfl

/-- `p.hd-harmonic` (lines 726-742), parts (a) and (b) (`zdHitFiniteProb_eq_sum`, `one_div_le_zdCap`,
`tendsto_zdHitProb_div_zdHitFiniteProb`). The statement is, word for word, the body of the frozen
`Book.Statement.p_hd_harmonic`, which is also the hypothesis `hharm` of `hd_capacity_diameter`
(`HighDimCapacity.lean`). -/
theorem hd_harmonic : ∀ d : ℕ, 3 ≤ d → ∀ K : Finset (Fin d → ℤ), K.Nonempty →
    ((∀ y : Fin d → ℤ, zdHitFiniteProb d K y = 2 * d * ∑ x ∈ K, zdGreen d (x - y) * zdEsc d K x) ∧
        1 / (2 * d * zdGreen d 0) ≤ zdCap d K) ∧
      ∀ x ∈ K, Tendsto (fun y => zdHitProb d K y x / zdHitFiniteProb d K y) cofinite
        (𝓝 (zdEsc d K x / zdCap d K)) :=
  fun _ hd K hK => ⟨⟨zdHitFiniteProb_eq_sum hd K, one_div_le_zdCap hd K hK⟩,
    fun _ hx => tendsto_zdHitProb_div_zdHitFiniteProb hd K hK hx⟩

end LaplacianGrowth.ExternalDLA
