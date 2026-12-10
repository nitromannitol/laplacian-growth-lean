import LaplacianGrowth.Rotor.SchrammBound
import LaplacianGrowth.Rotor.CircuitBasic
import LaplacianGrowth.Rotor.SymmetricEulerian
import LaplacianGrowth.Potential.Polya

/-!
# Successive whole rotor walks and the escape-rate bound

The solution of `x.schramm.lower.bound.chan` (`chapter-solutions.tex` at `65beea4`, lines 5337-5372). Rotor walks are run
successively from `o`, each from the limiting rotors of the walk before it. Splitting each transient walk at its visits
to `o` gives the particles of the infinite experiment (`expRotors {o}`), one of which per walk never returns, so
`I(ρ, ℓ_n) = n`; the escape-rate bound `schramm_rotor_bound` along `ℓ_n` and the geometric law of the number of visits of
simple random walk to `o` give the inequality.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Digraph.ExercisesWalker

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-! ### Limiting rotors of a transient walk -/

/-- A step of the walk away from `v` does not change the rotor at `v`. -/
theorem rotorAt_succ_of_ne (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (v : {v : V // v ∉ (∅ : Set V)})
    (h : G.rotorWalk ρ o t ≠ v.1) : G.rotorAt ρ o (t + 1) v = G.rotorAt ρ o t v := by
  obtain ⟨u, hu⟩ := v
  show (G.walkStep^[t + 1] (ρ, o)).1 ⟨u, hu⟩ = (G.walkStep^[t] (ρ, o)).1 ⟨u, hu⟩
  rw [G.rotor_formula ρ o (t + 1) u hu, G.rotor_formula ρ o t u hu, Nat.count_succ, if_neg h, Nat.add_zero]

/-- The rotors of a transient walk converge pointwise (exercise, `chapter-rotor-basic.tex` line 2529, "the pointwise
limiting rotor configuration left by the transient walk").

FILL (the book uses the limit without proof): a transient walk visits `v` finitely often, and the rotor at `v` is constant
after the last visit to `v`. -/
theorem exists_stable (ρ : G.RotorConfig (∅ : Set V)) (o : V) (htr : ¬ G.IsRecurrentWalk ρ o)
    (v : {v : V // v ∉ (∅ : Set V)}) : ∃ T, ∀ t, T ≤ t → G.rotorAt ρ o t v = G.rotorAt ρ o T v := by
  have hfin : {n | G.rotorWalk ρ o n = v.1}.Finite := by
    by_contra h
    exact htr ⟨v.1, h⟩
  obtain ⟨T, hT⟩ := hfin.bddAbove
  refine ⟨T + 1, fun t ht => ?_⟩
  induction t, ht using Nat.le_induction with
  | base => rfl
  | succ t ht ih =>
    rw [rotorAt_succ_of_ne G ρ o t v (fun h => by
      have := hT (show t ∈ {n | G.rotorWalk ρ o n = v.1} from h)
      omega), ih]

/-- If the rotor at `v` is `c` from some time on, the limiting rotor at `v` (`Digraph.limitRotor`) is `c`. FILL, with
`exists_stable`. -/
theorem limitRotor_eq (ρ : G.RotorConfig (∅ : Set V)) (o : V) (v : {v : V // v ∉ (∅ : Set V)})
    (c : Fin (G.deg v.1)) (T : ℕ) (hT : ∀ t, T ≤ t → G.rotorAt ρ o t v = c) : G.limitRotor ρ o v = c := by
  classical
  have h : ∃ T, ∀ t, T ≤ t → G.rotorAt ρ o t v = G.rotorAt ρ o T v :=
    ⟨T, fun t ht => (hT t ht).trans (hT T le_rfl).symm⟩
  unfold limitRotor
  rw [dif_pos h]
  have h1 := Nat.find_spec h (max T (Nat.find h)) (le_max_right _ _)
  rw [← h1]
  exact hT _ (le_max_left _ _)

/-- The walk continued from a visit to `o` has the same limiting rotors (`chapter-solutions.tex` lines 5341-5343: the
segments of one walk are consecutive particles, and the last one leaves the limiting rotors of the walk). -/
theorem limitRotor_shift (ρ : G.RotorConfig (∅ : Set V)) (o : V) (htr : ¬ G.IsRecurrentWalk ρ o) (s : ℕ)
    (hs : G.rotorWalk ρ o s = o) : G.limitRotor (G.rotorAt ρ o s) o = G.limitRotor ρ o := by
  funext v
  obtain ⟨T, hT⟩ := exists_stable G ρ o htr v
  rw [limitRotor_eq G ρ o v (G.rotorAt ρ o T v) T hT]
  refine limitRotor_eq G (G.rotorAt ρ o s) o v _ T fun t ht => ?_
  have h1 : G.rotorAt ρ o (s + t) = G.rotorAt (G.rotorAt ρ o s) o t := by
    rw [G.rotorAt_add ρ o s t, hs]
  rw [← h1]
  exact hT (s + t) (by omega)

/-- The walk continued from a visit to `o` is transient if the walk is. -/
theorem not_recurrent_shift (ρ : G.RotorConfig (∅ : Set V)) (o : V) (htr : ¬ G.IsRecurrentWalk ρ o) (s : ℕ)
    (hs : G.rotorWalk ρ o s = o) : ¬ G.IsRecurrentWalk (G.rotorAt ρ o s) o := by
  rintro ⟨v, hv⟩
  refine htr ⟨v, fun hfin => hv ?_⟩
  have h1 : {n | G.rotorWalk (G.rotorAt ρ o s) o n = v} = (fun k => s + k) ⁻¹' {n | G.rotorWalk ρ o n = v} := by
    ext k
    show G.rotorWalk (G.rotorAt ρ o s) o k = v ↔ G.rotorWalk ρ o (s + k) = v
    rw [G.circBasic_walk_shift ρ o s hs k]
  rw [h1]
  exact hfin.preimage (fun a _ b _ hab => by
    have : s + a = s + b := hab
    omega)

/-- Splitting a walk at its first return to `o`, at time `t` (`chapter-solutions.tex` line 5340): its visits to `o` are
the time `0` and the visits of the walk continued from time `t`. -/
theorem visits_eq_insert (ρ : G.RotorConfig (∅ : Set V)) (o : V) (t : ℕ) (ht : G.rotorWalk ρ o t = o)
    (hmin : ∀ s, 1 ≤ s → s < t → G.rotorWalk ρ o s ≠ o) :
    {k | G.rotorWalk ρ o k = o} = insert 0 ((fun k => t + k) '' {k | G.rotorWalk (G.rotorAt ρ o t) o k = o}) := by
  ext k
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image]
  constructor
  · intro hk
    by_cases h0 : k = 0
    · exact Or.inl h0
    · right
      have hkt : t ≤ k := by
        by_contra hlt
        exact hmin k (by omega) (by omega) hk
      refine ⟨k - t, ?_, by omega⟩
      rw [← G.circBasic_walk_shift ρ o t ht (k - t)]
      have h1 : t + (k - t) = k := by omega
      rw [h1]
      exact hk
  · rintro (h0 | ⟨j, hj, rfl⟩)
    · rw [h0]
      rfl
    · rw [G.circBasic_walk_shift ρ o t ht j]
      exact hj

/-! ### The segments of the walks are the particles of the infinite experiment -/

/-- `chapter-solutions.tex` lines 5340-5343, for one transient walk: if the rotors before particle `m` of the infinite
experiment are `ρ'` and the walk from `o` with rotors `ρ'` is transient with `N` visits to `o`, then the next `N`
particles are the segments of this walk; exactly one of them never returns, and the rotors after them are the limiting
rotors of the walk. -/
theorem exp_segment (o : V) (ρ : G.RotorConfig (∅ : Set V)) :
    ∀ (N : ℕ) (ρ' : G.RotorConfig (∅ : Set V)) (m : ℕ), ¬ G.IsRecurrentWalk ρ' o →
      {t | G.rotorWalk ρ' o t = o}.ncard = N → G.expRotors {o} o ρ m = ρ' →
      G.expRotors {o} o ρ (m + N) = G.limitRotor ρ' o ∧ G.expEscapes o ρ (m + N) = G.expEscapes o ρ m + 1 := by
  classical
  intro N
  induction N with
  | zero =>
    intro ρ' m htr hN _
    have hfin : {t | G.rotorWalk ρ' o t = o}.Finite := by
      by_contra h
      exact htr ⟨o, h⟩
    have hempty := (Set.ncard_eq_zero hfin).1 hN
    have h0 : (0 : ℕ) ∈ {t | G.rotorWalk ρ' o t = o} := rfl
    rw [hempty] at h0
    exact absurd h0 (Set.notMem_empty 0)
  | succ N ih =>
    intro ρ' m htr hN hm
    have hnext : G.expRotors {o} o ρ (m + 1) = G.nextRotors {o} ρ' o := by
      show G.nextRotors {o} (G.expRotors {o} o ρ m) o = _
      rw [hm]
    have hesc := G.schr_escapes_succ o ρ m
    rw [hm] at hesc
    by_cases h : ∃ t, 1 ≤ t ∧ G.rotorWalk ρ' o t ∈ ({o} : Set V)
    · -- the segment returns to `o` at time `t`; the rest of the walk is the walk from the rotors at time `t`
      obtain ⟨ht1, hto⟩ := Nat.find_spec h
      have hmin : ∀ s, 1 ≤ s → s < Nat.find h → G.rotorWalk ρ' o s ∉ ({o} : Set V) :=
        fun s hs1 hs hso => Nat.find_min h hs ⟨hs1, hso⟩
      have hstop : G.stopTime {o} ρ' o = (Nat.find h : ℕ) := G.stopTime_eq {o} ρ' o _ ⟨ht1, hto⟩ hmin
      have hne : ((Nat.find h : ℕ) : ℕ∞) ≠ ⊤ := ENat.coe_ne_top _
      have hnext' : G.expRotors {o} o ρ (m + 1) = G.rotorAt ρ' o (Nat.find h) := by
        rw [hnext]
        unfold nextRotors
        rw [hstop, if_neg hne, ENat.toNat_coe]
      have hto' : G.rotorWalk ρ' o (Nat.find h) = o := hto
      have hvis := visits_eq_insert G ρ' o (Nat.find h) hto' (fun s hs1 hs => hmin s hs1 hs)
      have htr' := not_recurrent_shift G ρ' o htr (Nat.find h) hto'
      have hfin' : {k | G.rotorWalk (G.rotorAt ρ' o (Nat.find h)) o k = o}.Finite := by
        by_contra hinf
        exact htr' ⟨o, hinf⟩
      have hinj : Function.Injective (fun k => Nat.find h + k) := fun a b hab => by
        have : Nat.find h + a = Nat.find h + b := hab
        omega
      have hN' : {k | G.rotorWalk (G.rotorAt ρ' o (Nat.find h)) o k = o}.ncard = N := by
        rw [hvis, Set.ncard_insert_of_notMem (by
          rintro ⟨j, -, hj⟩
          have : Nat.find h + j = 0 := hj
          omega) (hfin'.image _), Set.ncard_image_of_injective _ hinj] at hN
        omega
      obtain ⟨hr, he⟩ := ih (G.rotorAt ρ' o (Nat.find h)) (m + 1) htr' hN' hnext'
      have h1 : m + (N + 1) = m + 1 + N := by omega
      rw [h1, hr, he, hesc, hstop, if_neg hne, limitRotor_shift G ρ' o htr (Nat.find h) hto']
      exact ⟨rfl, rfl⟩
    · -- the segment never returns: it is the whole walk
      have hstop : G.stopTime {o} ρ' o = ⊤ := by
        unfold stopTime
        rw [dif_neg h]
      have hvis : {t | G.rotorWalk ρ' o t = o} = {0} := by
        ext t
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        constructor
        · intro ht
          by_contra h0
          exact h ⟨t, by omega, ht⟩
        · intro h0
          rw [h0]
          rfl
      rw [hvis, Set.ncard_singleton] at hN
      have hN0 : N = 0 := by omega
      subst hN0
      rw [hnext, hesc, hstop, if_pos rfl]
      unfold nextRotors
      rw [hstop, if_pos rfl]
      exact ⟨rfl, rfl⟩

/-- `chapter-solutions.tex` lines 5343-5350: reading all segments in chronological order reproduces the infinite
experiment, and `I(ρ, ℓ_n(ρ, o)) = n`. Here `R k` are the rotors before the `k`th walk and the first `n` walks are
transient; `ℓ_n` is the sum of their numbers of visits to `o`. -/
theorem exp_walks (o : V) (ρ : G.RotorConfig (∅ : Set V)) (R : ℕ → G.RotorConfig (∅ : Set V)) (hR0 : R 0 = ρ)
    (hRs : ∀ k, R (k + 1) = G.limitRotor (R k) o) :
    ∀ n, (∀ k, k < n → ¬ G.IsRecurrentWalk (R k) o) →
      G.expRotors {o} o ρ (∑ k ∈ Finset.range n, {t | G.rotorWalk (R k) o t = o}.ncard) = R n ∧
      G.expEscapes o ρ (∑ k ∈ Finset.range n, {t | G.rotorWalk (R k) o t = o}.ncard) = n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [Finset.range_zero, Finset.sum_empty, hR0]
      rfl
    · rw [Finset.range_zero, Finset.sum_empty]
      simp [expEscapes]
  | succ n ih =>
    intro htr
    obtain ⟨hr, he⟩ := ih fun k hk => htr k (by omega)
    obtain ⟨hr', he'⟩ := exp_segment G o ρ _ (R n) _ (htr n (by omega)) rfl hr
    rw [Finset.sum_range_succ, hr', he', he, hRs n]
    exact ⟨rfl, rfl⟩

/-! ### The inequality -/

/-- `chapter-solutions.tex` lines 5356-5365: if `I(S_n) = n`, `S_n ≥ n` and `limsup_m I(m)/m ≤ p`, then, applying the
bound along the sequence `S_n`, `limsup_n n/S_n ≤ p`, and taking reciprocals, `liminf_n S_n/n ≥ 1/p`. -/
theorem inv_le_liminf_of_limsup_le (I S : ℕ → ℕ) (hI : ∀ n, I (S n) = n) (hnS : ∀ n, n ≤ S n) (p : ℝ≥0∞)
    (hp : Filter.limsup (fun m : ℕ => (I m : ℝ≥0∞) / m) Filter.atTop ≤ p) :
    p⁻¹ ≤ Filter.liminf (fun n : ℕ => (S n : ℝ≥0∞) / n) Filter.atTop := by
  have hS : Filter.Tendsto S Filter.atTop Filter.atTop := Filter.tendsto_atTop_mono hnS Filter.tendsto_id
  have h1 : Filter.limsup (fun n : ℕ => (n : ℝ≥0∞) / (S n : ℝ≥0∞)) Filter.atTop ≤ p := by
    have h2 : (fun n : ℕ => (n : ℝ≥0∞) / (S n : ℝ≥0∞)) = (fun m : ℕ => (I m : ℝ≥0∞) / m) ∘ S := by
      funext n
      show (n : ℝ≥0∞) / (S n : ℝ≥0∞) = ((I (S n) : ℕ) : ℝ≥0∞) / (S n : ℝ≥0∞)
      rw [hI n]
    rw [h2]
    exact (hS.limsup_comp_le_limsup).trans hp
  have h3 : Filter.liminf (fun n : ℕ => (S n : ℝ≥0∞) / n) Filter.atTop =
      Filter.liminf (fun n : ℕ => ((n : ℝ≥0∞) / (S n : ℝ≥0∞))⁻¹) Filter.atTop := by
    refine Filter.liminf_congr ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (by omega : n ≠ 0)
    exact (ENNReal.inv_div (Or.inl (ENNReal.natCast_ne_top _)) (Or.inr hn0)).symm
  rw [h3, ← ENNReal.inv_limsup]
  exact ENNReal.inv_le_inv.2 h1

/-- `chapter-solutions.tex` lines 5365-5369: by the strong Markov property at the successive returns to `o`, the number
of visits of simple random walk to `o`, the visit at time `0` included, is geometric with success probability
`p = P_o{X_k ≠ o for every k ≥ 1}`, so its expectation is `1/p` (both sides infinite when `p = 0`). The strong Markov
property at the returns is `Polya.tsum_pj_eq_tsum_pow`: at least `K + 1` visits have probability `(1 - p)^K`. -/
theorem lintegral_visits_eq_inv (o : V) :
    ∫⁻ ω, (({k : ℕ | G.walkPath o ω k = o}.encard : ℕ∞) : ℝ≥0∞) ∂driverLaw =
      (driverLaw {ω | ∀ k, 1 ≤ k → G.walkPath o ω k ≠ o})⁻¹ := by
  letI : MeasurableSpace V := ⊤
  haveI : MeasurableSingletonClass V := ⟨fun _ => trivial⟩
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hmeas : ∀ n : ℕ, MeasurableSet {ω : ℕ → ℝ | G.walkPath o ω n = o} := fun n =>
    (Digraph.measurable_walkPath_apply G o n) (measurableSet_singleton o)
  have hL : ∑' n, DiracPlusOne.pj G n o o =
      ∫⁻ ω, (({k | G.walkPath o ω k = o}.encard : ℕ∞) : ℝ≥0∞) ∂driverLaw := by
    calc ∑' n, DiracPlusOne.pj G n o o
        = ∑' n : ℕ, ∫⁻ ω, {ω : ℕ → ℝ | G.walkPath o ω n = o}.indicator 1 ω ∂driverLaw := by
          refine tsum_congr fun n => ?_
          rw [lintegral_indicator_one (hmeas n)]
          rfl
      _ = ∫⁻ ω, ∑' n : ℕ, {ω : ℕ → ℝ | G.walkPath o ω n = o}.indicator 1 ω ∂driverLaw :=
          (lintegral_tsum fun n => ((measurable_one.indicator (hmeas n)).aemeasurable)).symm
      _ = _ := by
          refine lintegral_congr fun ω => ?_
          have : ∀ n : ℕ, {ω : ℕ → ℝ | G.walkPath o ω n = o}.indicator (1 : (ℕ → ℝ) → ℝ≥0∞) ω =
              {k | G.walkPath o ω k = o}.indicator (fun _ => (1 : ℝ≥0∞)) n := fun n => by
            by_cases h : G.walkPath o ω n = o <;> simp [Set.indicator, h]
          simp_rw [this]
          rw [← tsum_subtype, ENNReal.tsum_set_one]
  have hret : MeasurableSet {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} := by
    have : {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} =
        ⋃ k : ℕ, ⋃ (_ : 1 ≤ k), {ω : ℕ → ℝ | G.walkPath o ω k = o} := by
      ext ω
      simp
    rw [this]
    exact MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => hmeas k
  have hcompl : {ω : ℕ → ℝ | ∀ k, 1 ≤ k → G.walkPath o ω k ≠ o} =
      {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o}ᶜ := by
    ext ω
    simp
  rw [← hL, Polya.tsum_pj_eq_tsum_pow G o, ENNReal.tsum_geometric, hcompl, prob_compl_eq_one_sub hret]

/-- The solution of `x.schramm.lower.bound.chan` (`chapter-solutions.tex` lines 5337-5372). `R k` are the rotors before
the `k`th walk; `ℓ n` is `∞` when one of the first `n` walks is recurrent (lines 5338-5340: the bound is then immediate),
and otherwise the total number of visits to `o` of the first `n` walks. Otherwise (lines 5340-5350) `I(ρ, ℓ_n) = n`
(`exp_walks`); since `ℓ_n ≥ n` (each walk is at `o` at time `0`), the escape-rate bound `t.schramm-rotor-bound`
(`schramm_rotor_bound`) along `ℓ_n` and reciprocals give `liminf ℓ_n / n ≥ 1/p` (lines 5356-5365,
`inv_le_liminf_of_limsup_le`), and `E_o ∑ 1{X_k = o} = 1/p` (lines 5365-5371, `lintegral_visits_eq_inv`). -/
theorem schramm_lower_bound_chan [Infinite V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected)
    (o : V) (ρ : G.RotorConfig (∅ : Set V)) (R : ℕ → G.RotorConfig (∅ : Set V)) (hR0 : R 0 = ρ)
    (hRs : ∀ k, R (k + 1) = G.limitRotor (R k) o) (ℓ : ℕ → ℕ∞)
    (hinf : ∀ n, (∃ k, k < n ∧ G.IsRecurrentWalk (R k) o) → ℓ n = ⊤)
    (hfin : ∀ n, (¬ ∃ k, k < n ∧ G.IsRecurrentWalk (R k) o) →
      ℓ n = ∑ k ∈ Finset.range n, {t : ℕ | G.rotorWalk (R k) o t = o}.encard) :
    ∫⁻ ω, (({k : ℕ | G.walkPath o ω k = o}.encard : ℕ∞) : ℝ≥0∞) ∂driverLaw ≤
      Filter.liminf (fun n : ℕ => ((ℓ n : ℕ∞) : ℝ≥0∞) / n) Filter.atTop := by
  by_cases hrec : ∃ k, G.IsRecurrentWalk (R k) o
  · -- one of the walks is recurrent: `ℓ_n = ∞` from the index of the first recurrent walk onward
    obtain ⟨k, hk⟩ := hrec
    have h1 : Filter.liminf (fun n : ℕ => ((ℓ n : ℕ∞) : ℝ≥0∞) / n) Filter.atTop =
        Filter.liminf (fun _ : ℕ => (⊤ : ℝ≥0∞)) Filter.atTop := by
      refine Filter.liminf_congr ?_
      filter_upwards [Filter.eventually_gt_atTop k] with n hn
      rw [hinf n ⟨k, hn, hk⟩, ENat.toENNReal_top]
      exact ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)
    rw [h1, Filter.liminf_const]
    exact le_top
  · -- all walks are transient
    have htr : ∀ k, ¬ G.IsRecurrentWalk (R k) o := fun k hk => hrec ⟨k, hk⟩
    have hE := G.isEulerianLF_of_isSymmetric hs hsym hc
    have hdeg : ∀ x, 1 ≤ G.deg x := G.one_le_deg_of_isStronglyConnected hc
    -- FILL: local finiteness, a hypothesis of `t.schramm-rotor-bound`, from `isEulerianLF_of_isSymmetric`
    have hlf : G.IsLocallyFinite := fun v =>
      Nat.finite_of_card_ne_zero (by rw [hE.2 v]; have := hdeg v; omega)
    have hI := fun n => (exp_walks G o ρ R hR0 hRs n fun k _ => htr k).2
    have hℓ : ∀ n, ((ℓ n : ℕ∞) : ℝ≥0∞) =
        ((∑ k ∈ Finset.range n, {t | G.rotorWalk (R k) o t = o}.ncard : ℕ) : ℝ≥0∞) := by
      intro n
      rw [hfin n (fun ⟨k, _, hk⟩ => htr k hk)]
      have h2 : ∑ k ∈ Finset.range n, {t : ℕ | G.rotorWalk (R k) o t = o}.encard =
          ((∑ k ∈ Finset.range n, {t | G.rotorWalk (R k) o t = o}.ncard : ℕ) : ℕ∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hfinite : {t | G.rotorWalk (R k) o t = o}.Finite := by
          by_contra h
          exact htr k ⟨o, h⟩
        exact hfinite.cast_ncard_eq.symm
      rw [h2]
      rfl
    -- `ℓ_n ≥ n` (line 5356): each walk is at `o` at time `0`
    have hone : ∀ k, 1 ≤ {t | G.rotorWalk (R k) o t = o}.ncard := fun k => by
      have hfinite : {t | G.rotorWalk (R k) o t = o}.Finite := by
        by_contra h
        exact htr k ⟨o, h⟩
      refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
      have hempty := (Set.ncard_eq_zero hfinite).1 h0
      have h0' : (0 : ℕ) ∈ {t | G.rotorWalk (R k) o t = o} := rfl
      rw [hempty] at h0'
      exact absurd h0' (Set.notMem_empty 0)
    have hnS : ∀ n, n ≤ ∑ k ∈ Finset.range n, {t | G.rotorWalk (R k) o t = o}.ncard := fun n => by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [Finset.sum_range_succ]
        have := hone n
        omega
    rw [lintegral_visits_eq_inv G o]
    simp_rw [hℓ]
    exact inv_le_liminf_of_limsup_le (G.expEscapes o ρ) _ hI hnS _
      (G.schramm_rotor_bound hc hlf o ρ)

end LaplacianGrowth.Digraph.ExercisesWalker
