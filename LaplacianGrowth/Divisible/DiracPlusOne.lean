import LaplacianGrowth.Rotor.SchrammBound
import LaplacianGrowth.Divisible.OdometerSup
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Divisible.Parallel
import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Walk.Green

/-!
# `p.diracplusone`: the odometer of `1 + β δ_o` (`chapter-divisible-sandpile.tex`, lines 589-647)

Proof of the proposition following the book: the odometer of parallel toppling of `σ = 1 + β δ_o` is `U_k(v) = β ∑_{j<k} q_j(v)`
with `q_j(v) = P_o{X_j = v}/deg v` (`eq:odomt`), because `Δ q_j = deg · (q_{j+1} - q_j)` (`eq:ptlaplacian`). The book uses without proof the
dichotomy "transient iff the Green function is finite, recurrent iff it is infinite"; here it is proved from the renewal equation for the returns.
-/

open MeasureTheory
open scoped ENNReal

universe u

namespace LaplacianGrowth.DiracPlusOne

open Digraph

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- `P_w{X_j = v}`. -/
noncomputable def pj (j : ℕ) (w v : V) : ℝ≥0∞ := driverLaw {ω | G.walkPath w ω j = v}

theorem pj_zero (w v : V) : pj G 0 w v = if w = v then 1 else 0 := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  unfold pj
  by_cases h : w = v
  · simp [Digraph.walkPath, h]
  · simp [Digraph.walkPath, h]

omit [DecidableEq V] in
/-- First step: `P_w{X_{j+1} = v} = (1/deg w) ∑_{y ∼ w} P_y{X_j = v}`. -/
theorem pj_succ (j : ℕ) (w v : V) (hw : 0 < G.deg w) :
    pj G (j + 1) w v = ∑ i : Fin (G.deg w), (G.deg w : ℝ≥0∞)⁻¹ * pj G j (G.head w i) v :=
  G.driverLaw_walkPath_firstStep w hw (fun p => p (j + 1) = v) (fun y => G.schr_meas_walk y v j)


/-- FILL (the first equality of `eq:ptlaplacian`, lines 611-615, uses this without proof): last step,
`P_w{X_{j+1} = v} = ∑_{y ∼ v} P_w{X_j = y}/deg y`. -/
theorem pj_succ_last (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (j : ℕ) :
    ∀ w v : V, pj G (j + 1) w v = ∑ k : Fin (G.deg v), pj G j w (G.head v k) * (G.deg (G.head v k) : ℝ≥0∞)⁻¹ := by
  induction j with
  | zero =>
    intro w v
    rw [pj_succ G 0 w v (hdeg w)]
    simp only [pj_zero]
    -- both sides count the edges between `w` and `v`
    have hL : ∑ i : Fin (G.deg w), (G.deg w : ℝ≥0∞)⁻¹ * (if G.head w i = v then 1 else 0) =
        (G.deg w : ℝ≥0∞)⁻¹ * (G.adj w v : ℝ≥0∞) := by
      rw [← Finset.mul_sum]
      congr 1
      unfold Digraph.adj
      rw [Finset.card_filter]
      push_cast
      rfl
    have hR : ∑ k : Fin (G.deg v), (if w = G.head v k then (1 : ℝ≥0∞) else 0) * (G.deg (G.head v k) : ℝ≥0∞)⁻¹ =
        (G.deg w : ℝ≥0∞)⁻¹ * (G.adj v w : ℝ≥0∞) := by
      have : ∀ k : Fin (G.deg v), (if w = G.head v k then (1 : ℝ≥0∞) else 0) * (G.deg (G.head v k) : ℝ≥0∞)⁻¹ =
          (G.deg w : ℝ≥0∞)⁻¹ * (if G.head v k = w then 1 else 0) := by
        intro k
        by_cases h : G.head v k = w
        · rw [if_pos h, if_pos h.symm, h]; simp
        · rw [if_neg h, if_neg (Ne.symm h)]; simp
      rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum]
      congr 1
      unfold Digraph.adj
      rw [Finset.card_filter]
      push_cast
      rfl
    rw [hL, hR]
    have : G.adj w v = G.adj v w := by
      classical
      rw [Digraph.adj_eq_ite_of_simple G hs, Digraph.adj_eq_ite_of_simple G hs]
      exact if_congr (hsym w v) rfl rfl
    rw [this]
  | succ j ih =>
    intro w v
    rw [pj_succ G (j + 1) w v (hdeg w)]
    have hL : ∀ i : Fin (G.deg w), pj G (j + 1) (G.head w i) v =
        ∑ k : Fin (G.deg v), pj G j (G.head w i) (G.head v k) * (G.deg (G.head v k) : ℝ≥0∞)⁻¹ := fun i => ih _ v
    have hR : ∀ k : Fin (G.deg v), pj G (j + 1) w (G.head v k) =
        ∑ i : Fin (G.deg w), (G.deg w : ℝ≥0∞)⁻¹ * pj G j (G.head w i) (G.head v k) := fun k => pj_succ G j w _ (hdeg w)
    simp only [hL, hR, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    ring

omit [DecidableEq V] in
theorem pj_ne_top (j : ℕ) (w v : V) : pj G j w v ≠ ⊤ := measure_ne_top _ _

/-- `q_j(v) = P_o{X_j = v}/deg v`. -/
noncomputable def qj (o : V) (j : ℕ) (v : V) : ℝ := (pj G j o v).toReal / G.deg v

omit [DecidableEq V] in
/-- `eq:ptlaplacian`: `Δ q_j(v) = deg(v) (q_{j+1}(v) - q_j(v))`. -/
theorem laplacian_qj (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (o : V) (j : ℕ) (v : V) :
    G.laplacian (qj G o j) v = G.deg v * (qj G o (j + 1) v - qj G o j v) := by
  classical
  have h1 : ∑ i : Fin (G.deg v), qj G o j (G.head v i) = (pj G (j + 1) o v).toReal := by
    rw [pj_succ_last G hs hsym hdeg, ENNReal.toReal_sum fun k _ => ENNReal.mul_ne_top (pj_ne_top G j o _)
      (ENNReal.inv_ne_top.2 (by exact_mod_cast (hdeg _).ne'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, qj]
    ring
  have hd : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast (hdeg v).ne'
  unfold Digraph.laplacian
  rw [Finset.sum_sub_distrib, h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold qj
  field_simp

omit [DecidableEq V] in
theorem laplacian_sum_range (f : ℕ → V → ℝ) (β : ℝ) (k : ℕ) (v : V) :
    G.laplacian (fun v => β * ∑ j ∈ Finset.range k, f j v) v = β * ∑ j ∈ Finset.range k, G.laplacian (f j) v := by
  unfold Digraph.laplacian
  simp only [← mul_sub, ← Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]

/-- `eq:odomt`: `U_k^σ(v) = β ∑_{j<k} q_j(v)` for `σ = 1 + β δ_o`. -/
theorem parallelOdometer_diracPlusOne (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (o : V) (β : ℝ)
    (hβ : 0 ≤ β) (k : ℕ) :
    ∀ v, G.parallelOdometer (diracPlusOne o β) k v = β * ∑ j ∈ Finset.range k, qj G o j v := by
  classical
  induction k with
  | zero => intro v; simp [Digraph.parallelOdometer]
  | succ k ih =>
    intro v
    have hP : G.parallelOdometer (diracPlusOne o β) k = fun v => β * ∑ j ∈ Finset.range k, qj G o j v := funext ih
    have hd : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast (hdeg v).ne'
    have hq0 : (G.deg v : ℝ) * qj G o 0 v = if v = o then 1 else 0 := by
      unfold qj
      rw [pj_zero]
      by_cases h : v = o
      · subst h; simp; field_simp
      · rw [if_neg h, if_neg (Ne.symm h)]; simp
    have hlap : G.laplacian (G.parallelOdometer (diracPlusOne o β) k) v = β * (G.deg v * (qj G o k v - qj G o 0 v)) := by
      rw [hP, laplacian_sum_range]
      simp only [laplacian_qj G hs hsym hdeg]
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j => qj G o j v)]
    have hmax : max (diracPlusOne o β v + G.laplacian (G.parallelOdometer (diracPlusOne o β) k) v - 1) 0 =
        β * (G.deg v * qj G o k v) := by
      have : diracPlusOne o β v + G.laplacian (G.parallelOdometer (diracPlusOne o β) k) v - 1 =
          β * (G.deg v * qj G o k v) := by
        rw [hlap]
        unfold diracPlusOne
        have : β * (G.deg v * (qj G o k v - qj G o 0 v)) = β * (G.deg v * qj G o k v) - β * (G.deg v * qj G o 0 v) := by ring
        have hb : β * (G.deg v * qj G o 0 v) = if v = o then β else 0 := by rw [hq0]; split_ifs <;> simp
        rw [this, hb]
        split_ifs <;> ring
      rw [this]
      refine max_eq_left (mul_nonneg hβ (mul_nonneg (Nat.cast_nonneg _) ?_))
      unfold qj
      exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
    show G.parallelOdometer (diracPlusOne o β) k v + max (diracPlusOne o β v + G.laplacian (G.parallelOdometer (diracPlusOne o β) k) v - 1) 0 / G.deg v = _
    rw [hmax, ih v, Finset.sum_range_succ]
    field_simp

omit [DecidableEq V] in
theorem ofReal_qj (hdeg : ∀ x, 0 < G.deg x) (o : V) (j : ℕ) (v : V) :
    ENNReal.ofReal (qj G o j v) = (G.deg v : ℝ≥0∞)⁻¹ * pj G j o v := by
  have : qj G o j v = ((G.deg v : ℝ≥0∞)⁻¹ * pj G j o v).toReal := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, qj]
    ring
  rw [this, ENNReal.ofReal_toReal]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by exact_mod_cast (hdeg v).ne')) (pj_ne_top G j o v)

/-- `U_∞^σ(v) = β 𝒢(o, v)`: the odometer of parallel toppling of `σ = 1 + β δ_o` (the end of the first paragraph of the book's proof). -/
theorem procOdometer_diracPlusOne (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ x, 0 < G.deg x) (o : V) (β : ℝ)
    (hβ : 0 ≤ β) (v : V) :
    procOdometer G.parallelProc (diracPlusOne o β) v = ENNReal.ofReal β * G.green o v := by
  rw [G.procOdometer_parallelProc]
  have hk : ∀ k : ℕ, ENNReal.ofReal (G.parallelOdometer (diracPlusOne o β) k v) =
      ENNReal.ofReal β * ((G.deg v : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.range k, pj G j o v) := by
    intro k
    rw [parallelOdometer_diracPlusOne G hs hsym hdeg o β hβ k v, ENNReal.ofReal_mul hβ,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => ?_)]
    · simp only [ofReal_qj G hdeg]
      rw [← Finset.mul_sum]
    · unfold qj
      exact div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  simp only [hk]
  unfold Digraph.green
  rw [ENNReal.tsum_eq_iSup_nat, ← ENNReal.mul_iSup, ← ENNReal.mul_iSup]
  rfl

/-! ### FILL (lines 637-638 and 643-644, used without proof): the Green function is finite iff the walk is transient -/

/-- The Markov property, one direction: `P_x{X_{a+b} = z} ≥ P_x{X_a = y} P_y{X_b = z}`. -/
theorem pj_add_ge (hdeg : ∀ x, 0 < G.deg x) (b : ℕ) (y z : V) (a : ℕ) :
    ∀ x : V, pj G a x y * pj G b y z ≤ pj G (a + b) x z := by
  induction a with
  | zero =>
    intro x
    rw [pj_zero]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  | succ a ih =>
    intro x
    rw [show a + 1 + b = (a + b) + 1 by omega, pj_succ G (a + b) x z (hdeg x), pj_succ G a x y (hdeg x), Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (ih _)

theorem exists_pj_ne_zero (hdeg : ∀ x, 0 < G.deg x) (hc : G.IsStronglyConnected) (x y : V) : ∃ m, pj G m x y ≠ 0 := by
  have h := hc x y
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, by rw [pj_zero, if_pos rfl]; exact one_ne_zero⟩
  | head hxz _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨i, hi⟩ := hxz
    refine ⟨m + 1, ?_⟩
    rw [pj_succ G m _ y (hdeg _)]
    intro h0
    rw [Finset.sum_eq_zero_iff] at h0
    have := h0 i (Finset.mem_univ _)
    rw [hi] at this
    rcases mul_eq_zero.1 this with h | h
    · exact (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) h
    · exact hm h

/-- The partial sums `∑_{n<L} P_o{X_n = o}`. -/
noncomputable def Sp (o : V) (L : ℕ) : ℝ≥0∞ := ∑ n ∈ Finset.range L, pj G n o o

/-- The first-return events `{X_k = o, X_j ≠ o for 0 < j < k}`. -/
noncomputable def fr (o : V) (k : ℕ) : ℝ≥0∞ := driverLaw (G.schrS o k o)

omit [DecidableEq V] in
/-- The renewal equation: `P_o{X_{N+1} = o} = ∑_{k=0}^N P_o{first return at k+1} P_o{X_{N-k} = o}`. -/
theorem renewal (o : V) (N : ℕ) : pj G (N + 1) o o = ∑ k ∈ Finset.range (N + 1), fr G o (k + 1) * pj G (N - k) o o := by
  let A : ℕ → Set (ℕ → ℝ) := fun k => G.schrS o (k + 1) o ∩ {ω | G.walkPath o ω (N + 1) = o}
  have hset : {ω : ℕ → ℝ | G.walkPath o ω (N + 1) = o} = ⋃ k ∈ Finset.range (N + 1), A k := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_range, exists_prop, A, Set.mem_inter_iff]
    constructor
    · intro h
      have hex : ∃ j, 1 ≤ j ∧ G.walkPath o ω j = o := ⟨N + 1, by omega, h⟩
      classical
      let m := Nat.find hex
      have hm : 1 ≤ m ∧ G.walkPath o ω m = o := Nat.find_spec hex
      have hmle : m ≤ N + 1 := Nat.find_min' hex ⟨by omega, h⟩
      refine ⟨m - 1, by omega, ⟨?_, ?_⟩, h⟩
      · rw [show m - 1 + 1 = m by omega]; exact hm.2
      · intro j hj1 hj2
        rw [show m - 1 + 1 = m by omega] at hj2
        exact fun hjo => Nat.find_min hex hj2 ⟨hj1, hjo⟩
    · rintro ⟨k, _, _, h⟩; exact h
  have hdisj : ∀ k ∈ Finset.range (N + 1), ∀ k' ∈ Finset.range (N + 1), k ≠ k' → Disjoint (A k) (A k') := by
    intro k _ k' _ hne
    rw [Set.disjoint_left]
    rintro ω ⟨⟨h1, h2⟩, _⟩ ⟨⟨h3, h4⟩, _⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h4 (k + 1) (by omega) (by omega) h1
    · exact h2 (k' + 1) (by omega) (by omega) h3
  have hmeas : ∀ k ∈ Finset.range (N + 1), MeasurableSet (A k) := fun k _ =>
    (G.schr_measS' o (k + 1) o).inter (G.schr_meas_walk o o (N + 1))
  unfold pj
  rw [hset, measure_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkN : k ≤ N := by simpa [Nat.lt_succ_iff] using hk
  have hA : A k = G.schrS o (k + 1) o ∩ shiftDrivers (k + 1) ⁻¹' {ω | G.walkPath o ω (N - k) = o} := by
    ext ω
    simp only [A, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := G.walkPath_add o ω (k + 1) (N - k)
      rw [show k + 1 + (N - k) = N + 1 by omega, h2, h1.1] at this
      exact this.symm
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have := G.walkPath_add o ω (k + 1) (N - k)
      rw [show k + 1 + (N - k) = N + 1 by omega, h1.1] at this
      rw [this]; exact h2
  rw [hA, driverLaw_inter_preimage_shiftDrivers (k + 1) _ (G.schr_measS o (k + 1) o) _ (G.schr_meas_walk o o (N - k))]
  rfl

theorem conv_range (a b : ℕ → ℝ≥0∞) (M : ℕ) :
    ∑ n ∈ Finset.range M, ∑ k ∈ Finset.range (n + 1), a k * b (n - k) =
      ∑ k ∈ Finset.range M, a k * ∑ j ∈ Finset.range (M - k), b j := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => a k * ∑ j ∈ Finset.range (M + 1 - k), b j),
      Finset.sum_range_succ (fun k => a k * b (M - k))]
    have : ∀ k ∈ Finset.range M, a k * ∑ j ∈ Finset.range (M + 1 - k), b j =
        a k * ∑ j ∈ Finset.range (M - k), b j + a k * b (M - k) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [show M + 1 - k = (M - k) + 1 by omega, Finset.sum_range_succ, mul_add]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, show M + 1 - M = 1 by omega]
    simp
    ring

omit [DecidableEq V] in
theorem Sp_succ (o : V) (M : ℕ) :
    Sp G o (M + 1) = ∑ k ∈ Finset.range M, fr G o (k + 1) * Sp G o (M - k) + 1 := by
  have h0 : pj G 0 o o = 1 := by simp [pj, Digraph.walkPath]
  unfold Sp
  rw [Finset.sum_range_succ', h0]
  congr 1
  rw [Finset.sum_congr rfl fun n _ => renewal G o n]
  exact conv_range (fun k => fr G o (k + 1)) (fun j => pj G j o o) M

omit [DecidableEq V] in
theorem Sp_mono (o : V) : Monotone (Sp G o) := fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono h)

omit [DecidableEq V] in
theorem Sp_le_tsum (o : V) (L : ℕ) : Sp G o L ≤ ∑' n, pj G n o o := ENNReal.sum_le_tsum _

omit [DecidableEq V] in
/-- The returns: `P_o{X_k = o for some k ≥ 1} = ∑_k P_o{first return at k}`. -/
theorem tsum_fr (o : V) :
    ∑' k, fr G o (k + 1) = driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} := by
  have hset : {ω : ℕ → ℝ | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} = ⋃ k : ℕ, G.schrS o (k + 1) o := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, schrS]
    constructor
    · rintro h
      classical
      let m := Nat.find h
      have hm : 1 ≤ m ∧ G.walkPath o ω m = o := Nat.find_spec h
      refine ⟨m - 1, ?_, ?_⟩
      · rw [show m - 1 + 1 = m by omega]; exact hm.2
      · intro j hj1 hj2
        rw [show m - 1 + 1 = m by omega] at hj2
        exact fun hjo => Nat.find_min h hj2 ⟨hj1, hjo⟩
    · rintro ⟨k, h1, _⟩; exact ⟨k + 1, by omega, h1⟩
  rw [hset, measure_iUnion]
  · rfl
  · intro k k' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact h4 (k + 1) (by omega) (by omega) h1
    · exact h2 (k' + 1) (by omega) (by omega) h3
  · exact fun k => G.schr_measS' o (k + 1) o

omit [DecidableEq V] in
theorem sum_fr_le (o : V) (K : ℕ) :
    ∑ k ∈ Finset.range K, fr G o (k + 1) ≤ driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} := by
  rw [← tsum_fr]; exact ENNReal.sum_le_tsum _

omit [DecidableEq V] in
/-- Transient case: the expected number of returns is finite (the renewal bound `S ≤ 1 + ρ S`, `ρ < 1`). -/
theorem tsum_pj_lt_top_of_ne_one (o : V) (hρ : driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} ≠ 1) :
    ∑' n, pj G n o o < ⊤ := by
  set ρ := driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} with hρdef
  have hρ1 : ρ < 1 := lt_of_le_of_ne prob_le_one hρ
  have hρt : ρ ≠ ⊤ := (hρ1.trans ENNReal.one_lt_top).ne
  have hρr : ρ.toReal < 1 := by
    have := (ENNReal.toReal_lt_toReal hρt ENNReal.one_ne_top).2 hρ1
    simpa using this
  have hb : ∀ L, Sp G o L ≤ ENNReal.ofReal (1 / (1 - ρ.toReal)) := by
    intro L
    cases L with
    | zero => simp [Sp]
    | succ M =>
      have hx : Sp G o (M + 1) ≠ ⊤ := by
        unfold Sp
        exact ENNReal.sum_ne_top.2 fun n _ => pj_ne_top G n o o
      have h1 : Sp G o (M + 1) ≤ ρ * Sp G o (M + 1) + 1 := by
        refine (Sp_succ G o M).le.trans (add_le_add ?_ le_rfl)
        calc ∑ k ∈ Finset.range M, fr G o (k + 1) * Sp G o (M - k)
            ≤ ∑ k ∈ Finset.range M, fr G o (k + 1) * Sp G o (M + 1) :=
              Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl (Sp_mono G o (by omega))
          _ = (∑ k ∈ Finset.range M, fr G o (k + 1)) * Sp G o (M + 1) := by rw [Finset.sum_mul]
          _ ≤ ρ * Sp G o (M + 1) := mul_le_mul' (sum_fr_le G o M) le_rfl
      have h2 : (Sp G o (M + 1)).toReal ≤ ρ.toReal * (Sp G o (M + 1)).toReal + 1 := by
        have := ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top, hρt, hx]) h1
        rwa [ENNReal.toReal_add (ENNReal.mul_ne_top hρt hx) ENNReal.one_ne_top, ENNReal.toReal_mul, ENNReal.toReal_one] at this
      have h3 : (Sp G o (M + 1)).toReal ≤ 1 / (1 - ρ.toReal) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      calc Sp G o (M + 1) = ENNReal.ofReal (Sp G o (M + 1)).toReal := (ENNReal.ofReal_toReal hx).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal h3
  rw [ENNReal.tsum_eq_iSup_nat]
  exact lt_of_le_of_lt (iSup_le hb) ENNReal.ofReal_lt_top

omit [DecidableEq V] in
/-- Recurrent case: the expected number of returns is infinite (`S ≥ 1 + F_K S` for every `K`, and `F_K ↑ ρ = 1`). -/
theorem tsum_pj_eq_top_of_eq_one (o : V) (hρ : driverLaw {ω | ∃ k, 1 ≤ k ∧ G.walkPath o ω k = o} = 1) :
    ∑' n, pj G n o o = ⊤ := by
  set S := ∑' n, pj G n o o with hS
  have hSsup : S = ⨆ L, Sp G o L := ENNReal.tsum_eq_iSup_nat
  have hK : ∀ K : ℕ, (∑ k ∈ Finset.range K, fr G o (k + 1)) * S + 1 ≤ S := by
    intro K
    conv_lhs => rw [hSsup]
    rw [ENNReal.mul_iSup, ENNReal.iSup_add]
    refine iSup_le fun L => ?_
    have hle : (∑ k ∈ Finset.range K, fr G o (k + 1)) * Sp G o (L + 1) + 1 ≤ Sp G o (K + L + 1) := by
      refine (add_le_add ?_ le_rfl).trans (Sp_succ G o (K + L)).ge
      calc (∑ k ∈ Finset.range K, fr G o (k + 1)) * Sp G o (L + 1)
          = ∑ k ∈ Finset.range K, fr G o (k + 1) * Sp G o (L + 1) := by rw [Finset.sum_mul]
        _ ≤ ∑ k ∈ Finset.range K, fr G o (k + 1) * Sp G o (K + L - k) :=
            Finset.sum_le_sum fun k hk => mul_le_mul' le_rfl (Sp_mono G o (by have := Finset.mem_range.1 hk; omega))
        _ ≤ ∑ k ∈ Finset.range (K + L), fr G o (k + 1) * Sp G o (K + L - k) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    calc (∑ k ∈ Finset.range K, fr G o (k + 1)) * Sp G o L + 1
        ≤ (∑ k ∈ Finset.range K, fr G o (k + 1)) * Sp G o (L + 1) + 1 :=
          add_le_add (mul_le_mul' le_rfl (Sp_mono G o (Nat.le_succ L))) le_rfl
      _ ≤ Sp G o (K + L + 1) := hle
      _ ≤ S := Sp_le_tsum G o _
  have hlim : ⨆ K : ℕ, ∑ k ∈ Finset.range K, fr G o (k + 1) = 1 := by
    rw [← ENNReal.tsum_eq_iSup_nat, tsum_fr, hρ]
  have h1' : (⨆ K : ℕ, ∑ k ∈ Finset.range K, fr G o (k + 1)) * S + 1 ≤ S := by
    rw [ENNReal.iSup_mul, ENNReal.iSup_add]
    exact iSup_le hK
  have h1 : 1 * S + 1 ≤ S := by rwa [hlim] at h1'
  by_contra hne
  have : S + 1 ≤ S + 0 := by simpa using h1
  exact absurd ((ENNReal.add_le_add_iff_left hne).1 this) (by simp)

/-- Recurrent case: `𝒢(o, v) = ∞` for every `v`. -/
theorem green_eq_top_of_recurrent (hdeg : ∀ x, 0 < G.deg x) (hc : G.IsStronglyConnected) (o : V)
    (hr : G.IsRecurrentAt o) (v : V) : G.green o v = ⊤ := by
  obtain ⟨m, hm⟩ := exists_pj_ne_zero G hdeg hc o v
  have hS := tsum_pj_eq_top_of_eq_one G o hr
  have h1 : (∑' n, pj G n o o) * pj G m o v ≤ ∑' n, pj G n o v := by
    rw [← ENNReal.tsum_mul_right]
    calc ∑' n, pj G n o o * pj G m o v ≤ ∑' n, pj G (n + m) o v := ENNReal.tsum_le_tsum fun n => pj_add_ge G hdeg m o v n o
      _ ≤ ∑' n, pj G n o v :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun n => n + m) (add_left_injective m) (fun n => pj G n o v)
  rw [hS, ENNReal.top_mul hm, top_le_iff] at h1
  unfold Digraph.green
  have : ∑' n : ℕ, driverLaw {ω | G.walkPath o ω n = v} = ⊤ := h1
  rw [this, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))]

/-- Transient case: `𝒢(o, v) < ∞` for every `v`. -/
theorem green_lt_top_of_transient (hdeg : ∀ x, 0 < G.deg x) (hc : G.IsStronglyConnected) (o : V)
    (hnr : ¬ G.IsRecurrentAt o) (v : V) : G.green o v < ⊤ := by
  obtain ⟨m, hm⟩ := exists_pj_ne_zero G hdeg hc v o
  have hS := tsum_pj_lt_top_of_ne_one G o hnr
  have hmT : pj G m v o ≠ ⊤ := pj_ne_top G m v o
  have h1 : (∑' n, pj G n o v) * pj G m v o ≤ ∑' n, pj G n o o := by
    rw [← ENNReal.tsum_mul_right]
    calc ∑' n, pj G n o v * pj G m v o ≤ ∑' n, pj G (n + m) o o := ENNReal.tsum_le_tsum fun n => pj_add_ge G hdeg m v o n o
      _ ≤ ∑' n, pj G n o o :=
        ENNReal.tsum_comp_le_tsum_of_injective (f := fun n => n + m) (add_left_injective m) (fun n => pj G n o o)
  have h2 : ∑' n, pj G n o v ≤ (∑' n, pj G n o o) * (pj G m v o)⁻¹ := by
    calc ∑' n, pj G n o v = (∑' n, pj G n o v) * pj G m v o * (pj G m v o)⁻¹ := by
          rw [mul_assoc, ENNReal.mul_inv_cancel hm hmT, mul_one]
      _ ≤ _ := mul_le_mul' h1 le_rfl
  have h3 : ∑' n, pj G n o v < ⊤ :=
    lt_of_le_of_lt h2 (ENNReal.mul_lt_top hS (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 hm)))
  unfold Digraph.green
  exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (by exact_mod_cast hdeg v)) h3

/-- `p.diracplusone`: the odometer of `σ = 1 + β δ_o` is `β 𝒢(o, ·)` (`U_k^σ = β ∑_{j<k} q_j`, `eq:odomt`); with `l.odometer-sup` (ii) and `t.LAP` (iii) this gives (a) and (b);
the dichotomy "Green function finite iff transient" that the book uses without proof is `DiracPlusOne.green_lt_top_of_transient` and `green_eq_top_of_recurrent` (FILL, lines 637-638 and 643-644). -/
theorem p_diracplusone : ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric →
    G.IsStronglyConnected → Nontrivial V →
    ∀ (o : V) (β : ℝ), 0 < β →
      (¬ G.IsRecurrentAt o → G.DivStabilizes (diracPlusOne o β) ∧
        ∀ v, G.divOdometerInf (diracPlusOne o β) v = ENNReal.ofReal β * G.green o v) ∧
      (G.IsRecurrentAt o → ¬ G.DivStabilizes (diracPlusOne o β)) := by
  intro V _ G hs hsym hc hnt o β hβ
  have hdeg : ∀ x, 0 < G.deg x := G.one_le_deg_of_isStronglyConnected hc
  have hodo : ∀ v, G.divOdometerInf (diracPlusOne o β) v = ENNReal.ofReal β * G.green o v := fun v => by
    rw [← G.procOdometer_parallelProc_eq_divOdometerInf hs hsym hc (diracPlusOne o β) v]
    exact DiracPlusOne.procOdometer_diracPlusOne G hs hsym hdeg o β hβ.le v
  have hβ0 : ENNReal.ofReal β ≠ 0 := (ENNReal.ofReal_pos.2 hβ).ne'
  refine ⟨fun hnr => ⟨?_, hodo⟩, fun hr => ?_⟩
  · rw [G.divStabilizes_iff_nonempty hs hc]
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have h1 : G.divOdometerInf (diracPlusOne o β) o = ⊤ := by
      unfold Digraph.divOdometerInf
      simp [hne]
    rw [hodo o] at h1
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (DiracPlusOne.green_lt_top_of_transient G hdeg hc o hnr o)).ne h1
  · rw [G.divStabilizes_iff_nonempty hs hc]
    rintro ⟨f, hf⟩
    have h1 : G.divOdometerInf (diracPlusOne o β) o ≤ ENNReal.ofReal (f o) := by
      unfold Digraph.divOdometerInf
      exact iInf₂_le f hf
    rw [hodo o, DiracPlusOne.green_eq_top_of_recurrent G hdeg hc o hr o, ENNReal.mul_top hβ0] at h1
    exact absurd h1 (by simp)

end LaplacianGrowth.DiracPlusOne
