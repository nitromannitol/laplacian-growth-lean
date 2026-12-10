import LaplacianGrowth.Divisible.ExercisesWalkDipole
import LaplacianGrowth.Divisible.FiniteVolume

/-!
# The dipole function, part (b): `Δf = δ_z - δ_y` (`x.dipole-function-bounded`)

`chapter-divisible-sandpile.tex` (pin `65beea4`), exercise lines 1733-1764; solution `chapter-solutions.tex` lines
4956-4973. With `A = V ∖ {y, z}`:
* "reversing each path from `y` to `z` before its first return to `y` or `z`" (lines 4965-4972):
  `deg(y) P_y{τ_z < τ_y^+} = deg(z) P_z{τ_y < τ_z^+}` (`dipole_escape_reverse`). The event is split by the value `m`
  of `τ_z` (`dipole_escape_eq_tsum`), and for each `m` the probability `R_m(a, b)` of going from `a` to `b` in `m`
  steps through `A` satisfies `deg(a) R_m(a, b) = deg(b) R_m(b, a)` (`dipoleR_reverse`). FILL of "reversing paths",
  as in `FiniteVolume.killedProb_reverse` but for an infinite `A`: first and last steps (`dipoleQ_succ`,
  `dipoleQ_last`) and the reversal of the killed walk (`dipole_killed_reverse`), by induction on the length.
* `Δf(z) = deg(z) P_z{τ_y < τ_z^+} / (deg(y) P_y{τ_z < τ_y^+})` (lines 4957-4964): `f(z) = 0`, and a first step from
  `z` (`dipole_sum_hit_z`); hence `Δf(z) = 1`.
* "By a first-step decomposition of the formula in (a), `Δf = -δ_y` off `z`" (line 4957): `dipole_firstStep_series`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Dipole

open Digraph FiniteVolume
open scoped Classical

variable {V : Type*} [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] (G : Digraph V)

/-- `Q_m(w, b) = P_w{X_m = b, X_t ∈ A for t < m}`. -/
noncomputable def dipoleQ (A : Set V) (m : ℕ) (w b : V) : ℝ :=
  (driverLaw {ω | G.walkPath w ω m = b ∧ ∀ t < m, G.walkPath w ω t ∈ A}).toReal

/-- `R_m(a, b) = P_a{X_m = b, X_t ∈ A for 0 < t < m}`. -/
noncomputable def dipoleR (A : Set V) (m : ℕ) (a b : V) : ℝ :=
  (driverLaw {ω | G.walkPath a ω m = b ∧ ∀ t, 1 ≤ t → t < m → G.walkPath a ω t ∈ A}).toReal

omit [DecidableEq V] in
theorem dipole_mset_Q (A : Set V) (m : ℕ) (b : V) :
    MeasurableSet {p : ℕ → V | p m = b ∧ ∀ t < m, p t ∈ A} := by
  rw [Set.setOf_and]
  refine ((measurableSet_singleton b).preimage (measurable_pi_apply m)).inter ?_
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    measurable_pi_apply t (Set.to_countable A).measurableSet

omit [DecidableEq V] in
theorem dipole_mset_R (A : Set V) (m : ℕ) (b : V) :
    MeasurableSet {p : ℕ → V | p m = b ∧ ∀ t, 1 ≤ t → t < m → p t ∈ A} := by
  rw [Set.setOf_and]
  refine ((measurableSet_singleton b).preimage (measurable_pi_apply m)).inter ?_
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurable_pi_apply t (Set.to_countable A).measurableSet

omit [DecidableEq V] [MeasurableSingletonClass V] [Countable V] in
/-- First-step decomposition of a probability, as real numbers. -/
theorem dipole_firstStep_real (hdeg : ∀ v, 1 ≤ G.deg v) (x : V) (P : (ℕ → V) → Prop)
    (hP : MeasurableSet {p | P p}) :
    (driverLaw {ω | P (G.walkPath x ω)}).toReal =
      (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), (driverLaw {ω | P (seqCons x (G.walkPath (G.head x i) ω))}).toReal := by
  have hm : ∀ y, MeasurableSet {ω | P (seqCons x (G.walkPath y ω))} := fun y =>
    ((measurable_seqCons_path x).comp (measurable_walkPath G y)) hP
  have hd : (G.deg x : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.one_pos.trans_le (hdeg x)).ne'
  rw [G.driverLaw_walkPath_firstStep x (Nat.one_pos.trans_le (hdeg x)) P hm,
    ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hd) (measure_ne_top _ _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- Both sides count the edges between `w` and `b`. -/
theorem dipole_sum_head_symm [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (w b : V) :
    ∑ i : Fin (G.deg w), (if G.head w i = b then (1 : ℝ) else 0) =
      ∑ j : Fin (G.deg b), (if G.head b j = w then (1 : ℝ) else 0) := by
  have hcount : ∀ u v : V, ∑ i : Fin (G.deg u), (if G.head u i = v then (1 : ℝ) else 0) = (G.adj u v : ℝ) := by
    intro u v
    unfold Digraph.adj
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hcount, hcount]
  have : G.adj w b = G.adj b w := by
    classical
    rw [Digraph.adj_eq_ite_of_simple G hs, Digraph.adj_eq_ite_of_simple G hs]
    exact if_congr (hsym w b) rfl rfl
  rw [this]

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem dipoleQ_zero (A : Set V) (w b : V) : dipoleQ G A 0 w b = if w = b then 1 else 0 := by
  unfold dipoleQ
  by_cases h : w = b
  · simp [walkPath, h]
  · simp [walkPath, h]

omit [DecidableEq V] in
/-- First step for `Q`. -/
theorem dipoleQ_succ (hdeg : ∀ v, 1 ≤ G.deg v) (A : Set V) (m : ℕ) (w b : V) :
    dipoleQ G A (m + 1) w b = if w ∈ A then (G.deg w : ℝ)⁻¹ * ∑ i : Fin (G.deg w), dipoleQ G A m (G.head w i) b
      else 0 := by
  by_cases hw : w ∈ A
  · rw [if_pos hw]
    unfold dipoleQ
    rw [dipole_firstStep_real G hdeg w (fun p => p (m + 1) = b ∧ ∀ t < m + 1, p t ∈ A) (dipole_mset_Q A (m + 1) b)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    ext ω
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun t ht => h2 (t + 1) (by omega)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t ht => ?_⟩
      cases t with
      | zero => exact hw
      | succ t => exact h2 t (by omega)
  · rw [if_neg hw]
    unfold dipoleQ
    have : {ω | G.walkPath w ω (m + 1) = b ∧ ∀ t < m + 1, G.walkPath w ω t ∈ A} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h
      exact hw (h 0 (Nat.succ_pos m))
    rw [this, measure_empty, ENNReal.toReal_zero]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The killed walk at `b` is the walk through `A` ending at `b ∈ A`. -/
theorem dipole_killed_eq_Q (A : Set V) (m : ℕ) (w b : V) :
    killedProb G A m w b = if b ∈ A then dipoleQ G A m w b else 0 := by
  unfold killedProb dipoleQ
  by_cases hb : b ∈ A
  · rw [if_pos hb]
    congr 2
    ext ω
    simp only [Set.mem_setOf_eq, RotorAggregate.lt_hitTime_iff, Set.mem_compl_iff, not_not]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun t ht => h2 t ht.le⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t ht => ?_⟩
      rcases ht.lt_or_eq with h | h
      · exact h2 t h
      · rw [h, h1]
        exact hb
  · rw [if_neg hb]
    have : {ω | G.walkPath w ω m = b ∧ (m : ℕ∞) < hitTime Aᶜ (G.walkPath w ω)} = ∅ := by
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and, RotorAggregate.lt_hitTime_iff,
        Set.mem_compl_iff, not_not]
      intro h1 h2
      exact hb (h1 ▸ h2 m le_rfl)
    rw [this, measure_empty, ENNReal.toReal_zero]

omit [DecidableEq V] in
/-- Last step for `Q`: `Q_{m+1}(w, b) = ∑_{u ∼ b} P_w{X_m = u, m < τ_{A^c}} / deg u`, by induction on `m` from first
steps. -/
theorem dipoleQ_last [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 1 ≤ G.deg v)
    (A : Set V) (b : V) : ∀ (m : ℕ) (w : V), dipoleQ G A (m + 1) w b =
      ∑ j : Fin (G.deg b), killedProb G A m w (G.head b j) / G.deg (G.head b j) := by
  intro m
  induction m with
  | zero =>
    intro w
    rw [dipoleQ_succ G hdeg]
    simp only [dipoleQ_zero, killedProb_zero]
    by_cases hw : w ∈ A
    · rw [if_pos hw]
      have hR : ∀ j : Fin (G.deg b), (if w = G.head b j ∧ w ∈ A then (1 : ℝ) else 0) / G.deg (G.head b j) =
          (G.deg w : ℝ)⁻¹ * (if G.head b j = w then (1 : ℝ) else 0) := fun j => by
        by_cases h : G.head b j = w
        · rw [if_pos ⟨h.symm, hw⟩, if_pos h, h]
          ring
        · rw [if_neg (fun h' => h h'.1.symm), if_neg h]
          ring
      rw [Finset.sum_congr rfl fun j _ => hR j, ← Finset.mul_sum, dipole_sum_head_symm G hs hsym w b]
    · rw [if_neg hw]
      symm
      exact Finset.sum_eq_zero fun j _ => by rw [if_neg (fun h => hw h.2), zero_div]
  | succ m ih =>
    intro w
    rw [dipoleQ_succ G hdeg]
    by_cases hw : w ∈ A
    · rw [if_pos hw]
      simp only [ih, killedProb_succ G hdeg, if_pos hw]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    · rw [if_neg hw]
      symm
      exact Finset.sum_eq_zero fun j _ => by rw [killedProb_succ G hdeg, if_neg hw, zero_div]

omit [DecidableEq V] in
/-- Reversal of the killed walk, for every `A`: `deg(u) P_u{X_m = v, m < τ} = deg(v) P_v{X_m = u, m < τ}`. -/
theorem dipole_killed_reverse [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 1 ≤ G.deg v)
    (A : Set V) : ∀ (m : ℕ) (u v : V), (G.deg u : ℝ) * killedProb G A m u v = G.deg v * killedProb G A m v u := by
  have hpos : ∀ w, (0 : ℝ) < G.deg w := fun w => by exact_mod_cast hdeg w
  intro m
  induction m with
  | zero =>
    intro u v
    by_cases h : u = v
    · subst h
      rfl
    · simp [killedProb_zero, h, Ne.symm h]
  | succ m ih =>
    intro u v
    rw [killedProb_succ G hdeg, dipole_killed_eq_Q, dipoleQ_last G hs hsym hdeg A u m v]
    by_cases hu : u ∈ A
    · rw [if_pos hu, if_pos hu, ← mul_assoc, mul_inv_cancel₀ (hpos u).ne', one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h := ih (G.head u j) v
      have h2 := (hpos (G.head u j)).ne'
      rw [← mul_div_assoc, eq_div_iff h2]
      linarith
    · rw [if_neg hu, if_neg hu, mul_zero, mul_zero]

omit [DecidableEq V] in
/-- First step for `R`: `R_{m+1}(a, b) = (1 / deg a) ∑_{w ∼ a} Q_m(w, b)`. -/
theorem dipoleR_succ (hdeg : ∀ v, 1 ≤ G.deg v) (A : Set V) (m : ℕ) (a b : V) :
    dipoleR G A (m + 1) a b = (G.deg a : ℝ)⁻¹ * ∑ i : Fin (G.deg a), dipoleQ G A m (G.head a i) b := by
  unfold dipoleR
  rw [dipole_firstStep_real G hdeg a (fun p => p (m + 1) = b ∧ ∀ t, 1 ≤ t → t < m + 1 → p t ∈ A)
    (dipole_mset_R A (m + 1) b)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold dipoleQ
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun t ht => h2 (t + 1) (by omega) (by omega)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun t ht1 ht => ?_⟩
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    exact h2 s (by omega)

omit [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
theorem dipoleR_zero (A : Set V) (a b : V) : dipoleR G A 0 a b = if a = b then 1 else 0 := by
  unfold dipoleR
  by_cases h : a = b
  · simp [walkPath, h]
  · simp [walkPath, h]

omit [DecidableEq V] in
/-- Path reversal: `deg(a) R_m(a, b) = deg(b) R_m(b, a)`. -/
theorem dipoleR_reverse [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 1 ≤ G.deg v)
    (A : Set V) (m : ℕ) (a b : V) : (G.deg a : ℝ) * dipoleR G A m a b = G.deg b * dipoleR G A m b a := by
  have hpos : ∀ w, (0 : ℝ) < G.deg w := fun w => by exact_mod_cast hdeg w
  have hstep : ∀ (m' : ℕ) (c d : V), (G.deg c : ℝ) * dipoleR G A (m' + 1) c d =
      ∑ i : Fin (G.deg c), dipoleQ G A m' (G.head c i) d := fun m' c d => by
    rw [dipoleR_succ G hdeg, ← mul_assoc, mul_inv_cancel₀ (hpos c).ne', one_mul]
  rcases m with _ | _ | k
  · rw [dipoleR_zero G, dipoleR_zero G]
    by_cases h : a = b
    · subst h
      rfl
    · rw [if_neg h, if_neg (Ne.symm h), mul_zero, mul_zero]
  · rw [hstep, hstep]
    simp only [dipoleQ_zero]
    exact dipole_sum_head_symm G hs hsym a b
  · rw [hstep, hstep]
    simp only [dipoleQ_last G hs hsym hdeg A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have h := dipole_killed_reverse G hs hsym hdeg A k (G.head a i) (G.head b j)
    have h1 := (hpos (G.head a i)).ne'
    have h2 := (hpos (G.head b j)).ne'
    rw [div_eq_div_iff h2 h1]
    linarith

omit [DecidableEq V] in
/-- The escape event split by the value `m` of `τ_b`: `P_a{τ_b < τ_a^+} = ∑_m R_m(a, b)` with `A = V ∖ {a, b}`. -/
theorem dipole_escape_eq_tsum (a b : V) (hab : a ≠ b) :
    (driverLaw {ω | hitTime {b} (G.walkPath a ω) < returnTime {a} (G.walkPath a ω)}).toReal =
      ∑' m, dipoleR G ({a, b}ᶜ) m a b := by
  set S : ℕ → Set (ℕ → ℝ) := fun m =>
    {ω | G.walkPath a ω m = b ∧ ∀ t, 1 ≤ t → t < m → G.walkPath a ω t ∈ ({a, b}ᶜ : Set V)} with hS
  have hSm : ∀ m, MeasurableSet (S m) := fun m => (measurable_walkPath G a) (dipole_mset_R _ m b)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro m m' hmm'
    refine Set.disjoint_left.2 fun ω h h' => ?_
    have hm0 : ∀ n, ω ∈ S n → 1 ≤ n := fun n hn => by
      by_contra h0
      have : n = 0 := by omega
      subst this
      exact hab hn.1
    rcases lt_or_gt_of_ne hmm' with hlt | hlt
    · have := h'.2 m (hm0 m h) hlt
      simp [h.1] at this
    · have := h.2 m' (hm0 m' h') hlt
      simp [h'.1] at this
  have hU : {ω | hitTime {b} (G.walkPath a ω) < returnTime {a} (G.walkPath a ω)} = ⋃ m, S m := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, hS, Set.mem_compl_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or]
    constructor
    · intro h
      obtain ⟨m, hm, hmeq⟩ := hitT_attain _ _ (ne_top_of_lt h)
      have hbefore := ((hitT_eq_nat_iff _ _ m).1 hmeq).2
      rw [hmeq] at h
      refine ⟨m, hm, fun t ht1 ht => ⟨fun hta => ?_, hbefore t ht⟩⟩
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hlt : ((s + 1 : ℕ) : ℕ∞) < returnTime {a} (G.walkPath a ω) :=
        lt_trans (by exact_mod_cast ht) h
      unfold returnTime at hlt
      have hlt' : (s : ℕ∞) < hitTime {a} (fun n => G.walkPath a ω (n + 1)) := by
        push_cast at hlt
        exact (ENat.add_lt_add_iff_right ENat.one_ne_top).1 hlt
      exact (RotorAggregate.lt_hitTime_iff _ _ _).1 hlt' s le_rfl hta
    · rintro ⟨m, hmb, hm⟩
      have hm1 : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        subst this
        exact hab hmb
      have h1 : hitTime {b} (G.walkPath a ω) ≤ m := hitT_le_of_mem _ _ m hmb
      have h2 : (m : ℕ∞) ≤ hitTime {a} (fun n => G.walkPath a ω (n + 1)) :=
        hitT_ge_of_forall _ _ m fun j hj => by
          by_contra hlt
          rcases (show j + 1 < m ∨ j + 1 = m by omega) with h' | h'
          · exact (hm (j + 1) (by omega) h').1 hj
          · have hjb : G.walkPath a ω (j + 1) = b := by rw [h']; exact hmb
            exact hab ((show G.walkPath a ω (j + 1) = a from hj).symm.trans hjb)
      have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ returnTime {a} (G.walkPath a ω) := by
        unfold returnTime
        push_cast
        exact add_le_add h2 le_rfl
      exact lt_of_le_of_lt h1 (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) h3)
  rw [hU, measure_iUnion hdisj hSm, ENNReal.tsum_toReal_eq fun _ => measure_ne_top _ _]
  rfl

omit [DecidableEq V] in
/-- Path reversal for the escape probabilities (solution lines 4965-4972):
`deg(y) P_y{τ_z < τ_y^+} = deg(z) P_z{τ_y < τ_z^+}`. -/
theorem dipole_escape_reverse [DecidableEq V] (hs : G.IsSimple) (hsym : G.IsSymmetric) (hdeg : ∀ v, 1 ≤ G.deg v)
    (y z : V) (hyz : y ≠ z) :
    (G.deg y : ℝ) * (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal =
      G.deg z * (driverLaw {ω | hitTime {y} (G.walkPath z ω) < returnTime {z} (G.walkPath z ω)}).toReal := by
  rw [dipole_escape_eq_tsum G y z hyz, dipole_escape_eq_tsum G z y (Ne.symm hyz), ← tsum_mul_left, ← tsum_mul_left,
    Set.pair_comm z y]
  exact tsum_congr fun m => dipoleR_reverse G hs hsym hdeg _ m y z

omit [DecidableEq V] in
/-- A first step from `z`: `∑_{w ∼ z} P_w{τ_y < τ_z} = deg(z) P_z{τ_y < τ_z^+}` (solution lines 4957-4964). -/
theorem dipole_sum_hit_z (hdeg : ∀ v, 1 ≤ G.deg v) (y z : V) (hyz : y ≠ z) :
    ∑ i : Fin (G.deg z), (driverLaw {ω | hitTime {y} (G.walkPath (G.head z i) ω) <
        hitTime {z} (G.walkPath (G.head z i) ω)}).toReal =
      G.deg z * (driverLaw {ω | hitTime {y} (G.walkPath z ω) < returnTime {z} (G.walkPath z ω)}).toReal := by
  have hpos : (0 : ℝ) < G.deg z := by exact_mod_cast hdeg z
  have hsh : Measurable fun p : ℕ → V => fun n => p (n + 1) :=
    measurable_pi_lambda _ fun n => measurable_pi_apply (n + 1)
  have hP : MeasurableSet {p : ℕ → V | hitTime {y} p < returnTime {z} p} :=
    ((measurable_hitTime {y}).prodMk ((measurable_of_countable fun t : ℕ∞ => t + 1).comp
      ((measurable_hitTime {z}).comp hsh))) (Set.to_countable {q : ℕ∞ × ℕ∞ | q.1 < q.2}).measurableSet
  rw [dipole_firstStep_real G hdeg z (fun p => hitTime {y} p < returnTime {z} p) hP, ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq]
  rw [hitTime_seqCons_of_not_mem {y} z _ (by simpa using Ne.symm hyz)]
  show _ ↔ hitTime {y} (G.walkPath (G.head z i) ω) + 1 < hitTime {z} (G.walkPath (G.head z i) ω) + 1
  rw [ENat.add_lt_add_iff_right ENat.one_ne_top]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- `P_z{τ_y < τ_z} = 0`: the walk from `z` is at `z` at time `0`. -/
theorem dipole_hit_z_zero (y z : V) :
    driverLaw {ω | hitTime {y} (G.walkPath z ω) < hitTime {z} (G.walkPath z ω)} = 0 := by
  have : {ω | hitTime {y} (G.walkPath z ω) < hitTime {z} (G.walkPath z ω)} = ∅ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    rw [hitTime_of_mem {z} _ rfl]
    exact zero_le
  rw [this, measure_empty]

omit [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V] [Countable V] in
/-- The visit probabilities are `P_x{X_j = y, j < τ_z} = P_x{X_j = y, j < τ_{({z}^c)^c}}`, the killed walk off `z`. -/
theorem dipole_visit_eq_killed (x y z : V) (j : ℕ) :
    (driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)}).toReal =
      killedProb G {z}ᶜ j x y := by
  unfold killedProb
  rw [compl_compl]

/-- First-step decomposition of the series of (a) off `z` (solution line 4957): if `g = ∑_j P_·{X_j = y, j < τ_z}`
converges at `x ≠ z` and its neighbours, then `g(x) = 1_{x = y} + (1 / deg x) ∑_{w ∼ x} g(w)`. -/
theorem dipole_firstStep_series (hdeg : ∀ v, 1 ≤ G.deg v) (y z x : V) (hxz : x ≠ z) (g : V → ℝ)
    (hg : ∀ v, HasSum (fun j => killedProb G {z}ᶜ j v y) (g v)) :
    g x = (if x = y then 1 else 0) + (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), g (G.head x i) := by
  have hxA : x ∈ ({z}ᶜ : Set V) := hxz
  have h1 : HasSum (fun j => killedProb G {z}ᶜ (j + 1) x y) (g x - (if x = y then 1 else 0)) := by
    have := (hasSum_nat_add_iff' 1).2 (hg x)
    simpa [killedProb_zero, hxA, hxz] using this
  have h2 : HasSum (fun j => killedProb G {z}ᶜ (j + 1) x y)
      ((G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), g (G.head x i)) := by
    have e : (fun j => killedProb G {z}ᶜ (j + 1) x y) =
        fun j => (G.deg x : ℝ)⁻¹ * ∑ i : Fin (G.deg x), killedProb G {z}ᶜ j (G.head x i) y := by
      funext j
      rw [killedProb_succ G hdeg, if_pos hxA]
    rw [e]
    exact (hasSum_sum fun i (_ : i ∈ Finset.univ) => hg (G.head x i)).mul_left _
  have := h1.unique h2
  linarith

/-- `x.dipole-function-bounded`: with `f(x) = P_x{τ_y < τ_z} / (deg(y) P_y{τ_z < τ_y^+})`, the denominator is
positive, (a) `f(x) = deg(y)⁻¹ ∑_j P_x{X_j = y, j < τ_z}` and (b) `Δf = δ_z - δ_y`. -/
theorem dipole_main (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (hrec : ∀ v, G.IsRecurrentAt v) (y z : V) (hyz : y ≠ z) :
    let f : V → ℝ := fun x =>
      (driverLaw {ω | hitTime {y} (G.walkPath x ω) < hitTime {z} (G.walkPath x ω)}).toReal /
        (G.deg y * (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal)
    0 < (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal ∧
      (∀ x, HasSum (fun j : ℕ => (G.deg y : ℝ)⁻¹ *
        (driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)}).toReal) (f x)) ∧
      G.laplacian f = Pi.single z 1 - Pi.single y 1 := by
  intro f
  have hdeg : ∀ v, 1 ≤ G.deg v := one_le_deg_of_isStronglyConnected G hc
  have hpos : ∀ v, (0 : ℝ) < G.deg v := fun v => by exact_mod_cast hdeg v
  have he0 : 0 < driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)} :=
    dipole_escape_pos G hc (fun v => hdeg v) y z hyz
  have heR : 0 < (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal :=
    ENNReal.toReal_pos he0.ne' (measure_ne_top _ _)
  -- (a)
  have ha : ∀ x, HasSum (fun j : ℕ => (G.deg y : ℝ)⁻¹ *
      (driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)}).toReal) (f x) := by
    intro x
    have hv := dipole_visits G y z hyz (hrec y) x
    have hne : ∑' j, driverLaw {ω | G.walkPath x ω j = y ∧ (j : ℕ∞) < hitTime {z} (G.walkPath x ω)} ≠ ⊤ := by
      rw [hv]
      exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.inv_ne_top.2 he0.ne')
    have h1 := (ENNReal.summable_toReal hne).hasSum
    rw [← ENNReal.tsum_toReal_eq (fun _ => measure_ne_top _ _), hv, ENNReal.toReal_mul, ENNReal.toReal_inv] at h1
    have hf : f x = (G.deg y : ℝ)⁻¹ *
        ((driverLaw {ω | hitTime {y} (G.walkPath x ω) < hitTime {z} (G.walkPath x ω)}).toReal *
          (driverLaw {ω | hitTime {z} (G.walkPath y ω) < returnTime {y} (G.walkPath y ω)}).toReal⁻¹) := by
      simp only [f]
      rw [div_eq_mul_inv, mul_inv]
      ring
    rw [hf]
    exact h1.mul_left _
  refine ⟨heR, ha, ?_⟩
  -- (b)
  have hg : ∀ v, HasSum (fun j => killedProb G {z}ᶜ j v y) (G.deg y * f v) := by
    intro v
    have := (ha v).mul_left (G.deg y : ℝ)
    simp only [← mul_assoc, mul_inv_cancel₀ (hpos y).ne', one_mul, dipole_visit_eq_killed G] at this
    exact this
  have hrev := dipole_escape_reverse G hs hsym hdeg y z hyz
  funext x
  simp only [Digraph.laplacian, Pi.sub_apply, Pi.single_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases hxz : x = z
  · rw [if_pos hxz, if_neg (fun h : x = y => hyz (h.symm.trans hxz))]
    have hfz : f x = 0 := by
      simp only [f, hxz, dipole_hit_z_zero G, ENNReal.toReal_zero, zero_div]
    have hsum : ∑ i : Fin (G.deg x), f (G.head x i) = 1 := by
      simp only [f]
      rw [← Finset.sum_div, hxz, dipole_sum_hit_z G hdeg y z hyz, ← hrev]
      exact div_self (mul_pos (hpos y) heR).ne'
    rw [hsum, hfz]
    ring
  · rw [if_neg hxz]
    have hser := dipole_firstStep_series G hdeg y z x hxz (fun v => G.deg y * f v) hg
    beta_reduce at hser
    rw [← Finset.mul_sum] at hser
    have hx := (hpos x).ne'
    have key : (G.deg x : ℝ) * (G.deg y * f x) =
        G.deg x * (if x = y then 1 else 0) + G.deg y * ∑ i : Fin (G.deg x), f (G.head x i) := by
      rw [hser, mul_add, ← mul_assoc (G.deg x : ℝ) _ (G.deg y * _), mul_inv_cancel₀ hx, one_mul]
    by_cases hxy : x = y
    · subst hxy
      rw [if_pos rfl] at key ⊢
      have h2 : (G.deg x : ℝ) * (G.deg x * f x) = G.deg x * (1 + ∑ i : Fin (G.deg x), f (G.head x i)) := by
        rw [key]
        ring
      have h3 := mul_left_cancel₀ hx h2
      linarith
    · rw [if_neg hxy] at key ⊢
      have h2 : (G.deg y : ℝ) * (G.deg x * f x) = G.deg y * ∑ i : Fin (G.deg x), f (G.head x i) := by
        linarith [key]
      have h3 := mul_left_cancel₀ (hpos y).ne' h2
      linarith

end LaplacianGrowth.Dipole
