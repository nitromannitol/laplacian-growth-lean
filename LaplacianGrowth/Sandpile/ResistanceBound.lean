import LaplacianGrowth.Sandpile.Basic
import LaplacianGrowth.Sandpile.Toppling
import LaplacianGrowth.Walk.HitTime

/-!
# A bound on the number of grain moves through expected hitting times of the sink

Book `chapter-sandpile.tex` (65beea4) lines 284-333, Proposition `p.resistancebound`. The weight of a vertex `x` is
`w(x) = E_x τ_s`; the weight of a sandpile is `∑ σ(x) w(x)`; toppling an unstable vertex `x` lowers the weight by `deg x`
(equation `telescopeme`).
-/

open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The weight `∑_x σ(x) E_x τ_s` of a sandpile (book, proof of `p.resistancebound`). -/
noncomputable def sinkWeight (s : V) (σ : G.Sandpile) : ℝ≥0∞ :=
  ∑' x : G.NonSink, ((σ x).toNat : ℝ≥0∞) * G.expHitTime {s} x

omit [DecidableEq V] in
/-- A sink of a digraph with a global sink `s` is `s`. -/
theorem eq_of_isSink_of_isGlobalSink {s : V} (hs : G.IsGlobalSink s) {y : V} (hy : G.deg y = 0) : y = s := by
  rcases Relation.ReflTransGen.cases_head (hs.2 y) with h | ⟨c, ⟨i, _⟩, _⟩
  · exact h
  · exact absurd hy (Fin.pos i).ne'

omit [DecidableEq V] in
/-- The weight of a sink is `0`. -/
theorem expHitTime_eq_zero_of_deg_eq_zero {s : V} (hs : G.IsGlobalSink s) {y : V} (hy : G.deg y = 0) :
    G.expHitTime {s} y = 0 :=
  G.expHitTime_of_mem {s} y (Set.mem_singleton_iff.2 (G.eq_of_isSink_of_isGlobalSink hs hy))

/-- Summing the weights of the heads of the out-edges of `x` is the sum of `adj x y * w y` over the non-sink `y`. -/
theorem sum_expHitTime_head_eq_tsum {s : V} (hs : G.IsGlobalSink s) (x : V) :
    ∑ i : Fin (G.deg x), G.expHitTime {s} (G.head x i) =
      ∑' y : G.NonSink, (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y := by
  have hsupp : Function.support (fun y : V => (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y) ⊆
      {v : V | G.deg v ≠ 0} := by
    intro y hy
    by_contra hd
    exact hy (by simp [G.expHitTime_eq_zero_of_deg_eq_zero hs (not_not.1 hd)])
  have h1 : ∑' y : G.NonSink, (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y =
      ∑' y : V, (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y :=
    tsum_subtype_eq_of_support_subset (s := {v : V | G.deg v ≠ 0}) hsupp
  have h2 : ∑' y : V, (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y =
      ∑ y ∈ Finset.univ.image (G.head x), (G.adj x y : ℝ≥0∞) * G.expHitTime {s} y := by
    refine tsum_eq_sum fun y hy => ?_
    have : G.adj x y = 0 := by
      unfold adj
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      exact hy (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
    simp [this]
  rw [h1, h2, Finset.sum_comp (f := fun y => G.expHitTime {s} y) (g := G.head x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [nsmul_eq_mul]
  rfl

omit [DecidableEq V] in
/-- The first-step identity `deg x · w(x) = deg x + ∑_i w(head x i)` at a vertex of positive degree outside `{s}`. -/
theorem deg_mul_expHitTime_eq {s : V} (x : V) (hx : x ≠ s) (hdeg : 0 < G.deg x) :
    (G.deg x : ℝ≥0∞) * G.expHitTime {s} x =
      (G.deg x : ℝ≥0∞) + ∑ i : Fin (G.deg x), G.expHitTime {s} (G.head x i) := by
  rw [G.expHitTime_eq_of_not_mem {s} x (by simpa using hx) hdeg, mul_add, mul_one, ← mul_assoc,
    ENNReal.mul_inv_cancel (by exact_mod_cast hdeg.ne') (ENNReal.natCast_ne_top _), one_mul]

/-- Toppling an unstable vertex of a nonnegative sandpile keeps it nonnegative, and (in `ℕ`) moves the grains. -/
theorem toNat_topple {σ : G.Sandpile} (h0 : 0 ≤ σ) {x : G.NonSink} (hx : G.IsUnstable σ x) (w : G.NonSink) :
    0 ≤ G.topple σ x w ∧
      (G.topple σ x w).toNat + (if w = x then G.deg x else 0) = (σ w).toNat + G.adj x w := by
  have hw : 0 ≤ σ w := h0 w
  have hx' : (G.deg x : ℤ) ≤ σ x := hx
  rw [topple_apply]
  by_cases h : w = x
  · subst h
    simp only [if_true]
    omega
  · simp only [if_neg h]
    omega

/-- Equation `eq:telescopeme` (`chapter-sandpile.tex` lines 321-327 at `65beea4`): toppling an unstable vertex `x` of a
nonnegative sandpile of finite weight lowers the weight by exactly `deg x`, `w(σ) - w(topple σ x) = deg x`. -/
theorem sinkWeight_topple {s : V} (hs : G.IsGlobalSink s) {σ : G.Sandpile} (h0 : 0 ≤ σ)
    (hfin : G.sinkWeight s σ ≠ ⊤) {x : G.NonSink} (hx : G.IsUnstable σ x) :
    G.sinkWeight s (G.topple σ x) + G.deg x = G.sinkWeight s σ := by
  -- finiteness of the weights of `x` and of its heads
  have hdeg : 0 < G.deg x.1 := Nat.pos_of_ne_zero x.2
  have hxs : x.1 ≠ s := fun h => x.2 (h ▸ hs.1)
  have hcx : (1 : ℝ≥0∞) ≤ ((σ x).toNat : ℝ≥0∞) := by
    have : 1 ≤ (σ x).toNat := by
      have : (G.deg x.1 : ℤ) ≤ σ x := hx
      omega
    exact_mod_cast this
  have hwx : G.expHitTime {s} x.1 ≠ ⊤ := by
    have hle : ((σ x).toNat : ℝ≥0∞) * G.expHitTime {s} x.1 ≤ G.sinkWeight s σ :=
      ENNReal.le_tsum (f := fun y : G.NonSink => ((σ y).toNat : ℝ≥0∞) * G.expHitTime {s} y) x
    intro htop
    apply hfin
    rw [htop, ENNReal.mul_top (zero_lt_one.trans_le hcx).ne'] at hle
    exact top_le_iff.1 hle
  have hS : ∑ i : Fin (G.deg x.1), G.expHitTime {s} (G.head x.1 i) ≠ ⊤ := by
    have h1 := G.deg_mul_expHitTime_eq x.1 hxs hdeg
    intro htop
    rw [htop, add_top] at h1
    exact (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hwx) h1
  -- the identity of weights
  have hid : G.sinkWeight s (G.topple σ x) + (G.deg x : ℝ≥0∞) * G.expHitTime {s} x.1 =
      G.sinkWeight s σ + ∑ i : Fin (G.deg x.1), G.expHitTime {s} (G.head x.1 i) := by
    rw [G.sum_expHitTime_head_eq_tsum hs x.1]
    unfold sinkWeight
    have hpt : ∀ w : G.NonSink,
        (((G.topple σ x w).toNat : ℝ≥0∞) * G.expHitTime {s} w +
          (if w = x then (G.deg x : ℝ≥0∞) * G.expHitTime {s} x.1 else 0)) =
        ((σ w).toNat : ℝ≥0∞) * G.expHitTime {s} w + (G.adj x w : ℝ≥0∞) * G.expHitTime {s} w := by
      intro w
      have hn := (G.toNat_topple h0 hx w).2
      have hn' : (((G.topple σ x w).toNat : ℝ≥0∞) + (if w = x then (G.deg x : ℝ≥0∞) else 0)) =
          ((σ w).toNat : ℝ≥0∞) + (G.adj x w : ℝ≥0∞) := by
        have := congrArg (fun n : ℕ => (n : ℝ≥0∞)) hn
        by_cases h : w = x
        · simp only [h, if_true] at this ⊢
          push_cast at this
          exact this
        · simp only [if_neg h] at this ⊢
          exact_mod_cast this
      by_cases h : w = x
      · subst h
        simp only [if_true] at hn' ⊢
        rw [← add_mul, ← add_mul, hn']
      · simp only [if_neg h, add_zero] at hn' ⊢
        rw [← add_mul, hn']
    have hsum : ∑' w : G.NonSink, (if w = x then (G.deg x : ℝ≥0∞) * G.expHitTime {s} x.1 else 0) =
        (G.deg x : ℝ≥0∞) * G.expHitTime {s} x.1 := tsum_ite_eq x _
    rw [← hsum, ← ENNReal.tsum_add]
    simp_rw [hpt]
    exact ENNReal.tsum_add
  rw [G.deg_mul_expHitTime_eq x.1 hxs hdeg] at hid
  have hid' : G.sinkWeight s (G.topple σ x) + (G.deg x : ℝ≥0∞) +
      ∑ i : Fin (G.deg x.1), G.expHitTime {s} (G.head x.1 i) =
      G.sinkWeight s σ + ∑ i : Fin (G.deg x.1), G.expHitTime {s} (G.head x.1 i) := by
    rw [add_assoc]; exact hid
  exact (ENNReal.add_left_inj hS).1 hid'

/-- The weight is finite after a toppling. -/
theorem sinkWeight_topple_ne_top {s : V} (hs : G.IsGlobalSink s) {σ : G.Sandpile} (h0 : 0 ≤ σ)
    (hfin : G.sinkWeight s σ ≠ ⊤) {x : G.NonSink} (hx : G.IsUnstable σ x) :
    G.sinkWeight s (G.topple σ x) ≠ ⊤ := by
  have := G.sinkWeight_topple hs h0 hfin hx
  intro htop
  rw [htop, top_add] at this
  exact hfin this.symm

/-- Along a legal toppling list, the weight drops by the number of grain moves (equation `telescopeme`, summed). -/
theorem sinkWeight_toppleList {s : V} (hs : G.IsGlobalSink s) (l : List G.NonSink) :
    ∀ σ : G.Sandpile, 0 ≤ σ → G.sinkWeight s σ ≠ ⊤ → G.IsLegal σ l →
      0 ≤ G.toppleList σ l ∧ G.sinkWeight s (G.toppleList σ l) ≠ ⊤ ∧
        G.sinkWeight s (G.toppleList σ l) + ((l.map fun v => G.deg v.1).sum : ℝ≥0∞) = G.sinkWeight s σ := by
  induction l with
  | nil => intro σ h0 hfin _; simpa using ⟨h0, hfin⟩
  | cons v l ih =>
    intro σ h0 hfin hl
    obtain ⟨hv, hl'⟩ := (isLegal_cons G σ v l).1 hl
    have h0' : 0 ≤ G.topple σ v := fun w => (G.toNat_topple h0 hv w).1
    have hfin' := G.sinkWeight_topple_ne_top hs h0 hfin hv
    obtain ⟨a, b, c⟩ := ih _ h0' hfin' hl'
    refine ⟨by simpa using a, by simpa using b, ?_⟩
    rw [toppleList_cons, List.map_cons, List.sum_cons, Nat.cast_add, ← add_assoc, add_comm _ (G.deg v.1 : ℝ≥0∞) ,
      add_assoc, c, add_comm]
    exact G.sinkWeight_topple hs h0 hfin hv

/-- `p.resistancebound`. -/
theorem stabilizes_and_grainMoves_le_expHitTime {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile) (h0 : 0 ≤ σ)
    (hfin : ∑' x : G.NonSink, ((σ x).toNat : ENNReal) * G.expHitTime {s} x < ⊤) :
    G.Stabilizes σ ∧ ∀ l, G.IsLegal σ l → G.IsStable (G.toppleList σ l) →
      ((l.map fun v => G.deg v.1).sum : ENNReal) ≤ ∑' x : G.NonSink, ((σ x).toNat : ENNReal) * G.expHitTime {s} x := by
  have hfin' : G.sinkWeight s σ ≠ ⊤ := hfin.ne
  refine ⟨?_, fun l hl _ => ?_⟩
  · by_contra hns
    -- every length is attained by a legal toppling list
    have hlen : ∀ k : ℕ, ∃ l : List G.NonSink, G.IsLegal σ l ∧ l.length = k := by
      intro k
      induction k with
      | zero => exact ⟨[], isLegal_nil G σ, rfl⟩
      | succ k ih =>
        obtain ⟨l, hl, hk⟩ := ih
        have hnst : ¬ G.IsStable (G.toppleList σ l) := fun hst => hns ⟨l, hl, hst⟩
        obtain ⟨v, hv⟩ : ∃ v : G.NonSink, G.IsUnstable (G.toppleList σ l) v := by
          by_contra hno
          push Not at hno
          exact hnst fun v => not_le.1 (hno v)
        refine ⟨l ++ [v], (isLegal_append G σ l [v]).2 ⟨hl, by simpa using hv⟩, ?_⟩
        simp [hk]
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hfin'
    obtain ⟨l, hl, hk⟩ := hlen n
    obtain ⟨-, -, hsum⟩ := G.sinkWeight_toppleList hs l σ h0 hfin' hl
    have h1 : (l.length : ℝ≥0∞) ≤ ((l.map fun v => G.deg v.1).sum : ℕ) := by
      exact_mod_cast (by
        have : ∀ m : List G.NonSink, m.length ≤ (m.map fun v => G.deg v.1).sum := by
          intro m
          induction m with
          | nil => simp
          | cons a m ihm =>
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            have := Nat.pos_of_ne_zero a.2
            omega
        exact this l)
    have h2 : ((l.map fun v => G.deg v.1).sum : ℝ≥0∞) ≤ G.sinkWeight s σ := by
      rw [← hsum]; exact le_add_self
    rw [hk] at h1
    exact absurd (lt_of_lt_of_le hn (h1.trans (by exact_mod_cast h2.trans' le_rfl) )) (lt_irrefl _)
  · obtain ⟨-, -, hsum⟩ := G.sinkWeight_toppleList hs l σ h0 hfin' hl
    show ((l.map fun v => G.deg v.1).sum : ℝ≥0∞) ≤ G.sinkWeight s σ
    rw [← hsum]
    exact le_add_self

end LaplacianGrowth.Digraph
