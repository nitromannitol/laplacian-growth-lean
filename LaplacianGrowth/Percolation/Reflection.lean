import LaplacianGrowth.Percolation.ReflectionMixed

/-!
# Step 3 of the solution of `x.percolation-annulus-cycle`: the reflection argument

`chapter-solutions.tex` at 65beea4, lines 5227-5247 (part (c), Step 3). This file collects the probabilistic bookkeeping of the step
(conditioning on the finitely many values of `M_K`, independence of events determined by disjoint finite sets of edges) and the
discrete topology.
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-! ### The reflection `r`, the walk `W = γ ∪ rγ` and the set `L` -/

/-- The reflection in the line `y = n` on vertices. -/
def rv (n : ℤ) (v : Vtx) : Vtx := (v.1, 2 * n - v.2)

theorem rv_rv (n : ℤ) (v : Vtx) : rv n (rv n v) = v := by simp [rv]

theorem vadj_rv (n : ℤ) {u v : Vtx} (h : VAdj u v) : VAdj (rv n u) (rv n v) := by
  simp only [VAdj, rv] at h ⊢
  omega

/-- The walk `γ` followed by `rγ` run backwards: a walk from the bottom to the top of `R = [0, m] × [0, 2n]`. -/
def Wwalk (n : ℤ) (k : ℕ) (γ : ℕ → Vtx) (i : ℕ) : Vtx := if i ≤ k then γ i else rv n (γ (2 * k - i))

theorem Wwalk_barrier {n : ℤ} (hn : 1 ≤ n) {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ) :
    BarrierWalk (2 * k) (Wwalk n k γ) (2 * n) (n + 1) := by
  have hk : 1 ≤ k := by
    by_contra h
    have : k = 0 := by omega
    subst this
    have h1 := hg.start
    have h2 := hg.stop
    omega
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · unfold Wwalk
    split_ifs with h
    · have := hg.mem i h
      simp only [InRect] at this
      omega
    · have := hg.mem (2 * k - i) (by omega)
      simp only [InRect, rv] at this ⊢
      omega
  · unfold Wwalk
    by_cases h1 : i + 1 ≤ k
    · rw [if_pos (by omega), if_pos h1]
      exact (hg.step i (by omega)).1
    · by_cases h2 : i = k
      · subst h2
        rw [if_pos le_rfl, if_neg h1]
        have hs := (hg.step (i - 1) (by omega)).1
        have e := hg.stop
        have := vadj_rv n (vadj_symm hs)
        rw [show i - 1 + 1 = i by omega] at this
        have hr : rv n (γ i) = γ i := Prod.ext rfl (by simp only [rv]; omega)
        rw [hr] at this
        rw [show 2 * i - (i + 1) = i - 1 by omega]
        exact this
      · rw [if_neg (by omega), if_neg h1]
        have hs := (hg.step (2 * k - (i + 1)) (by omega)).1
        rw [show 2 * k - (i + 1) + 1 = 2 * k - i by omega] at hs
        exact vadj_rv n (vadj_symm hs)
  · simp [Wwalk, hg.start]
  · unfold Wwalk
    rw [if_neg (by omega)]
    simp [rv, hg.start]

/-- The vertex `v` lies on `W`. -/
def OnW (n : ℤ) (k : ℕ) (γ : ℕ → Vtx) (v : Vtx) : Prop := ∃ i ≤ 2 * k, Wwalk n k γ i = v

theorem OnW_rv {n : ℤ} {k : ℕ} {γ : ℕ → Vtx} {v : Vtx} (hn : (γ k).2 = n) (h : OnW n k γ v) : OnW n k γ (rv n v) := by
  obtain ⟨i, hi, rfl⟩ := h
  unfold OnW Wwalk
  by_cases h1 : i < k
  · refine ⟨2 * k - i, by omega, ?_⟩
    rw [if_neg (by omega), if_pos (by omega)]
    congr 2
    omega
  · by_cases h2 : i = k
    · subst h2
      refine ⟨i, by omega, ?_⟩
      rw [if_pos le_rfl]
      exact Prod.ext rfl (by simp only [rv]; omega)
    · refine ⟨2 * k - i, by omega, ?_⟩
      simp only [if_pos (show 2 * k - i ≤ k by omega), if_neg (show ¬ i ≤ k by omega), rv_rv]

/-- The set `L` (`chapter-solutions.tex` line 5234): the vertices of `R = [0, m] × [0, 2n]` such that every path in `R` from the vertex to the right side
of `R` meets `W`. -/
def InL (n m : ℤ) (k : ℕ) (γ : ℕ → Vtx) (v : Vtx) : Prop :=
  InRect 0 m 0 (2 * n) v ∧ ¬ ∃ (l : ℕ) (π : ℕ → Vtx), π 0 = v ∧ (π l).1 = m ∧ (∀ i ≤ l, InRect 0 m 0 (2 * n) (π i)) ∧
    (∀ i < l, VAdj (π i) (π (i + 1))) ∧ (∀ i ≤ l, OffW (2 * k) (Wwalk n k γ) (π i))

theorem OnW_inL {n m : ℤ} (hn : 1 ≤ n) (hnm : n + 1 ≤ m) {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ) {v : Vtx}
    (h : OnW n k γ v) : InL n m k γ v := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨?_, ?_⟩
  · have := (Wwalk_barrier hn hg).mem i hi
    simp only [InRect]
    omega
  · rintro ⟨l, π, h0, -, -, -, hoff⟩
    exact hoff 0 (Nat.zero_le _) i hi (h0 ▸ rfl)

theorem InL_rv {n m : ℤ} {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ) {v : Vtx} (h : InL n m k γ v) :
    InL n m k γ (rv n v) := by
  obtain ⟨hv, hno⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [InRect, rv] at hv ⊢
    omega
  · rintro ⟨l, π, h0, hl, hR, hadj, hoff⟩
    apply hno
    refine ⟨l, fun i => rv n (π i), by simp [h0, rv_rv], by simpa [rv] using hl, fun i hi => ?_, fun i hi => vadj_rv n (hadj i hi),
      fun i hi j hj hj' => ?_⟩
    · have := hR i hi
      simp only [InRect, rv] at this ⊢
      omega
    · apply hoff i hi j hj
      have : OnW n k γ (rv n (π i)) := ⟨j, hj, hj'⟩
      have := OnW_rv hg.stop this
      rw [rv_rv] at this
      obtain ⟨j', hj'', e⟩ := this
      exact absurd e (hoff i hi j' hj'')

/-! ### The events `Y_γ` -/

/-- `R = [0, m] × [0, 2n]` has an open path from its right side to a vertex satisfying `T` (for instance a vertex of `γ`), with no other vertex in `L`
(`chapter-solutions.tex` line 5244: the event `Y_γ`). -/
def Yev (n m : ℤ) (Lp T : Vtx → Prop) (ω : Config) : Prop :=
  ∃ (l : ℕ) (π : ℕ → Vtx), (π 0).1 = m ∧ (∀ i ≤ l, InRect 0 m 0 (2 * n) (π i)) ∧
    (∀ i < l, VAdj (π i) (π (i + 1)) ∧ ω (edgeOf (π i) (π (i + 1))) = true) ∧ T (π l) ∧ (∀ i < l, ¬ Lp (π i))

open Classical in
/-- The edges of `R` that are not in `F`. -/
noncomputable def Sset (n m : ℤ) (P : Vtx → Prop) : Finset Edge :=
  (((Finset.Icc 0 m) ×ˢ (Finset.Icc 0 (2 * n))) ×ˢ (Finset.univ : Finset Bool)).filter
    (fun e => EdgeInRect 0 m 0 (2 * n) e ∧ ¬ InF n P e)

theorem mem_Sset {n m : ℤ} {P : Vtx → Prop} {e : Edge} : e ∈ Sset n m P ↔ EdgeInRect 0 m 0 (2 * n) e ∧ ¬ InF n P e := by
  classical
  unfold Sset
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : InRect 0 m 0 (2 * n) e.ends.1 := h.1.1
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  simp only [InRect, Edge.ends] at h1
  omega

/-- `Y_γ` is determined by the edges of `R` outside `F` (`chapter-solutions.tex` line 5244: "every edge of such a path has an endpoint outside `L`,
so it is not in `F`"), provided both endpoints of every edge of `F` lie in `L`. -/
theorem detBy_Yev {n m : ℤ} {P : Vtx → Prop} {Lp : Vtx → Prop} (hF : ∀ e, InF n P e → Lp e.ends.1 ∧ Lp e.ends.2) (T : Vtx → Prop) :
    DetBy (Sset n m P) (Yev n m Lp T) := by
  have key : ∀ ω ω' : Config, (∀ e ∈ Sset n m P, ω e = ω' e) → Yev n m Lp T ω → Yev n m Lp T ω' := by
    rintro ω ω' hag ⟨l, π, h0, hR, hs, hT, hL⟩
    refine ⟨l, π, h0, hR, fun i hi => ⟨(hs i hi).1, ?_⟩, hT, hL⟩
    have hmem : edgeOf (π i) (π (i + 1)) ∈ Sset n m P := by
      rw [mem_Sset]
      have hadj := (hs i hi).1
      refine ⟨?_, fun hf => ?_⟩
      · rcases edgeOf_ends hadj with h | h
        · rw [EdgeInRect, h]; exact ⟨hR i hi.le, hR (i + 1) hi⟩
        · rw [EdgeInRect, h]; exact ⟨hR (i + 1) hi, hR i hi.le⟩
      · have := hF _ hf
        rcases edgeOf_ends hadj with h | h
        · rw [h] at this; exact hL i hi this.1
        · rw [h] at this; exact hL i hi this.2
    rw [← hag _ hmem]
    exact (hs i hi).2
  intro ω ω' hag
  exact ⟨key ω ω' hag, key ω' ω (fun e he => (hag e he).symm)⟩

/-! ### Both endpoints of every edge of `F` lie in `L` -/

theorem kap_true (x y : ℤ) : Edge.kap ((x, y), true) = ((x, y), false) := by simp [Edge.kap]

theorem kap_false (x y : ℤ) : Edge.kap ((x, y), false) = ((x - 1, y + 1), true) := by simp [Edge.kap]

theorem corner_of_kap (c : Edge) {u w : Vtx} (hu : u = c.ends.1 ∨ u = c.ends.2) (hw : w = (Edge.kap c).ends.1 ∨ w = (Edge.kap c).ends.2) :
    Corner (u.1 - 1, u.2) w := by
  obtain ⟨⟨x, y⟩, b⟩ := c
  cases b
  · rw [kap_false] at hw
    simp only [Edge.ends, Bool.false_eq_true, if_false, if_true] at hu hw
    unfold Corner
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp
  · rw [kap_true] at hw
    simp only [Edge.ends, Bool.false_eq_true, if_false, if_true] at hu hw
    unfold Corner
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> simp

theorem kap_dn {a b : Vtx} (h : VAdj a b) : Edge.kap (dualCrossed (dn a) (dn b)) = edgeOf a b := by
  have h' : VAdj (dn a) (dn b) := by
    simp only [VAdj, dn] at h ⊢
    omega
  rw [kap_dualCrossed h']
  simp [dn]

theorem dualCrossed_row_le {n : ℤ} {a b : Vtx} (ha : a.2 ≤ n - 1) (hb : b.2 ≤ n - 1) : (dualCrossed a b).1.2 ≤ n - 1 := by
  unfold dualCrossed
  split_ifs <;> simp <;> omega

theorem edgeOf_row_ge {n : ℤ} {a b : Vtx} (ha : n ≤ a.2) (hb : n ≤ b.2) : n ≤ (edgeOf a b).1.2 := by
  unfold edgeOf
  split_ifs <;> simp <;> omega

theorem Wwalk_row_ge {n : ℤ} {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ) {j : ℕ} (hk : k ≤ j) (hj : j ≤ 2 * k) :
    n ≤ (Wwalk n k γ j).2 := by
  unfold Wwalk
  by_cases h : j ≤ k
  · rw [if_pos h, show j = k by omega]
    exact hg.stop.ge
  · rw [if_neg h]
    have := hg.mem (2 * k - j) (by omega)
    simp only [InRect, rv] at this ⊢
    omega

theorem no_wedge {n : ℤ} {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ) {a b : Vtx} (hadj : VAdj a b)
    (ha : InRect 0 (n + 1) 0 (n - 1) a) (hb : InRect 0 (n + 1) 0 (n - 1) b) (hPa : P a) (hPb : P b) :
    ∀ j < 2 * k, edgeOf (Wwalk n k γ j) (Wwalk n k γ (j + 1)) ≠ dualCrossed (a.1 - 1, a.2) (b.1 - 1, b.2) := by
  intro j hj he
  rw [← kap_edgeOf hadj] at he
  by_cases hjk : j < k
  · have hs := hg.step j hjk
    have h1 : Wwalk n k γ j = γ j := by simp [Wwalk, hjk.le]
    have h2 : Wwalk n k γ (j + 1) = γ (j + 1) := by simp [Wwalk, hjk]
    rw [h1, h2, ← kap_dn hs.1] at he
    have := Edge.kap.injective he
    have hne := hs.2.2
    rw [this] at hne
    apply hne
    rcases edgeOf_ends hadj with h | h <;> rw [h]
    · exact iff_of_true hPa hPb
    · exact iff_of_true hPb hPa
  · have r1 := Wwalk_row_ge hg (show k ≤ j by omega) hj.le
    have r2 := Wwalk_row_ge hg (show k ≤ j + 1 by omega) (by omega)
    have := edgeOf_row_ge r1 r2
    rw [he, kap_edgeOf hadj] at this
    have := dualCrossed_row_le (n := n) (a := (a.1 - 1, a.2)) (b := (b.1 - 1, b.2)) (by simp only [InRect] at ha; simp only; omega)
      (by simp only [InRect] at hb; simp only; omega)
    omega

/-- Both endpoints of every edge of `F` lie in `L` (`chapter-solutions.tex` lines 5240-5241): otherwise the open dual path of `K` from the left side to `q ∈ M_0`,
the segment from `q` to the corner `w`, and a path from `w` to the right side missing `W` would form a mixed path missing `W` and joining the left
and right sides, contradicting the discrete (P). -/
theorem InF_endpoints_inL {n m : ℤ} (hn : 1 ≤ n) (hnm : n + 1 ≤ m) {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ)
    {ω₀ : Config} (hP : ∀ v, P v ↔ MSet (Config.kT ω₀) (n + 1) (n - 1) v) {e : Edge} (he : InF n P e) :
    InL n m k γ e.ends.1 ∧ InL n m k γ e.ends.2 := by
  obtain ⟨heQ, hcK, hPe⟩ := he
  have hkc : Edge.kap (Edge.kap.symm e) = e := Equiv.apply_symm_apply _ _
  obtain ⟨u, hu, hPu⟩ : ∃ u, (u = (Edge.kap.symm e).ends.1 ∨ u = (Edge.kap.symm e).ends.2) ∧ P u := by
    rcases hPe with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  have key : ∀ w, (w = e.ends.1 ∨ w = e.ends.2) → InL n m k γ w := by
    intro w hw
    have hwQ : InRect 0 n 0 n w := by
      rcases hw with rfl | rfl
      · exact heQ.1
      · exact heQ.2
    refine ⟨by simp only [InRect] at hwQ ⊢; omega, ?_⟩
    rintro ⟨l, π, h0, hl, hR, hadj, hoff⟩
    obtain ⟨u0, hu0, h00, hr⟩ := (hP u).1 hPu
    obtain ⟨kδ, δ, hδ0, hδk, hδs⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen hr
    have hδM : ∀ i ≤ kδ, MSet (Config.kT ω₀) (n + 1) (n - 1) (δ i) := by
      intro i
      induction i with
      | zero => intro _; rw [hδ0]; exact ⟨u0, hu0, h00, Relation.ReflTransGen.refl⟩
      | succ i ih =>
        intro hi
        obtain ⟨u', hu', h', hr'⟩ := ih (by omega)
        exact ⟨u', hu', h', hr'.tail (hδs i (by omega))⟩
    have hδR : ∀ i ≤ kδ, InRect 0 (n + 1) 0 (n - 1) (δ i) := fun i hi => MSet_inRect (hδM i hi)
    let z : ℕ → Node := fun i => if i ≤ kδ then (true, ((δ i).1 - 1, (δ i).2)) else (false, π (i - kδ - 1))
    have hzd : ∀ i ≤ kδ, z i = (true, ((δ i).1 - 1, (δ i).2)) := fun i hi => by simp [z, hi]
    have hzp : ∀ j, z (kδ + 1 + j) = (false, π j) := fun j => by
      have : ¬ (kδ + 1 + j ≤ kδ) := by omega
      simp only [z, if_neg this]
      congr 3
      omega
    have hW := Wwalk_barrier hn hg
    refine no_mixed_path hW (by omega) (l := kδ + 1 + l) z (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
    · rcases lt_trichotomy i kδ with h | h | h
      · rw [hzd i h.le, hzd (i + 1) (by omega)]
        have hs := hδs i h
        refine ⟨?_, ?_⟩
        · have := hs.2.2.1
          simp only [VAdj] at this ⊢
          omega
        · exact no_wedge hg hs.2.2.1 (hδR i h.le) (hδR (i + 1) (by omega)) ((hP _).2 (hδM i h.le)) ((hP _).2 (hδM (i + 1) (by omega)))
      · subst h
        rw [hzd i le_rfl, show i + 1 = i + 1 + 0 by rfl, hzp 0]
        refine ⟨?_, hoff 0 (Nat.zero_le _)⟩
        rw [hδk, h0]
        exact corner_of_kap (Edge.kap.symm e) hu (by rw [hkc]; exact hw)
      · obtain ⟨j, rfl⟩ : ∃ j, i = kδ + 1 + j := ⟨i - kδ - 1, by omega⟩
        rw [hzp j, show kδ + 1 + j + 1 = kδ + 1 + (j + 1) by omega, hzp (j + 1)]
        exact ⟨hadj j (by omega), hoff j (by omega), hoff (j + 1) (by omega)⟩
    · by_cases h : i ≤ kδ
      · rw [hzd i h]
        have := hδR i h
        simp only [InRect] at this
        show 0 ≤ (δ i).2 ∧ (δ i).2 ≤ 2 * n - 1
        omega
      · obtain ⟨j, rfl⟩ : ∃ j, i = kδ + 1 + j := ⟨i - kδ - 1, by omega⟩
        rw [hzp j]
        have := hR j (by omega)
        simp only [InRect] at this
        show 0 ≤ (π j).2 ∧ (π j).2 ≤ 2 * n
        omega
    · rw [hzd 0 (Nat.zero_le _)]
      show (δ 0).1 - 1 + 1 ≤ 0
      rw [hδ0]
      omega
    · rw [hzp l]
      show n + 1 ≤ (π l).1
      omega
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-! ### A horizontal crossing of `R` gives `Y_γ` or `Y_{rγ}` -/

theorem hcrossing_walk {ω : Config} {a b c d : ℤ} (h : HCrossing ω a b c d) :
    ∃ (k : ℕ) (ρ : ℕ → Vtx), (∀ i ≤ k, InRect a b c d (ρ i)) ∧ (∀ i < k, VAdj (ρ i) (ρ (i + 1)) ∧ ω (edgeOf (ρ i) (ρ (i + 1))) = true) ∧
      (ρ 0).1 = a ∧ (ρ k).1 = b := by
  obtain ⟨k, γ, hγ, hR, h0, hl, -, -⟩ := h
  refine ⟨k, toNat γ, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · rw [toNat_of_le γ hi]; exact hR _
  · have := hγ ⟨i, hi⟩
    rw [toNat_of_le γ hi.le, toNat_of_le γ hi]
    exact this
  · rw [toNat_of_le γ (Nat.zero_le _)]; simpa using h0
  · rw [toNat_of_le γ le_rfl]; exact hl

theorem OnW_cases {n : ℤ} {k : ℕ} {γ : ℕ → Vtx} {v : Vtx} (h : OnW n k γ v) : (∃ i ≤ k, γ i = v) ∨ (∃ i ≤ k, rv n (γ i) = v) := by
  obtain ⟨i, hi, rfl⟩ := h
  unfold Wwalk
  by_cases h1 : i ≤ k
  · rw [if_pos h1]; exact Or.inl ⟨i, h1, rfl⟩
  · rw [if_neg h1]; exact Or.inr ⟨2 * k - i, by omega, rfl⟩

/-- If `R = [0, m] × [0, 2n]` has a horizontal crossing then `Y_γ` or `Y_{rγ}` occurs (`chapter-solutions.tex` line 5245: "let `z` be the first vertex of `ξ`
in `L`").

DIFFERENCE OF FORM (E-064): (P) at line 5247 (a horizontal crossing meets `W`), through `no_mixed_path`. -/
theorem hcrossing_subset_Y {n m : ℤ} (hn : 1 ≤ n) (hnm : n + 1 ≤ m) {P : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (hg : GoodFor n P k γ)
    {ω : Config} (h : HCrossing ω 0 m 0 (2 * n)) :
    Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, γ i = v) ω ∨ Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, rv n (γ i) = v) ω := by
  classical
  obtain ⟨kx, ρ, hR, hs, h0, hl⟩ := hcrossing_walk h
  have hW := Wwalk_barrier hn hg
  -- the crossing meets `W`
  have hmeet : ∃ j ≤ kx, OnW n k γ (ρ j) := by
    by_contra hno0
    have hno : ∀ j ≤ kx, ¬ OnW n k γ (ρ j) := fun j hj h => hno0 ⟨j, hj, h⟩
    refine no_mixed_path hW (by omega) (l := kx) (fun i => (false, ρ i)) (fun i hi => ⟨(hs i hi).1, ?_, ?_⟩) (fun i hi => ?_) ?_ ?_
    · intro j hj hj'; exact hno i hi.le ⟨j, hj, hj'⟩
    · intro j hj hj'; exact hno (i + 1) hi ⟨j, hj, hj'⟩
    · have := hR i hi
      simp only [InRect] at this
      show 0 ≤ (ρ i).2 ∧ (ρ i).2 ≤ 2 * n
      omega
    · show (ρ 0).1 ≤ 0
      omega
    · show n + 1 ≤ (ρ kx).1
      omega
  let ξ : ℕ → Vtx := fun j => ρ (kx - j)
  have hex : ∃ j, j ≤ kx ∧ InL n m k γ (ξ j) := by
    obtain ⟨j, hj, hjW⟩ := hmeet
    exact ⟨kx - j, by omega, by simp only [ξ, show kx - (kx - j) = j by omega]; exact OnW_inL hn hnm hg hjW⟩
  let j₀ := Nat.find hex
  have hj₀ : j₀ ≤ kx ∧ InL n m k γ (ξ j₀) := Nat.find_spec hex
  have hmin : ∀ j < j₀, ¬ (j ≤ kx ∧ InL n m k γ (ξ j)) := fun j hj => Nat.find_min hex hj
  have hOn : OnW n k γ (ξ j₀) := by
    by_contra hno
    apply hj₀.2.2
    refine ⟨j₀, fun t => ξ (j₀ - t), by show ξ (j₀ - 0) = ξ j₀; rw [Nat.sub_zero], by simpa [ξ] using hl, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · exact hR _ (by omega)
    · have e : kx - (j₀ - (i + 1)) = kx - (j₀ - i) + 1 := by omega
      have := (hs (kx - (j₀ - i)) (by omega)).1
      show VAdj (ρ (kx - (j₀ - i))) (ρ (kx - (j₀ - (i + 1))))
      rw [e]
      exact this
    · intro j hj hj'
      have hon : OnW n k γ (ξ (j₀ - i)) := ⟨j, hj, hj'⟩
      have hi0 : i = 0 := by
        by_contra hne
        exact hmin (j₀ - i) (by omega) ⟨by have := hj₀.1; omega, OnW_inL hn hnm hg hon⟩
      subst hi0
      exact hno (by simpa using hon)
  have hY : ∀ T : Vtx → Prop, T (ξ j₀) → Yev n m (InL n m k γ) T ω := fun T hT => by
    refine ⟨j₀, ξ, by simpa [ξ] using hl, fun i hi => hR _ (by omega), fun i hi => ?_, hT, fun i hi => fun hL => hmin i hi ⟨by omega, hL⟩⟩
    have e : kx - i = (kx - (i + 1)) + 1 := by omega
    have := (hs (kx - (i + 1)) (by omega)).1
    have h2 := (hs (kx - (i + 1)) (by omega)).2
    refine ⟨?_, ?_⟩
    · show VAdj (ρ (kx - i)) (ρ (kx - (i + 1)))
      rw [e]
      exact vadj_symm this
    · show ω (edgeOf (ρ (kx - i)) (ρ (kx - (i + 1)))) = true
      rw [e, ← edgeOf_comm this]
      exact h2
  rcases OnW_cases hOn with ⟨i, hi, e⟩ | ⟨i, hi, e⟩
  · exact Or.inl (hY _ ⟨i, hi, e⟩)
  · exact Or.inr (hY _ ⟨i, hi, e⟩)

/-! ### `P(Y_γ) = P(Y_{rγ})` -/

theorem Yev_of_reindex {n m : ℤ} {Lp : Vtx → Prop} (hL : ∀ v, Lp (rv n v) ↔ Lp v) {T1 T2 : Vtx → Prop} (hT : ∀ v, T1 (rv n v) ↔ T2 v)
    {ω : Config} (h : Yev n m Lp T1 (Config.reindex (Edge.reflY n) ω)) : Yev n m Lp T2 ω := by
  obtain ⟨l, π, h0, hR, hs, hTl, hLl⟩ := h
  refine ⟨l, fun i => rv n (π i), by simpa [rv] using h0, fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_⟩
  · have := hR i hi
    simp only [InRect, rv] at this ⊢
    omega
  · obtain ⟨hadj, hopen⟩ := hs i hi
    refine ⟨vadj_rv n hadj, ?_⟩
    have e : edgeOf (rv n (π i)) (rv n (π (i + 1))) = Edge.reflY n (edgeOf (π i) (π (i + 1))) := edgeOf_reflY n hadj
    rw [e]
    exact hopen
  · rw [← hT, rv_rv]; exact hTl
  · rw [hL]; exact hLl i hi

/-- `r` preserves `R`, `L` and the law of the edge states, so `P(Y_γ) = P(Y_{rγ})` (`chapter-solutions.tex` line 5245). -/
theorem percLaw_Yev_refl {n m : ℤ} {Lp : Vtx → Prop} (hL : ∀ v, Lp (rv n v) ↔ Lp v) {T1 T2 : Vtx → Prop} (hT : ∀ v, T1 (rv n v) ↔ T2 v) :
    percLaw (1 / 2) {ω | Yev n m Lp T1 ω} = percLaw (1 / 2) {ω | Yev n m Lp T2 ω} := by
  have hT' : ∀ v, T2 (rv n v) ↔ T1 v := fun v => by rw [← hT, rv_rv]
  have hset : {ω | Yev n m Lp T2 ω} = Config.reindex (Edge.reflY n) ⁻¹' {ω | Yev n m Lp T1 ω} := by
    ext ω
    refine ⟨fun h => ?_, fun h => Yev_of_reindex hL hT h⟩
    have h2 : Config.reindex (Edge.reflY n) (Config.reindex (Edge.reflY n) ω) = ω := by
      funext e
      simp only [Config.reindex]
      congr 1
      obtain ⟨⟨x, y⟩, b⟩ := e
      cases b <;> simp [Edge.reflY]; omega
    exact Yev_of_reindex hL hT' (by rw [Set.mem_setOf_eq] at h; show Yev n m Lp T2 (Config.reindex (Edge.reflY n) (Config.reindex (Edge.reflY n) ω)); rw [h2]; exact h)
  rw [hset, measure_preimage_reindex]

/-! ### Assembly: the estimate of Step 3 -/

theorem GoodFor.congr {n : ℤ} {P Q : Vtx → Prop} {k : ℕ} {γ : ℕ → Vtx} (h : ∀ v, P v ↔ Q v) (hg : GoodFor n P k γ) : GoodFor n Q k γ :=
  ⟨hg.mem, hg.start, hg.stop, hg.first, hg.last, fun i hi =>
    ⟨(hg.step i hi).1, (hg.step i hi).2.1, fun hh => (hg.step i hi).2.2 (by rw [h, h]; exact hh)⟩⟩

/-- The event `X`: `R = [0, m] × [0, 2n]` has an open path from its right side to a vertical crossing of `Q = [0, n]²` (`chapter-solutions.tex` line 5229). -/
def XEv (n m : ℤ) (ω : Config) : Prop :=
  ∃ (k : ℕ) (γ : ℕ → Vtx), (∀ i ≤ k, InRect 0 n 0 n (γ i)) ∧ (γ 0).2 = 0 ∧ (γ k).2 = n ∧
    (∀ i < k, VAdj (γ i) (γ (i + 1)) ∧ ω (edgeOf (γ i) (γ (i + 1))) = true) ∧
    ∃ (l : ℕ) (π : ℕ → Vtx), (π 0).1 = m ∧ (∀ i ≤ l, InRect 0 m 0 (2 * n) (π i)) ∧
      (∀ i < l, VAdj (π i) (π (i + 1)) ∧ ω (edgeOf (π i) (π (i + 1))) = true) ∧ ∃ j ≤ k, π l = γ j

/-- `M_0` is a value of `M_K` on `V`. -/
def ValidM (n : ℤ) (M₀ : Finset Vtx) : Prop :=
  ∃ ω₀ : Config, VCrossing ω₀ 0 n 0 n ∧ ∀ v, v ∈ M₀ ↔ MSet (Config.kT ω₀) (n + 1) (n - 1) v

theorem ValidM.good {n : ℤ} (hn : 1 ≤ n) {M₀ : Finset Vtx} (h : ValidM n M₀) :
    ∃ kγ : ℕ × (ℕ → Vtx), GoodFor n (· ∈ M₀) kγ.1 kγ.2 := by
  obtain ⟨ω₀, hV, hM⟩ := h
  obtain ⟨k, γ, hg⟩ := exists_good hn hV
  exact ⟨(k, γ), hg.congr fun v => (hM v).symm⟩

theorem ValidM.right {n : ℤ} {M₀ : Finset Vtx} (h : ValidM n M₀) (y : ℤ) : (n + 1, y) ∉ M₀ := by
  obtain ⟨ω₀, hV, hM⟩ := h
  have hno : ¬ HCrossing (Config.kT ω₀) 0 (n + 1) 0 (n - 1) := fun h =>
    not_hcrossing_and_dualVCrossing (n + 1) (n - 1) _ h (dualVCrossing_kT hV)
  rw [hM]
  exact MSet_right hno y

/-- **Step 3** (`chapter-solutions.tex` lines 5230-5250): for `n ≥ 1` and `m ≥ 2n`, `P(X) ≥ (1/2) Π(m, 2n) P(V)`, where `V` is the event that `Q = [0, n]²`
has a vertical crossing and `X` that `R = [0, m] × [0, 2n]` has an open path from its right side to a vertical crossing of `Q`. -/
theorem step3 {n m : ℤ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) :
    2⁻¹ * crossProb (1 / 2) m (2 * n) * percLaw (1 / 2) {ω | VCrossing ω 0 n 0 n} ≤ percLaw (1 / 2) {ω | XEv n m ω} := by
  classical
  have hnm : n + 1 ≤ m := by omega
  haveI := percLaw_isProb (p := 1 / 2) (by norm_num) (by norm_num)
  -- the rule choosing `γ` from `M_0`
  let G : Finset Vtx → ℕ × (ℕ → Vtx) := fun M₀ =>
    if h : ValidM n M₀ then Classical.choose (h.good hn) else (0, fun _ => (0, 0))
  have hG : ∀ M₀, ValidM n M₀ → GoodFor n (· ∈ M₀) (G M₀).1 (G M₀).2 := fun M₀ h => by
    simp only [G, dif_pos h]
    exact Classical.choose_spec (h.good hn)
  let A : Finset Vtx → Set Config := fun M₀ => {ω | ValidM n M₀ ∧ ∀ v, v ∈ M₀ ↔ MSet (Config.kT ω) (n + 1) (n - 1) v}
  let Y : Finset Vtx → Set Config := fun M₀ =>
    {ω | ValidM n M₀ ∧ Yev n m (InL n m (G M₀).1 (G M₀).2) (fun v => ∃ i ≤ (G M₀).1, (G M₀).2 i = v) ω}
  have hFL : ∀ M₀, ValidM n M₀ → ∀ e, InF n (· ∈ M₀) e →
      InL n m (G M₀).1 (G M₀).2 e.ends.1 ∧ InL n m (G M₀).1 (G M₀).2 e.ends.2 := by
    intro M₀ h e he
    have hv := h
    obtain ⟨ω₀, -, hM⟩ := h
    exact InF_endpoints_inL hn hnm (hG M₀ hv) hM he
  have hYeq : ∀ M₀, ValidM n M₀ → Y M₀ = {ω | Yev n m (InL n m (G M₀).1 (G M₀).2) (fun v => ∃ i ≤ (G M₀).1, (G M₀).2 i = v) ω} := fun M₀ h => by
    ext ω; simp [Y, h]
  have hYempty : ∀ M₀, ¬ ValidM n M₀ → Y M₀ = ∅ := fun M₀ h => by ext ω; simp [Y, h]
  have hAeq : ∀ M₀, ValidM n M₀ → A M₀ = {ω | ∀ v, v ∈ M₀ ↔ MSet (Config.kT ω) (n + 1) (n - 1) v} := fun M₀ h => by
    ext ω; simp [A, h]
  have hAempty : ∀ M₀, ¬ ValidM n M₀ → A M₀ = ∅ := fun M₀ h => by ext ω; simp [A, h]
  have hAdet : ∀ M₀, ValidM n M₀ → DetBy (Fset n (· ∈ M₀)) (A M₀) := fun M₀ h => by
    rw [hAeq M₀ h]; exact detBy_Mevent n _
  have hYdet : ∀ M₀, ValidM n M₀ → DetBy (Sset n m (· ∈ M₀)) (Y M₀) := fun M₀ h => by
    rw [hYeq M₀ h]; exact detBy_Yev (m := m) (hFL M₀ h) (fun v => ∃ i ≤ (G M₀).1, (G M₀).2 i = v)
  have hAm : ∀ M₀, MeasurableSet (A M₀) := fun M₀ => by
    by_cases h : ValidM n M₀
    · exact (hAdet M₀ h).measurableSet
    · rw [hAempty M₀ h]; exact MeasurableSet.empty
  have hYm : ∀ M₀, MeasurableSet (Y M₀) := fun M₀ => by
    by_cases h : ValidM n M₀
    · exact (hYdet M₀ h).measurableSet
    · rw [hYempty M₀ h]; exact MeasurableSet.empty
  have hind : ∀ M₀, percLaw (1 / 2) (A M₀ ∩ Y M₀) = percLaw (1 / 2) (A M₀) * percLaw (1 / 2) (Y M₀) := fun M₀ => by
    by_cases h : ValidM n M₀
    · refine percLaw_inter_of_detBy (by norm_num) (by norm_num) ?_ (hAdet M₀ h) (hYdet M₀ h)
      rw [Finset.disjoint_left]
      intro e he he'
      rw [mem_Fset] at he
      rw [mem_Sset] at he'
      exact he'.2 he
    · simp [hAempty M₀ h]
  have hdisj : Pairwise (Function.onFun Disjoint A) := by
    intro M₀ M₁ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, h0⟩ ⟨-, h1⟩
    exact hne (Finset.ext fun v => (h0 v).trans (h1 v).symm)
  have hV : {ω | VCrossing ω 0 n 0 n} ⊆ ⋃ M₀, A M₀ := by
    intro ω hω
    have hfin : {v | MSet (Config.kT ω) (n + 1) (n - 1) v}.Finite :=
      (Finset.finite_toSet ((Finset.Icc 0 (n + 1)) ×ˢ (Finset.Icc 0 (n - 1)))).subset fun v hv => by
        have := MSet_inRect hv
        simp only [InRect] at this
        simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
        omega
    refine Set.mem_iUnion.2 ⟨hfin.toFinset, ⟨⟨ω, hω, fun v => by simp⟩, fun v => by simp⟩⟩
  have hY : ∀ M₀, percLaw (1 / 2) (A M₀) ≠ 0 → 2⁻¹ * crossProb (1 / 2) m (2 * n) ≤ percLaw (1 / 2) (Y M₀) := by
    intro M₀ hne
    by_cases h : ValidM n M₀
    · have hg := hG M₀ h
      rw [hYeq M₀ h]
      set k := (G M₀).1
      set γ := (G M₀).2
      have hcover : {ω | HCrossing ω 0 m 0 (2 * n)} ⊆ {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, γ i = v) ω} ∪
          {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, rv n (γ i) = v) ω} := fun ω hω => hcrossing_subset_Y hn hnm hg hω
      have hsym : percLaw (1 / 2) {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, γ i = v) ω} =
          percLaw (1 / 2) {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, rv n (γ i) = v) ω} := by
        refine percLaw_Yev_refl (fun v => ⟨fun h => by simpa [rv_rv] using InL_rv hg h, fun h => InL_rv hg h⟩) (fun v => ?_)
        constructor
        · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [e, rv_rv]⟩
        · rintro ⟨i, hi, e⟩; exact ⟨i, hi, by rw [← e, rv_rv]⟩
      have h2 : crossProb (1 / 2) m (2 * n) ≤ 2 * percLaw (1 / 2) {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, γ i = v) ω} := by
        calc crossProb (1 / 2) m (2 * n) ≤ _ := measure_mono hcover
          _ ≤ _ := measure_union_le _ _
          _ = _ := by rw [← hsym, two_mul]
      calc 2⁻¹ * crossProb (1 / 2) m (2 * n) ≤ 2⁻¹ * (2 * percLaw (1 / 2) {ω | Yev n m (InL n m k γ) (fun v => ∃ i ≤ k, γ i = v) ω}) := by gcongr
        _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    · exact absurd (by rw [hAempty M₀ h]; simp) hne
  have hX : ∀ M₀, A M₀ ∩ Y M₀ ⊆ {ω | XEv n m ω} := by
    rintro M₀ ω ⟨⟨h, hM⟩, -, hy⟩
    have hg := hG M₀ h
    obtain ⟨l, π, h0, hR, hs, ⟨j, hj, hTj⟩, -⟩ := hy
    have hopen := GoodFor.open_of (ω' := ω) (P := (· ∈ M₀)) (fun v => hM v) (fun y => h.right y) hg
    exact ⟨(G M₀).1, (G M₀).2, hg.mem, hg.start, hg.stop, fun i hi => ⟨(hg.step i hi).1, hopen i hi⟩, l, π, h0, hR, hs, j, hj, hTj.symm⟩
  exact mul_le_of_partition (μ := percLaw (1 / 2)) hAm hYm hdisj hV hind hY hX

end LaplacianGrowth.Percolation
