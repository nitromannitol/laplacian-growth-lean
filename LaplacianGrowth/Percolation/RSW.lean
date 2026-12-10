import LaplacianGrowth.Percolation.Reflection

/-!
# Steps 4 and 5 of the solution of `x.percolation-annulus-cycle`: the gluing estimate and crossings of rectangles of bounded aspect ratio

`chapter-solutions.tex` at 65beea4, lines 5249-5258 (part (c), Steps 4 and 5): `Π(2m - n, 2n) ≥ Π(m, 2n)² / 32` for `n ≥ 1`, `m ≥ 2n`
(Harris inequality applied to the events `X`, `X₁` of Step 3 and a horizontal crossing of `[0, n]²`), and the existence of `c > 0` such that every
rectangle of shorter side at least `2` and longer side at most ten times the shorter one has a crossing joining its two shorter sides with
probability at least `c`.
-/

open MeasureTheory

namespace LaplacianGrowth.Percolation

/-! ### The Harris inequality for events determined by finitely many edges -/

/-- An increasing event of configurations. -/
def MonoSet (A : Set Config) : Prop := ∀ ω ω' : Config, ω ≤ ω' → ω ∈ A → ω' ∈ A

theorem open_mono {ω ω' : Config} (h : ω ≤ ω') {e : Edge} (he : ω e = true) : ω' e = true := by
  have := h e
  rw [he] at this
  exact Bool.le_iff_imp.1 this rfl

theorem isUpperSet_image {S : Finset Edge} {A : Set Config} (hm : MonoSet A) : IsUpperSet (S.restrict '' A) := by
  classical
  rintro f g hfg ⟨ω, hω, rfl⟩
  let ω' : Config := fun e => if h : e ∈ S then g ⟨e, h⟩ else ω e
  have hle : ω ≤ ω' := fun e => by
    by_cases h : e ∈ S
    · simp only [ω', dif_pos h]; exact hfg ⟨e, h⟩
    · simp only [ω', dif_neg h]; exact le_rfl
  refine ⟨ω', hm ω ω' hle hω, ?_⟩
  funext ⟨e, he⟩
  simp [ω', Finset.restrict, he]

/-- The Harris inequality for increasing events determined by the same finite set of edges (`chapter-solutions.tex` line 5203, used at line 5257). -/
theorem percLaw_harris {S : Finset Edge} {A B : Set Config} (hA : DetBy S A) (hB : DetBy S B) (hAm : MonoSet A) (hBm : MonoSet B) :
    percLaw (1 / 2) A * percLaw (1 / 2) B ≤ percLaw (1 / 2) (A ∩ B) := by
  classical
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have eA := hA.eq_preimage
  have eB := hB.eq_preimage
  have eAB : A ∩ B = S.restrict ⁻¹' (S.restrict '' A ∩ S.restrict '' B) := by
    rw [Set.preimage_inter, ← eA, ← eB]
  have mA := (Set.toFinite (S.restrict '' A)).measurableSet
  have mB := (Set.toFinite (S.restrict '' B)).measurableSet
  have e1 : percLaw (1 / 2) A = prodLaw (bernoulliLaw (1 / 2)) S (S.restrict '' A) := by
    have h := percLaw_restrict_event h0 h1 S mA
    rwa [show {ω : Config | S.restrict ω ∈ S.restrict '' A} = A from eA.symm] at h
  have e2 : percLaw (1 / 2) B = prodLaw (bernoulliLaw (1 / 2)) S (S.restrict '' B) := by
    have h := percLaw_restrict_event h0 h1 S mB
    rwa [show {ω : Config | S.restrict ω ∈ S.restrict '' B} = B from eB.symm] at h
  have e3 : percLaw (1 / 2) (A ∩ B) = prodLaw (bernoulliLaw (1 / 2)) S (S.restrict '' A ∩ S.restrict '' B) := by
    have h := percLaw_restrict_event h0 h1 S (mA.inter mB)
    rwa [show {ω : Config | S.restrict ω ∈ S.restrict '' A ∩ S.restrict '' B} = A ∩ B from eAB.symm] at h
  rw [e1, e2, e3]
  exact harris_bernoulli h0 h1 (isUpperSet_image hAm) (isUpperSet_image hBm)

theorem MonoSet.inter {A B : Set Config} (hA : MonoSet A) (hB : MonoSet B) : MonoSet (A ∩ B) :=
  fun ω ω' h hω => ⟨hA ω ω' h hω.1, hB ω ω' h hω.2⟩

/-! ### Edges of a box, and transfer of open walks between configurations that agree on a box -/

open Classical in
/-- The edges of the rectangle `[a, b] × [c, d]`. -/
noncomputable def boxSet (a b c d : ℤ) : Finset Edge :=
  (((Finset.Icc a b) ×ˢ (Finset.Icc c d)) ×ˢ (Finset.univ : Finset Bool)).filter (EdgeInRect a b c d)

theorem mem_boxSet {a b c d : ℤ} {e : Edge} : e ∈ boxSet a b c d ↔ EdgeInRect a b c d e := by
  classical
  unfold boxSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have h1 : InRect a b c d e.ends.1 := h.1
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true]
  simp only [InRect, Edge.ends] at h1
  omega

theorem agree_edge {a b c d : ℤ} {ω ω' : Config} (hag : ∀ e ∈ boxSet a b c d, ω e = ω' e) {u v : Vtx} (hu : InRect a b c d u)
    (hv : InRect a b c d v) (hadj : VAdj u v) : ω (edgeOf u v) = ω' (edgeOf u v) := by
  apply hag
  rw [mem_boxSet]
  rcases edgeOf_ends hadj with h | h
  · rw [EdgeInRect, h]; exact ⟨hu, hv⟩
  · rw [EdgeInRect, h]; exact ⟨hv, hu⟩

theorem walk_transfer {ω ω' : Config} {S : Vtx → Prop} {l : ℕ} {ρ : ℕ → Vtx} (hS : ∀ i ≤ l, S (ρ i))
    (hag : ∀ u v, S u → S v → VAdj u v → ω (edgeOf u v) = ω' (edgeOf u v))
    (hs : ∀ i < l, VAdj (ρ i) (ρ (i + 1)) ∧ ω (edgeOf (ρ i) (ρ (i + 1))) = true) :
    ∀ i < l, VAdj (ρ i) (ρ (i + 1)) ∧ ω' (edgeOf (ρ i) (ρ (i + 1))) = true :=
  fun i hi => ⟨(hs i hi).1, by rw [← hag _ _ (hS i hi.le) (hS (i + 1) hi) (hs i hi).1]; exact (hs i hi).2⟩

theorem walk_mono {ω ω' : Config} (h : ω ≤ ω') {l : ℕ} {ρ : ℕ → Vtx}
    (hs : ∀ i < l, VAdj (ρ i) (ρ (i + 1)) ∧ ω (edgeOf (ρ i) (ρ (i + 1))) = true) :
    ∀ i < l, VAdj (ρ i) (ρ (i + 1)) ∧ ω' (edgeOf (ρ i) (ρ (i + 1))) = true :=
  fun i hi => ⟨(hs i hi).1, open_mono h (hs i hi).2⟩

/-! ### The reflection `x ↦ n - x` and the event `X₁` -/

/-- Reflection of the edges in the line `x = a / 2` (the reflection `(x, y) ↦ (a - x, y)` of the vertices; `a` may be odd). -/
def Edge.reflV (a : ℤ) : Edge ≃ Edge where
  toFun e := if e.2 then ((a - e.1.1 - 1, e.1.2), true) else ((a - e.1.1, e.1.2), false)
  invFun e := if e.2 then ((a - e.1.1 - 1, e.1.2), true) else ((a - e.1.1, e.1.2), false)
  left_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp; omega
  right_inv := by rintro ⟨⟨x, y⟩, h⟩; cases h <;> simp; omega

theorem edgeOf_reflV (a : ℤ) {u v : Vtx} (h : VAdj u v) :
    edgeOf (a - u.1, u.2) (a - v.1, v.2) = Edge.reflV a (edgeOf u v) := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  unfold VAdj at h
  dsimp only at h
  by_cases h1 : y = y'
  · simp [edgeOf, Edge.reflV, h1]; omega
  · have h2 : x = x' := by omega
    simp [edgeOf, Edge.reflV, h1, h2]

/-- The reflection of `X` in the line `x = n / 2` (`chapter-solutions.tex` line 5251): `Q` has a vertical crossing, joined by an open path of
`[n - m, n] × [0, 2n]` to the left side `x = n - m`. -/
def XEv₁ (n m : ℤ) (ω : Config) : Prop :=
  ∃ (k : ℕ) (γ : ℕ → Vtx), (∀ i ≤ k, InRect 0 n 0 n (γ i)) ∧ (γ 0).2 = 0 ∧ (γ k).2 = n ∧
    (∀ i < k, VAdj (γ i) (γ (i + 1)) ∧ ω (edgeOf (γ i) (γ (i + 1))) = true) ∧
    ∃ (l : ℕ) (π : ℕ → Vtx), (π 0).1 = n - m ∧ (∀ i ≤ l, InRect (n - m) n 0 (2 * n) (π i)) ∧
      (∀ i < l, VAdj (π i) (π (i + 1)) ∧ ω (edgeOf (π i) (π (i + 1))) = true) ∧ ∃ j ≤ k, π l = γ j

/-- The vertex reflection `(x, y) ↦ (n - x, y)`. -/
def lv (n : ℤ) (v : Vtx) : Vtx := (n - v.1, v.2)

theorem vadj_lv (n : ℤ) {u v : Vtx} (h : VAdj u v) : VAdj (lv n u) (lv n v) := by
  simp only [VAdj, lv] at h ⊢
  omega

theorem lv_open (n : ℤ) {ω : Config} {u v : Vtx} (h : VAdj u v) (ho : Config.reindex (Edge.reflV n) ω (edgeOf u v) = true) :
    ω (edgeOf (lv n u) (lv n v)) = true := by
  have e : edgeOf (lv n u) (lv n v) = Edge.reflV n (edgeOf u v) := edgeOf_reflV n h
  rw [e]
  exact ho

theorem XEv₁_of_reindex {n m : ℤ} {ω : Config} (h : XEv n m (Config.reindex (Edge.reflV n) ω)) : XEv₁ n m ω := by
  obtain ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩ := h
  refine ⟨k, fun i => lv n (γ i), fun i hi => ?_, h0, hk, fun i hi => ⟨vadj_lv n (hs i hi).1, lv_open n (hs i hi).1 (hs i hi).2⟩,
    l, fun i => lv n (π i), by simp [lv, hp0], fun i hi => ?_, fun i hi => ⟨vadj_lv n (hps i hi).1, lv_open n (hps i hi).1 (hps i hi).2⟩,
    j, hj, by simp [hpl]⟩
  · have := hR i hi
    simp only [InRect, lv] at this ⊢
    omega
  · have := hpR i hi
    simp only [InRect, lv] at this ⊢
    omega

/-- The reflection back: an edge `{u, v}` open for `ω` gives the edge `{lv u, lv v}` open for the reflected configuration. -/
theorem lv_open_reindex (n : ℤ) {ω : Config} {u v : Vtx} (h : VAdj u v) (ho : ω (edgeOf u v) = true) :
    Config.reindex (Edge.reflV n) ω (edgeOf (lv n u) (lv n v)) = true := by
  have e := edgeOf_reflV n (vadj_lv n h)
  have hu : ((n - (lv n u).1, (lv n u).2) : Vtx) = u := by simp [lv]
  have hv : ((n - (lv n v).1, (lv n v).2) : Vtx) = v := by simp [lv]
  rw [hu, hv] at e
  show ω (Edge.reflV n (edgeOf (lv n u) (lv n v))) = true
  rw [← e]
  exact ho

/-- The converse of `XEv₁_of_reindex`: the reflection in the line `x = n / 2` is an involution, so `X₁` for `ω` gives `X` for the reflected
configuration. -/
theorem XEv_reindex_of_XEv₁ {n m : ℤ} {ω : Config} (h : XEv₁ n m ω) : XEv n m (Config.reindex (Edge.reflV n) ω) := by
  obtain ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩ := h
  refine ⟨k, fun i => lv n (γ i), fun i hi => ?_, h0, hk,
    fun i hi => ⟨vadj_lv n (hs i hi).1, lv_open_reindex n (hs i hi).1 (hs i hi).2⟩,
    l, fun i => lv n (π i), by simp [lv, hp0], fun i hi => ?_,
    fun i hi => ⟨vadj_lv n (hps i hi).1, lv_open_reindex n (hps i hi).1 (hps i hi).2⟩, j, hj, by simp [hpl]⟩
  · have := hR i hi
    simp only [InRect, lv] at this ⊢
    omega
  · have := hpR i hi
    simp only [InRect, lv] at this ⊢
    omega

/-- `P(X) = P(X₁)` (`chapter-solutions.tex` at `65beea4`, line 5249, "By Steps 2 and 3, `P(X) = P(X₁)`"): `X₁` is the preimage of `X` under the
reflection in the line `x = n / 2` (`XEv₁_of_reindex`, `XEv_reindex_of_XEv₁`), which preserves the law of the edge states. -/
theorem percLaw_XEv_eq_XEv₁ (n m : ℤ) :
    percLaw (1 / 2) {ω | XEv n m ω} = percLaw (1 / 2) {ω | XEv₁ n m ω} := by
  have hpre : Config.reindex (Edge.reflV n) ⁻¹' {ω | XEv n m ω} = {ω | XEv₁ n m ω} :=
    Set.ext fun _ => ⟨XEv₁_of_reindex, XEv_reindex_of_XEv₁⟩
  rw [← hpre, measure_preimage_reindex]

/-! ### Gluing: `X`, `X₁` and a horizontal crossing of `Q` give a horizontal crossing of `[n - m, m] × [0, 2n]` -/

/-- Vertices joined by an open path inside `S`. -/
def Reach (ω : Config) (S : Vtx → Prop) (u v : Vtx) : Prop :=
  Relation.ReflTransGen (fun a b => S a ∧ S b ∧ VAdj a b ∧ ω (edgeOf a b) = true) u v

theorem Reach.symm {ω : Config} {S : Vtx → Prop} {u v : Vtx} (h : Reach ω S u v) : Reach ω S v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih =>
    obtain ⟨ha, hb, hadj, ho⟩ := hbc
    exact (Relation.ReflTransGen.single ⟨hb, ha, vadj_symm hadj, by rw [edgeOf_comm (vadj_symm hadj)]; exact ho⟩).trans ih

theorem Reach.trans {ω : Config} {S : Vtx → Prop} {u v w : Vtx} (h : Reach ω S u v) (h' : Reach ω S v w) : Reach ω S u w :=
  Relation.ReflTransGen.trans h h'

theorem walk_reach {ω : Config} {S : Vtx → Prop} {l : ℕ} {ρ : ℕ → Vtx} (hS : ∀ i ≤ l, S (ρ i))
    (hs : ∀ i < l, VAdj (ρ i) (ρ (i + 1)) ∧ ω (edgeOf (ρ i) (ρ (i + 1))) = true) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) :
    Reach ω S (ρ i) (ρ j) := by
  have h0 : ∀ t ≤ l, Reach ω S (ρ 0) (ρ t) := by
    intro t
    induction t with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      exact (ih (by omega)).trans (Relation.ReflTransGen.single ⟨hS t (by omega), hS (t + 1) ht, (hs t (by omega)).1, (hs t (by omega)).2⟩)
  exact (h0 i hi).symm.trans (h0 j hj)

theorem hcrossing_of_reach {ω : Config} {a b c d : ℤ} {u v : Vtx} (h : Reach ω (InRect a b c d) u v) (hS : InRect a b c d u) (hu : u.1 = a)
    (hv : v.1 = b) :
    HCrossing ω a b c d := by
  obtain ⟨k, γ, h0, hk, hs⟩ := Sandpile.AccessibleSeq.exists_seq_of_reflTransGen h
  refine hcrossing_of_walk γ (l := k) (fun i hi => ?_) (fun i hi => ?_) (by rw [h0]; exact hu) (by rw [hk]; exact hv)
  · rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]; exact hS
    · have := (hs (i - 1) (by omega)).2.1
      rwa [show i - 1 + 1 = i by omega] at this
  · exact ⟨(hs i hi).2.2.1, (hs i hi).2.2.2⟩

/-- (P) in the square: a horizontal crossing of `Q = [0, n]²` meets every vertical crossing of `Q` (`chapter-solutions.tex` line 5249).

DIFFERENCE OF FORM (E-064): (P) at line 5249, proved for this instance on lattice paths. -/
theorem hcross_meets_vcross {n : ℤ} (hn : 1 ≤ n) {l : ℕ} {η : ℕ → Vtx} (hηR : ∀ i ≤ l, InRect 0 n 0 n (η i))
    (hηs : ∀ i < l, VAdj (η i) (η (i + 1))) (hη0 : (η 0).1 = 0) (hηl : (η l).1 = n) {k : ℕ} {γ : ℕ → Vtx}
    (hγR : ∀ i ≤ k, InRect 0 n 0 n (γ i)) (hγs : ∀ i < k, VAdj (γ i) (γ (i + 1))) (hγ0 : (γ 0).2 = 0) (hγk : (γ k).2 = n) :
    ∃ i ≤ l, ∃ j ≤ k, η i = γ j := by
  by_contra hno
  have hoff : ∀ i ≤ l, OffW k γ (η i) := fun i hi j hj hij => hno ⟨i, hi, j, hj, hij.symm⟩
  have hW : BarrierWalk k γ n (n + 1) := by
    refine ⟨fun i hi => ?_, hγs, hγ0, hγk⟩
    have := hγR i hi
    simp only [InRect] at this
    omega
  let z : ℕ → Node := fun i => (false, if i ≤ l then η i else (n + 1, (η l).2))
  have hz : ∀ i ≤ l, z i = (false, η i) := fun i hi => by simp [z, hi]
  have hzl : z (l + 1) = (false, (n + 1, (η l).2)) := by simp [z]
  refine no_mixed_path hW (by omega) (l := l + 1) z (fun i hi => ?_) (fun i hi => ?_) ?_ ?_
  · by_cases h : i < l
    · rw [hz i h.le, hz (i + 1) h]
      exact ⟨hηs i h, hoff i h.le, hoff (i + 1) h⟩
    · have hil : i = l := by omega
      rw [hil, hz l le_rfl, hzl]
      refine ⟨?_, hoff l le_rfl, ?_⟩
      · exact Or.inl ⟨rfl, Or.inl (by show n + 1 = (η l).1 + 1; omega)⟩
      · intro j hj hj'
        have := hγR j hj
        rw [hj'] at this
        have h2 : n + 1 ≤ n := this.2.1
        omega
  · by_cases h : i ≤ l
    · rw [hz i h]
      have := hηR i h
      simp only [InRect] at this
      show 0 ≤ (η i).2 ∧ (η i).2 ≤ n
      omega
    · have hil : i = l + 1 := by omega
      subst hil
      rw [hzl]
      have := hηR l le_rfl
      simp only [InRect] at this
      show 0 ≤ (η l).2 ∧ (η l).2 ≤ n
      omega
  · rw [hz 0 (Nat.zero_le _)]
    show (η 0).1 ≤ 0
    omega
  · rw [hzl]
    show n + 1 ≤ n + 1
    exact le_rfl

/-- The three events glue to a horizontal crossing of `[n - m, m] × [0, 2n]` (`chapter-solutions.tex` lines 5255-5256, Figure `fig:annulus-gluing`). -/
theorem glue {n m : ℤ} (hn : 1 ≤ n) (hnm : n ≤ m) {ω : Config} (hX : XEv n m ω) (hX₁ : XEv₁ n m ω) (hC : HCrossing ω 0 n 0 n) :
    HCrossing ω (n - m) m 0 (2 * n) := by
  obtain ⟨k, γ, hγR, hγ0, hγk, hγs, l, π, hπ0, hπR, hπs, j, hj, hπl⟩ := hX
  obtain ⟨k₁, γ₁, hγ₁R, hγ₁0, hγ₁k, hγ₁s, l₁, π₁, hπ₁0, hπ₁R, hπ₁s, j₁, hj₁, hπ₁l⟩ := hX₁
  obtain ⟨lη, η, hηR, hηs, hη0, hηl⟩ := hcrossing_walk hC
  obtain ⟨i₂, hi₂, j₂, hj₂, e₂⟩ := hcross_meets_vcross hn hηR (fun i hi => (hηs i hi).1) hη0 hηl hγR (fun i hi => (hγs i hi).1) hγ0 hγk
  obtain ⟨i₁, hi₁, j₁', hj₁', e₁⟩ := hcross_meets_vcross hn hηR (fun i hi => (hηs i hi).1) hη0 hηl hγ₁R (fun i hi => (hγ₁s i hi).1) hγ₁0 hγ₁k
  let S : Vtx → Prop := InRect (n - m) m 0 (2 * n)
  have hQS : ∀ v, InRect 0 n 0 n v → S v := fun v hv => by simp only [S, InRect] at hv ⊢; omega
  have hRS : ∀ v, InRect 0 m 0 (2 * n) v → S v := fun v hv => by simp only [S, InRect] at hv ⊢; omega
  have hR₁S : ∀ v, InRect (n - m) n 0 (2 * n) v → S v := fun v hv => by simp only [S, InRect] at hv ⊢; omega
  have r1 : Reach ω S (π₁ 0) (π₁ l₁) := walk_reach (fun i hi => hR₁S _ (hπ₁R i hi)) hπ₁s (Nat.zero_le _) le_rfl
  have r2 : Reach ω S (γ₁ j₁) (γ₁ j₁') := walk_reach (fun i hi => hQS _ (hγ₁R i hi)) hγ₁s hj₁ hj₁'
  have r3 : Reach ω S (η i₁) (η i₂) := walk_reach (fun i hi => hQS _ (hηR i hi)) hηs hi₁ hi₂
  have r4 : Reach ω S (γ j₂) (γ j) := walk_reach (fun i hi => hQS _ (hγR i hi)) hγs hj₂ hj
  have r5 : Reach ω S (π l) (π 0) := walk_reach (fun i hi => hRS _ (hπR i hi)) hπs le_rfl (Nat.zero_le _)
  have c1 : Reach ω S (π₁ 0) (γ₁ j₁) := by rw [← hπ₁l]; exact r1
  have c2 : Reach ω S (π₁ 0) (η i₁) := by rw [e₁]; exact c1.trans r2
  have c3 : Reach ω S (π₁ 0) (η i₂) := c2.trans r3
  rw [e₂] at c3
  have c4 : Reach ω S (π₁ 0) (π l) := by rw [hπl]; exact c3.trans r4
  exact hcrossing_of_reach (c4.trans r5) (hR₁S _ (hπ₁R 0 (Nat.zero_le _))) hπ₁0 hπ0

/-! ### Translation -/

theorem open_translate (t : ℤ × ℤ) {ω : Config} {u v : Vtx} (h : VAdj u v) (ho : ω (edgeOf u v) = true) :
    Config.reindex (Edge.translate t) ω (edgeOf (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2)) = true := by
  have h' : VAdj (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2) := by
    simp only [VAdj] at h ⊢
    omega
  have e := edgeOf_translate t h'
  simp only [sub_add_cancel, Prod.mk.eta] at e
  show ω (Edge.translate t (edgeOf (u.1 - t.1, u.2 - t.2) (v.1 - t.1, v.2 - t.2))) = true
  rw [← e]
  exact ho

/-- A horizontal crossing of `[a, b] × [c, d]` is, after translating the configuration, a horizontal crossing of the translated rectangle. -/
theorem hcrossing_translate (t : ℤ × ℤ) {ω : Config} {a b c d : ℤ} (h : HCrossing ω a b c d) :
    HCrossing (Config.reindex (Edge.translate t) ω) (a - t.1) (b - t.1) (c - t.2) (d - t.2) := by
  obtain ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩ := h
  refine ⟨k, fun i => ((γ i).1 - t.1, (γ i).2 - t.2), fun i => ⟨?_, open_translate t (hγ i).1 (hγ i).2⟩, fun i => ?_, by simp [h0], by simp [hl],
    fun i hi => hb i (by simp only at hi; omega), fun i hi => ht i (by simp only at hi; omega)⟩
  · have := (hγ i).1
    simp only [VAdj] at this ⊢
    omega
  · have := hR i
    simp only [InRect] at this ⊢
    omega

/-! ### Step 4 -/

theorem monoSet_XEv (n m : ℤ) : MonoSet {ω | XEv n m ω} := by
  rintro ω ω' hle ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩
  exact ⟨k, γ, hR, h0, hk, walk_mono hle hs, l, π, hp0, hpR, walk_mono hle hps, j, hj, hpl⟩

theorem monoSet_XEv₁ (n m : ℤ) : MonoSet {ω | XEv₁ n m ω} := by
  rintro ω ω' hle ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩
  exact ⟨k, γ, hR, h0, hk, walk_mono hle hs, l, π, hp0, hpR, walk_mono hle hps, j, hj, hpl⟩

theorem monoSet_hcrossing (a b c d : ℤ) : MonoSet {ω | HCrossing ω a b c d} := by
  rintro ω ω' hle ⟨k, γ, hγ, hrest⟩
  exact ⟨k, γ, fun i => ⟨(hγ i).1, open_mono hle (hγ i).2⟩, hrest⟩

theorem detBy_of_imp {S : Finset Edge} {A : Set Config} (h : ∀ ω ω' : Config, (∀ e ∈ S, ω e = ω' e) → ω ∈ A → ω' ∈ A) : DetBy S A :=
  fun ω ω' hag => ⟨h ω ω' hag, h ω' ω (fun e he => (hag e he).symm)⟩

theorem detBy_XEv {n m : ℤ} (hnm : n ≤ m) : DetBy (boxSet (n - m) m 0 (2 * n)) {ω | XEv n m ω} := by
  refine detBy_of_imp fun ω ω' hag => ?_
  rintro ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩
  refine ⟨k, γ, hR, h0, hk, walk_transfer (S := InRect (n - m) m 0 (2 * n)) (fun i hi => ?_) (fun u v hu hv hadj => agree_edge hag hu hv hadj) hs,
    l, π, hp0, hpR, walk_transfer (S := InRect (n - m) m 0 (2 * n)) (fun i hi => ?_) (fun u v hu hv hadj => agree_edge hag hu hv hadj) hps, j, hj, hpl⟩
  · have := hR i hi
    simp only [InRect] at this ⊢
    omega
  · have := hpR i hi
    simp only [InRect] at this ⊢
    omega

theorem detBy_XEv₁ {n m : ℤ} (hnm : n ≤ m) : DetBy (boxSet (n - m) m 0 (2 * n)) {ω | XEv₁ n m ω} := by
  refine detBy_of_imp fun ω ω' hag => ?_
  rintro ⟨k, γ, hR, h0, hk, hs, l, π, hp0, hpR, hps, j, hj, hpl⟩
  refine ⟨k, γ, hR, h0, hk, walk_transfer (S := InRect (n - m) m 0 (2 * n)) (fun i hi => ?_) (fun u v hu hv hadj => agree_edge hag hu hv hadj) hs,
    l, π, hp0, hpR, walk_transfer (S := InRect (n - m) m 0 (2 * n)) (fun i hi => ?_) (fun u v hu hv hadj => agree_edge hag hu hv hadj) hps, j, hj, hpl⟩
  · have := hR i hi
    simp only [InRect] at this ⊢
    omega
  · have := hpR i hi
    simp only [InRect] at this ⊢
    omega

theorem detBy_hcrossing_Q {n m : ℤ} (hnm : n ≤ m) : DetBy (boxSet (n - m) m 0 (2 * n)) {ω | HCrossing ω 0 n 0 n} := by
  refine detBy_of_imp fun ω ω' hag => ?_
  rintro ⟨k, γ, hγ, hR, h0, hl, hb, ht⟩
  refine ⟨k, γ, fun i => ⟨(hγ i).1, ?_⟩, hR, h0, hl, hb, ht⟩
  have := agree_edge (a := n - m) (b := m) (c := 0) (d := 2 * n) hag (u := γ i.castSucc) (v := γ i.succ)
    (by have := hR i.castSucc; simp only [InRect] at this ⊢; omega) (by have := hR i.succ; simp only [InRect] at this ⊢; omega) (hγ i).1
  rw [← this]
  exact (hγ i).2

/-- Step 4 (`chapter-solutions.tex` at `65beea4`, line 5249): `Π(2m - n, 2n) ≥ Π(m, 2n)²/32` for `n ≥ 1` and `m ≥ 2n`. By Steps 2 and 3,
`P(X) = P(X₁) ≥ Π(m, 2n)/4` (`step3`, `half_le_vcrossing`, `percLaw_XEv_eq_XEv₁`); if `X`, `X₁` occur and `Q` has a horizontal crossing, the
paths contain a horizontal crossing of `[n - m, m] × [0, 2n]` (`glue`, then the translation by `(n - m, 0)`); the three events are increasing, so
part (a) (`percLaw_harris`, twice) and `eq:square` (`half_le_crossProb`) give `Π(2m - n, 2n) ≥ P(X) P(X₁) Π(n, n) ≥ Π(m, 2n)²/32`. -/
theorem step4 {n m : ℤ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) :
    (2⁻¹ : ENNReal) ^ 5 * crossProb (1 / 2) m (2 * n) ^ 2 ≤ crossProb (1 / 2) (2 * m - n) (2 * n) := by
  have hnm : n ≤ m := by omega
  set A : Set Config := {ω | XEv n m ω} with hA
  set B : Set Config := {ω | XEv₁ n m ω} with hB
  set C : Set Config := {ω | HCrossing ω 0 n 0 n} with hC
  set Pm := crossProb (1 / 2) m (2 * n) with hPm
  -- the probabilities of `A`, `B`, `C`
  have hVA : 2⁻¹ * Pm * 2⁻¹ ≤ percLaw (1 / 2) A := by
    calc 2⁻¹ * Pm * 2⁻¹ ≤ 2⁻¹ * Pm * percLaw (1 / 2) {ω | VCrossing ω 0 n 0 n} := by gcongr; exact half_le_vcrossing n hn
      _ ≤ _ := step3 hn hm
  have hAB : percLaw (1 / 2) A = percLaw (1 / 2) B := percLaw_XEv_eq_XEv₁ n m
  have hCP : 2⁻¹ ≤ percLaw (1 / 2) C := half_le_crossProb n hn
  -- Harris
  have h1 : percLaw (1 / 2) A * percLaw (1 / 2) B ≤ percLaw (1 / 2) (A ∩ B) :=
    percLaw_harris (detBy_XEv hnm) (detBy_XEv₁ hnm) (monoSet_XEv n m) (monoSet_XEv₁ n m)
  have h2 : percLaw (1 / 2) (A ∩ B) * percLaw (1 / 2) C ≤ percLaw (1 / 2) (A ∩ B ∩ C) :=
    percLaw_harris ((detBy_XEv hnm).inter (detBy_XEv₁ hnm)) (detBy_hcrossing_Q hnm) ((monoSet_XEv n m).inter (monoSet_XEv₁ n m))
      (monoSet_hcrossing 0 n 0 n)
  -- gluing and translation
  have h3 : percLaw (1 / 2) (A ∩ B ∩ C) ≤ crossProb (1 / 2) (2 * m - n) (2 * n) := by
    have hsub : A ∩ B ∩ C ⊆ Config.reindex (Edge.translate (n - m, 0)) ⁻¹' {ω | HCrossing ω 0 (2 * m - n) 0 (2 * n)} := by
      rintro ω ⟨⟨hωA, hωB⟩, hωC⟩
      have := hcrossing_translate (n - m, 0) (glue hn hnm hωA hωB hωC)
      simp only [sub_self, sub_zero] at this
      rw [show m - (n - m) = 2 * m - n by ring] at this
      exact this
    calc percLaw (1 / 2) (A ∩ B ∩ C) ≤ percLaw (1 / 2) (Config.reindex (Edge.translate (n - m, 0)) ⁻¹' {ω | HCrossing ω 0 (2 * m - n) 0 (2 * n)}) :=
          measure_mono hsub
      _ = crossProb (1 / 2) (2 * m - n) (2 * n) := measure_preimage_reindex _ _
  calc (2⁻¹ : ENNReal) ^ 5 * Pm ^ 2 = (2⁻¹ * Pm * 2⁻¹) * (2⁻¹ * Pm * 2⁻¹) * 2⁻¹ := by ring
    _ ≤ percLaw (1 / 2) A * percLaw (1 / 2) B * percLaw (1 / 2) C := by
        gcongr
        exact hVA.trans hAB.le
    _ ≤ percLaw (1 / 2) (A ∩ B) * percLaw (1 / 2) C := by gcongr
    _ ≤ percLaw (1 / 2) (A ∩ B ∩ C) := h2
    _ ≤ _ := h3

/-! ### Step 5 -/

/-- The recursion of Step 5: a bound `2^{-k}` for `Π(m, 2n)` becomes `2^{-2k-5}` for `Π(2m - n, 2n)` (`chapter-solutions.tex` line 5258). -/
theorem step5_step {n m : ℤ} (hn : 1 ≤ n) (hm : 2 * n ≤ m) {k : ℕ} (h : (2⁻¹ : ENNReal) ^ k ≤ crossProb (1 / 2) m (2 * n)) :
    (2⁻¹ : ENNReal) ^ (2 * k + 5) ≤ crossProb (1 / 2) (2 * m - n) (2 * n) := by
  calc (2⁻¹ : ENNReal) ^ (2 * k + 5) = 2⁻¹ ^ 5 * (2⁻¹ ^ k) ^ 2 := by ring
    _ ≤ 2⁻¹ ^ 5 * crossProb (1 / 2) m (2 * n) ^ 2 := by gcongr
    _ ≤ _ := step4 hn hm

/-- `Π(33n, 2n) ≥ 2^{-187}` for every integer `n ≥ 1` (`chapter-solutions.tex` line 5258: `m = 2n, 3n, 5n, 9n, 17n`). -/
theorem crossProb_33 {n : ℤ} (hn : 1 ≤ n) : (2⁻¹ : ENNReal) ^ 187 ≤ crossProb (1 / 2) (33 * n) (2 * n) := by
  have h0 : (2⁻¹ : ENNReal) ^ 1 ≤ crossProb (1 / 2) (2 * n) (2 * n) := by rw [pow_one]; exact half_le_crossProb (2 * n) (by omega)
  have h1 := step5_step hn (le_refl (2 * n)) h0
  rw [show 2 * (2 * n) - n = 3 * n by ring] at h1
  have h2 := step5_step hn (by omega : 2 * n ≤ 3 * n) h1
  rw [show 2 * (3 * n) - n = 5 * n by ring] at h2
  have h3 := step5_step hn (by omega : 2 * n ≤ 5 * n) h2
  rw [show 2 * (5 * n) - n = 9 * n by ring] at h3
  have h4 := step5_step hn (by omega : 2 * n ≤ 9 * n) h3
  rw [show 2 * (9 * n) - n = 17 * n by ring] at h4
  have h5 := step5_step hn (by omega : 2 * n ≤ 17 * n) h4
  rw [show 2 * (17 * n) - n = 33 * n by ring] at h5
  exact h5

/-- A horizontal crossing of `[0, M] × [0, 2n]`, stopped at its first visit to the line `x = W`, is a horizontal crossing of `[0, W] × [0, H]`
(`chapter-solutions.tex` line 5258). -/
theorem hcrossing_truncate {ω : Config} {M W H n : ℤ} (hW0 : 0 ≤ W) (hWM : W ≤ M) (hH : 2 * n ≤ H) (h : HCrossing ω 0 M 0 (2 * n)) :
    HCrossing ω 0 W 0 H := by
  classical
  obtain ⟨k, ρ, hR, hs, h0, hl⟩ := hcrossing_walk h
  have hex : ∃ j, j ≤ k ∧ W ≤ (ρ j).1 := ⟨k, le_rfl, by omega⟩
  let j₀ := Nat.find hex
  have hj₀ : j₀ ≤ k ∧ W ≤ (ρ j₀).1 := Nat.find_spec hex
  have hmin : ∀ j < j₀, ¬ (j ≤ k ∧ W ≤ (ρ j).1) := fun j hj => Nat.find_min hex hj
  have hlt : ∀ j < j₀, (ρ j).1 < W := fun j hj => by
    have := hmin j hj
    have hjk : j ≤ k := by have := hj₀.1; omega
    by_contra hh
    exact this ⟨hjk, by omega⟩
  have hjW : (ρ j₀).1 = W := by
    rcases Nat.eq_zero_or_pos j₀ with h00 | h00
    · have := hj₀.2
      rw [h00] at this ⊢
      omega
    · have h1 := hlt (j₀ - 1) (by omega)
      have h2 := (hs (j₀ - 1) (by have := hj₀.1; omega)).1
      rw [show j₀ - 1 + 1 = j₀ by omega] at h2
      have := hj₀.2
      simp only [VAdj] at h2
      omega
  refine hcrossing_of_walk ρ (l := j₀) (fun i hi => ?_) (fun i hi => ⟨(hs i (by have := hj₀.1; omega)).1, (hs i (by have := hj₀.1; omega)).2⟩) h0 hjW
  have hik : i ≤ k := by have := hj₀.1; omega
  have := hR i hik
  simp only [InRect] at this ⊢
  rcases Nat.lt_or_ge i j₀ with hh | hh
  · have := hlt i hh
    omega
  · have : i = j₀ := by omega
    subst this
    omega

/-- The case of a rectangle `[0, W] × [0, H]` with `2 ≤ H ≤ W ≤ 10 H`: `Π(W, H) ≥ 2^{-187}` (`chapter-solutions.tex` line 5258). -/
theorem crossProb_core {W H : ℤ} (hH : 2 ≤ H) (hHW : H ≤ W) (hW : W ≤ 10 * H) : (2⁻¹ : ENNReal) ^ 187 ≤ crossProb (1 / 2) W H := by
  have hn : 1 ≤ H / 2 := by omega
  refine (crossProb_33 hn).trans (measure_mono fun ω hω => ?_)
  exact hcrossing_truncate (n := H / 2) (by omega) (by omega) (by omega) hω

theorem ofReal_half_pow : ENNReal.ofReal ((1 / 2 : ℝ) ^ 187) = (2⁻¹ : ENNReal) ^ 187 := by
  rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

/-- **Part (c) of the exercise** (`chapter-rotor-basic.tex` line 2500; `chapter-solutions.tex` line 5258): there is `c > 0` such that every rectangle
`[a, b] × [c', d']` whose shorter side has length at least `2` and whose longer side is at most ten times its shorter side has a crossing joining its
two shorter sides with probability at least `c` at `p = 1/2`: a horizontal crossing if the rectangle is at least as wide as it is high, and a
vertical crossing if it is at least as high as it is wide. -/
theorem crossing_probability_lower_bound :
    ∃ c : ℝ, 0 < c ∧
      (∀ a b c' d' : ℤ, 2 ≤ d' - c' → d' - c' ≤ b - a → b - a ≤ 10 * (d' - c') →
        ENNReal.ofReal c ≤ percLaw (1 / 2) {ω | HCrossing ω a b c' d'}) ∧
      (∀ a b c' d' : ℤ, 2 ≤ b - a → b - a ≤ d' - c' → d' - c' ≤ 10 * (b - a) →
        ENNReal.ofReal c ≤ percLaw (1 / 2) {ω | VCrossing ω a b c' d'}) := by
  have hH : ∀ a b c' d' : ℤ, 2 ≤ d' - c' → d' - c' ≤ b - a → b - a ≤ 10 * (d' - c') →
      ENNReal.ofReal ((1 / 2 : ℝ) ^ 187) ≤ percLaw (1 / 2) {ω | HCrossing ω a b c' d'} := by
    intro a b c' d' h1 h2 h3
    rw [ofReal_half_pow]
    refine (crossProb_core h1 h2 h3).trans ?_
    have hsub : {ω | HCrossing ω 0 (b - a) 0 (d' - c')} ⊆
        Config.reindex (Edge.translate (-a, -c')) ⁻¹' {ω | HCrossing ω a b c' d'} := by
      intro ω hω
      have := hcrossing_translate (-a, -c') hω
      simp only [sub_neg_eq_add, sub_add_cancel, zero_add] at this
      exact this
    calc crossProb (1 / 2) (b - a) (d' - c') ≤ percLaw (1 / 2) (Config.reindex (Edge.translate (-a, -c')) ⁻¹' {ω | HCrossing ω a b c' d'}) :=
          measure_mono hsub
      _ = _ := measure_preimage_reindex _ _
  refine ⟨(1 / 2 : ℝ) ^ 187, by positivity, hH, fun a b c' d' h1 h2 h3 => ?_⟩
  have h := hH c' d' a b h1 h2 h3
  refine h.trans ?_
  calc percLaw (1 / 2) {ω | HCrossing ω c' d' a b} = percLaw (1 / 2) (Config.reindex Edge.swap ⁻¹' {ω | HCrossing ω c' d' a b}) :=
        (measure_preimage_reindex _ _).symm
    _ ≤ _ := measure_mono fun ω hω => vcrossing_of_hcrossing_swap hω

end LaplacianGrowth.Percolation
