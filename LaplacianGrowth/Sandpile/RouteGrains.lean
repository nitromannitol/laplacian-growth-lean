import LaplacianGrowth.Sandpile.StabilizesToLemmas

/-!
# Routing grains to every vertex (`l.route-grains`)
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- On a directed path from a vertex satisfying `P` to one that does not, some edge leaves `P`. -/
theorem exists_adj_of_reaches (P : V → Prop) {a b : V} (h : G.Reaches a b) (ha : P a) (hb : ¬ P b) :
    ∃ u u', G.Adj u u' ∧ P u ∧ ¬ P u' ∧ G.Reaches u' b := by
  have key : ∀ {c : V}, Relation.ReflTransGen G.Adj c b → P c →
      ∃ u u', G.Adj u u' ∧ P u ∧ ¬ P u' ∧ G.Reaches u' b := by
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => intro hp; exact absurd hp hb
    | @head x y hxy hyb ih =>
      intro hp
      by_cases hq : P y
      · exact ih hq
      · exact ⟨x, y, hxy, hp, hq, hyb⟩
  exact key h ha

omit [DecidableEq V] in
/-- A sink reaches only itself. -/
theorem eq_of_reaches_of_isSink {u b : V} (hu : G.IsSink u) (h : G.Reaches u b) : b = u := by
  have key : ∀ {c : V}, Relation.ReflTransGen G.Adj c b → G.IsSink c → b = c := by
    intro c hc
    induction hc using Relation.ReflTransGen.head_induction_on with
    | refl => intro _; rfl
    | @head x y hxy _ _ =>
      intro hs
      exfalso
      obtain ⟨i, _⟩ := hxy
      have hs' : G.deg x = 0 := hs
      have := i.2
      omega
  exact key h hu

/-- Proof of `l.route-grains`, `chapter-sandpile.tex` lines 1007-1015 at `65beea4` ("Iterating
$(\sigma+\beta)^\circ=\sigma$ gives $(\sigma+(\deg(v)+1)\beta)^\circ=\sigma$. [...] toppling $v$ once is legal. This
toppling produces a sandpile of the form $\sigma+\beta'$ with $\beta'\geq\beta$ and $\beta'(w)\geq1$ [...] By
Lemma~\ref{l.toppling-sequence-comparison}(b) we have $(\sigma+\beta')^\circ=\sigma$"), for the edge `uN → u'N` with
`β(uN) ≥ 1` and `β(u'N) = 0`. -/
theorem exists_le_of_topple_route [Fintype V] {s : V} (hs : G.IsGlobalSink s) {σ β : G.Sandpile} (hσ : 0 ≤ σ)
    (hβ0 : 0 ≤ β) (hst : G.StabilizesTo (σ + β) σ) (uN u'N : G.NonSink) (hβuN : 1 ≤ β uN) (hne : u'N ≠ uN)
    (hβu'N : β u'N = 0) (hadjpos : 1 ≤ G.adj uN.1 u'N.1) :
    ∃ β' : G.Sandpile, β ≤ β' ∧ G.StabilizesTo (σ + β') σ ∧ 1 ≤ β' u'N := by
  have hβnn : ∀ x : G.NonSink, (0 : ℤ) ≤ β x := fun x => Pi.le_def.1 hβ0 x
  obtain ⟨β', hβ'⟩ : ∃ β' : G.Sandpile,
      β' = G.topple (σ + (G.deg uN.1 + 1) • β) uN - σ := ⟨_, rfl⟩
  have hσu : (0 : ℤ) ≤ σ uN := Pi.le_def.1 hσ uN
  have hunst : G.IsUnstable (σ + (G.deg uN.1 + 1) • β) uN := by
    show (G.deg uN.1 : ℤ) ≤ (σ + (G.deg uN.1 + 1) • β) uN
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    have hmul : ((G.deg uN.1 : ℤ) + 1) * 1 ≤ ((G.deg uN.1 : ℤ) + 1) * β uN :=
      mul_le_mul_of_nonneg_left hβuN (by positivity)
    push_cast
    linarith
  have hlegal : G.IsLegal (σ + (G.deg uN.1 + 1) • β) [uN] :=
    (isLegal_cons G _ uN []).2 ⟨hunst, isLegal_nil G _⟩
  have hst2 : G.StabilizesTo (G.toppleList (σ + (G.deg uN.1 + 1) • β) [uN]) σ :=
    stabilizesTo_toppleList G hs (stabilizesTo_add_nsmul G hβ0 hst (G.deg uN.1 + 1)) [uN] hlegal
  have hcomp : σ + β' = G.toppleList (σ + (G.deg uN.1 + 1) • β) [uN] := by
    rw [hβ', toppleList_cons, toppleList_nil]
    abel
  have hst' : G.StabilizesTo (σ + β') σ := by
    rw [hcomp]
    exact hst2
  have hββ' : β ≤ β' := by
    refine Pi.le_def.2 fun x => ?_
    rw [hβ', Pi.sub_apply, topple_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
    by_cases hx : x = uN
    · rw [if_pos hx, hx]
      have hd : (G.deg uN.1 : ℤ) * 1 ≤ (G.deg uN.1 : ℤ) * β uN :=
        mul_le_mul_of_nonneg_left hβuN (by positivity)
      have ha : (0 : ℤ) ≤ (G.adj uN.1 uN.1 : ℤ) := by positivity
      push_cast
      linarith
    · rw [if_neg hx]
      have hd : (0 : ℤ) ≤ (G.deg uN.1 : ℤ) * β x := mul_nonneg (by positivity) (hβnn x)
      have ha : (0 : ℤ) ≤ (G.adj uN.1 x.1 : ℤ) := by positivity
      push_cast
      linarith
  have hβ'u' : 1 ≤ β' u'N := by
    rw [hβ', Pi.sub_apply, topple_apply, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, if_neg hne,
      hβu'N, mul_zero]
    omega
  exact ⟨β', hββ', hst', hβ'u'⟩

/-- The book's support-growing argument (`chapter-sandpile.tex` lines 999-1016 at `65beea4`): some `β ≥ α` with
`(σ + β)° = σ` has at least one grain at every non-sink vertex (lines 999-1000). Step by step:
- lines 1000-1003: among all `β ≥ α` with `(σ + β)° = σ`, choose one whose support has the largest number of
  vertices; such sandpiles exist since `α` is one of them, and the graph is finite (the support sizes are at most
  `Fintype.card G.NonSink`; the largest is `Nat.findGreatest`, by `Nat.findGreatest_spec` and `Nat.le_findGreatest`);
- lines 1003-1004: suppose for the sake of contradiction that `β(w₀) = 0` at a non-sink vertex `w₀`;
- lines 1004-1007: the edge `v → w` with `v ∈ supp(β)` and `w` a non-sink vertex outside `supp(β)`, on a directed
  path from `supp(α) ⊆ supp(β)` to `w₀`, is `exists_adj_of_reaches` (with `eq_of_reaches_of_isSink` for "non-sink");
- lines 1007-1014: the toppling of `v` in `σ + (deg(v)+1)β` giving `σ + β'`, `β' ≥ β`, `β'(w) ≥ 1`,
  `(σ + β')° = σ`, is `exists_le_of_topple_route`;
- lines 1014-1016: `β' ≥ α` and the support of `β'` strictly contains that of `β`, which contradicts the choice of
  `β`; hence `β(w) ≥ 1` at every non-sink vertex `w`. -/
theorem exists_one_le_of_route [Fintype V] {s : V} (hs : G.IsGlobalSink s) {σ α : G.Sandpile} (hσ : 0 ≤ σ)
    (hα : 0 ≤ α) (h : G.StabilizesTo (σ + α) σ)
    (hroute : ∀ w : G.NonSink, ∃ v : G.NonSink, α v ≠ 0 ∧ G.Reaches v.1 w.1) :
    ∃ β : G.Sandpile, α ≤ β ∧ G.StabilizesTo (σ + β) σ ∧ ∀ v, 1 ≤ β v := by
  classical
  -- the support sizes of the sandpiles `β ≥ α` with `(σ + β)° = σ`
  let P : ℕ → Prop := fun n => ∃ β : G.Sandpile, α ≤ β ∧ G.StabilizesTo (σ + β) σ ∧
    (Finset.univ.filter fun w : G.NonSink => β w ≠ 0).card = n
  have hle : ∀ β : G.Sandpile,
      (Finset.univ.filter fun w : G.NonSink => β w ≠ 0).card ≤ Fintype.card G.NonSink := fun β =>
    le_trans (Finset.card_filter_le _ _) Finset.card_univ.le
  -- such sandpiles exist, since `α` is one of them, and the graph is finite: choose `β` of largest support
  obtain ⟨β, hαβ, hst, hcard⟩ := Nat.findGreatest_spec (P := P) (hle α) ⟨α, le_rfl, h, rfl⟩
  have hmax : ∀ β'' : G.Sandpile, α ≤ β'' → G.StabilizesTo (σ + β'') σ →
      (Finset.univ.filter fun w : G.NonSink => β'' w ≠ 0).card ≤
        (Finset.univ.filter fun w : G.NonSink => β w ≠ 0).card := fun β'' h1 h2 => by
    rw [hcard]
    exact Nat.le_findGreatest (P := P) (hle β'') ⟨β'', h1, h2, rfl⟩
  have hβ0 : (0 : G.Sandpile) ≤ β := le_trans hα hαβ
  have hβnn : ∀ x : G.NonSink, (0 : ℤ) ≤ β x := fun x => Pi.le_def.1 hβ0 x
  have hαnn : ∀ x : G.NonSink, (0 : ℤ) ≤ α x := fun x => Pi.le_def.1 hα x
  have hαβx : ∀ x : G.NonSink, α x ≤ β x := fun x => Pi.le_def.1 hαβ x
  refine ⟨β, hαβ, hst, fun w₀ => ?_⟩
  -- suppose for the sake of contradiction that `β(w₀) = 0`
  by_contra hlt
  have hw₀ : β w₀ = 0 := by
    have := hβnn w₀
    omega
  -- the edge `v → w` leaving `supp(β)` on a directed path from `supp(α) ⊆ supp(β)` to `w₀`
  obtain ⟨v₀, hv₀α, hreach⟩ := hroute w₀
  have hv₀β : (1 : ℤ) ≤ β v₀ := by
    have := hαnn v₀
    have := hαβx v₀
    omega
  have hnP : ¬ ∃ y : G.NonSink, y.1 = w₀.1 ∧ 1 ≤ β y := by
    rintro ⟨y, hy, hle⟩
    have hyw : y = w₀ := Subtype.ext hy
    subst hyw
    omega
  obtain ⟨u, u', hadj, ⟨uN, huN, hβuN⟩, hnPu', hreach'⟩ :=
    G.exists_adj_of_reaches (fun x => ∃ y : G.NonSink, y.1 = x ∧ 1 ≤ β y) hreach ⟨v₀, rfl, hv₀β⟩ hnP
  subst huN
  have hu'ne : G.deg u' ≠ 0 := by
    intro h0
    have he : w₀.1 = u' := G.eq_of_reaches_of_isSink h0 hreach'
    apply w₀.2
    rw [he]
    exact h0
  obtain ⟨u'N, hu'N⟩ : ∃ y : G.NonSink, y.1 = u' := ⟨⟨u', hu'ne⟩, rfl⟩
  subst hu'N
  have hβu'N : β u'N = 0 := by
    have hnle : ¬ (1 : ℤ) ≤ β u'N := fun hle => hnPu' ⟨u'N, rfl, hle⟩
    have := hβnn u'N
    omega
  have hne : u'N ≠ uN := by
    intro h
    rw [h] at hβu'N
    omega
  have hadjpos : 1 ≤ G.adj uN.1 u'N.1 := by
    obtain ⟨i, hi⟩ := hadj
    unfold Digraph.adj
    exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩
  -- toppling `v` once in `σ + (deg(v) + 1) β` gives `σ + β'` with `β' ≥ β`, `β'(w) ≥ 1`, `(σ + β')° = σ`
  obtain ⟨β', hββ', hst', hβ'u'⟩ := G.exists_le_of_topple_route hs hσ hβ0 hst uN u'N hβuN hne hβu'N hadjpos
  -- the support of `β'` strictly contains that of `β`, and `β' ≥ α`: this contradicts the choice of `β`
  have hsub : Finset.univ.filter (fun w : G.NonSink => β w ≠ 0) ⊆
      Finset.univ.filter (fun w : G.NonSink => β' w ≠ 0) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have h1 : β x ≤ β' x := Pi.le_def.1 hββ' x
    have h2 : (0 : ℤ) ≤ β x := hβnn x
    omega
  have hgt : (Finset.univ.filter (fun w : G.NonSink => β w ≠ 0)).card <
      (Finset.univ.filter (fun w : G.NonSink => β' w ≠ 0)).card :=
    Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
      ⟨u'N, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, fun hm => by
        have := (Finset.mem_filter.1 hm).2
        omega⟩)
  have := hmax β' (le_trans hαβ hββ') hst'
  omega

/-- `l.route-grains`, library form. -/
theorem isRecurrent_of_route [Fintype V] {s : V} (hs : G.IsGlobalSink s) {σ α : G.Sandpile} (hσ : 0 ≤ σ)
    (hα : 0 ≤ α) (h : G.StabilizesTo (σ + α) σ)
    (hroute : ∀ w : G.NonSink, ∃ v : G.NonSink, α v ≠ 0 ∧ G.Reaches v.1 w.1) : G.IsRecurrent σ := by
  obtain ⟨β, _, hst, hpos⟩ := G.exists_one_le_of_route hs hσ hα h hroute
  exact G.isRecurrent_of_one_le hpos hst

end LaplacianGrowth.Digraph
