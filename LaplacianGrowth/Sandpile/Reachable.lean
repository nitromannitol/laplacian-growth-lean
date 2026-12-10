import LaplacianGrowth.Sandpile.RouteGrains

/-!
# Recurrence and reachability (`l.eq`)

`chapter-sandpile.tex` (pin `65beea4`): the remark that a recurrent sandpile is reachable from every sandpile (lines
972-981) and `l.eq` (statement lines 1031-1043, proof lines 1045-1060).
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- A path avoiding `s` is in particular a path in `G`. -/
theorem reaches_of_reachesAvoiding {s v w : V} (h : G.ReachesAvoiding s v w) : G.Reaches v w := by
  unfold ReachesAvoiding at h
  unfold Reaches
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail hbc.1

/-- A sandpile is recurrent iff it is reachable from every sandpile (pin `65beea4` lines 972-981). -/
theorem isRecurrent_iff_forall_reachableFrom [Fintype G.NonSink] (σ : G.Sandpile) :
    G.IsRecurrent σ ↔ ∀ ξ, G.ReachableFrom ξ σ := by
  constructor
  · rintro ⟨hst, hacc⟩ ξ
    obtain ⟨β, hβ, l, hl, heq⟩ := G.exists_of_reflTransGen (hacc ξ)
    exact ⟨β, hβ, l, hl, hst, heq⟩
  · intro H
    obtain ⟨_, _, _, _, hs0, _⟩ := H 0
    refine ⟨hs0, ?_⟩
    intro τ
    obtain ⟨β, hβ, l, hl, _, heq⟩ := H τ
    have h1 := G.reflTransGen_add τ β hβ
    have h2 := G.reflTransGen_toppleList (τ + β) l hl
    rw [heq] at h2
    exact h1.trans h2

/-- Stabilizing in two stages: `η° = τ` and `(τ + ξ)° = ρ` with `ξ ≥ 0` give `(η + ξ)° = ρ`. -/
theorem stabilizesTo_add_of_stabilizesTo {η τ ξ ρ : G.Sandpile} (h₁ : G.StabilizesTo η τ) (hξ : 0 ≤ ξ)
    (h₂ : G.StabilizesTo (τ + ξ) ρ) : G.StabilizesTo (η + ξ) ρ := by
  obtain ⟨l₁, hl₁, _, rfl⟩ := h₁
  obtain ⟨l₂, hl₂, hs₂, heq₂⟩ := h₂
  refine ⟨l₁ ++ l₂, ?_, hs₂, ?_⟩
  · rw [isLegal_append]
    exact ⟨isLegal_add_of_nonneg G η ξ hξ l₁ hl₁, by rw [toppleList_add]; exact hl₂⟩
  · rw [toppleList_append, toppleList_add]
    exact heq₂

/-- `(σ + a)° = σ` and `(σ + b)° = σ` with `a, b ≥ 0` give `(σ + (a + b))° = σ`. -/
theorem stabilizesTo_add_add {σ a b : G.Sandpile} (_ha : 0 ≤ a) (hb : 0 ≤ b) (h₁ : G.StabilizesTo (σ + a) σ)
    (h₂ : G.StabilizesTo (σ + b) σ) : G.StabilizesTo (σ + (a + b)) σ := by
  have h := G.stabilizesTo_add_of_stabilizesTo h₁ hb h₂
  rw [add_assoc] at h
  exact h

/-- Mutual reachability in `G ∖ s` (paths avoiding `s` both ways): its classes are the strongly connected components of
`G ∖ s` (`chapter-sandpile.tex`, pin `65beea4`, lines 983-986). -/
def sccSetoid (s : V) : Setoid G.NonSink where
  r w w' := G.ReachesAvoiding s w.1 w'.1 ∧ G.ReachesAvoiding s w'.1 w.1
  iseqv := ⟨fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩, fun h => ⟨h.2, h.1⟩,
    fun h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩⟩

/-- `l.eq`, library form; the proof of `chapter-sandpile.tex` (pin `65beea4`) lines 1045-1060, as printed.
Lines 1046-1048: (1) ⇒ (2) ⇒ (3) ⇒ (4), since a recurrent sandpile is reachable from every sandpile.
Lines 1050-1054: in each strongly connected component `c` of `G ∖ s` (a class of `sccSetoid`, item (4) applied to a
vertex of `c`) choose `v` and `ξ_v ≥ 0` with `(E_v(σ) + ξ_v)° = σ`, where `E_v(σ) = (σ + δ_v)°` exists by
`l.finite-sandpile-stabilizes` (`stabilizes_of_nonneg_of_finite`); by the abelian property `(σ + δ_v + ξ_v)° = σ`
(`stabilizesTo_add_of_stabilizesTo`, FILL: the two-stage stabilization of the proof of `l.com`, lines 353-362).
Lines 1054-1056: `α` is the sum of `δ_v + ξ_v` over the chosen vertices, one per component, and repeated stabilization
gives `(σ + α)° = σ` (`stabilizesTo_add_add`). Lines 1056-1059: `α` is nonzero at the chosen vertex of each component,
so every non-sink vertex is reached by a directed path from `supp α`; by `l.route-grains` (`isRecurrent_of_route`),
`σ` is recurrent. -/
theorem isRecurrent_tfae [Fintype V] {s : V} (hs : G.IsGlobalSink s) (σ : G.Sandpile) (hσ : 0 ≤ σ) :
    List.TFAE
      [G.IsRecurrent σ,
       ∀ ξ, G.ReachableFrom σ ξ → G.ReachableFrom ξ σ,
       ∀ (v : G.NonSink) (τ : G.Sandpile), G.StabilizesTo (σ + Pi.single v 1) τ → G.ReachableFrom τ σ,
       ∀ w : G.NonSink, ∃ v : G.NonSink, G.ReachesAvoiding s v.1 w.1 ∧ G.ReachesAvoiding s w.1 v.1 ∧
         ∀ τ : G.Sandpile, G.StabilizesTo (σ + Pi.single v 1) τ → G.ReachableFrom τ σ] := by
  tfae_have 1 → 2 := fun h ξ _ => (G.isRecurrent_iff_forall_reachableFrom σ).1 h ξ
  tfae_have 2 → 3 := fun H v τ hτ => H τ ⟨Pi.single v 1, by simp, hτ⟩
  tfae_have 3 → 4 := fun H w => ⟨w, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, H w⟩
  tfae_have 4 → 1 := by
    intro H4
    classical
    -- in each strongly connected component `c`: a vertex `v` and `a = δ_v + ξ_v ≥ 0` with `(σ + a)° = σ`
    have hA : ∀ c : Quotient (G.sccSetoid s), ∃ v : G.NonSink, G.ReachesAvoiding s v.1 c.out.1 ∧
        ∃ a : G.Sandpile, 0 ≤ a ∧ G.StabilizesTo (σ + a) σ ∧ 1 ≤ a v := by
      intro c
      obtain ⟨v, hvw, _, hH⟩ := H4 c.out
      -- `E_v(σ) = (σ + δ_v)°`, by `l.finite-sandpile-stabilizes`
      have hδ : (0 : G.Sandpile) ≤ Pi.single v 1 := by simp
      obtain ⟨τ, hτ⟩ := (G.stabilizes_iff_exists_stabilizesTo (σ + Pi.single v 1)).1
        (G.stabilizes_of_nonneg_of_finite hs (σ + Pi.single v 1) (add_nonneg hσ hδ) (Set.toFinite _))
      obtain ⟨ξ, hξ, hξst⟩ := hH τ hτ
      have hξv : (0 : ℤ) ≤ ξ v := Pi.le_def.1 hξ v
      refine ⟨v, hvw, Pi.single v 1 + ξ, add_nonneg hδ hξ, ?_, ?_⟩
      · -- the abelian property: `(σ + δ_v + ξ_v)° = σ`
        rw [← add_assoc]
        exact G.stabilizesTo_add_of_stabilizesTo hτ hξ hξst
      · simp only [Pi.add_apply, Pi.single_eq_same]
        linarith
    choose v hv a ha0 hast ha1 using hA
    have hstab : G.IsStable σ := by
      intro x
      obtain ⟨_, _, hs', _⟩ := hast (Quotient.mk (G.sccSetoid s) x)
      exact hs' x
    -- repeated stabilization: `(σ + α)° = σ` for `α` the sum over the components
    have hsum : ∀ S : Finset (Quotient (G.sccSetoid s)), G.StabilizesTo (σ + ∑ c ∈ S, a c) σ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, add_zero]
        exact ⟨[], isLegal_nil G _, hstab, rfl⟩
      | insert x S hx ih =>
        rw [Finset.sum_insert hx]
        exact G.stabilizesTo_add_add (ha0 x) (Finset.sum_nonneg fun w _ => ha0 w) (hast x) ih
    have hα : (0 : G.Sandpile) ≤ ∑ c, a c := Finset.sum_nonneg fun c _ => ha0 c
    -- `l.route-grains`
    refine G.isRecurrent_of_route hs hσ hα (hsum Finset.univ) ?_
    intro w
    -- `w` lies in the component `c` of `w`, whose chosen vertex `v c` reaches `w`
    have hout : Quotient.mk (G.sccSetoid s) (Quotient.mk (G.sccSetoid s) w).out = Quotient.mk (G.sccSetoid s) w :=
      Quotient.out_eq _
    obtain ⟨hw1, _⟩ : G.ReachesAvoiding s (Quotient.mk (G.sccSetoid s) w).out.1 w.1 ∧
        G.ReachesAvoiding s w.1 (Quotient.mk (G.sccSetoid s) w).out.1 := Quotient.exact hout
    refine ⟨v (Quotient.mk _ w), ?_, G.reaches_of_reachesAvoiding ((hv _).trans hw1)⟩
    rw [Finset.sum_apply]
    have h1 : a (Quotient.mk _ w) (v (Quotient.mk _ w)) ≤ ∑ c, a c (v (Quotient.mk _ w)) :=
      Finset.single_le_sum (f := fun c => a c (v (Quotient.mk _ w))) (fun c _ => Pi.le_def.1 (ha0 c) _)
        (Finset.mem_univ _)
    have h2 := ha1 (Quotient.mk _ w)
    omega
  tfae_finish

end LaplacianGrowth.Digraph
