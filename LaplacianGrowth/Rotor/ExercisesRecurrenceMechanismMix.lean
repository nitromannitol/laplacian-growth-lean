import LaplacianGrowth.Rotor.ExercisesRecurrenceMechanism

/-!
# Recurrence under a change of the mechanism at finitely many vertices (`x.fin.rotormechanism.differ`)

`chapter-solutions.tex`, lines 5102-5103: "Since finitely many changes can be made one vertex at a time, it suffices to
consider mechanisms that differ only at one vertex `v`." The intermediate mechanism `mixAt G G' v` is that of `G` at `v`
and that of `G'` elsewhere.
-/

namespace LaplacianGrowth.ExercisesRecurrence

open LaplacianGrowth Digraph

variable {V : Type*} [DecidableEq V]

/-- FILL (the text does not construct it): the intermediate mechanism of lines 5102-5103, that of `G` at `v` and of `G'` at
every other vertex. -/
def mixAt (G G' : Digraph V) (v : V) : Digraph V where
  deg u := if u = v then G.deg u else G'.deg u
  head u i := if h : u = v then G.head u (Fin.cast (if_pos h) i) else G'.head u (Fin.cast (if_neg h) i)

theorem mixAt_deg_pos (G G' : Digraph V) (v u : V) (h : u = v) : (mixAt G G' v).deg u = G.deg u := if_pos h

theorem mixAt_deg_neg (G G' : Digraph V) (v u : V) (h : ¬ u = v) : (mixAt G G' v).deg u = G'.deg u := if_neg h

theorem mixAt_head_pos (G G' : Digraph V) (v u : V) (h : u = v) (i : Fin ((mixAt G G' v).deg u)) :
    (mixAt G G' v).head u i = G.head u (Fin.cast (mixAt_deg_pos G G' v u h) i) := dif_pos h

theorem mixAt_head_neg (G G' : Digraph V) (v u : V) (h : ¬ u = v) (i : Fin ((mixAt G G' v).deg u)) :
    (mixAt G G' v).head u i = G'.head u (Fin.cast (mixAt_deg_neg G G' v u h) i) := dif_neg h

theorem mixAt_isSimple (G G' : Digraph V) (hs : G.IsSimple) (hs' : G'.IsSimple) (v : V) : (mixAt G G' v).IsSimple := by
  refine ⟨fun u i => ?_, fun u i j hij => ?_⟩
  · by_cases h : u = v
    · rw [mixAt_head_pos G G' v u h]
      exact hs.1 u _
    · rw [mixAt_head_neg G G' v u h]
      exact hs'.1 u _
  · by_cases h : u = v
    · rw [mixAt_head_pos G G' v u h, mixAt_head_pos G G' v u h] at hij
      exact Fin.cast_injective _ (hs.2 u hij)
    · rw [mixAt_head_neg G G' v u h, mixAt_head_neg G G' v u h] at hij
      exact Fin.cast_injective _ (hs'.2 u hij)

theorem mixAt_adj (G G' : Digraph V) (hadj : ∀ a b, G.Adj a b ↔ G'.Adj a b) (v a b : V) :
    G.Adj a b ↔ (mixAt G G' v).Adj a b := by
  by_cases h : a = v
  · constructor
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast (mixAt_deg_pos G G' v a h).symm i, by rw [mixAt_head_pos G G' v a h, Fin.cast_cast, Fin.cast_eq_self, hi]⟩
    · rintro ⟨i, hi⟩
      rw [mixAt_head_pos G G' v a h] at hi
      exact ⟨_, hi⟩
  · rw [hadj a b]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast (mixAt_deg_neg G G' v a h).symm i, by rw [mixAt_head_neg G G' v a h, Fin.cast_cast, Fin.cast_eq_self, hi]⟩
    · rintro ⟨i, hi⟩
      rw [mixAt_head_neg G G' v a h] at hi
      exact ⟨_, hi⟩

/-- The mechanisms of `G` and `mixAt G G' v` agree at `v`, and elsewhere wherever those of `G` and `G'` agree. -/
theorem mechAgree_mixAt_left (G G' : Digraph V) (hs : G.IsSimple) (v w : V) (h : w ≠ v → MechAgree G G' w) :
    MechAgree G (mixAt G G' v) w := by
  intro i j hij
  by_cases hw : w = v
  · rw [mixAt_head_pos G G' v w hw] at hij
    rw [mixAt_head_pos G G' v w hw, ← Digraph.finRotate_cast, ← hs.2 w hij]
  · rw [mixAt_head_neg G G' v w hw] at hij
    rw [mixAt_head_neg G G' v w hw, ← Digraph.finRotate_cast]
    exact h hw i _ hij

/-- The mechanisms of `mixAt G G' v` and `G'` agree away from `v`. -/
theorem mechAgree_mixAt_right (G G' : Digraph V) (hs' : G'.IsSimple) (v w : V) (hw : w ≠ v) :
    MechAgree (mixAt G G' v) G' w := by
  intro i j hij
  rw [mixAt_head_neg G G' v w hw] at hij
  rw [mixAt_head_neg G G' v w hw, ← Digraph.finRotate_cast, hs'.2 w hij]

/-- The rotors of `G` at `v` and of `G'` elsewhere, on `mixAt G G' v`. -/
def mixRotor (G G' : Digraph V) (v : V) (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V)) :
    (mixAt G G' v).RotorConfig (∅ : Set V) := fun u =>
  if h : u.1 = v then Fin.cast (mixAt_deg_pos G G' v u.1 h).symm (ρ u)
  else Fin.cast (mixAt_deg_neg G G' v u.1 h).symm (ρ' u)

theorem mixRotor_head (G G' : Digraph V) (v : V) (ρ : G.RotorConfig (∅ : Set V)) (ρ' : G'.RotorConfig (∅ : Set V))
    (hρ : ∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u)) (u : {u : V // u ∉ (∅ : Set V)}) :
    (mixAt G G' v).head u.1 (mixRotor G G' v ρ ρ' u) = G.head u.1 (ρ u) ∧
      (mixAt G G' v).head u.1 (mixRotor G G' v ρ ρ' u) = G'.head u.1 (ρ' u) := by
  unfold mixRotor
  by_cases h : u.1 = v
  · rw [dif_pos h, mixAt_head_pos G G' v u.1 h, Fin.cast_cast, Fin.cast_eq_self]
    exact ⟨rfl, hρ u⟩
  · rw [dif_neg h, mixAt_head_neg G G' v u.1 h, Fin.cast_cast, Fin.cast_eq_self]
    exact ⟨(hρ u).symm, rfl⟩

/-- Book lines 5102-5103, by induction on the finite set `D` outside which the mechanisms agree: change the mechanism
at one vertex of `D` (`isRecurrentWalk_of_mechAgree_off`), then at the others. -/
theorem isRecurrentWalk_of_mechAgree_finset (G : Digraph V) (hs : G.IsSimple) (hc : G.IsStronglyConnected)
    (ρ : G.RotorConfig (∅ : Set V)) (D : Finset V) :
    ∀ (G' : Digraph V) (ρ' : G'.RotorConfig (∅ : Set V)), G'.IsSimple → (∀ a b, G.Adj a b ↔ G'.Adj a b) →
      (∀ w, w ∉ D → MechAgree G G' w) → (∀ u, G.head u.1 (ρ u) = G'.head u.1 (ρ' u)) →
      ∀ x, G.IsRecurrentWalk ρ x → G'.IsRecurrentWalk ρ' x := by
  induction D using Finset.induction_on with
  | empty =>
    intro G' ρ' hs' hadj hag hρ x hx
    exact isRecurrentWalk_of_mechAgree_off G G' hs hs' hadj hc x (fun w _ => hag w (Finset.notMem_empty w))
      ρ ρ' hρ x hx
  | @insert v D hvD ih =>
    intro G' ρ' hs' hadj hag hρ x hx
    have hM := ih (mixAt G G' v) (mixRotor G G' v ρ ρ') (mixAt_isSimple G G' hs hs' v) (mixAt_adj G G' hadj v)
      (fun w hw => mechAgree_mixAt_left G G' hs v w
        (fun hwv => hag w (by rw [Finset.mem_insert, not_or]; exact ⟨hwv, hw⟩)))
      (fun u => (mixRotor_head G G' v ρ ρ' hρ u).1.symm) x hx
    have hadjM : ∀ a b, (mixAt G G' v).Adj a b ↔ G'.Adj a b := fun a b => (mixAt_adj G G' hadj v a b).symm.trans (hadj a b)
    exact isRecurrentWalk_of_mechAgree_off (mixAt G G' v) G' (mixAt_isSimple G G' hs hs' v) hs' hadjM
      (isStronglyConnected_of_adj_iff G _ (mixAt_adj G G' hadj v) hc) v
      (fun w hw => mechAgree_mixAt_right G G' hs' v w hw) _ ρ' (fun u => (mixRotor_head G G' v ρ ρ' hρ u).2) x hM

end LaplacianGrowth.ExercisesRecurrence
