import LaplacianGrowth.Rotor.RoutingExists
import LaplacianGrowth.Rotor.Acyclic

/-!
# Adding the edge `s → v` (proof of `l.bij`, `chapter-rotor-basic.tex` lines 407-417)

`Ĝ := G.addSinkEdge s v` gives the sink `s` a single out-edge, to `v`. A rotor configuration `ρ` on `G` (rotors on `V ∖ {s}`)
extends to `ext ρ` on `Ĝ` (rotors everywhere). Rotor walk on `Ĝ` from `(ext ρ, s)` first steps to `v` and then follows the
rotor walk on `G` from `(ρ, v)` until it returns to `s`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- `G` with one new out-edge at `s`, pointing to `v` (the old out-edges of `s`, if any, are dropped). -/
def addSinkEdge (s v : V) : Digraph V where
  deg u := if u = s then 1 else G.deg u
  head u i := if h : u = s then v else G.head u ⟨i.1, by simpa [h] using i.2⟩

/-- Extend rotors on `V ∖ {s}` to `Ĝ` by putting the rotor of `s` on its only edge. -/
def extRotor {s v : V} (ρ : G.RotorConfig {s}) : (G.addSinkEdge s v).RotorConfig (∅ : Set V) :=
  fun u => if h : u.1 = s then ⟨0, by simp [addSinkEdge, h]⟩ else
    Fin.cast (by simp [addSinkEdge, h]) (ρ ⟨u.1, by simpa using h⟩)

/-- A rotor on a vertex of out-degree one never moves. -/
theorem finRotate_eq_self_of_deg_one {m : ℕ} (hm : m = 1) (a : Fin m) : finRotate m a = a := by
  subst hm
  exact Subsingleton.elim _ _

theorem addSinkEdge_deg_of_ne {s v x : V} (hx : x ≠ s) : (G.addSinkEdge s v).deg x = G.deg x := by
  simp [addSinkEdge, hx]

theorem addSinkEdge_deg_self (s v : V) : (G.addSinkEdge s v).deg s = 1 := by
  simp [addSinkEdge]

theorem addSinkEdge_head_of_ne {s v x : V} (hx : x ≠ s) (i : Fin ((G.addSinkEdge s v).deg x)) :
    (G.addSinkEdge s v).head x i = G.head x ⟨i.1, by simpa [addSinkEdge, hx] using i.2⟩ := by
  simp [addSinkEdge, hx]

theorem addSinkEdge_head_self (s v : V) (i : Fin ((G.addSinkEdge s v).deg s)) :
    (G.addSinkEdge s v).head s i = v := by
  simp [addSinkEdge]

/-- The rotor of `s` in `Ĝ` has one edge, so advancing it does nothing. -/
theorem advance_extRotor_sink {s v : V} (ρ : G.RotorConfig {s}) :
    (G.addSinkEdge s v).advance (G.extRotor (v := v) ρ) ⟨s, Set.notMem_empty s⟩ = G.extRotor (v := v) ρ := by
  funext u
  simp only [advance]
  split_ifs with hu
  · have hus : u.1 = s := congrArg Subtype.val hu
    exact finRotate_eq_self_of_deg_one (by rw [hus]; exact addSinkEdge_deg_self G s v) _
  · rfl

/-- Away from `s`, the extended rotor is the rotor of `G`, cast along the degree equality. -/
theorem extRotor_apply_of_ne {s v : V} (ρ : G.RotorConfig {s}) (u : {u : V // u ∉ (∅ : Set V)}) (hu : u.1 ≠ s) :
    G.extRotor (v := v) ρ u = Fin.cast (addSinkEdge_deg_of_ne G hu).symm
      (ρ ⟨u.1, fun h => hu (Set.mem_singleton_iff.mp h)⟩) := by
  simp only [extRotor, dif_neg hu]

/-- One step of `Ĝ` from a vertex `x ≠ s` is one step of `G` on the rotors on `V ∖ {s}`, with the extended rotors. -/
theorem walkStep_addSinkEdge_step {s v : V} (p : G.RotorConfig {s} × V) (hp : p.2 ≠ s) :
    (G.addSinkEdge s v).walkStep (G.extRotor (v := v) p.1, p.2) =
      (G.extRotor (v := v) (G.walkStep p).1, (G.walkStep p).2) := by
  have hx : p.2 ∉ ({s} : Set V) := fun h => hp (Set.mem_singleton_iff.mp h)
  have hadv : (G.addSinkEdge s v).advance (G.extRotor (v := v) p.1) ⟨p.2, Set.notMem_empty _⟩ =
      G.extRotor (v := v) (G.advance p.1 ⟨p.2, hx⟩) := by
    funext ⟨a, ha⟩
    simp only [advance]
    by_cases hau : a = p.2
    · subst hau
      rw [if_pos rfl, extRotor_apply_of_ne G _ ⟨p.2, ha⟩ hp, extRotor_apply_of_ne G _ ⟨p.2, ha⟩ hp]
      simp only [advance, ↓reduceIte]
      exact finRotate_cast _ _
    · have hne : (⟨a, ha⟩ : {u : V // u ∉ (∅ : Set V)}) ≠ ⟨p.2, Set.notMem_empty _⟩ :=
        fun h => hau (congrArg Subtype.val h)
      rw [if_neg hne]
      by_cases has : a = s
      · simp only [extRotor, dif_pos has]
      · rw [extRotor_apply_of_ne G _ ⟨a, ha⟩ has, extRotor_apply_of_ne G _ ⟨a, ha⟩ has]
        simp only [advance, Subtype.mk.injEq, hau, ↓reduceIte]
  rw [walkStep_eq_of_mem (G.addSinkEdge s v) _ (Set.notMem_empty _), walkStep_eq_of_mem G p hx]
  dsimp only
  refine Prod.ext hadv ?_
  dsimp only
  rw [hadv, addSinkEdge_head_of_ne G hp, extRotor_apply_of_ne G _ ⟨p.2, Set.notMem_empty _⟩ hp]
  rfl

/-- Walk correspondence: while the `G`-walk from `(ρ, v)` stays outside `s`, the `Ĝ`-walk from `(ext ρ, s)` is one step ahead
of it, with extended rotors. -/
theorem walkStep_addSinkEdge_iterate {s v : V} (_hv : v ≠ s) (ρ : G.RotorConfig {s}) (n : ℕ)
    (hn : ∀ k < n, (G.walkStep^[k] (ρ, v)).2 ≠ s) :
    (G.addSinkEdge s v).walkStep^[n + 1] (G.extRotor (v := v) ρ, s) =
      (G.extRotor (v := v) (G.walkStep^[n] (ρ, v)).1, (G.walkStep^[n] (ρ, v)).2) := by
  induction n with
  | zero =>
    rw [zero_add, Function.iterate_one, Function.iterate_zero_apply, walkStep_eq_of_mem (G.addSinkEdge s v) _
      (Set.notMem_empty s), advance_extRotor_sink, addSinkEdge_head_self]
  | succ n ih =>
    have hn' : ∀ k < n, (G.walkStep^[k] (ρ, v)).2 ≠ s := fun k hk => hn k (by omega)
    rw [Function.iterate_succ_apply' (f := (G.addSinkEdge s v).walkStep), ih hn',
      Function.iterate_succ_apply' (f := G.walkStep)]
    exact G.walkStep_addSinkEdge_step (G.walkStep^[n] (ρ, v)) (hn n (Nat.lt_succ_self n))

/-- Routing one particle from `v` ends at the rotors of the `G`-walk at its first visit to `s`. -/
theorem routesTo_single_of_walk {s v : V} (ρ : G.RotorConfig {s}) (n : ℕ) (hns : (G.walkStep^[n] (ρ, v)).2 = s)
    (hn : ∀ k < n, (G.walkStep^[k] (ρ, v)).2 ≠ s) (_hv : v ≠ s) :
    G.RoutesTo (Pi.single v 1) ρ (G.walkStep^[n] (ρ, v)).1 := by
  unfold RoutesTo
  have hx1 : 1 ≤ (⟨Pi.single v 1, ρ⟩ : G.PRState {s}).σ v := by simp
  have hn' : ∀ k < n, (G.walkStep^[k] ((⟨Pi.single v 1, ρ⟩ : G.PRState {s}).ρ, v)).2 ∉ ({s} : Set V) :=
    fun k hk h => hn k hk (Set.mem_singleton_iff.mp h)
  obtain ⟨l, hl, hact⟩ := G.exists_isLegalAct_walk ⟨Pi.single v 1, ρ⟩ v hx1 n hn'
  refine ⟨l, hl, ?_, congrArg PRState.ρ hact⟩
  rw [hact]
  unfold PRState.IsStable
  intro w hw
  have hws : w ≠ s := by simpa using hw
  simp [hns, hws]

end LaplacianGrowth.Digraph
