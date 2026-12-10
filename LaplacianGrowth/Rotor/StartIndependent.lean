import LaplacianGrowth.Rotor.StartIndependentOrderA
import LaplacianGrowth.Rotor.SplitVertexAbsorb
import LaplacianGrowth.Rotor.LegalExtension

/-!
# Recurrence does not depend on the start (`l.rotor-recurrence-start-independent`)

`chapter-rotor-basic.tex`, lines 650-684. If the walk from `x` is recurrent and `y` is a neighbour of `x`, then for every
`m` the walk from `y` visits `x` at least `m` times. Split `x` into a source and an absorbing copy (`splitAt`), make the
vertices outside `S` next to `S` absorbing (`splitAbsorbing`), and compare two orders of routing `deg x + m` particles from
the source: one at a time (`exists_orderA`), and a full turn at the source followed by the particle at `y`, then the `m`
particles still at the source.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The initial state of the second order: `N` particles at the source `some x`, with the rotors `ρ` lifted to the split graph. -/
def startIndep_init (x : V) (S : Set V) (ρ : G.RotorConfig (∅ : Set V)) (N : ℕ) :
    (G.splitAt x).PRState (G.splitAbsorbing S) :=
  ⟨Pi.single (some x) N, G.liftRotor x (G.none_mem_splitAbsorbing S) ρ⟩

/-- No edge of the split graph enters the source `some x`: the source has no edge to itself. -/
theorem startIndep_adj_self (x : V) : (G.splitAt x).adj (some x) (some x) = 0 := by
  unfold adj
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  show ¬ (if G.head x i = x then none else some (G.head x i)) = some x
  split_ifs with h <;> simp [h]

/-- The walk from `y` after `t + n` steps, when it is at `x` at time `t`, is the walk from `x` with the rotors at time `t`. -/
theorem startIndep_iterate_eq (ρ : G.RotorConfig (∅ : Set V)) (y x : V) (t n : ℕ) (hwt : G.rotorWalk ρ y t = x) :
    (G.walkStep^[t + n] (ρ, y)).1 = (G.walkStep^[n] ((G.walkStep^[t] (ρ, y)).1, x)).1 := by
  have hp : G.walkStep^[t] (ρ, y) = ((G.walkStep^[t] (ρ, y)).1, x) := Prod.ext rfl hwt
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact congrArg (fun p => (G.walkStep^[n] p).1) hp

/-- The time `T` of the `N`-th return of a recurrent walk to its start. -/
theorem exists_time_of_returns (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (x : V)
    (hx : G.IsRecurrentWalk ρ x) (N : ℕ) (hN : 1 ≤ N) :
    ∃ T, ((Finset.range (T + 1)).filter (fun t => 1 ≤ t ∧ G.rotorWalk ρ x t = x)).card = N ∧ G.rotorWalk ρ x T = x := by
  have hinf : (setOf (fun t => 1 ≤ t ∧ G.rotorWalk ρ x t = x)).Infinite := by
    refine ((G.infinite_visits_of_isRecurrentWalk hc ρ x hx x).sdiff (Set.finite_singleton 0)).mono ?_
    intro t ht
    show 1 ≤ t ∧ G.rotorWalk ρ x t = x
    exact ⟨Nat.one_le_iff_ne_zero.2 (fun h => ht.2 (Set.mem_singleton_iff.2 h)), ht.1⟩
  have hP := Nat.nth_mem_of_infinite hinf (N - 1)
  refine ⟨Nat.nth (fun t => 1 ≤ t ∧ G.rotorWalk ρ x t = x) (N - 1), ?_, hP.2⟩
  rw [← Nat.count_eq_card_filter_range,
    (Nat.count_succ_eq_succ_count_iff (p := fun t => 1 ≤ t ∧ G.rotorWalk ρ x t = x)).2 hP,
    Nat.count_nth_of_infinite hinf (N - 1)]
  omega

/-- DIFFERENCE OF FORM (E-009): l.abelian-rotor applied in its
library form, which needs no finite vertex set; the book's implicit restriction to the finite digraph spanned by S, its
neighbours and the two copies of x (lines 678-679, pin 65beea4) is therefore not made.

One route of the second order (book lines 675-679, pin 65beea4). From a state reached legally from `s₀`, from which order A ends
with all `N` particles at `none`, with rotors lifted from `ρ'` and a particle at `some v`: routing that particle until it is
absorbed is legal, it is absorbed at `none` (by the abelian property), and the route is the walk in `G` from `v` up to its
first visit to `x`, at a time `n ≥ 1`. -/
theorem startIndep_route (x : V) (S : Set V) (s₀ : (G.splitAt x).PRState (G.splitAbsorbing S))
    (lA ys : List {u : Option V // u ∉ G.splitAbsorbing S}) (N : ℕ) (hlA : (G.splitAt x).IsLegalAct s₀ lA)
    (hA : ((G.splitAt x).actuateList s₀ lA).σ = Pi.single none N) (hys : (G.splitAt x).IsLegalAct s₀ ys)
    (ρ' : G.RotorConfig (∅ : Set V))
    (hρ : ((G.splitAt x).actuateList s₀ ys).ρ = G.liftRotor x (G.none_mem_splitAbsorbing S) ρ') (v : V)
    (hv : 1 ≤ ((G.splitAt x).actuateList s₀ ys).σ (some v)) :
    ∃ n l, 1 ≤ n ∧ G.rotorWalk ρ' v n = x ∧ (G.splitAt x).IsLegalAct s₀ (ys ++ l) ∧
      (G.splitAt x).actuateList s₀ (ys ++ l) =
        ⟨((G.splitAt x).actuateList s₀ ys).σ - Pi.single (some v) 1 + Pi.single none 1,
          G.liftRotor x (G.none_mem_splitAbsorbing S) (G.walkStep^[n] (ρ', v)).1⟩ := by
  classical
  have hZ : none ∈ G.splitAbsorbing S := G.none_mem_splitAbsorbing S
  -- the final state of `lA` is stable: all its particles are at `none`
  have hst : ((G.splitAt x).actuateList s₀ lA).IsStable := by
    intro u hu
    rw [hA, Pi.single_apply]
    split_ifs with h
    · subst h
      exact absurd hZ hu
    · rfl
  have hex : ∃ n, ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some v)).2 ∈
      G.splitAbsorbing S :=
    (G.splitAt x).exists_walkStep_mem_of_isStable s₀ lA ys hlA hst hys (some v) hv
  -- `n` is the first time the particle at `some v` is absorbed
  obtain ⟨n, hPn, hmin⟩ : ∃ n, ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some v)).2 ∈
      G.splitAbsorbing S ∧ ∀ k < n,
        ((G.splitAt x).walkStep^[k] (((G.splitAt x).actuateList s₀ ys).ρ, some v)).2 ∉ G.splitAbsorbing S :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  obtain ⟨l, -, hl, hlst⟩ :=
    (G.splitAt x).exists_isLegalAct_walk_length ((G.splitAt x).actuateList s₀ ys) (some v) hv n hmin
  have hleg : (G.splitAt x).IsLegalAct s₀ (ys ++ l) :=
    ((G.splitAt x).isLegalAct_append s₀ ys l).2 ⟨hys, hl⟩
  have hfull : (G.splitAt x).actuateList s₀ (ys ++ l) =
      (G.splitAt x).actuateList ((G.splitAt x).actuateList s₀ ys) l :=
    (G.splitAt x).actuateList_append s₀ ys l
  -- the particle is still there at the end, at the absorbing vertex `z`; by the abelian property `z = none`
  have hzle : 1 ≤ ((G.splitAt x).actuateList s₀ (ys ++ l)).σ
      ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some v)).2 := by
    rw [hfull, hlst]
    dsimp only
    rw [Pi.add_apply, Pi.single_eq_same]
    omega
  have hzn : ((G.splitAt x).walkStep^[n] (((G.splitAt x).actuateList s₀ ys).ρ, some v)).2 = none := by
    have h1 := (G.splitAt x).one_le_sigma_of_isLegalAct_of_isStable s₀ lA (ys ++ l) hlA hst hleg hPn hzle
    rw [hA] at h1
    by_contra hne
    rw [Pi.single_apply, if_neg hne] at h1
    omega
  -- the route from `some v` is the walk in `G`, with the rotors lifted from `ρ'`
  have hρ' : ∀ k < n, ((G.splitAt x).walkStep^[k] (G.liftRotor x hZ ρ', some v)).2 ∉ G.splitAbsorbing S := by
    intro k hk
    have h := hmin k hk
    rw [hρ] at h
    exact h
  have hnone : ((G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ', some v)).2 = none := by
    rw [← hρ]
    exact hzn
  obtain ⟨h1n, hwx, -, hstate⟩ := G.walkStep_splitAt_first_absorb x hZ ρ' v n hρ' hnone
  have hB : ((G.splitAt x).walkStep^[n] (G.liftRotor x hZ ρ', some v)).1 =
      G.liftRotor x hZ (G.walkStep^[n] (ρ', v)).1 :=
    congrArg Prod.fst hstate
  refine ⟨n, l, h1n, hwx, hleg, ?_⟩
  rw [hfull, hlst, hzn, hρ, hB]

/-- Claim (book lines 672-683): for every `k ≤ m`, a legal route from the initial state (the full turn at the source, the
particle at `y` routed until it returns to `x`, then `k` of the `m` particles still at the source routed one at a time)
ends with `k` more visits of the walk from `y` to `x` counted up to the current time, and `m - k` particles at the source. -/
theorem startIndep_claim (ρ : G.RotorConfig (∅ : Set V)) (x y : V) (S : Set V) (hxS : x ∈ S) (m : ℕ)
    (hxy : G.Adj x y) (hne : y ≠ x) (lA : List {u : Option V // u ∉ G.splitAbsorbing S})
    (hlA : (G.splitAt x).IsLegalAct (G.startIndep_init x S ρ (G.deg x + m)) lA)
    (hA : ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) lA).σ =
      Pi.single none (G.deg x + m)) :
    ∀ k, k ≤ m → ∃ ys t, (G.splitAt x).IsLegalAct (G.startIndep_init x S ρ (G.deg x + m)) ys ∧
      G.rotorWalk ρ y t = x ∧ k + 1 ≤ Nat.count (fun s => G.rotorWalk ρ y s = x) (t + 1) ∧
      ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) ys).ρ =
        G.liftRotor x (G.none_mem_splitAbsorbing S) (G.walkStep^[t] (ρ, y)).1 ∧
      ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) ys).σ (some x) = m - k := by
  have hZ : none ∈ G.splitAbsorbing S := G.none_mem_splitAbsorbing S
  have hsx : some x ∉ G.splitAbsorbing S := G.orderA_some_not_mem S x hxS
  have hne' : some y ≠ some x := fun h => hne (Option.some.inj h)
  have hσ0 : (G.startIndep_init x S ρ (G.deg x + m)).σ (some x) = G.deg x + m := by
    simp [startIndep_init]
  have hs0 : (G.startIndep_init x S ρ (G.deg x + m)).σ (some y) = 0 := by
    simp [startIndep_init, hne]
  have hturn : G.deg x ≤ (G.startIndep_init x S ρ (G.deg x + m)).σ (some x) := by
    rw [hσ0]
    omega
  -- the full turn: `deg x` particles at the source each take one step
  obtain ⟨l₁, hl₁⟩ : ∃ l₁ : List {w : Option V // w ∉ G.splitAbsorbing S},
      l₁ = List.replicate (G.deg x) ⟨some x, hsx⟩ := ⟨_, rfl⟩
  have hleg₁ : (G.splitAt x).IsLegalAct (G.startIndep_init x S ρ (G.deg x + m)) l₁ := by
    rw [hl₁]
    exact (G.splitAt x).isLegalAct_replicate_of_le _ ⟨some x, hsx⟩ (G.deg x) hturn
  -- the rotors at the source are unchanged, so the rotors are `liftRotor x hZ ρ`
  have hρ₁ : ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) l₁).ρ =
      G.liftRotor x hZ ρ := by
    rw [hl₁]
    exact (G.splitAt x).actuateList_replicate_deg_ρ _ ⟨some x, hsx⟩
  -- after the full turn, the source keeps `m` particles and `y` has one
  have hσ₁x : ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) l₁).σ (some x) = m := by
    have h := (G.splitAt x).actuateList_replicate_deg_σ (G.startIndep_init x S ρ (G.deg x + m))
      ⟨some x, hsx⟩ hturn (some x)
    rw [if_pos rfl, G.startIndep_adj_self x] at h
    have h' : (((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m))
        (List.replicate (G.deg x) ⟨some x, hsx⟩)).σ (some x) : ℤ) =
        ((G.startIndep_init x S ρ (G.deg x + m)).σ (some x) : ℤ) - (G.deg x : ℤ) + ((0 : ℕ) : ℤ) := h
    rw [hl₁]
    omega
  have hσ₁y : 1 ≤ ((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m)) l₁).σ (some y) := by
    have h := (G.splitAt x).actuateList_replicate_deg_σ (G.startIndep_init x S ρ (G.deg x + m))
      ⟨some x, hsx⟩ hturn (some y)
    rw [if_neg hne'] at h
    have h' : (((G.splitAt x).actuateList (G.startIndep_init x S ρ (G.deg x + m))
        (List.replicate (G.deg x) ⟨some x, hsx⟩)).σ (some y) : ℤ) =
        ((G.startIndep_init x S ρ (G.deg x + m)).σ (some y) : ℤ) - ((0 : ℕ) : ℤ) +
          (((G.splitAt x).adj (some x) (some y) : ℕ) : ℤ) := h
    have h1 := G.one_le_adj_splitAt x y hxy hne
    rw [hl₁]
    omega
  intro k
  induction k with
  | zero =>
    intro _
    -- the particle at `y` is routed until it returns to `x`
    obtain ⟨n, l, -, hwx, hleg, hst⟩ :=
      G.startIndep_route x S (G.startIndep_init x S ρ (G.deg x + m)) lA l₁ (G.deg x + m) hlA hA hleg₁ ρ hρ₁ y hσ₁y
    refine ⟨l₁ ++ l, n, hleg, hwx, ?_, congrArg (fun s => s.ρ) hst, ?_⟩
    · have hsucc := (Nat.count_succ_eq_succ_count_iff (p := fun s => G.rotorWalk ρ y s = x)).2 hwx
      omega
    · rw [hst]
      dsimp only
      have h2 : (Pi.single (some y) 1 : Option V → ℕ) (some x) = 0 := Pi.single_eq_of_ne hne'.symm 1
      have h3 : (Pi.single none 1 : Option V → ℕ) (some x) = 0 :=
        Pi.single_eq_of_ne (Option.some_ne_none x) 1
      rw [Pi.add_apply, Pi.sub_apply, h2, h3, hσ₁x]
      simp
  | succ k ih =>
    intro hk
    obtain ⟨ys, t, hys, hwt, hcount, hρt, hσt⟩ := ih (by omega)
    -- route one of the `m - k` particles still at the source, from `x` with the rotors at time `t`
    obtain ⟨n, l, hn1, hwx, hleg', hst'⟩ :=
      G.startIndep_route x S (G.startIndep_init x S ρ (G.deg x + m)) lA ys (G.deg x + m) hlA hA hys
        (G.walkStep^[t] (ρ, y)).1 hρt x (by rw [hσt]; omega)
    refine ⟨ys ++ l, t + n, hleg', ?_, ?_, ?_, ?_⟩
    · rw [G.rotorWalk_add ρ y t n, hwt]
      exact hwx
    · have hmono := Nat.count_monotone (fun s => G.rotorWalk ρ y s = x) (show t + 1 ≤ t + n by omega)
      have hpos : G.rotorWalk ρ y (t + n) = x := by
        rw [G.rotorWalk_add ρ y t n, hwt]
        exact hwx
      have hsucc := (Nat.count_succ_eq_succ_count_iff (p := fun s => G.rotorWalk ρ y s = x)).2 hpos
      omega
    · rw [hst']
      exact congrArg (G.liftRotor x hZ) (G.startIndep_iterate_eq ρ y x t n hwt).symm
    · rw [hst']
      dsimp only
      have h2 : (Pi.single (some x) 1 : Option V → ℕ) (some x) = 1 := Pi.single_eq_same _ _
      have h3 : (Pi.single none 1 : Option V → ℕ) (some x) = 0 :=
        Pi.single_eq_of_ne (Option.some_ne_none x) 1
      rw [Pi.add_apply, Pi.sub_apply, h2, h3, hσt]
      omega

/-- Book lines 659-683: if the walk from `x` is recurrent and `x → y` is an edge with `y ≠ x`, then for every `m` the walk
from `y` visits `x` at least `m` times. -/
theorem le_count_rotorWalk_of_adj (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (x y : V)
    (hx : G.IsRecurrentWalk ρ x) (hxy : G.Adj x y) (hne : y ≠ x) (m : ℕ) :
    ∃ T, m ≤ Nat.count (fun t => G.rotorWalk ρ y t = x) T := by
  have hdeg : 1 ≤ G.deg x := by
    obtain ⟨i, -⟩ := hxy
    have := Fin.pos i
    omega
  obtain ⟨T, hT, hTx⟩ := G.exists_time_of_returns hc ρ x hx (G.deg x + m) (by omega)
  obtain ⟨lA, hlA, hA⟩ := G.exists_orderA ρ x (G.deg x + m) T hT hTx (by omega)
  have hxS : x ∈ G.rotorRange ρ x T := ⟨0, Nat.zero_le _, rfl⟩
  obtain ⟨ys, t, -, -, hcount, -, -⟩ :=
    G.startIndep_claim ρ x y (G.rotorRange ρ x T) hxS m hxy hne lA hlA hA m le_rfl
  exact ⟨t + 1, by omega⟩

/-- Book lines 659-661: recurrence passes from `x` to each out-neighbour `y` of `x`. -/
theorem isRecurrentWalk_of_adj (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (x y : V)
    (hx : G.IsRecurrentWalk ρ x) (hxy : G.Adj x y) : G.IsRecurrentWalk ρ y := by
  by_cases hne : y = x
  · subst hne
    exact hx
  unfold IsRecurrentWalk
  refine ⟨x, ?_⟩
  intro hfin
  obtain ⟨T, hT⟩ := G.le_count_rotorWalk_of_adj hc ρ x y hx hxy hne (hfin.toFinset.card + 1)
  have hle := Nat.count_le_card hfin T
  omega

/-- `l.rotor-recurrence-start-independent` (line 651): on a strongly connected digraph, if the rotor walk from one vertex
is recurrent, then so is the walk from every vertex. -/
theorem isRecurrentWalk_of_isStronglyConnected (hc : G.IsStronglyConnected) (ρ : G.RotorConfig (∅ : Set V)) (x z : V)
    (hx : G.IsRecurrentWalk ρ x) : G.IsRecurrentWalk ρ z := by
  have h : Relation.ReflTransGen G.Adj x z := hc x z
  induction h with
  | refl => exact hx
  | tail _ hadj ih => exact G.isRecurrentWalk_of_adj hc ρ _ _ ih hadj

end LaplacianGrowth.Digraph
