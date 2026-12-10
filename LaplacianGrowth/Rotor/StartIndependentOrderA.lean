import LaplacianGrowth.Rotor.SplitVertex
import LaplacianGrowth.Rotor.RoutingExists

/-!
# The first routing order (proof of `l.rotor-recurrence-start-independent`, `chapter-rotor-basic.tex` lines 664-670)

Let `S` be the set of vertices visited by the rotor walk from `x` until it has made `N` returns to `x`, and make absorbing the
copy `none` of `x` and every vertex outside `S` adjacent to `S`. Routing `N` particles from the source one at a time reproduces
the walk up to its `N`-th return, so every particle is absorbed at the copy of `x`.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- The absorbing vertices of the split graph: the copy of `x`, and the vertices outside `S` adjacent to `S`. -/
def splitAbsorbing (S : Set V) : Set (Option V) := {none} ∪ some '' {w | w ∉ S ∧ ∃ u ∈ S, G.Adj u w}

omit [DecidableEq V] in
theorem none_mem_splitAbsorbing (S : Set V) : none ∈ G.splitAbsorbing S := Or.inl rfl

omit [DecidableEq V] in
/-- A vertex of `S` is not absorbing in the split graph. -/
theorem orderA_some_not_mem (S : Set V) (w : V) (hw : w ∈ S) : some w ∉ G.splitAbsorbing S := by
  rintro (h | ⟨a, ⟨hna, -⟩, ha⟩)
  · exact Option.some_ne_none w h
  · have haw : a = w := Option.some.inj ha
    subst haw
    exact hna hw

/-- The walk from `x` with the rotors at its `t`-th visit to `x`, at time `j`, is the original walk at time `t + j`. -/
theorem orderA_shift (ρ : G.RotorConfig (∅ : Set V)) (x : V) (t j : ℕ) (hwt : G.rotorWalk ρ x t = x) :
    G.rotorWalk (G.walkStep^[t] (ρ, x)).1 x j = G.rotorWalk ρ x (t + j) := by
  rw [G.rotorWalk_add ρ x t j, hwt]

/-- The rotors after `t + n` steps are those after `n` further steps from the state at time `t`, when `x` is revisited at `t`. -/
theorem orderA_iterate_eq (ρ : G.RotorConfig (∅ : Set V)) (x : V) (t n : ℕ) (hwt : G.rotorWalk ρ x t = x) :
    (G.walkStep^[t + n] (ρ, x)).1 = (G.walkStep^[n] ((G.walkStep^[t] (ρ, x)).1, x)).1 := by
  have hp : G.walkStep^[t] (ρ, x) = ((G.walkStep^[t] (ρ, x)).1, x) := Prod.ext rfl hwt
  rw [Nat.add_comm, Function.iterate_add_apply]
  exact congrArg (fun p => (G.walkStep^[n] p).1) hp

/-- From the `k`-th visit to `x` at time `t ≤ T` (with `k < N` visits by time `T`), the next visit to `x` is at time
`t + (m + 1) ≤ T`, and the walk does not visit `x` strictly between. -/
theorem orderA_next (ρ : G.RotorConfig (∅ : Set V)) (x : V) (T N t k : ℕ)
    (hcT : Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (T + 1) = N) (ht : t ≤ T)
    (hck : Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + 1) = k) (hk : k < N) :
    ∃ m, t + (m + 1) ≤ T ∧ G.rotorWalk ρ x (t + (m + 1)) = x ∧
      (∀ j, 1 ≤ j → j ≤ m → G.rotorWalk ρ x (t + j) ≠ x) ∧
      Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + (m + 1) + 1) = k + 1 := by
  -- there is a visit to `x` in `(t, T]`: otherwise the count up to `T` would be `k < N`
  have hex : ∃ s, t + 1 ≤ s ∧ s ≤ T ∧ 1 ≤ s ∧ G.rotorWalk ρ x s = x := by
    by_contra hne
    have hc := orderA_count_const (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + 1) (T - t)
      (fun s h1 h2 hp => hne ⟨s, h1, by omega, hp⟩)
    rw [show t + 1 + (T - t) = T + 1 by omega, hck, hcT] at hc
    omega
  obtain ⟨s₀, hs1, hs2, hs3, hs4⟩ := hex
  have hex' : ∃ m, 1 ≤ t + 1 + m ∧ G.rotorWalk ρ x (t + 1 + m) = x :=
    ⟨s₀ - (t + 1), by omega, by rw [show t + 1 + (s₀ - (t + 1)) = s₀ by omega]; exact hs4⟩
  have hspec := Nat.find_spec hex'
  have hmin : ∀ j, j < Nat.find hex' → ¬ (1 ≤ t + 1 + j ∧ G.rotorWalk ρ x (t + 1 + j) = x) :=
    fun j hj => Nat.find_min hex' hj
  have hle : Nat.find hex' ≤ s₀ - (t + 1) :=
    Nat.find_min' hex' ⟨by omega, by rw [show t + 1 + (s₀ - (t + 1)) = s₀ by omega]; exact hs4⟩
  refine ⟨Nat.find hex', ?_, ?_, ?_, ?_⟩
  · omega
  · rw [show t + (Nat.find hex' + 1) = t + 1 + Nat.find hex' by omega]
    exact hspec.2
  · intro j h1 h2 hx
    apply hmin (j - 1) (by omega)
    rw [show t + 1 + (j - 1) = t + j by omega]
    exact ⟨by omega, hx⟩
  · have hc1 : Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + 1 + Nat.find hex') =
        Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + 1) := by
      apply orderA_count_const
      intro s h1 h2 hp
      have := hmin (s - (t + 1)) (by omega)
      rw [show t + 1 + (s - (t + 1)) = s by omega] at this
      exact this hp
    rw [show t + (Nat.find hex' + 1) + 1 = (t + 1 + Nat.find hex') + 1 by omega, Nat.count_succ,
      if_pos hspec, hc1, hck]

/-- One particle leaves the source and is routed along the walk from `x` with rotors `r`, until it returns to `x` at time
`m + 1` and is absorbed at `none`. The walk stays in `S` and does not revisit `x` before then. -/
theorem orderA_one (r : G.RotorConfig (∅ : Set V)) (x : V) (S : Set V) (m : ℕ) (σ : Option V → ℕ)
    (hσ : 1 ≤ σ (some x)) (hS : ∀ j ≤ m + 1, G.rotorWalk r x j ∈ S)
    (hno : ∀ j, 1 ≤ j → j ≤ m → G.rotorWalk r x j ≠ x) (harr : G.rotorWalk r x (m + 1) = x) :
    ∃ l, (G.splitAt x).IsLegalAct ⟨σ, G.liftRotor x (G.none_mem_splitAbsorbing S) r⟩ l ∧
      (G.splitAt x).actuateList ⟨σ, G.liftRotor x (G.none_mem_splitAbsorbing S) r⟩ l =
        ⟨σ - Pi.single (some x) 1 + Pi.single none 1,
          G.liftRotor x (G.none_mem_splitAbsorbing S) (G.walkStep^[m + 1] (r, x)).1⟩ := by
  have hSn : ∀ j ≤ m + 1, some (G.rotorWalk r x j) ∉ G.splitAbsorbing S := fun j hj =>
    G.orderA_some_not_mem S _ (hS j hj)
  have harrive := G.walkStep_splitAt_arrive x (G.none_mem_splitAbsorbing S) r x m
    (fun k h1 h2 => hno k h1 h2) (fun k hk => hSn k (by omega)) harr
  have hn : ∀ k < m + 1, ((G.splitAt x).walkStep^[k]
      (G.liftRotor x (G.none_mem_splitAbsorbing S) r, some x)).2 ∉ G.splitAbsorbing S := by
    intro k hk
    rw [G.walkStep_splitAt x (G.none_mem_splitAbsorbing S) r x k
      (fun j h1 h2 => hno j h1 (by omega)) (fun j hj => hSn j (by omega))]
    exact hSn k (by omega)
  obtain ⟨l, hl, hlst⟩ := (G.splitAt x).exists_isLegalAct_walk
    ⟨σ, G.liftRotor x (G.none_mem_splitAbsorbing S) r⟩ (some x) hσ (m + 1) hn
  refine ⟨l, hl, ?_⟩
  rw [hlst, harrive]

/-- Order A: if the walk from `x` returns to `x` at least `N` times by time `T` (with `T` the time of the `N`-th return),
routing `N` particles from the source one at a time is a legal sequence that ends with all `N` particles at `none`. -/
theorem exists_orderA (ρ : G.RotorConfig (∅ : Set V)) (x : V) (N T : ℕ)
    (hT : ((Finset.range (T + 1)).filter (fun t => 1 ≤ t ∧ G.rotorWalk ρ x t = x)).card = N)
    (_hTx : G.rotorWalk ρ x T = x) (_hN : 1 ≤ N) :
    ∃ l, (G.splitAt x).IsLegalAct
        ⟨Pi.single (some x) N, G.liftRotor x (G.none_mem_splitAbsorbing (G.rotorRange ρ x T)) ρ⟩ l ∧
      ((G.splitAt x).actuateList
        ⟨Pi.single (some x) N, G.liftRotor x (G.none_mem_splitAbsorbing (G.rotorRange ρ x T)) ρ⟩ l).σ =
        Pi.single none N := by
  have hcT : Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (T + 1) = N := by
    rw [Nat.count_eq_card_filter_range]
    exact hT
  -- after `k` particles: `k` of them are at `none`, the rest at the source, and the rotors are those at the `k`-th visit
  have key : ∀ k, k ≤ N → ∃ t, t ≤ T ∧ G.rotorWalk ρ x t = x ∧
      Nat.count (fun s => 1 ≤ s ∧ G.rotorWalk ρ x s = x) (t + 1) = k ∧
      ∃ l, (G.splitAt x).IsLegalAct
          ⟨Pi.single (some x) N, G.liftRotor x (G.none_mem_splitAbsorbing (G.rotorRange ρ x T)) ρ⟩ l ∧
        (G.splitAt x).actuateList
          ⟨Pi.single (some x) N, G.liftRotor x (G.none_mem_splitAbsorbing (G.rotorRange ρ x T)) ρ⟩ l =
          ⟨Pi.single (some x) (N - k) + Pi.single none k,
            G.liftRotor x (G.none_mem_splitAbsorbing (G.rotorRange ρ x T)) (G.walkStep^[t] (ρ, x)).1⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨0, Nat.zero_le _, rfl, ?_, [], trivial, ?_⟩
      · simp [Nat.count_succ]
      · simp only [actuateList_nil]
        congr 1
        simp
    | succ k ih =>
      intro hk
      obtain ⟨t, ht, hwt, hck, l₁, hl₁, hst₁⟩ := ih (by omega)
      obtain ⟨m, htm, harr, hno, hcnt⟩ := G.orderA_next ρ x T N t k hcT ht hck (by omega)
      have hσ : 1 ≤ (Pi.single (some x) (N - k) + Pi.single none k : Option V → ℕ) (some x) := by
        simp
        omega
      obtain ⟨l₂, hl₂, hst₂⟩ := G.orderA_one (G.walkStep^[t] (ρ, x)).1 x (G.rotorRange ρ x T) m
        (Pi.single (some x) (N - k) + Pi.single none k) hσ
        (fun j hj => by
          rw [G.orderA_shift ρ x t j hwt]
          exact ⟨t + j, by omega, rfl⟩)
        (fun j h1 h2 => by
          rw [G.orderA_shift ρ x t j hwt]
          exact hno j h1 h2)
        (by
          rw [G.orderA_shift ρ x t (m + 1) hwt]
          exact harr)
      refine ⟨t + (m + 1), by omega, harr, hcnt, l₁ ++ l₂, ?_, ?_⟩
      · exact ((G.splitAt x).isLegalAct_append _ l₁ l₂).2 ⟨hl₁, by rw [hst₁]; exact hl₂⟩
      · rw [actuateList_append, hst₁, hst₂, G.orderA_iterate_eq ρ x t (m + 1) hwt]
        congr 1
        funext y
        rcases y with _ | y
        · simp
        · by_cases hy : y = x
          · simp [hy]
            omega
          · simp [hy]
  obtain ⟨_, _, _, _, l, hl, hst⟩ := key N le_rfl
  refine ⟨l, hl, ?_⟩
  rw [hst]
  simp

end LaplacianGrowth.Digraph
