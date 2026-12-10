import LaplacianGrowth.Rotor.ExercisesFiniteBallRun

/-!
# The witness of `x.finiteball-error`: the setting of the section, the two properties of the argument, the difference

FILL (`chapter-solutions.tex`, pin `65beea4`, lines 5321-5334; the book gives no example). On the graph of
`ExercisesFiniteBallGraph` with `n = 4`, `r₁ = 1`, `r₂ = r = 2`: the graph is strongly connected, nontrivial and locally
finite; the returning particle of the infinite experiment (particle `3`) stays in `B(o, 1)`; an escaping particle
(particles `0, 1, 2`) never comes back to `B(o, 1)` after leaving `B(o, 2)`; before particle `3` the rotor at vertex
`3 ∈ B(o, 1)` differs between the two experiments.
-/

namespace LaplacianGrowth.FiniteBall

open Digraph

/-! ### The setting of the section -/

theorem hop {v w : V} (k : ℕ) (hk : k < G.deg v) (h : headN v k = w) : G.Reaches v w :=
  Relation.ReflTransGen.single (adj_of k hk h)

theorem ray_to_base (c : Fin 3) (m : ℕ) : G.Reaches (.inr (c, m)) (base c) := by
  induction m with
  | zero => exact hop 1 (by rw [deg_inr]; omega) rfl
  | succ m ih => exact (hop 1 (by rw [deg_inr]; omega) (by simp [headN])).trans ih

theorem base_to_ray (c : Fin 3) (m : ℕ) : G.Reaches (base c) (.inr (c, m)) := by
  induction m with
  | zero =>
    obtain ⟨c, hc⟩ := c
    interval_cases c
    · exact hop 0 (by decide +revert) rfl
    · exact hop 2 (by decide +revert) rfl
    · exact hop 1 (by decide +revert) rfl
  | succ m ih => exact ih.trans (hop 0 (by rw [deg_inr]; omega) (by simp [headN]))

theorem core_to_o (a : Fin 7) : G.Reaches (.inl a) o := by
  have h2 : G.Reaches (.inl 2) o := hop 0 (by decide) rfl
  have h62 : G.Reaches (.inl 6) (.inl 2) := hop 2 (by decide) rfl
  obtain ⟨a, ha⟩ := a
  interval_cases a
  · exact Relation.ReflTransGen.refl
  · exact (hop 0 (by decide +revert) rfl).trans h2
  · exact h2
  · exact (hop 0 (by decide +revert) rfl).trans h2
  · exact (hop 3 (by decide +revert) rfl).trans h2
  · exact (hop 0 (by decide +revert) rfl).trans (h62.trans h2)
  · exact h62.trans h2

theorem o_to_core (a : Fin 7) : G.Reaches o (.inl a) := by
  have h6 : G.Reaches o (.inl 6) := hop 1 (by decide) rfl
  obtain ⟨a, ha⟩ := a
  interval_cases a
  · exact Relation.ReflTransGen.refl
  · exact h6.trans ((hop 1 (by decide) rfl).trans (hop 0 (by decide) rfl))
  · exact h6.trans (hop 2 (by decide) rfl)
  · exact hop 2 (by decide) rfl
  · exact h6.trans (hop 1 (by decide) rfl)
  · exact h6.trans (hop 0 (by decide) rfl)
  · exact h6

theorem stronglyConnected : G.IsStronglyConnected := by
  have to_o : ∀ v : V, G.Reaches v o := by
    rintro (a | ⟨c, m⟩)
    · exact core_to_o a
    · exact (ray_to_base c m).trans (core_to_o _)
  have of_o : ∀ v : V, G.Reaches o v := by
    rintro (a | ⟨c, m⟩)
    · exact o_to_core a
    · exact (o_to_core _).trans (base_to_ray c m)
  exact fun v w => (to_o v).trans (of_o w)

instance : Nontrivial V := ⟨⟨.inl 0, .inl 1, by simp⟩⟩

/-- The depth of a vertex on its ray (`0` on the core). -/
def depth : V → ℕ
  | .inl _ => 0
  | .inr (_, m) => m

/-- The tails of the edges into `v`: core vertices and ray vertices of depth less than `depth v + 2`. -/
def tails (v : V) : Set V :=
  Set.range Sum.inl ∪ Set.range fun q : Fin 3 × Fin (depth v + 2) => (Sum.inr (q.1, q.2.val) : V)

theorem mem_tails {u v : V} {i : Fin (G.deg u)} (h : G.head u i = v) : u ∈ tails v := by
  rcases u with a | ⟨c, j⟩
  · exact Or.inl ⟨a, rfl⟩
  · refine Or.inr ⟨(c, ⟨j, ?_⟩), rfl⟩
    subst h
    show j < depth (headN (.inr (c, j)) i.val) + 2
    simp only [headN]
    split_ifs <;> simp only [depth, base] <;> omega

theorem locallyFinite : G.IsLocallyFinite := by
  intro v
  have hC : (tails v).Finite := (Set.finite_range _).union (Set.finite_range _)
  have hS : {p : (u : V) × Fin (G.deg u) | G.head p.1 p.2 = v}.Finite := by
    refine (hC.biUnion fun u _ =>
      Set.finite_range (fun i : Fin (G.deg u) => (⟨u, i⟩ : (u : V) × Fin (G.deg u)))).subset ?_
    rintro ⟨u, i⟩ hp
    exact Set.mem_biUnion (mem_tails hp) ⟨i, rfl⟩
  exact hS.to_subtype

/-! ### The rotors before each particle -/

theorem inf_exp_1 : G.expRotors {o} o (toCfg r0) 1 = toCfg r1 := inf_0.2.1

theorem inf_exp_2 : G.expRotors {o} o (toCfg r0) 2 = toCfg r2 := by
  rw [expRotors_succ, inf_exp_1]
  exact inf_1.2.1

theorem inf_exp_3 : G.expRotors {o} o (toCfg r0) 3 = toCfg r3 := by
  rw [expRotors_succ, inf_exp_2]
  exact inf_2.2.1

theorem fin_exp_3 : G.expRotors (G.finiteStopSet o 2) o (toCfg r0) 3 = toCfg f3 := by
  rw [expRotors_succ, expRotors_succ, expRotors_succ]
  show G.nextRotors _ (G.nextRotors _ (G.nextRotors _ (toCfg r0) o) o) o = _
  rw [fin_0, fin_1, fin_2]

/-! ### The two properties of the argument -/

/-- The first property (`r₁ = 1`): the returning particle (particle `3`) stays in `B(o, 1)` up to its return. -/
theorem property_return : ∀ k < 4, G.stopTime {o} (G.expRotors {o} o (toCfg r0) k) o ≠ ⊤ →
    ∀ t : ℕ, (t : ℕ∞) ≤ G.stopTime {o} (G.expRotors {o} o (toCfg r0) k) o →
      G.rotorWalk (G.expRotors {o} o (toCfg r0) k) o t ∈ G.ballOut o 1 := by
  intro k hk
  interval_cases k
  · exact fun h => absurd inf_0.1 h
  · rw [inf_exp_1]
    exact fun h => absurd inf_1.1 h
  · rw [inf_exp_2]
    exact fun h => absurd inf_2.1 h
  · rw [inf_exp_3, inf_3]
    intro _ t ht
    have ht' : t ≤ 2 := by exact_mod_cast ht
    have key : ∀ t ≤ 2, inB1 (stepR^[t] (r3, o)).2 = true := by decide
    rw [rotorWalk_toCfg]
    exact mem_B1 (key t ht')

/-- An escaping particle, in `B(o, 2)` before time `T` and at distance more than `1` from `o` from time `T` on, never
comes back to `B(o, 1)` after leaving `B(o, 2)`. -/
theorem no_return_of {r : V → ℕ} {c : Fin 3} {t₀ T : ℕ}
    (hwalk : ∀ n, G.rotorWalk (toCfg r) o (t₀ + n) = .inr (c, n))
    (hin : ∀ t < T, inB2 (stepR^[t] (r, o)).2 = true) (hmid : ∀ s < t₀, T ≤ s → 1 < dist0 (stepR^[s] (r, o)).2)
    (hray : ∀ n, T ≤ t₀ + n → 1 < dist0 (.inr (c, n))) :
    ∀ t s : ℕ, t ≤ s → G.rotorWalk (toCfg r) o t ∉ G.ballOut o 2 → G.rotorWalk (toCfg r) o s ∉ G.ballOut o 1 := by
  intro t s hts ht
  have hTt : T ≤ t := by
    by_contra h
    apply ht
    rw [rotorWalk_toCfg]
    exact mem_B2 (hin t (by omega))
  apply not_mem_ballOut
  rcases Nat.lt_or_ge s t₀ with h | h
  · rw [rotorWalk_toCfg]
    exact hmid s h (by omega)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hwalk n]
    exact hray n (by omega)

/-- The second property (`r₁ = 1`, `r₂ = 2`): an escaping particle (particles `0, 1, 2`) never comes back to `B(o, 1)`
after leaving `B(o, 2)`. -/
theorem property_escape : ∀ k < 4, G.stopTime {o} (G.expRotors {o} o (toCfg r0) k) o = ⊤ →
    ∀ t s : ℕ, t ≤ s → G.rotorWalk (G.expRotors {o} o (toCfg r0) k) o t ∉ G.ballOut o 2 →
      G.rotorWalk (G.expRotors {o} o (toCfg r0) k) o s ∉ G.ballOut o 1 := by
  intro k hk
  interval_cases k
  · intro _
    refine no_return_of (T := 2) inf_0.2.2 (by decide) (by decide) fun n hn => ?_
    show 1 < (if (0 : Fin 3).val = 0 then 1 else 3) + n
    rw [if_pos (by decide)]
    omega
  · rw [inf_exp_1]
    intro _
    refine no_return_of (T := 3) inf_1.2.2 (by decide) (by decide) fun n hn => ?_
    show 1 < (if (1 : Fin 3).val = 0 then 1 else 3) + n
    rw [if_neg (by decide)]
    omega
  · rw [inf_exp_2]
    intro _
    refine no_return_of (T := 5) inf_2.2.2 (by decide) (by decide) fun n hn => ?_
    show 1 < (if (2 : Fin 3).val = 0 then 1 else 3) + n
    rw [if_neg (by decide)]
    omega
  · rw [inf_exp_3, inf_3]
    exact fun h => absurd h (ENat.coe_ne_top 2)

/-! ### The difference inside `B(o, 1)` -/

/-- Vertex `3`, in `B(o, 1)`. -/
def v3 : {v : V // v ∉ (∅ : Set V)} := ⟨.inl 3, Set.notMem_empty _⟩

theorem v3_mem : v3.1 ∈ G.ballOut o 1 := mem_B1 (by decide)

/-- Before particle `3` the rotor at vertex `3` is `0` in the finite experiment of radius `2` and `1` in the infinite
experiment. -/
theorem rotor_differs :
    G.expRotors (G.finiteStopSet o 2) o (toCfg r0) 3 v3 ≠ G.expRotors {o} o (toCfg r0) 3 v3 := by
  rw [fin_exp_3, inf_exp_3]
  intro h
  have h' := congrArg Fin.val h
  exact absurd h' (by decide)

/-! ### The witness -/

open Classical in
/-- `x.finiteball-error`: solution lines 5321-5334 of `chapter-solutions.tex`.

* Lines 5322-5323: stopping an escaping particle at `∂B(o, r)` omits the rotor changes it makes after its first visit to
  `∂B(o, r)`. Particle `1` stops at vertex `1 ∈ ∂B(o, 2)` at time `3` in the finite experiment (`fin_1`); in the
  infinite experiment it goes on to vertex `2` and turns the rotor there towards ray `1` (`inf_1`).
* Lines 5323-5325: the choice of `r₂` only prevents re-entering `B(o, r₁)`; the particle may re-enter
  `B(o, r) ∖ B(o, r₁)` and change rotors there. Particle `1` re-enters at vertex `2`, at distance `2`, after leaving
  `B(o, 2)` at vertex `1`; no escaping particle comes back to `B(o, 1)` after leaving `B(o, 2)` (`property_escape`),
  and the returning particle `3` stays in `B(o, 1)` (`property_return`).
* Lines 5325-5329: a later particle that escapes in the infinite experiment but revisits `B(o, r₁)` before leaving
  `B(o, r₂)` follows different routes in the two experiments and leaves different rotors in `B(o, r₁)`. Particle `2`
  follows `0, 3, 2` and then ray `1` (stopping at its first vertex) in the finite experiment, `0, 3, 2, 3, 4` and then
  ray `2` in the infinite one; before particle `3` the rotor at vertex `3 ∈ B(o, 1)` differs (`rotor_differs`).
* Lines 5329-5333 (the remark on the proof of `l.rotor-finite-ball-limit`) are not part of the statement.

The statement is the frozen statement `Statement.x_finiteball_error` unfolded. It reads `DecidableEq V` classically
and the witness with the instance of `Fin 7 ⊕ (Fin 3 × ℕ)`; the two instances are equal (`convert`). -/
theorem finiteball_error :
    ∃ (V : Type) (G : Digraph V), G.IsStronglyConnected ∧ Nontrivial V ∧ G.IsLocallyFinite ∧
      ∃ (o : V) (ρ : G.RotorConfig (∅ : Set V)) (n r₁ r₂ r : ℕ), 1 ≤ n ∧ r₁ ≤ r₂ ∧ r₂ ≤ r ∧
        (∀ k < n, G.stopTime {o} (G.expRotors {o} o ρ k) o ≠ ⊤ →
          ∀ t : ℕ, (t : ℕ∞) ≤ G.stopTime {o} (G.expRotors {o} o ρ k) o →
            G.rotorWalk (G.expRotors {o} o ρ k) o t ∈ G.ballOut o r₁) ∧
        (∀ k < n, G.stopTime {o} (G.expRotors {o} o ρ k) o = ⊤ →
          ∀ t s : ℕ, t ≤ s → G.rotorWalk (G.expRotors {o} o ρ k) o t ∉ G.ballOut o r₂ →
            G.rotorWalk (G.expRotors {o} o ρ k) o s ∉ G.ballOut o r₁) ∧
        ∃ k ≤ n, ∃ v : {v : V // v ∉ (∅ : Set V)}, v.1 ∈ G.ballOut o r₁ ∧
          G.expRotors (G.finiteStopSet o r) o ρ k v ≠ G.expRotors {o} o ρ k v := by
  refine ⟨FiniteBall.V, FiniteBall.G, stronglyConnected, inferInstance, locallyFinite, ?_⟩
  have h : ∃ (o' : FiniteBall.V) (ρ : FiniteBall.G.RotorConfig (∅ : Set FiniteBall.V)) (n r₁ r₂ r : ℕ),
      1 ≤ n ∧ r₁ ≤ r₂ ∧ r₂ ≤ r ∧
      (∀ k < n, FiniteBall.G.stopTime {o'} (FiniteBall.G.expRotors {o'} o' ρ k) o' ≠ ⊤ →
        ∀ t : ℕ, (t : ℕ∞) ≤ FiniteBall.G.stopTime {o'} (FiniteBall.G.expRotors {o'} o' ρ k) o' →
          FiniteBall.G.rotorWalk (FiniteBall.G.expRotors {o'} o' ρ k) o' t ∈ FiniteBall.G.ballOut o' r₁) ∧
      (∀ k < n, FiniteBall.G.stopTime {o'} (FiniteBall.G.expRotors {o'} o' ρ k) o' = ⊤ →
        ∀ t s : ℕ, t ≤ s →
          FiniteBall.G.rotorWalk (FiniteBall.G.expRotors {o'} o' ρ k) o' t ∉ FiniteBall.G.ballOut o' r₂ →
          FiniteBall.G.rotorWalk (FiniteBall.G.expRotors {o'} o' ρ k) o' s ∉ FiniteBall.G.ballOut o' r₁) ∧
      ∃ k ≤ n, ∃ v : {v : FiniteBall.V // v ∉ (∅ : Set FiniteBall.V)}, v.1 ∈ FiniteBall.G.ballOut o' r₁ ∧
        FiniteBall.G.expRotors (FiniteBall.G.finiteStopSet o' r) o' ρ k v ≠
          FiniteBall.G.expRotors {o'} o' ρ k v :=
    ⟨o, toCfg r0, 4, 1, 2, 2, le_rfl.trans (by omega), by omega, le_rfl, property_return, property_escape,
      3, by omega, v3, v3_mem, rotor_differs⟩
  convert h

end LaplacianGrowth.FiniteBall
