import LaplacianGrowth.Rotor.ExercisesFiniteBallGraph

/-!
# The two experiments on the witness graph of `x.finiteball-error`

FILL (`chapter-solutions.tex`, pin `65beea4`, lines 5321-5334; the book gives no example). On the graph of
`ExercisesFiniteBallGraph`, from `o = 0` with the initial rotors `r0`, the walks of the first particles are computed on
raw rotor values (`stepR`). Infinite experiment: particle `0` escapes along ray `0`, particle `1` along `0, 6, 4, 1, 2`
and ray `1`, particle `2` along `0, 3, 2, 3, 4` and ray `2`; particle `3` returns along `0, R₀, 0`. Finite experiment of
radius `2`: the three first particles stop at time `3`, at `inr (0, 2)` (depth 3 of ray `0`), `1` and
`inr (1, 0)` (depth 1 of ray `1`).
-/

namespace LaplacianGrowth.FiniteBall

open Digraph

/-! ### Rotor walk on raw values -/

/-- One step of rotor walk on raw rotor values. -/
def stepR (q : (V → ℕ) × V) : (V → ℕ) × V :=
  (Function.update q.1 q.2 (q.1 q.2 % deg q.2 + 1), headN q.2 ((q.1 q.2 % deg q.2 + 1) % deg q.2))

theorem walkStep_iterate_toCfg (r : V → ℕ) (x : V) (n : ℕ) :
    G.walkStep^[n] (toCfg r, x) = (toCfg (stepR^[n] (r, x)).1, (stepR^[n] (r, x)).2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', walkStep_toCfg]
    rfl

theorem rotorWalk_toCfg (r : V → ℕ) (x : V) (n : ℕ) : G.rotorWalk (toCfg r) x n = (stepR^[n] (r, x)).2 := by
  unfold rotorWalk
  rw [walkStep_iterate_toCfg]

theorem rotorAt_toCfg (r : V → ℕ) (x : V) (n : ℕ) : G.rotorAt (toCfg r) x n = toCfg (stepR^[n] (r, x)).1 := by
  unfold rotorAt
  rw [walkStep_iterate_toCfg]

/-- A vertex not visited before time `n` keeps its rotor value. -/
theorem stepR_iterate_unvisited (q : (V → ℕ) × V) (v : V) (n : ℕ) (h : ∀ s < n, (stepR^[s] q).2 ≠ v) :
    (stepR^[n] q).1 v = q.1 v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show Function.update _ _ _ v = _
    rw [Function.update_of_ne (h n (Nat.lt_succ_self n)).symm]
    exact ih fun s hs => h s (Nat.lt_succ_of_lt hs)

/-- A particle that reaches the start of the ray `c` at time `t₀`, through core vertices only, on rotors pointing back
along the ray: its limiting rotors, and its positions from time `t₀` on. -/
theorem escape_of {r : V → ℕ} {c : Fin 3} {t₀ : ℕ} (hpos : (stepR^[t₀] (r, o)).2 = .inr (c, 0))
    (hcore : ∀ s < t₀, (stepR^[s] (r, o)).2.isLeft = true) (hray : ∀ j, r (.inr (c, j)) % 2 = 1) :
    G.limitRotor (toCfg r) o = toCfg (rayAll (stepR^[t₀] (r, o)).1 c) ∧
      ∀ n, G.rotorWalk (toCfg r) o (t₀ + n) = .inr (c, n) := by
  have h₀ : G.walkStep^[t₀] (toCfg r, o) = (toCfg (stepR^[t₀] (r, o)).1, .inr (c, 0)) := by
    rw [walkStep_iterate_toCfg, hpos]
  have hr : ∀ j, (stepR^[t₀] (r, o)).1 (.inr (c, j)) % 2 = 1 := by
    intro j
    rw [stepR_iterate_unvisited _ _ _ fun s hs he => by
      have := hcore s hs
      rw [he] at this
      exact Bool.false_ne_true this]
    exact hray j
  exact ⟨limitRotor_of_escape h₀ hr, rotorWalk_of_escape h₀ hr⟩

/-! ### Stopping times and the rotors handed on -/

theorem stopTime_top {ρ : G.RotorConfig (∅ : Set V)} {A : Set V} {x : V} (h : ∀ t, 1 ≤ t → G.rotorWalk ρ x t ∉ A) :
    G.stopTime A ρ x = ⊤ := by
  unfold stopTime
  rw [dif_neg]
  rintro ⟨t, ht, hA⟩
  exact h t ht hA

theorem nextRotors_of_top {ρ : G.RotorConfig (∅ : Set V)} {A : Set V} {x : V} (h : G.stopTime A ρ x = ⊤) :
    G.nextRotors A ρ x = G.limitRotor ρ x := by
  unfold nextRotors
  rw [if_pos h]

theorem nextRotors_of_eq {ρ : G.RotorConfig (∅ : Set V)} {A : Set V} {x : V} {t : ℕ} (h : G.stopTime A ρ x = t) :
    G.nextRotors A ρ x = G.rotorAt ρ x t := by
  unfold nextRotors
  rw [if_neg (by rw [h]; exact ENat.coe_ne_top t), h, ENat.toNat_coe]

theorem expRotors_succ (A : Set V) (ρ : G.RotorConfig (∅ : Set V)) (k : ℕ) :
    G.expRotors A o ρ (k + 1) = G.nextRotors A (G.expRotors A o ρ k) o := rfl

/-! ### Balls around `o` -/

/-- The vertices of `B(o, 2)`, as a decidable test: the core but `1`, and the first two vertices of ray `0`. -/
def inB2 : V → Bool
  | .inl a => decide (a.val ≠ 1)
  | .inr (c, m) => decide (c.val = 0 ∧ m < 2)

/-- The vertices of `B(o, 1)`, as a decidable test: `o`, `3`, `6` and the first vertex of ray `0`. -/
def inB1 : V → Bool
  | .inl a => decide (a.val = 0 ∨ a.val = 3 ∨ a.val = 6)
  | .inr (c, m) => decide (c.val = 0 ∧ m = 0)

theorem mem_ballOut_of {y : V} {k r : ℕ} (hk : k ≤ r) (h : G.ReachesIn k o y) : y ∈ G.ballOut o r := ⟨k, hk, h⟩

theorem mem_B1 {y : V} (h : inB1 y = true) : y ∈ G.ballOut o 1 := by
  rcases y with ⟨a, ha⟩ | ⟨⟨c, hc⟩, m⟩
  · have h' : a = 0 ∨ a = 3 ∨ a = 6 := by simpa [inB1] using h
    rcases h' with rfl | rfl | rfl
    · exact mem_ballOut_of (Nat.zero_le _) (.refl _)
    · exact mem_ballOut_of le_rfl (.step (adj_of 2 (by decide) rfl) (.refl _))
    · exact mem_ballOut_of le_rfl (.step (adj_of 1 (by decide) rfl) (.refl _))
  · have h' : c = 0 ∧ m = 0 := by simpa [inB1] using h
    obtain ⟨rfl, rfl⟩ := h'
    exact mem_ballOut_of le_rfl (.step (adj_of 0 (by decide) rfl) (.refl _))

theorem mem_B2 {y : V} (h : inB2 y = true) : y ∈ G.ballOut o 2 := by
  have h6 : G.Adj o (.inl 6) := adj_of 1 (by decide) rfl
  have hr : G.Adj o (.inr (0, 0)) := adj_of 0 (by decide) rfl
  rcases y with ⟨a, ha⟩ | ⟨⟨c, hc⟩, m⟩
  · have h' : a ≠ 1 := by simpa [inB2] using h
    interval_cases a
    · exact mem_ballOut_of (Nat.zero_le _) (.refl _)
    · exact absurd rfl h'
    · exact mem_ballOut_of le_rfl (.step h6 (.step (adj_of 2 (by decide) rfl) (.refl _)))
    · exact mem_ballOut_of (by omega) (.step (adj_of 2 (by decide) rfl) (.refl _))
    · exact mem_ballOut_of le_rfl (.step h6 (.step (adj_of 1 (by decide) rfl) (.refl _)))
    · exact mem_ballOut_of le_rfl (.step h6 (.step (adj_of 0 (by decide) rfl) (.refl _)))
    · exact mem_ballOut_of (by omega) (.step h6 (.refl _))
  · have h' : c = 0 ∧ m < 2 := by simpa [inB2] using h
    obtain ⟨rfl, hm⟩ := h'
    interval_cases m
    · exact mem_ballOut_of (by omega) (.step hr (.refl _))
    · exact mem_ballOut_of le_rfl (.step hr (.step (adj_of 0 (by decide) rfl) (.refl _)))

theorem notMem_stop {y : V} (h1 : y ≠ o) (h2 : inB2 y = true) : y ∉ G.finiteStopSet o 2 := by
  rintro (h | ⟨h, _⟩)
  · exact h1 h
  · exact h (mem_B2 h2)

theorem mem_stop {x y : V} (h1 : 2 < dist0 y) (h2 : inB2 x = true) (h3 : G.Adj x y) : y ∈ G.finiteStopSet o 2 :=
  Or.inr ⟨not_mem_ballOut h1, x, mem_B2 h2, h3⟩

/-! ### The initial rotors and the rotors before each particle -/

/-- The initial rotors: at the core `0:2, 1:1, 2:1, 3:1, 4:3, 5:0, 6:0`, every ray rotor pointing back. -/
def r0 : V → ℕ
  | .inl a => match a.val with
    | 0 => 2
    | 1 => 1
    | 2 => 1
    | 3 => 1
    | 4 => 3
    | _ => 0
  | .inr _ => 1

/-- Infinite experiment: the rotors before particles `1, 2, 3`. -/
def r1 : V → ℕ := rayAll (stepR^[1] (r0, o)).1 0
def r2 : V → ℕ := rayAll (stepR^[5] (r1, o)).1 1
def r3 : V → ℕ := rayAll (stepR^[5] (r2, o)).1 2

/-- Finite experiment of radius `2`: the rotors before particles `1, 2, 3`. -/
def f1 : V → ℕ := (stepR^[3] (r0, o)).1
def f2 : V → ℕ := (stepR^[3] (f1, o)).1
def f3 : V → ℕ := (stepR^[3] (f2, o)).1

/-- An escaping particle of the infinite experiment: its stopping time is `⊤`, the next rotors are `r'`, and from time
`t₀` on it is at depth `n + 1` of the ray `c`. -/
theorem inf_escape {r r' : V → ℕ} {c : Fin 3} {t₀ : ℕ} (hpos : (stepR^[t₀] (r, o)).2 = .inr (c, 0))
    (hcore : ∀ s < t₀, (stepR^[s] (r, o)).2.isLeft = true) (hray : ∀ j, r (.inr (c, j)) % 2 = 1)
    (hne : ∀ s < t₀, 1 ≤ s → (stepR^[s] (r, o)).2 ≠ o) (hr' : r' = rayAll (stepR^[t₀] (r, o)).1 c) :
    G.stopTime {o} (toCfg r) o = ⊤ ∧ G.nextRotors {o} (toCfg r) o = toCfg r' ∧
      ∀ n, G.rotorWalk (toCfg r) o (t₀ + n) = .inr (c, n) := by
  obtain ⟨hlim, hwalk⟩ := escape_of hpos hcore hray
  have htop : G.stopTime {o} (toCfg r) o = ⊤ := by
    refine stopTime_top fun t ht hA => ?_
    rcases Nat.lt_or_ge t t₀ with h | h
    · rw [rotorWalk_toCfg] at hA
      exact hne t h ht hA
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [hwalk n] at hA
      exact Sum.inr_ne_inl hA
  exact ⟨htop, by rw [nextRotors_of_top htop, hlim, hr'], hwalk⟩

theorem inf_0 : G.stopTime {o} (toCfg r0) o = ⊤ ∧ G.nextRotors {o} (toCfg r0) o = toCfg r1 ∧
    ∀ n, G.rotorWalk (toCfg r0) o (1 + n) = .inr (0, n) :=
  inf_escape (by decide) (by decide) (fun _ => rfl) (by decide) rfl

theorem inf_1 : G.stopTime {o} (toCfg r1) o = ⊤ ∧ G.nextRotors {o} (toCfg r1) o = toCfg r2 ∧
    ∀ n, G.rotorWalk (toCfg r1) o (5 + n) = .inr (1, n) :=
  inf_escape (by decide) (by decide) (fun _ => rfl) (by decide) rfl

theorem inf_2 : G.stopTime {o} (toCfg r2) o = ⊤ ∧ G.nextRotors {o} (toCfg r2) o = toCfg r3 ∧
    ∀ n, G.rotorWalk (toCfg r2) o (5 + n) = .inr (2, n) :=
  inf_escape (by decide) (by decide) (fun _ => rfl) (by decide) rfl

theorem inf_3 : G.stopTime {o} (toCfg r3) o = (2 : ℕ) := by
  refine stopTime_eq G _ _ _ _ ⟨by omega, ?_⟩ fun s hs hs2 => ?_
  · rw [rotorWalk_toCfg]
    exact (by decide : (stepR^[2] (r3, o)).2 = o)
  · obtain rfl : s = 1 := by omega
    rw [rotorWalk_toCfg]
    exact (by decide : (stepR^[1] (r3, o)).2 ≠ o)

/-- A particle of the finite experiment of radius `2` that stops at time `3` at `y`, coming from `x`. -/
theorem fin_stop {r : V → ℕ} {x y : V} (hy : (stepR^[3] (r, o)).2 = y) (h1 : 2 < dist0 y)
    (h2 : (stepR^[2] (r, o)).2 = x) (hx : inB2 x = true) (hxy : G.Adj x y)
    (hne : ∀ s < 3, 1 ≤ s → (stepR^[s] (r, o)).2 ≠ o ∧ inB2 (stepR^[s] (r, o)).2 = true) :
    G.nextRotors (G.finiteStopSet o 2) (toCfg r) o = toCfg (stepR^[3] (r, o)).1 := by
  have h3 : G.stopTime (G.finiteStopSet o 2) (toCfg r) o = (3 : ℕ) := by
    refine stopTime_eq G _ _ _ _ ⟨by omega, ?_⟩ fun s hs hs3 => ?_
    · rw [rotorWalk_toCfg, hy]
      exact mem_stop h1 hx (h2 ▸ hxy)
    · rw [rotorWalk_toCfg]
      exact notMem_stop (hne s hs3 hs).1 (hne s hs3 hs).2
  rw [nextRotors_of_eq h3, rotorAt_toCfg]

theorem fin_0 : G.nextRotors (G.finiteStopSet o 2) (toCfg r0) o = toCfg f1 :=
  fin_stop (y := .inr (0, 2)) (x := .inr (0, 1)) (by decide) (by decide) (by decide) (by decide)
    (adj_of 0 (by decide) rfl) (by decide)

theorem fin_1 : G.nextRotors (G.finiteStopSet o 2) (toCfg f1) o = toCfg f2 :=
  fin_stop (y := .inl 1) (x := .inl 4) (by decide) (by decide) (by decide) (by decide)
    (adj_of 0 (by decide) rfl) (by decide)

theorem fin_2 : G.nextRotors (G.finiteStopSet o 2) (toCfg f2) o = toCfg f3 :=
  fin_stop (y := .inr (1, 0)) (x := .inl 2) (by decide) (by decide) (by decide) (by decide)
    (adj_of 2 (by decide) rfl) (by decide)

end LaplacianGrowth.FiniteBall
