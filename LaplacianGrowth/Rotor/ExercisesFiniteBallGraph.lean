import LaplacianGrowth.Rotor.Experiments

/-!
# The witness graph of `x.finiteball-error` and rotor walk on it

FILL (`chapter-solutions.tex`, pin `65beea4`, lines 5321-5334): the solution describes the mechanism of the error but
gives no example; this file builds one (the graph is the one of the coordination check of the statement). A core of
seven vertices `0 = o, …, 6` and three rays, at the core vertices `0`, `2` and `4`. The vertex type is
`Fin 7 ⊕ (Fin 3 × ℕ)`: `inr (c, m)` is the vertex at depth `m + 1` of the ray `c`. The out-edges, in rotor order:

* `0`: ray `0`, `6`, `3`;  `1`: `2`, `3`;  `2`: `0`, `6`, ray `1`, `3`;  `3`: `2`, `4`;
* `4`: `1`, ray `2`, `5`, `2`;  `5`: `6`;  `6`: `5`, `4`, `2`;
* a ray vertex: forward (`0`), back (`1`).

Rotor configurations are handled through a function `r : V → ℕ` read modulo the degree (`toCfg`), so that a step of the
walk is a `Function.update` of `r`.
-/

namespace LaplacianGrowth.FiniteBall

open Digraph

/-- The vertices: the core `Fin 7` and the rays `Fin 3 × ℕ`. -/
abbrev V : Type := Fin 7 ⊕ (Fin 3 × ℕ)

/-- The out-degrees of the core vertices. -/
def coreDeg : ℕ → ℕ
  | 0 => 3
  | 1 => 2
  | 2 => 4
  | 3 => 2
  | 4 => 4
  | 5 => 1
  | 6 => 3
  | _ => 1

/-- The heads of the out-edges of the core vertices, in rotor order. -/
def coreHead : ℕ → ℕ → V
  | 0, 0 => .inr (0, 0)
  | 0, 1 => .inl 6
  | 0, _ => .inl 3
  | 1, 0 => .inl 2
  | 1, _ => .inl 3
  | 2, 0 => .inl 0
  | 2, 1 => .inl 6
  | 2, 2 => .inr (1, 0)
  | 2, _ => .inl 3
  | 3, 0 => .inl 2
  | 3, _ => .inl 4
  | 4, 0 => .inl 1
  | 4, 1 => .inr (2, 0)
  | 4, 2 => .inl 5
  | 4, _ => .inl 2
  | 5, _ => .inl 6
  | 6, 0 => .inl 5
  | 6, 1 => .inl 4
  | 6, _ => .inl 2
  | _, _ => .inl 0

/-- The out-degree. -/
def deg : V → ℕ
  | .inl a => coreDeg a.val
  | .inr _ => 2

/-- The core vertex at which the ray `c` starts: `0`, `2`, `4`. -/
def base (c : Fin 3) : V := .inl ⟨2 * c.val, by omega⟩

/-- The head of the out-edge with index `k`. -/
def headN : V → ℕ → V
  | .inl a, k => coreHead a.val k
  | .inr (c, m), k => if k = 0 then .inr (c, m + 1) else if m = 0 then base c else .inr (c, m - 1)

/-- The witness digraph. -/
def G : Digraph V where
  deg := deg
  head v i := headN v i.val

theorem deg_pos (v : V) : 0 < G.deg v := by
  have h : ∀ a : Fin 7, 0 < coreDeg a.val := by decide
  rcases v with a | p
  · exact h a
  · show 0 < 2
    omega

/-- The rotor configuration read from `r : V → ℕ` modulo the degree. -/
def toCfg (r : V → ℕ) : G.RotorConfig (∅ : Set V) := fun v => ⟨r v.1 % G.deg v.1, Nat.mod_lt _ (deg_pos v.1)⟩

theorem toCfg_congr {r r' : V → ℕ} (h : ∀ v, r v % G.deg v = r' v % G.deg v) : toCfg r = toCfg r' := by
  funext v
  exact Fin.ext (h v.1)

/-- One step of rotor walk on `G`: the rotor value at `x` goes up by one, the particle moves along the new rotor. -/
theorem walkStep_toCfg (r : V → ℕ) (x : V) :
    G.walkStep (toCfg r, x) =
      (toCfg (Function.update r x (r x % G.deg x + 1)), headN x ((r x % G.deg x + 1) % G.deg x)) := by
  have hx : x ∉ (∅ : Set V) := Set.notMem_empty x
  unfold walkStep
  rw [dif_pos hx]
  refine Prod.ext ?_ ?_
  · funext w
    show (if w = ⟨x, hx⟩ then _ else _) = _
    by_cases hw : w = ⟨x, hx⟩
    · subst hw
      rw [if_pos rfl]
      apply Fin.ext
      rw [val_finRotate]
      simp [toCfg]
    · rw [if_neg hw]
      apply Fin.ext
      have hw' : w.1 ≠ x := fun e => hw (Subtype.ext e)
      simp [toCfg, Function.update_of_ne hw']
  · show headN x (G.advance (toCfg r) ⟨x, hx⟩ ⟨x, hx⟩).val = _
    unfold advance
    rw [if_pos rfl, val_finRotate]
    rfl

/-- The same step, with the value of the rotor and the head given. -/
theorem walkStep_toCfg_of {r : V → ℕ} {x y : V} {a : ℕ} (ha : r x % G.deg x = a)
    (hy : headN x ((a + 1) % G.deg x) = y) :
    G.walkStep (toCfg r, x) = (toCfg (Function.update r x (a + 1)), y) := by
  rw [walkStep_toCfg, ha, hy]

theorem deg_inr (p : Fin 3 × ℕ) : G.deg (.inr p) = 2 := rfl

/-! ### A particle on a ray whose rotors all point back goes forward forever -/

/-- The rotor values after a particle went forward along the ray `c` from depth `m + 1` for `n` steps. -/
def rayFwd (r : V → ℕ) (c : Fin 3) (m n : ℕ) : V → ℕ := fun v =>
  match v with
  | .inr (c', j) => if c' = c ∧ m ≤ j ∧ j < m + n then 0 else r v
  | .inl _ => r v

theorem walkStep_iterate_ray (r : V → ℕ) (c : Fin 3) (m : ℕ) (hr : ∀ j, m ≤ j → r (.inr (c, j)) % 2 = 1) (n : ℕ) :
    G.walkStep^[n] (toCfg r, .inr (c, m)) = (toCfg (rayFwd r c m n), .inr (c, m + n)) := by
  induction n with
  | zero =>
    refine Prod.ext (toCfg_congr fun v => ?_) rfl
    rcases v with a | ⟨c', j⟩
    · rfl
    · simp only [rayFwd]
      split_ifs with h
      · exfalso
        obtain ⟨_, h1, h2⟩ := h
        omega
      · rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have hval : rayFwd r c m n (.inr (c, m + n)) % G.deg (.inr (c, m + n)) = 1 := by
      have := hr (m + n) (by omega)
      simp only [rayFwd]
      rw [if_neg (fun h => absurd h.2.2 (lt_irrefl _))]
      exact this
    rw [walkStep_toCfg_of (y := .inr (c, m + (n + 1))) hval (by rw [deg_inr]; simp [headN, Nat.add_assoc])]
    refine Prod.ext (toCfg_congr fun v => ?_) rfl
    · rcases v with a | ⟨c', j⟩
      · rfl
      · by_cases hv : (Sum.inr (c', j) : V) = .inr (c, m + n)
        · have h0 : rayFwd r c m (n + 1) (.inr (c, m + n)) = 0 :=
            if_pos (⟨rfl, by omega, by omega⟩ : c = c ∧ m ≤ m + n ∧ m + n < m + (n + 1))
          rw [hv, Function.update_self, h0, deg_inr]
        · rw [Function.update_of_ne hv]
          have hv' : ¬ (c' = c ∧ j = m + n) := fun h => hv (by rw [h.1, h.2])
          simp only [rayFwd]
          by_cases h1 : c' = c ∧ m ≤ j ∧ j < m + n
          · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1, Nat.lt_succ_of_lt h1.2.2⟩]
          · rw [if_neg h1, if_neg (fun h2 => by
              rcases Nat.lt_succ_iff_lt_or_eq.1 h2.2.2 with h3 | h3
              · exact h1 ⟨h2.1, h2.2.1, h3⟩
              · exact hv' ⟨h2.1, h3⟩)]

/-- The rotor values after a particle escaped along the whole ray `c`. -/
def rayAll (r : V → ℕ) (c : Fin 3) : V → ℕ := fun v =>
  match v with
  | .inr (c', _) => if c' = c then 0 else r v
  | .inl _ => r v

/-! ### Limits of rotors and stopping times -/

theorem limitRotor_eq {ρ σ : G.RotorConfig (∅ : Set V)} {o : V}
    (h : ∀ v, ∃ T, ∀ t, T ≤ t → G.rotorAt ρ o t v = σ v) : G.limitRotor ρ o = σ := by
  classical
  funext v
  obtain ⟨T, hT⟩ := h v
  have hex : ∃ T, ∀ t, T ≤ t → G.rotorAt ρ o t v = G.rotorAt ρ o T v :=
    ⟨T, fun t ht => (hT t ht).trans (hT T le_rfl).symm⟩
  unfold limitRotor
  rw [dif_pos hex]
  have h1 := Nat.find_spec hex (max T (Nat.find hex)) (le_max_right _ _)
  rw [← h1, hT _ (le_max_left _ _)]

/-- A particle that escapes along the ray `c`: it is at the start of the ray at time `t₀`, with all rotors of the ray
pointing back; its rotors converge to `rayAll`. -/
theorem limitRotor_of_escape {r r₁ : V → ℕ} {o : V} {c : Fin 3} {t₀ : ℕ}
    (h₀ : G.walkStep^[t₀] (toCfg r, o) = (toCfg r₁, .inr (c, 0))) (hr : ∀ j, r₁ (.inr (c, j)) % 2 = 1) :
    G.limitRotor (toCfg r) o = toCfg (rayAll r₁ c) := by
  apply limitRotor_eq
  intro v
  refine ⟨t₀ + (match v.1 with | .inr (_, j) => j + 1 | .inl _ => 0), fun t ht => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right _ _) ht)
  have hn : (match v.1 with | .inr (_, j) => j + 1 | .inl _ => 0) ≤ n := by omega
  unfold rotorAt
  rw [add_comm, Function.iterate_add_apply, h₀, walkStep_iterate_ray r₁ c 0 (fun j _ => hr j) n]
  apply Fin.ext
  show rayFwd r₁ c 0 n v.1 % G.deg v.1 = rayAll r₁ c v.1 % G.deg v.1
  obtain ⟨w, hw⟩ := v
  rcases w with a | ⟨c', j⟩
  · rfl
  · simp only at hn
    simp only [rayFwd, rayAll]
    by_cases hc : c' = c
    · rw [if_pos ⟨hc, Nat.zero_le _, by omega⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.1), if_neg hc]

/-- The position of an escaping particle after time `t₀`. -/
theorem rotorWalk_of_escape {r r₁ : V → ℕ} {o : V} {c : Fin 3} {t₀ : ℕ}
    (h₀ : G.walkStep^[t₀] (toCfg r, o) = (toCfg r₁, .inr (c, 0))) (hr : ∀ j, r₁ (.inr (c, j)) % 2 = 1) (n : ℕ) :
    G.rotorWalk (toCfg r) o (t₀ + n) = .inr (c, n) := by
  unfold rotorWalk
  rw [add_comm, Function.iterate_add_apply, h₀, walkStep_iterate_ray r₁ c 0 (fun j _ => hr j) n, zero_add]

/-! ### Balls -/

/-- A lower bound for the distance from `o = 0`: the distance itself. -/
def dist0 : V → ℕ
  | .inl a => match a.val with
    | 0 => 0
    | 1 => 3
    | 2 => 2
    | 3 => 1
    | 4 => 2
    | 5 => 2
    | _ => 1
  | .inr (c, m) => (if c.val = 0 then 1 else 3) + m

theorem dist0_head (v : V) (i : Fin (G.deg v)) : dist0 (G.head v i) ≤ dist0 v + 1 := by
  have key : ∀ a : Fin 7, ∀ k : Fin 4, k.val < coreDeg a.val →
      dist0 (coreHead a.val k.val) ≤ dist0 (.inl a) + 1 := by decide
  have hdeg : ∀ a : Fin 7, coreDeg a.val ≤ 4 := by decide
  have hb : ∀ c : Fin 3, dist0 (base c) ≤ dist0 (.inr (c, 0)) + 1 := by decide
  rcases v with a | ⟨c, m⟩
  · obtain ⟨k, hk⟩ := i
    exact key a ⟨k, lt_of_lt_of_le hk (hdeg a)⟩ hk
  · obtain ⟨k, hk⟩ := i
    show dist0 (headN (.inr (c, m)) k) ≤ dist0 (.inr (c, m)) + 1
    simp only [headN]
    split_ifs with h0 hm
    · simp only [dist0]
      split_ifs <;> omega
    · subst hm
      exact hb c
    · simp only [dist0]
      split_ifs <;> omega

theorem dist0_le_of_reachesIn {k : ℕ} {v w : V} (h : G.ReachesIn k v w) : dist0 w ≤ dist0 v + k := by
  induction h with
  | refl => omega
  | step hvw _ ih =>
    obtain ⟨i, rfl⟩ := hvw
    have := dist0_head _ i
    omega

/-- The origin of the experiments. -/
def o : V := .inl 0

theorem not_mem_ballOut {y : V} {r : ℕ} (h : r < dist0 y) : y ∉ G.ballOut o r := by
  rintro ⟨k, hk, hr⟩
  have := dist0_le_of_reachesIn hr
  have h0 : dist0 o = 0 := rfl
  omega

theorem adj_of {v w : V} (k : ℕ) (hk : k < G.deg v) (h : headN v k = w) : G.Adj v w := ⟨⟨k, hk⟩, h⟩

end LaplacianGrowth.FiniteBall
