import LaplacianGrowth.Rotor.ActionFree

/-!
# Rotor side of `x.swee.hong.lemma35`: edge traversals and conservation of particles

`chapter-solutions.tex` (pin 65beea4), solution of `x.swee.hong.lemma35`, lines 5037-5099. The `n` rotor walks from `o`
are a legal actuation list `l` from `(n·1_o, ρ)` ending stable; `ℓ_n(ρ, y)` is the number of actuations of `y` in `l`,
and the number `N_n(y, x)` of traversals of the oriented edge `(y, x)` is the departure count
`nu y (ρ y) (ℓ_n(ρ, y)) x`. Everything is written on the vertex set `V`, with value `0` at the sink `s`.
-/

namespace LaplacianGrowth.ExercisesVisits

open Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- On a simple digraph (injective heads) there is at most one edge from `y` to `x`. -/
theorem adj_le_one {y : V} (hinj : Function.Injective (G.head y)) (x : V) : G.adj y x ≤ 1 := by
  unfold adj
  refine Finset.card_le_one.2 fun a ha b hb => hinj ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  rw [ha, hb]

/-- An edge from `y` to `x` is counted by `adj`. -/
theorem one_le_adj {y x : V} (h : G.Adj y x) : 1 ≤ G.adj y x := by
  obtain ⟨i, hi⟩ := h
  unfold adj
  exact Finset.card_pos.2 ⟨i, by simp [hi]⟩

/-- Solution lines 5038-5045, "by the rotor mechanism at `y`": the departures from `y` toward its neighbour `x` after `c`
actuations number `N` with `|N - c/deg(y)| ≤ 1`. Write `c = deg(y) q + m` with `m < deg(y)`: the `q` full turns send
exactly `q` particles along the edge `(y, x)` (`nu_deg_mul_add`), and the last `m < deg(y)` departures send at most one
(`nu_mono`, `nu_deg`). -/
theorem abs_nu_sub_le {Z : Set V} (v : {v : V // v ∉ Z}) (hinj : Function.Injective (G.head v.1)) (r : Fin (G.deg v.1))
    (c : ℕ) {x : V} (hadj : G.Adj v.1 x) :
    |(G.nu v r c x : ℝ) - c / G.deg v.1| ≤ 1 := by
  have hd : 0 < G.deg v.1 := Fin.pos r
  have hdR : (0 : ℝ) < G.deg v.1 := by exact_mod_cast hd
  have hadj1 : G.adj v.1 x = 1 := le_antisymm (adj_le_one G hinj x) (one_le_adj G hadj)
  have hc := (Nat.div_add_mod c (G.deg v.1)).symm
  have hm := Nat.mod_lt c hd
  have hN : G.nu v r c x = G.nu v r (c % G.deg v.1) x + c / G.deg v.1 := by
    conv_lhs => rw [hc]
    rw [nu_deg_mul_add, hadj1, mul_one]
  have hle : G.nu v r (c % G.deg v.1) x ≤ 1 := by
    have := G.nu_mono v r x hm.le
    simp only at this
    rw [nu_deg, hadj1] at this
    exact this
  have hcR : (c : ℝ) / G.deg v.1 = ((c / G.deg v.1 : ℕ) : ℝ) + ((c % G.deg v.1 : ℕ) : ℝ) / G.deg v.1 := by
    conv_lhs => rw [hc]
    push_cast
    rw [add_div, mul_div_cancel_left₀ _ hdR.ne']
  have hm0 : (0 : ℝ) ≤ ((c % G.deg v.1 : ℕ) : ℝ) / G.deg v.1 := by positivity
  have hm1 : ((c % G.deg v.1 : ℕ) : ℝ) / G.deg v.1 < 1 :=
    (div_lt_one hdR).2 (by exact_mod_cast hm)
  have hleR : (G.nu v r (c % G.deg v.1) x : ℝ) ≤ 1 := by exact_mod_cast hle
  have h0R : (0 : ℝ) ≤ G.nu v r (c % G.deg v.1) x := Nat.cast_nonneg _
  rw [hN, hcR, abs_le]
  push_cast
  constructor <;> linarith

/-- Departures from `y` toward a vertex `x` that is not a neighbour: none (`N(y, x) = 0`). -/
theorem nu_eq_zero_of_not_adj {Z : Set V} (v : {v : V // v ∉ Z}) (r : Fin (G.deg v.1)) (c : ℕ) {x : V}
    (hadj : ¬ G.Adj v.1 x) : G.nu v r c x = 0 := by
  have hd : 0 < G.deg v.1 := Fin.pos r
  have hc := (Nat.div_add_mod c (G.deg v.1)).symm
  have hm := Nat.mod_lt c hd
  have h0 := Digraph.divSupp_adj_eq_zero G _ _ hadj
  have hle := G.nu_mono v r x hm.le
  simp only at hle
  rw [nu_deg, h0] at hle
  rw [hc, nu_deg_mul_add, h0, mul_zero, add_zero]
  omega

variable [Fintype V]

open Classical in
/-- `ℓ_n(ρ, y)`: the number of actuations of `y` in `l`, as a function on `V` (`0` at the sink `s`). -/
noncomputable def visits {s : V} (l : List {v : V // v ∉ ({s} : Set V)}) (y : V) : ℝ :=
  if hy : y ∉ ({s} : Set V) then (l.count ⟨y, hy⟩ : ℝ) else 0

open Classical in
/-- `N_n(y, x)`: the number of traversals of the oriented edge `(y, x)`, i.e. of departures from `y` to `x` during `l`
(`0` for `y = s`, since the walks stop at `s`). -/
noncomputable def traversals {s : V} (ρ : G.RotorConfig {s}) (l : List {v : V // v ∉ ({s} : Set V)}) (y x : V) : ℝ :=
  if hy : y ∉ ({s} : Set V) then (G.nu ⟨y, hy⟩ (ρ ⟨y, hy⟩) (l.count ⟨y, hy⟩) x : ℝ) else 0

/-- Solution lines 5059-5066, "by conservation of particles at a non-sink vertex `x`":
`ℓ_n(ρ, x) = n 1{x = o} + ∑_{y ∼ x} N_n(y, x)` (the sum is over all `y`; `N_n(y, x) = 0` unless `y ∼ x`, and
`N_n(s, x) = 0`). The particles at `x` at the end are `0` (`balance_of_stable`). -/
theorem visits_eq_sum_traversals {s : V} (σ : V → ℕ) (ρ : G.RotorConfig {s})
    (l : List {v : V // v ∉ ({s} : Set V)}) (hl : G.IsLegalAct ⟨σ, ρ⟩ l)
    (hst : (G.actuateList ⟨σ, ρ⟩ l).IsStable) {x : V} (hx : x ∉ ({s} : Set V)) :
    visits l x = σ x + ∑ y, traversals G ρ l y x := by
  classical
  have hb := G.balance_of_stable ⟨σ, ρ⟩ l hl hst Finset.univ (fun _ => Finset.mem_univ _) ⟨x, hx⟩
  have hbR : (σ x : ℝ) - (l.count ⟨x, hx⟩ : ℝ) +
      ∑ v : {v : V // v ∉ ({s} : Set V)}, (G.nu v (ρ v) (l.count v) x : ℝ) = 0 := by
    exact_mod_cast hb
  have hsum : ∑ y, traversals G ρ l y x =
      ∑ v : {v : V // v ∉ ({s} : Set V)}, (G.nu v (ρ v) (l.count v) x : ℝ) := by
    rw [← Finset.sum_filter_of_ne (p := fun y => y ∉ ({s} : Set V))
      (fun y _ hy => by by_contra h; exact hy (by unfold traversals; rw [dif_neg (not_not.2 h)]))]
    rw [Finset.sum_subtype (p := fun y => y ∉ ({s} : Set V)) (Finset.univ.filter fun y => y ∉ ({s} : Set V))
      (by simp)]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold traversals
    rw [dif_pos v.2]
  rw [hsum]
  unfold visits
  rw [dif_pos hx]
  linarith

end LaplacianGrowth.ExercisesVisits
