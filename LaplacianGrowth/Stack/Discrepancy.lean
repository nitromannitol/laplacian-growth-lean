import LaplacianGrowth.Stack.Rotor
import Mathlib.Data.Int.CardIntervalMod

/-!
# The discrepancy of a rotor stack (`eq:rotor-discrepancy-bound`)

`chapter-rotor-router-single-source.tex`, lines 98-110: for a rotor stack at `x` and `m = 2dq + k` with `0 ≤ k < 2d`,
`k` of the neighbours of `x` have received `q + 1` of the first `m` particles to leave `x` and the others `q`
(`IsRotorStack.arrowCount_zd`, `IsRotorStack.card_nbrs_arrowCount_zd`); hence `Disc_ρ(x, y, m)` is `1 - k/(2d)` for those
`k` neighbours and `-k/(2d)` for the others (`IsRotorStack.stackDisc_zd_eq`), and since `0 ≤ k ≤ 2d - 1`,
`|Disc_ρ(x, y, m)| ≤ 1 - 1/(2d)` (`IsRotorStack.abs_stackDisc_le`).

The count of the arrows of a rotor stack that equal a given out-edge (`IsRotorStack.card_filter_eq`) holds on every
digraph.
-/

namespace LaplacianGrowth.Stack

open Finset

variable {V : Type*} [DecidableEq V] {G : Digraph V}

omit [DecidableEq V] in
/-- A rotor stack is periodic (RR 98-99): the `j`-th arrow at `x` is the arrow of index `j mod deg x`. -/
theorem IsRotorStack.apply_mod {ρ : Stacks G} (h : IsRotorStack ρ) (x : V) (j : ℕ) :
    ρ x j = ρ x (j % G.deg x) := by
  have key : ∀ i q : ℕ, ρ x (i + G.deg x * q) = ρ x i := by
    intro i q
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, (h x).1, ih]
  conv_lhs => rw [← Nat.mod_add_div j (G.deg x)]
  exact key _ _

omit [DecidableEq V] in
/-- The arrows of a rotor stack at `x` (RR 98-99, 101-103): among the first `m` arrows at `x`, the out-edge that appears
in position `i₀` of the first `deg x` arrows appears `q + 1` times if `i₀ < k` and `q` times otherwise, where
`m = (deg x) q + k` with `0 ≤ k < deg x`. -/
theorem IsRotorStack.card_filter_eq {ρ : Stacks G} (h : IsRotorStack ρ) (x : V) (i₀ : Fin (G.deg x)) (m : ℕ) :
    #{j ∈ range m | ρ x j = ρ x i₀} = m / G.deg x + if (i₀ : ℕ) < m % G.deg x then 1 else 0 := by
  have hn : 0 < G.deg x := i₀.pos
  have key : ∀ j, ρ x j = ρ x i₀ ↔ j ≡ i₀ [MOD G.deg x] := by
    intro j
    rw [h.apply_mod x j, Nat.ModEq, Nat.mod_eq_of_lt i₀.isLt]
    constructor
    · intro hj
      exact congrArg Fin.val ((h x).2 (a₁ := ⟨j % G.deg x, Nat.mod_lt _ hn⟩) (a₂ := i₀) hj)
    · intro hj
      rw [hj]
  rw [Finset.filter_congr fun j _ => key j, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card m hn,
    Nat.mod_eq_of_lt i₀.isLt]

/-- On `ℤ^d` (RR 100-103): for a rotor stack at `x` and a neighbour `y` of `x`, let `i₀` be the position of the arrow
`(x, y)` among the first `2d` arrows at `x`. With `m = 2dq + k`, `0 ≤ k < 2d`, the number of the first `m` particles to
leave `x` that move to `y` is `q + 1` if `i₀ < k` and `q` otherwise. -/
theorem IsRotorStack.arrowCount_zd {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) {x y : Fin d → ℤ}
    (hxy : (zd d).Adj x y) :
    ∃ i₀ : Fin ((zd d).deg x), (zd d).head x (ρ x i₀) = y ∧
      ∀ m, arrowCount ρ x y m = m / (2 * d) + if (i₀ : ℕ) < m % (2 * d) then 1 else 0 := by
  obtain ⟨e, he⟩ := hxy
  obtain ⟨i₀, hi₀⟩ := Finite.surjective_of_injective (h x).2 e
  refine ⟨i₀, by simp only at hi₀; rw [hi₀, he], fun m => ?_⟩
  have hfilter : ∀ j, (zd d).head x (ρ x j) = y ↔ ρ x j = ρ x i₀ := by
    intro j
    simp only at hi₀
    rw [hi₀, ← he]
    exact ⟨fun hj => (zd_isSimple d).2 x hj, fun hj => by rw [hj]⟩
  unfold arrowCount
  rw [Finset.filter_congr fun j _ => hfilter j]
  exact h.card_filter_eq x i₀ m

/-- On `ℤ^d` (RR 101-103): for a rotor stack at `x` and `m = 2dq + k` with `0 ≤ k < 2d`, every neighbour of `x` has
received `q` or `q + 1` of the first `m` particles to leave `x`. -/
theorem IsRotorStack.arrowCount_zd_eq {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) {x y : Fin d → ℤ}
    (hxy : (zd d).Adj x y) (m : ℕ) :
    (m % (2 * d) ≠ 0 ∧ arrowCount ρ x y m = m / (2 * d) + 1) ∨ arrowCount ρ x y m = m / (2 * d) := by
  obtain ⟨i₀, -, hi₀⟩ := h.arrowCount_zd hxy
  rw [hi₀ m]
  split_ifs with hk
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr rfl

/-- On `ℤ^d` (RR 101-103): for a rotor stack at `x` and `m = 2dq + k` with `0 ≤ k < 2d`, exactly `k` of the neighbours
of `x` have received `q + 1` of the first `m` particles to leave `x` (and the others `q`, `arrowCount_zd_eq`). -/
theorem IsRotorStack.card_nbrs_arrowCount_zd {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) (x : Fin d → ℤ)
    (m : ℕ) : #{y ∈ zdNbrs d x | arrowCount ρ x y m = m / (2 * d) + 1} = m % (2 * d) := by
  have hd : 0 < 2 * d := (ρ x 0).pos
  -- the neighbours of `x`, listed by the position of their arrow among the first `2d` arrows at `x`
  set f : Fin ((zd d).deg x) → Fin d → ℤ := fun i => (zd d).head x (ρ x i) with hf
  have hfinj : Function.Injective f := fun i i' hii' => (h x).2 ((zd_isSimple d).2 x hii')
  have hcount : ∀ i, arrowCount ρ x (f i) m = m / (2 * d) + if (i : ℕ) < m % (2 * d) then 1 else 0 := by
    intro i
    obtain ⟨i₀, hi₀, hc⟩ := h.arrowCount_zd (y := f i) ⟨ρ x i, rfl⟩
    have : i₀ = i := (h x).2 ((zd_isSimple d).2 x hi₀)
    rw [hc m, this]
  have himage : zdNbrs d x = univ.image f := by
    ext y
    simp only [mem_zdNbrs, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨i, hi⟩ := Finite.surjective_of_injective (h x).2 e
      exact ⟨i, by simp only [hf]; simp only at hi; rw [hi, he]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ρ x i, rfl⟩
  rw [himage, Finset.filter_image, Finset.card_image_of_injective _ hfinj]
  have hcard : #(univ.filter fun i : Fin ((zd d).deg x) => (i : ℕ) < m % (2 * d)) = m % (2 * d) := by
    rw [Fin.card_filter_val_lt]
    exact min_eq_right (Nat.mod_lt _ hd).le
  rw [← hcard]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hcount i]
  split_ifs with hi <;> simp [hi]

/-- The exact values of the discrepancy of a rotor stack on `ℤ^d` (RR 100-104): with `m = 2dq + k`, `0 ≤ k < 2d`,
`Disc_ρ(x, y, m)` equals `1 - k/(2d)` for the `k` neighbours `y` of `x` that have received `q + 1` of the first `m`
particles (so `k ≥ 1` in that case), and `-k/(2d)` for the others. -/
theorem IsRotorStack.stackDisc_zd_eq {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) {x y : Fin d → ℤ}
    (hxy : (zd d).Adj x y) (m : ℕ) :
    (m % (2 * d) ≠ 0 ∧ stackDisc ρ x y m = 1 - ((m % (2 * d) : ℕ) : ℝ) / (2 * d)) ∨
      stackDisc ρ x y m = -(((m % (2 * d) : ℕ) : ℝ) / (2 * d)) := by
  have hd : 0 < 2 * d := (ρ x 0).pos
  have hd' : (2 * (d : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * d := by exact_mod_cast hd
    exact this.ne'
  have hm : (m : ℝ) = 2 * d * ((m / (2 * d) : ℕ) : ℝ) + ((m % (2 * d) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod m (2 * d)).symm
  have hdisc : stackDisc ρ x y m = (arrowCount ρ x y m : ℝ) - m / (2 * d) := stackDisc_zd ρ hxy m
  rcases h.arrowCount_zd_eq hxy m with ⟨hk, hc⟩ | hc
  · refine Or.inl ⟨hk, ?_⟩
    rw [hdisc, hc, hm, add_div, mul_div_cancel_left₀ _ hd']
    push_cast
    ring
  · refine Or.inr ?_
    rw [hdisc, hc, hm, add_div, mul_div_cancel_left₀ _ hd']
    ring

/-- `eq:rotor-discrepancy-bound` (RR 98-110): every rotor stack on `ℤ^d` satisfies `|Disc_ρ(x, y, m)| ≤ 1 - 1/(2d)` for
every edge `(x, y)` and every integer `m ≥ 0`. Proof (RR 100-105): by `stackDisc_zd_eq` the discrepancy is `1 - k/(2d)`
(with `k ≥ 1`) or `-k/(2d)`, and `0 ≤ k ≤ 2d - 1`. (`d ≥ 1` because the stacks of `ℤ^0` would need an out-edge at the
single site.) -/
theorem IsRotorStack.abs_stackDisc_le {d : ℕ} {ρ : Stacks (zd d)} (h : IsRotorStack ρ) {x y : Fin d → ℤ}
    (hxy : (zd d).Adj x y) (m : ℕ) : |stackDisc ρ x y m| ≤ 1 - 1 / (2 * d) := by
  have hd : 0 < 2 * d := (ρ x 0).pos
  have hD : (0 : ℝ) < 2 * d := by exact_mod_cast hd
  have hk : ((m % (2 * d) : ℕ) : ℝ) + 1 ≤ 2 * d := by
    have := Nat.mod_lt m hd
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ ((m % (2 * d) : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases h.stackDisc_zd_eq hxy m with ⟨hk1, he⟩ | he
  · have hk1' : (1 : ℝ) ≤ ((m % (2 * d) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk1
    have h1 : ((m % (2 * d) : ℕ) : ℝ) / (2 * d) ≤ 1 := (div_le_one hD).2 (by linarith)
    have h2 : 1 / (2 * d : ℝ) ≤ ((m % (2 * d) : ℕ) : ℝ) / (2 * d) := div_le_div_of_nonneg_right hk1' hD.le
    rw [he, abs_of_nonneg (by linarith)]
    linarith
  · rw [he, abs_neg, abs_of_nonneg (div_nonneg hk0 hD.le), le_sub_iff_add_le, ← add_div, div_le_one hD]
    exact hk
end LaplacianGrowth.Stack
