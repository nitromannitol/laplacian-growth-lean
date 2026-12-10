import LaplacianGrowth.Rotor.CombDiamond

/-!
# The comb with lopsided cyclic orders (`x.comb-lopsided`): the mean of an indicator

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.comb-lopsided`, lines 5389-5395: "The edge `(v, par(v))`
has a uniform position among the `2(d - j + 1)` places of the cyclic order at `v` after the initial rotor, and
`(v, 2v - par(v))` is `m_{j,s}` places after it, so the indicator at `v` has mean `q_{j,s}`." Here this is proved for any
offset `m`, `1 ≤ m < deg v`: with a uniform initial rotor, the edge `i` precedes the edge `j` that is `m` places after it
with probability `1 - m / deg v` (`edgeInd_mean_offset`). For `m = deg v / 2` this is the half-turn case
`edgeInd_mean` of `t.comb-diamond`.
-/

open MeasureTheory

namespace LaplacianGrowth

/-- If `j` is `m` places after `i` in the cyclic order of `Fin δ` (`1 ≤ m < δ`), then, in the order that starts just after
`r`, `i` comes before `j` exactly when the position of `i` is at most `δ - m`. -/
theorem posR_lt_iff_of_offset (δ m : ℕ) (hm1 : 1 ≤ m) (hm : m < δ) (r i j : Fin δ)
    (h : (j.val + δ - i.val) % δ = m) : posR r i < posR r j ↔ posR r i ≤ δ - m := by
  have hb := posR_bounds r i
  have hi : i.val = (r.val + posR r i) % δ := congrArg Fin.val (eq_advR_posR r i)
  have hj : j.val = (r.val + (posR r i + m)) % δ := by
    have h1 : Nat.ModEq δ (j.val + δ - i.val) m := by
      unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt hm]
    have h2 : Nat.ModEq δ (j.val + δ - i.val + i.val) (m + i.val) := h1.add_right _
    have h3 : j.val + δ - i.val + i.val = j.val + δ := by have := i.2; omega
    rw [h3] at h2
    have h4 : Nat.ModEq δ j.val (m + i.val) := (Nat.add_modEq_right (n := δ)).symm.trans h2
    have h5 : Nat.ModEq δ i.val (r.val + posR r i) := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt i.2]; exact hi
    have h6 : Nat.ModEq δ j.val (r.val + (posR r i + m)) := by
      refine h4.trans ?_
      have := h5.add_left m
      refine this.trans ?_
      rw [show m + (r.val + posR r i) = r.val + (posR r i + m) by ring]
    unfold Nat.ModEq at h6
    rw [← h6, Nat.mod_eq_of_lt j.2]
  have hjr : j = advR r (posR r i + m) := Fin.ext hj
  by_cases hc : posR r i ≤ δ - m
  · have : posR r j = posR r i + m := by
      rw [hjr]; exact posR_advR r _ (by omega) (by omega)
    constructor
    · intro _; exact hc
    · intro _; omega
  · have e : advR r (posR r i + m) = advR r (posR r i + m - δ) := by
      have := advR_add r (posR r i + m - δ)
      rw [show posR r i + m - δ + δ = posR r i + m by omega] at this
      exact this
    have : posR r j = posR r i + m - δ := by
      rw [hjr, e]; exact posR_advR r _ (by omega) (by omega)
    constructor
    · intro _; omega
    · intro hh; omega

/-- Over the `δ` choices of the initial rotor `r`, the edge `i` precedes the edge `j` that is `m` places after it
(`1 ≤ m < δ`) for exactly `δ - m` of them: the position of `i` after `r` is uniform on `1, …, δ`. -/
theorem offset_count (δ m : ℕ) (hm1 : 1 ≤ m) (hm : m < δ) (i j : Fin δ) (h : (j.val + δ - i.val) % δ = m) :
    (Finset.univ.filter fun r : Fin δ => posR r i < posR r j).card = δ - m := by
  have : (Finset.Icc 1 (δ - m)).card = δ - m := by simp
  rw [← this]
  refine Finset.card_bij (fun r _ => posR r i) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [posR_lt_iff_of_offset δ m hm1 hm r i j h] at hr
    simp only [Finset.mem_Icc]
    exact ⟨(posR_bounds r i).1, hr⟩
  · intro r _ r' _ hh; exact posR_left_inj i hh
  · intro p hp
    simp only [Finset.mem_Icc] at hp
    obtain ⟨r, hr⟩ := posR_left_surj i hp.1 (by omega)
    refine ⟨r, ?_, hr⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [posR_lt_iff_of_offset δ m hm1 hm r i j h, hr]; exact hp.2

variable {d : ℕ}

/-- Solution of `x.comb-lopsided`, lines 5389-5395: at a vertex `v = par y ≠ 0` of the comb from which the path continues
straight on to `y = 2v - par(v)`, if the edge `(v, y)` is `m` places after the edge `(v, par v)` in the cyclic order
(`1 ≤ m < deg v`), then under a uniform initial rotor at `v` the indicator that `(v, par v)` precedes `(v, y)` has mean
`1 - m / deg v` (the book's `q_{j,s}` with `deg v = 2(d - j + 1)` and `m = m_{j,s}`). -/
theorem edgeInd_mean_offset (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) {y : Fin d → ℤ} (hy : y ≠ 0)
    (hpy : combPar y ≠ 0) (m : ℕ) (hm1 : 1 ≤ m) (hm : m < G.deg (combPar y))
    (hoff : ∀ i j : Fin (G.deg (combPar y)), G.head (combPar y) i = combPar (combPar y) → G.head (combPar y) j = y →
      (j.val + G.deg (combPar y) - i.val) % G.deg (combPar y) = m) :
    ∫ r, edgeInd G (combPar y) (combPar (combPar y)) y r ∂(uniformLaw (G.deg (combPar y))) =
      1 - (m : ℝ) / G.deg (combPar y) := by
  classical
  set v := combPar y with hv
  obtain ⟨i, hi⟩ : G.Adj v (combPar v) := (hG.2 _ _).2 (Or.inl ⟨hpy, rfl⟩)
  obtain ⟨j, hj⟩ : G.Adj v y := (hG.2 _ _).2 (Or.inr ⟨hy, rfl⟩)
  have hturn := hoff i j hi hj
  have hδ : 1 ≤ G.deg v := by have := i.2; omega
  have hinj := hG.1.2 v
  have key : ∀ r : Fin (G.deg v), edgeInd G v (combPar v) y r = if posR r i < posR r j then 1 else 0 := by
    intro r
    unfold edgeInd
    by_cases hlt : posR r i < posR r j
    · rw [if_pos hlt, if_pos ⟨i, j, hi, hj, hlt⟩]
    · rw [if_neg hlt, if_neg]
      rintro ⟨i', j', hi', hj', hl⟩
      have e1 : i' = i := hinj (hi'.trans hi.symm)
      have e2 : j' = j := hinj (hj'.trans hj.symm)
      subst e1 e2
      exact hlt hl
  rw [uniformLaw_integral _ hδ]
  simp only [key]
  rw [Finset.sum_boole, offset_count _ m hm1 hm i j hturn]
  have hδ' : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast (by omega : G.deg v ≠ 0)
  rw [Nat.cast_sub hm.le]
  field_simp

end LaplacianGrowth
