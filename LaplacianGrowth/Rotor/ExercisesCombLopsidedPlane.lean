import LaplacianGrowth.Rotor.ExercisesCombLopsidedRange
import Mathlib.Analysis.Convex.Combination
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The comb with lopsided cyclic orders (`x.comb-lopsided`): part (a), the plane with the order N, E, W, S

`chapter-solutions.tex` (pin `65beea4`), lines 5380-5385 and 5426. In `ℤ^2` (first coordinate east, second
north) with the cyclic order N, E, W, S on the axis, the straight edge at a vertex `x = (x_0, 0)` with `x_0 > 0` comes
three edges after the parent edge (W, S, N, E), and one edge after it when `x_0 < 0` (E, W); on a tooth the degree is
`2`. So `m_{1,+} = 3` and the other offsets are `1` (`news_offsets`), `q_{1,+} = 1/4`, `q_{1,-} = 3/4`,
`q_{2,±} = 1/2`, and `nK` is the quadrilateral `P_n` with vertices `(4n, 0)`, `(-4n/3, 0)`, `(0, ±2n)` (`plane_hull`).
Part (a) is then the shape theorem `lop_shape` for these offsets (`plane_part_a`).
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace LaplacianGrowth

namespace CombLopsided

/-- The offsets of the order N, E, W, S: `m_{1,+} = 3` (index `0`, positive side), all others `1`. -/
def mNEWS : Fin 2 → Bool → ℕ := fun j s => if j = 0 ∧ s = true then 3 else 1

theorem mNEWS_bounds : ∀ (j : Fin 2) (s : Bool), 1 ≤ mNEWS j s ∧ mNEWS j s < 2 * (2 - j.val) := by
  decide

theorem offset_three (a b D : ℕ) (hD : D = 4) (ha : a < D) (hb : b = (((a + 1) % D + 1) % D + 1) % D) :
    (b + D - a) % D = 3 := by
  subst hD; omega

theorem offset_one (a b D : ℕ) (ha : a < D) (hb : b = (a + 1) % D) (hD : D = 4) : (b + D - a) % D = 1 := by
  subst hD; omega

theorem offset_two (a b D : ℕ) (hD : D = 2) (ha : a < D) (hb' : b < D) (hab : a ≠ b) : (b + D - a) % D = 1 := by
  subst hD; omega

/-- Solution lines 5380-5383: with the cyclic order N, E, W, S on the axis, the offsets are `m_{1,+} = 3` and `1`
otherwise (FILL: the book reads the offsets off the order; here the order is followed edge by edge with `finRotate`,
and on a tooth the degree is `2`). -/
theorem news_offsets (G : Digraph (Fin 2 → ℤ)) (hG : IsCombMechanism G)
    (hN : ∀ x : Fin 2 → ℤ, x 1 = 0 → ∀ i : Fin (G.deg x),
      (G.head x i - x = Pi.single 1 1 → G.head x (finRotate _ i) - x = Pi.single 0 1) ∧
      (G.head x i - x = Pi.single 0 1 → G.head x (finRotate _ i) - x = Pi.single 0 (-1)) ∧
      (G.head x i - x = Pi.single 0 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 (-1)) ∧
      (G.head x i - x = Pi.single 1 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 1)) :
    LopOffsets G mNEWS := by
  intro j s
  refine ⟨(mNEWS_bounds j s).1, (mNEWS_bounds j s).2, ?_⟩
  intro x hxj htop hs i i' hi hi'
  have hj : IsTop x j := ⟨hxj, htop⟩
  have hdeg := comb_deg_top G hG hj
  obtain ⟨hpar, hstr⟩ := single_sign_eq hj
  have hinj := hG.1.2 x
  have hne : i ≠ i' := by
    intro hii
    have hh : combPar x = x + x - combPar x := by rw [← hi', ← hii]; exact hi.symm
    rw [hstr, hpar] at hh
    have := congrFun hh j
    simp only [Pi.add_apply, Pi.single_eq_same, add_right_inj] at this
    rcases int_sign_cases hxj with h | h <;> rw [h] at this <;> norm_num at this
  fin_cases j
  · -- the axis: degree `4`
    have hx1 : x 1 = 0 := htop 1 (by decide)
    have hD : G.deg x = 4 := by rw [hdeg]; rfl
    simp only [Fin.zero_eta, Fin.isValue] at hpar hstr hs
    cases s with
    | true =>
      have hpos : 0 < x 0 := hs.2 rfl
      have hsg : (x 0).sign = 1 := Int.sign_eq_one_of_pos hpos
      have h0 : G.head x i - x = Pi.single 0 (-1) := by rw [hi, hpar, hsg]; abel
      have h1 := (hN x hx1 i).2.2.1 h0
      have h2 := (hN x hx1 _).2.2.2 h1
      have h3 := (hN x hx1 _).1 h2
      have heq : G.head x (finRotate _ (finRotate _ (finRotate _ i))) = G.head x i' := by
        rw [hi', hstr, hsg]
        have := congrArg (· + x) h3
        simp only [sub_add_cancel] at this
        rw [this]; abel
      have hii := hinj heq
      change _ = 3
      refine offset_three i.val i'.val (G.deg x) hD i.isLt ?_
      rw [← hii, val_finRotate, val_finRotate, val_finRotate]
    | false =>
      have hneg : x 0 < 0 := by
        rcases lt_trichotomy (x 0) 0 with h | h | h
        · exact h
        · exact absurd h hxj
        · exact absurd (hs.1 h) (by simp)
      have hsg : (x 0).sign = -1 := Int.sign_eq_neg_one_of_neg hneg
      have h0 : G.head x i - x = Pi.single 0 1 := by rw [hi, hpar, hsg]; simp
      have h1 := (hN x hx1 i).2.1 h0
      have heq : G.head x (finRotate _ i) = G.head x i' := by
        rw [hi', hstr, hsg]
        have := congrArg (· + x) h1
        simp only [sub_add_cancel] at this
        rw [this]; abel
      have hii := hinj heq
      change _ = 1
      exact offset_one i.val i'.val (G.deg x) i.isLt (by rw [← hii, val_finRotate]) hD
  · -- a tooth: degree `2`
    have hD : G.deg x = 2 := by rw [hdeg]; rfl
    change _ = 1
    exact offset_two i.val i'.val (G.deg x) hD i.isLt i'.isLt fun h => hne (Fin.ext h)

/-! ### `nK = P_n` -/

theorem lopQ_news_zero (s : Bool) : lopQ mNEWS 0 s = if s then 1 / 4 else 3 / 4 := by
  cases s <;> norm_num [lopQ, mNEWS]

theorem lopQ_news_one (s : Bool) : lopQ mNEWS 1 s = 1 / 2 := by
  cases s <;> norm_num [lopQ, mNEWS]

/-- `F` in the plane: `F(a, b) = a⁺/4 + 3a⁻/4 + (b⁺ + b⁻)/2`. -/
theorem lopFR_news (y : Fin 2 → ℝ) :
    lopFR mNEWS y = max (y 0) 0 / 4 + 3 * max (-y 0) 0 / 4 + (max (y 1) 0 + max (-y 1) 0) / 2 := by
  unfold lopFR
  rw [Fin.sum_univ_two, lopQ_news_zero, lopQ_news_one]
  rcases le_or_gt (y 0) 0 with h0 | h0 <;> rcases le_total (y 1) 0 with h1 | h1
  · rw [decide_eq_false (not_lt.2 h0), abs_of_nonpos h0, abs_of_nonpos h1, max_eq_right h0,
      max_eq_left (by linarith : 0 ≤ -y 0), max_eq_right h1, max_eq_left (by linarith : 0 ≤ -y 1)]
    simp; ring
  · rw [decide_eq_false (not_lt.2 h0), abs_of_nonpos h0, abs_of_nonneg h1, max_eq_right h0,
      max_eq_left (by linarith : 0 ≤ -y 0), max_eq_left h1, max_eq_right (by linarith : -y 1 ≤ 0)]
    simp; ring
  · rw [decide_eq_true h0, abs_of_pos h0, abs_of_nonpos h1, max_eq_left h0.le,
      max_eq_right (by linarith : -y 0 ≤ 0), max_eq_right h1, max_eq_left (by linarith : 0 ≤ -y 1)]
    simp; ring
  · rw [decide_eq_true h0, abs_of_pos h0, abs_of_nonneg h1, max_eq_left h0.le,
      max_eq_right (by linarith : -y 0 ≤ 0), max_eq_left h1, max_eq_right (by linarith : -y 1 ≤ 0)]
    simp; ring

/-- `F` is positively homogeneous. -/
theorem lopFR_smul {d : ℕ} (m : Fin d → Bool → ℕ) {c : ℝ} (hc : 0 ≤ c) (y : Fin d → ℝ) :
    lopFR m (c • y) = c * lopFR m y := by
  unfold lopFR
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc]
  rcases hc.lt_or_eq with h | h
  · rw [decide_eq_decide.2 (mul_pos_iff_of_pos_left h)]; ring
  · subst h; simp

/-- `K` is convex (FILL: `F` is subadditive, `lopFR_add_le`, and positively homogeneous). -/
theorem convex_lopK {d : ℕ} (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    Convex ℝ (lopK m) := by
  intro x hx y hy a b ha hb' hab
  have hx' : lopFR m x ≤ 1 := hx
  have hy' : lopFR m y ≤ 1 := hy
  show lopFR m (a • x + b • y) ≤ 1
  calc lopFR m (a • x + b • y) ≤ lopFR m (a • x) + lopFR m (b • y) := lopFR_add_le m hb _ _
    _ = a * lopFR m x + b * lopFR m y := by rw [lopFR_smul m ha, lopFR_smul m hb']
    _ ≤ a * 1 + b * 1 := by gcongr
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- Solution lines 5383-5385: `tK = P_t`, the convex hull of `(4t, 0)`, `(-4t/3, 0)`, `(0, 2t)`, `(0, -2t)` (`t > 0`).
FILL: the book reads the intercepts `q⁻¹` off `K`; here `⊇` holds since `tK` is convex and contains the four vertices,
and `⊆` by writing a point of `tK` as an explicit convex combination of the vertices. -/
theorem plane_hull (t : ℝ) (ht : 0 < t) :
    convexHull ℝ {![4 * t, 0], ![-(4 * t / 3), 0], ![0, 2 * t], ![0, -(2 * t)]} = t • lopK mNEWS := by
  apply le_antisymm
  · refine convexHull_min ?_ ((convex_lopK mNEWS mNEWS_bounds).smul t)
    intro y hy
    rw [mem_smul_lopK mNEWS ht, lopFR_news]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ 4 * t), max_eq_right (by linarith : -(4 * t) ≤ 0)]
      simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith : -(4 * t / 3) ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(-(4 * t / 3)))]
      simp; linarith
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith : (0 : ℝ) ≤ 2 * t), max_eq_right (by linarith : -(2 * t) ≤ 0)]
      simp
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith : -(2 * t) ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ -(-(2 * t)))]
      simp
  · intro y hy
    rw [mem_smul_lopK mNEWS ht, lopFR_news] at hy
    set a := y 0
    set b := y 1
    set r := t - (max a 0 / 4 + 3 * max (-a) 0 / 4 + (max b 0 + max (-b) 0) / 2) with hr
    have hr0 : 0 ≤ r := by linarith
    have ha := le_max_right a 0
    have ha' := le_max_right (-a) 0
    have hb := le_max_right b 0
    have hb' := le_max_right (-b) 0
    let w : Fin 4 → ℝ := ![(max a 0 + r) / (4 * t), 3 * (max (-a) 0 + r) / (4 * t), max b 0 / (2 * t),
      max (-b) 0 / (2 * t)]
    let z : Fin 4 → (Fin 2 → ℝ) := ![![4 * t, 0], ![-(4 * t / 3), 0], ![0, 2 * t], ![0, -(2 * t)]]
    have hmem := (convex_convexHull ℝ ({![4 * t, 0], ![-(4 * t / 3), 0], ![0, 2 * t], ![0, -(2 * t)]} :
      Set (Fin 2 → ℝ))).sum_mem (t := Finset.univ) (w := w) (z := z) ?_ ?_ ?_
    · have hsa : max a 0 - max (-a) 0 = a := by
        rcases le_total a 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hsb : max b 0 - max (-b) 0 = b := by
        rcases le_total b 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      convert hmem using 1
      funext i
      fin_cases i
      · simp [w, z, Fin.sum_univ_four]
        field_simp
        linarith
      · simp [w, z, Fin.sum_univ_four]
        field_simp
        linarith
    · intro i _
      fin_cases i <;> simp [w] <;> positivity
    · simp only [w, Fin.sum_univ_four]
      simp
      field_simp
      linarith
    · intro i _
      fin_cases i <;> simp [z] <;> apply subset_convexHull <;> simp

/-- `x.comb-lopsided` (a) (solution lines 5380-5385 and 5422): the case `d = 2` of the shape theorem, with the
order N, E, W, S (`news_offsets`) and `nK = P_n` (`plane_hull`). -/
theorem plane_part_a : ∀ G : Digraph (Fin 2 → ℤ), IsCombMechanism G →
    (∀ x : Fin 2 → ℤ, x 1 = 0 → ∀ i : Fin (G.deg x),
      (G.head x i - x = Pi.single 1 1 → G.head x (finRotate _ i) - x = Pi.single 0 1) ∧
      (G.head x i - x = Pi.single 0 1 → G.head x (finRotate _ i) - x = Pi.single 0 (-1)) ∧
      (G.head x i - x = Pi.single 0 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 (-1)) ∧
      (G.head x i - x = Pi.single 1 (-1) → G.head x (finRotate _ i) - x = Pi.single 1 1)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ᶠ n : ℕ in atTop,
        (∀ x : Fin 2 → ℤ, (fun i => (x i : ℝ)) ∈ (1 - ε) • convexHull ℝ
            {![4 * (n : ℝ), 0], ![-(4 * (n : ℝ) / 3), 0], ![0, 2 * (n : ℝ)], ![0, -(2 * (n : ℝ))]} →
          x ∈ G.circuitRange ρ 0 n) ∧
        (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ (1 + ε) • convexHull ℝ
            {![4 * (n : ℝ), 0], ![-(4 * (n : ℝ) / 3), 0], ![0, 2 * (n : ℝ)], ![0, -(2 * (n : ℝ))]}) := by
  intro G hG hN ε hε0 hε1
  filter_upwards [lop_shape (by norm_num) G hG mNEWS (news_offsets G hG hN) ε hε0 hε1] with ρ hρ
  filter_upwards [hρ, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [plane_hull (n : ℝ) hn0, smul_smul, smul_smul]
  exact hn

end CombLopsided

end LaplacianGrowth
