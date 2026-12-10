import LaplacianGrowth.Percolation.SmallAnnuliRegion

/-!
# Step 8 of the solution of `x.percolation-annulus-cycle`: the explicit cycle for `1 ≤ ℓ < 32`, and `LatticeLayer`

`chapter-solutions.tex` at 65beea4, line 5275: the rectangle with vertical sides `u = ±(ℓ + 1/2)` and horizontal sides `v = ±ℓ`, with the top edge from `(-1/2, ℓ)` to `(1/2, ℓ)` replaced by the three edges
through `(-1/2, ℓ + 1)` and `(1/2, ℓ + 1)`, and the reflected replacement at the bottom: a simple cycle with `8ℓ + 6` edges, which surrounds the origin, lies in `ℓ < |u| + |v| < 3ℓ`, and has all its edges
open with probability `2^{-(8ℓ + 6)} ≥ 2^{-254}`.  In the vertex coordinates `(a, w)`, `(u, v) = (a - 1/2, w)`, the sides are `a = ℓ + 1` and `a = -ℓ`, `w = ±ℓ`, and the notches go through
`(1, ℓ + 1), (0, ℓ + 1)` and `(0, -ℓ - 1), (1, -ℓ - 1)`.  With Step 7 this gives `LatticeLayer`.

`LatticeLayer` is proved from `latticeLayer_odd_all` (Steps 7-8 with the ray parity at the origin). `smallAnnuli` (the same
step without the parity) is no longer used by it; it is kept.
-/

open MeasureTheory Finset

namespace LaplacianGrowth.Percolation

/-! ### The vertices -/

/-- The `i`th vertex of the cycle, counterclockwise from the bottom right corner `(ℓ + 1, -ℓ)`: the right side up, the top to the notch `(1, ℓ + 1), (0, ℓ + 1)`, on to the top left corner, the left side down,
the bottom to the notch `(0, -ℓ - 1), (1, -ℓ - 1)`, and back to the start.  (It is periodic with period `8ℓ + 6`, since `cyc ℓ (8ℓ + 6) = cyc ℓ 0`.) -/
def cyc (ℓ : ℕ) (i : ℕ) : Vtx :=
  if i ≤ 2 * ℓ then ((ℓ : ℤ) + 1, (i : ℤ) - ℓ)
  else if i ≤ 3 * ℓ then (3 * (ℓ : ℤ) + 1 - i, ℓ)
  else if i = 3 * ℓ + 1 then (1, (ℓ : ℤ) + 1)
  else if i = 3 * ℓ + 2 then (0, (ℓ : ℤ) + 1)
  else if i ≤ 4 * ℓ + 2 then (3 * (ℓ : ℤ) + 3 - i, ℓ)
  else if i ≤ 6 * ℓ + 3 then (-(ℓ : ℤ), 5 * (ℓ : ℤ) + 3 - i)
  else if i ≤ 7 * ℓ + 3 then ((i : ℤ) - 7 * ℓ - 3, -(ℓ : ℤ))
  else if i = 7 * ℓ + 4 then (0, -(ℓ : ℤ) - 1)
  else if i = 7 * ℓ + 5 then (1, -(ℓ : ℤ) - 1)
  else ((i : ℤ) - 7 * ℓ - 5, -(ℓ : ℤ))

/-- The vertex `cyc ℓ i`, piece by piece. -/
theorem cyc_spec (ℓ i : ℕ) :
    ((i ≤ 2 * ℓ) ∧ cyc ℓ i = ((ℓ : ℤ) + 1, (i : ℤ) - ℓ)) ∨ ((2 * ℓ < i ∧ i ≤ 3 * ℓ) ∧ cyc ℓ i = (3 * (ℓ : ℤ) + 1 - i, (ℓ : ℤ))) ∨ ((i = 3 * ℓ + 1) ∧ cyc ℓ i = ((1 : ℤ), (ℓ : ℤ) + 1)) ∨ ((i = 3 * ℓ + 2) ∧ cyc ℓ i = ((0 : ℤ), (ℓ : ℤ) + 1)) ∨ ((3 * ℓ + 2 < i ∧ i ≤ 4 * ℓ + 2) ∧ cyc ℓ i = (3 * (ℓ : ℤ) + 3 - i, (ℓ : ℤ))) ∨ ((4 * ℓ + 2 < i ∧ i ≤ 6 * ℓ + 3) ∧ cyc ℓ i = (-(ℓ : ℤ), 5 * (ℓ : ℤ) + 3 - i)) ∨ ((6 * ℓ + 3 < i ∧ i ≤ 7 * ℓ + 3) ∧ cyc ℓ i = ((i : ℤ) - 7 * ℓ - 3, -(ℓ : ℤ))) ∨ ((i = 7 * ℓ + 4) ∧ cyc ℓ i = ((0 : ℤ), -(ℓ : ℤ) - 1)) ∨ ((i = 7 * ℓ + 5) ∧ cyc ℓ i = ((1 : ℤ), -(ℓ : ℤ) - 1)) ∨ ((7 * ℓ + 5 < i) ∧ cyc ℓ i = ((i : ℤ) - 7 * ℓ - 5, -(ℓ : ℤ))) := by
  by_cases c1 : i ≤ 2 * ℓ
  · exact Or.inl (⟨c1, by simp only [cyc, if_pos c1]⟩)
  by_cases c2 : i ≤ 3 * ℓ
  · exact Or.inr (Or.inl (⟨⟨by omega, c2⟩, by simp only [cyc, if_neg c1, if_pos c2]⟩))
  by_cases c3 : i = 3 * ℓ + 1
  · exact Or.inr (Or.inr (Or.inl (⟨c3, by simp only [cyc, if_neg c1, if_neg c2, if_pos c3]⟩)))
  by_cases c4 : i = 3 * ℓ + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inl (⟨c4, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_pos c4]⟩))))
  by_cases c5 : i ≤ 4 * ℓ + 2
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨by omega, c5⟩, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_pos c5]⟩)))))
  by_cases c6 : i ≤ 6 * ℓ + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨by omega, c6⟩, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_pos c6]⟩))))))
  by_cases c7 : i ≤ 7 * ℓ + 3
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨⟨by omega, c7⟩, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos c7]⟩)))))))
  by_cases c8 : i = 7 * ℓ + 4
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨c8, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_pos c8]⟩))))))))
  by_cases c9 : i = 7 * ℓ + 5
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨c9, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_pos c9]⟩)))))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨by omega, by simp only [cyc, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_neg c7, if_neg c8, if_neg c9]⟩)))))))))

theorem cyc_closed (ℓ : ℕ) : cyc ℓ (8 * ℓ + 6) = cyc ℓ 0 := by
  rcases cyc_spec ℓ (8 * ℓ + 6) with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;> try omega
  rw [e]
  rcases cyc_spec ℓ 0 with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;> try omega
  rw [e']
  simp only [Prod.mk.injEq]
  omega

theorem cyc_adj {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i < 8 * ℓ + 6) : VAdj (cyc ℓ i) (cyc ℓ (i + 1)) := by
  rcases cyc_spec ℓ i with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
  rcases cyc_spec ℓ (i + 1) with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;>
  first | (exfalso; omega) | (rw [e, e']; unfold VAdj; dsimp only; omega)

theorem cyc_inj {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i j : ℕ} (hi : i < 8 * ℓ + 6) (hj : j < 8 * ℓ + 6) (h : cyc ℓ i = cyc ℓ j) : i = j := by
  rcases cyc_spec ℓ i with ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
  rcases cyc_spec ℓ j with ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
  (rw [e1, e2] at h; simp only [Prod.mk.injEq] at h; omega)

theorem cyc_rr {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℕ} (ht : t < 8 * ℓ + 6) : rr (cyc ℓ t) (cyc ℓ (t + 1)) = if t = 3 * ℓ + 1 then 1 else 0 := by
  rw [rr_eq (cyc_adj hℓ ht)]
  rcases cyc_spec ℓ t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
  rcases cyc_spec ℓ (t + 1) with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;>
  first | (exfalso; omega) | (rw [e, e']; dsimp only; split_ifs <;> first | rfl | (exfalso; omega))

/-- The cycle has exactly one step along the ray: the edge from `(1, ℓ + 1)` to `(0, ℓ + 1)` of the top notch. -/
theorem cyc_rr_sum {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∑ t ∈ range (8 * ℓ + 6), rr (cyc ℓ t) (cyc ℓ (t + 1)) = 1 := by
  rw [Finset.sum_congr rfl fun t ht => cyc_rr hℓ (Finset.mem_range.1 ht)]
  rw [Finset.sum_ite_eq' (range (8 * ℓ + 6)) (3 * ℓ + 1) (fun _ => (1 : ZMod 2))]
  rw [if_pos (Finset.mem_range.2 (by omega))]

/-! ### The shell -/

/-- The vertex `p` satisfies `L + 1/2 ≤ |u| + |v| ≤ 2L + 1/2` (in integers, `|u| = |2a - 1| / 2`). -/
def VShell (L : ℤ) (p : Vtx) : Prop :=
  2 * L + 1 ≤ max (2 * p.1 - 1) (1 - 2 * p.1) + 2 * max p.2 (-p.2) ∧ max (2 * p.1 - 1) (1 - 2 * p.1) + 2 * max p.2 (-p.2) ≤ 4 * L + 1

theorem abs_u (a M : ℤ) (hM : M = max (2 * a - 1) (1 - 2 * a)) : |(a : ℝ) - 1 / 2| = (M : ℝ) / 2 := by
  subst hM
  rcases le_or_gt 1 a with h | h
  · have h' : (1 : ℝ) ≤ a := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith), max_eq_left (by omega)]
    push_cast; ring
  · have h' : (a : ℝ) ≤ 0 := by exact_mod_cast (by omega : a ≤ 0)
    rw [abs_of_neg (by linarith), max_eq_right (by omega)]
    push_cast; ring

theorem abs_w (w M : ℤ) (hM : M = max w (-w)) : |(w : ℝ)| = (M : ℝ) := by
  subst hM
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg (by exact_mod_cast h), max_eq_left (by omega)]
  · rw [abs_of_nonpos (by exact_mod_cast h), max_eq_right (by omega)]
    push_cast; ring

/-- `L + 1/2 ≤ |u| + |v| ≤ 2L + 1/2` at the point of the vertex `p`. -/
def ShellR (L : ℝ) (p : Vtx) : Prop :=
  L + 1 / 2 ≤ |(LatCycle.pt p).1| + |(LatCycle.pt p).2| ∧ |(LatCycle.pt p).1| + |(LatCycle.pt p).2| ≤ 2 * L + 1 / 2

theorem shellR_of_int {L : ℤ} {p : Vtx} (h : VShell L p) : ShellR (L : ℝ) p := by
  obtain ⟨h1, h2⟩ := h
  have e1 := abs_u p.1 _ rfl
  have e2 := abs_w p.2 _ rfl
  generalize max (2 * p.1 - 1) (1 - 2 * p.1) = m1 at *
  generalize max p.2 (-p.2) = m2 at *
  have c1 : ((2 * L + 1 : ℤ) : ℝ) ≤ ((m1 + 2 * m2 : ℤ) : ℝ) := by exact_mod_cast h1
  have c2 : ((m1 + 2 * m2 : ℤ) : ℝ) ≤ ((4 * L + 1 : ℤ) : ℝ) := by exact_mod_cast h2
  push_cast at c1 c2
  unfold ShellR LatCycle.pt
  simp only
  rw [e1, e2]
  constructor <;> linarith

theorem abs_conv_ge {s t x y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0)) :
    min |x| |y| ≤ |s * x + t * y| := by
  obtain rfl : t = 1 - s := by linarith
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hs (sub_nonneg.2 (min_le_left x y)), mul_nonneg ht (sub_nonneg.2 (min_le_right x y))]
  · rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos (by nlinarith)]
    nlinarith [mul_nonneg hs (sub_nonneg.2 (min_le_left (-x) (-y))), mul_nonneg ht (sub_nonneg.2 (min_le_right (-x) (-y)))]

/-- A unit step between two shell vertices stays in the shell, except that a horizontal step across the line `u = 0` needs `|v| ≥ L + 1`. -/
theorem seg_shell {L : ℝ} {p q : Vtx} (hadj : VAdj p q) (hp : ShellR L p) (hq : ShellR L q)
    (hx : p.2 = q.2 → ((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) → L + 1 ≤ |(p.2 : ℝ)|)
    {z : ℝ × ℝ} (hz : z ∈ segment ℝ (LatCycle.pt p) (LatCycle.pt q)) :
    L + 1 / 2 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ 2 * L + 1 / 2 := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hq1, hq2⟩ := hq
  simp only [LatCycle.pt, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hp1 hp2 hq1 hq2 ⊢
  set u1 : ℝ := (p.1 : ℝ) - 1 / 2 with hu1
  set u2 : ℝ := (q.1 : ℝ) - 1 / 2 with hu2
  set v1 : ℝ := (p.2 : ℝ) with hv1
  set v2 : ℝ := (q.2 : ℝ) with hv2
  have hz1 : |s * u1 + t * u2| ≤ s * |u1| + t * |u2| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  have hz2 : |s * v1 + t * v2| ≤ s * |v1| + t * |v2| :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  refine ⟨?_, ?_⟩
  swap
  · nlinarith [mul_le_mul_of_nonneg_left hp2 hs, mul_le_mul_of_nonneg_left hq2 ht]
  simp only [VAdj] at hadj
  rcases hadj with ⟨hh, hc⟩ | ⟨hv, hc⟩
  · -- a horizontal step: `z.2 = v1`
    have hvv : v2 = v1 := by rw [hv1, hv2]; exact_mod_cast hh.symm
    have hz2' : s * v1 + t * v2 = v1 := by
      rw [hvv, ← add_mul, hst, one_mul]
    rw [hz2']
    rw [hvv] at hq1
    have hsg : (1 ≤ p.1 ∧ 1 ≤ q.1) ∨ (p.1 ≤ 0 ∧ q.1 ≤ 0) ∨ ((p.1 = 0 ∧ q.1 = 1) ∨ (p.1 = 1 ∧ q.1 = 0)) := by omega
    rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩ | hex
    · have h1' : (1 : ℝ) ≤ p.1 := by exact_mod_cast h1
      have h2' : (1 : ℝ) ≤ q.1 := by exact_mod_cast h2
      have := abs_conv_ge hs ht hst (x := u1) (y := u2) (Or.inl ⟨by linarith, by linarith⟩)
      rcases min_cases |u1| |u2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at this <;> linarith
    · have h1' : (p.1 : ℝ) ≤ 0 := by exact_mod_cast h1
      have h2' : (q.1 : ℝ) ≤ 0 := by exact_mod_cast h2
      have := abs_conv_ge hs ht hst (x := u1) (y := u2) (Or.inr ⟨by linarith, by linarith⟩)
      rcases min_cases |u1| |u2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at this <;> linarith
    · have := hx hh hex
      have := abs_nonneg (s * u1 + t * u2)
      linarith
  · -- a vertical step: `z.1 = u1`
    have hu : u2 = u1 := by rw [hu1, hu2, hv]
    have hz1' : s * u1 + t * u2 = u1 := by rw [hu, ← add_mul, hst, one_mul]
    rw [hz1']
    have hsg : (0 ≤ p.2 ∧ 0 ≤ q.2) ∨ (p.2 ≤ 0 ∧ q.2 ≤ 0) := by omega
    rcases hsg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' : (0 : ℝ) ≤ p.2 := by exact_mod_cast h1
      have h2' : (0 : ℝ) ≤ q.2 := by exact_mod_cast h2
      have := abs_conv_ge hs ht hst (x := v1) (y := v2) (Or.inl ⟨h1', h2'⟩)
      rw [hu] at hq1
      rcases min_cases |v1| |v2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at this <;> linarith
    · have h1' : (p.2 : ℝ) ≤ 0 := by exact_mod_cast h1
      have h2' : (q.2 : ℝ) ≤ 0 := by exact_mod_cast h2
      have := abs_conv_ge hs ht hst (x := v1) (y := v2) (Or.inr ⟨h1', h2'⟩)
      rw [hu] at hq1
      rcases min_cases |v1| |v2| with ⟨hm, _⟩ | ⟨hm, _⟩ <;> rw [hm] at this <;> linarith

theorem cyc_shell {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℕ} (ht : t ≤ 8 * ℓ + 6) : VShell (ℓ : ℤ) (cyc ℓ t) := by
  unfold VShell
  rcases cyc_spec ℓ t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
  (rw [e]; dsimp only; omega)

theorem cyc_hx {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {t : ℕ} (ht : t < 8 * ℓ + 6) (h1 : (cyc ℓ t).2 = (cyc ℓ (t + 1)).2)
    (h2 : ((cyc ℓ t).1 = 0 ∧ (cyc ℓ (t + 1)).1 = 1) ∨ ((cyc ℓ t).1 = 1 ∧ (cyc ℓ (t + 1)).1 = 0)) :
    (ℓ : ℤ) + 1 ≤ max (cyc ℓ t).2 (-(cyc ℓ t).2) := by
  rcases cyc_spec ℓ t with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ <;>
  rcases cyc_spec ℓ (t + 1) with ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ | ⟨h', e'⟩ <;>
  first | (exfalso; omega) | (rw [e, e'] at h1 h2; rw [e]; dsimp only at h1 h2 ⊢; omega)

/-! ### The cycle -/


theorem cyc_rot {ℓ : ℕ} (i : Fin (8 * ℓ + 5 + 1)) : cyc ℓ (finRotate (8 * ℓ + 5 + 1) i).val = cyc ℓ (i.val + 1) := by
  rw [coe_finRotate]
  by_cases hi : i = Fin.last (8 * ℓ + 5)
  · rw [if_pos hi, hi]
    simp only [Fin.val_last]
    exact (cyc_closed ℓ).symm
  · rw [if_neg hi]

/-- The cycle of Step 8, with `8ℓ + 6` vertices. -/
def smallCycle (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : LatCycle where
  len := 8 * ℓ + 5 + 1
  vtx i := cyc ℓ i.val
  three_le := by omega
  injective := fun i j h => Fin.ext (cyc_inj hℓ (by have := i.2; omega) (by have := j.2; omega) h)
  adj i := by
    show VAdj (cyc ℓ i.val) (cyc ℓ (finRotate (8 * ℓ + 5 + 1) i).val)
    rw [cyc_rot]
    exact cyc_adj hℓ (by have := i.2; omega)

/-- Every point of the curve of the cycle satisfies `ℓ + 1/2 ≤ |u| + |v| ≤ 2ℓ + 1/2` (`chapter-solutions.tex` line 5275: `ℓ + 1/2 ≤ |u| + |v| ≤ 2ℓ + 1/2` on the rectangle, and
`≤ ℓ + 3/2 ≤ 2ℓ + 1/2` on the replacements). -/
theorem smallCycle_shell {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : ∀ z ∈ (smallCycle ℓ hℓ).curve, (ℓ : ℝ) + 1 / 2 ≤ |z.1| + |z.2| ∧ |z.1| + |z.2| ≤ 2 * ℓ + 1 / 2 := by
  intro z hz
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  have hi' : z ∈ segment ℝ (LatCycle.pt (cyc ℓ i.val)) (LatCycle.pt (cyc ℓ (i.val + 1))) := by
    rw [← cyc_rot]; exact hi
  have hlt : i.val < 8 * ℓ + 6 := by have : i.val < 8 * ℓ + 5 + 1 := i.2; omega
  have := seg_shell (L := ((ℓ : ℤ) : ℝ)) (cyc_adj hℓ hlt) (shellR_of_int (cyc_shell hℓ hlt.le)) (shellR_of_int (cyc_shell hℓ (by omega)))
    (fun h1 h2 => by
      have := cyc_hx hℓ hlt h1 h2
      rw [abs_w _ _ rfl]
      exact_mod_cast this) hi'
  simpa using this

/-! ### The region inside the cycle -/

theorem seg_curve {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {i : ℕ} (hi : i < 8 * ℓ + 6) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (LatCycle.pt (cyc ℓ i)) (LatCycle.pt (cyc ℓ (i + 1)))) : z ∈ (smallCycle ℓ hℓ).curve := by
  refine Set.mem_iUnion.2 ⟨⟨i, show i < 8 * ℓ + 5 + 1 by omega⟩, ?_⟩
  show z ∈ segment ℝ (LatCycle.pt (cyc ℓ i)) (LatCycle.pt (cyc ℓ (finRotate (8 * ℓ + 5 + 1) ⟨i, by omega⟩).val))
  rw [cyc_rot]
  exact hz

/-- A point of a vertical side of the cycle, on the step `i` between heights `k` and `k + 1` at `u = a - 1/2`. -/
theorem vert_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (a k : ℤ) (i : ℕ) (hi : i < 8 * ℓ + 6)
    (h : (cyc ℓ i = (a, k) ∧ cyc ℓ (i + 1) = (a, k + 1)) ∨ (cyc ℓ i = (a, k + 1) ∧ cyc ℓ (i + 1) = (a, k)))
    {u v : ℝ} (hu : u = (a : ℝ) - 1 / 2) (h1 : (k : ℝ) ≤ v) (h2 : v ≤ k + 1) : (u, v) ∈ (smallCycle ℓ hℓ).curve := by
  subst hu
  apply seg_curve hℓ hi
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact vseg_mem a k h1 h2
  · rw [e1, e2, segment_symm]
    exact vseg_mem a k h1 h2

/-- A point of a horizontal side of the cycle, on the step `i` between `u = k - 1/2` and `u = k + 1/2` at `v = w`. -/
theorem horiz_mem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k w : ℤ) (i : ℕ) (hi : i < 8 * ℓ + 6)
    (h : (cyc ℓ i = (k, w) ∧ cyc ℓ (i + 1) = (k + 1, w)) ∨ (cyc ℓ i = (k + 1, w) ∧ cyc ℓ (i + 1) = (k, w)))
    {u v : ℝ} (hv : v = (w : ℝ)) (h1 : (k : ℝ) - 1 / 2 ≤ u) (h2 : u ≤ k + 1 / 2) :
    (u, v) ∈ (smallCycle ℓ hℓ).curve := by
  subst hv
  apply seg_curve hℓ hi
  rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2]
    exact hseg_mem k w h1 h2
  · rw [e1, e2, segment_symm]
    exact hseg_mem k w h1 h2

/-- The vertex `cyc l i`, read off `cyc_spec` (the index `i` being fixed by the hypotheses). -/
macro "cyc_val " l:term:max i:term:max : tactic =>
  `(tactic| (rcases cyc_spec $l $i with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩ |
    ⟨h, e⟩ | ⟨h, e⟩ <;> first | (exfalso; omega) | (rw [e]; refine Prod.ext ?_ ?_ <;> dsimp only <;> omega) | (rw [e]; done)))

/-- FILL (the computation the book leaves to the reader at line 5275). The frontier of the region inside the rectangle,
enlarged by the replacements, lies on the cycle: each of the twelve
sides of `frontier_cases` is a union of steps of the cycle. -/
theorem frontier_sub_curve {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : frontier (notchedBox ℓ) ⊆ (smallCycle ℓ hℓ).curve := by
  rintro ⟨u, v⟩ hz
  have hL : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rcases frontier_cases (by linarith) hz with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
    ⟨rfl, h1, h2⟩
  · -- the right side `u = ℓ + 1/2`, steps `k + ℓ` (up)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := -(ℓ : ℤ)) (d := ℓ) (by omega) (x := v)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k + ℓ := ⟨(k + ℓ).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact vert_mem hℓ ((ℓ : ℤ) + 1) k i (by omega) (Or.inl ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) hk3 hk4
  · -- the left side `u = -(ℓ + 1/2)`, steps `5ℓ + 2 - k` (down)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := -(ℓ : ℤ)) (d := ℓ) (by omega) (x := v)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = 5 * ℓ + 2 - k := ⟨(5 * ℓ + 2 - k).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact vert_mem hℓ (-(ℓ : ℤ)) k i (by omega) (Or.inr ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) hk3 hk4
  · -- the top side, `u ≥ 1/2`, steps `3ℓ - k` (to the left)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := 1) (d := (ℓ : ℤ) + 1) (by omega) (x := u + 1 / 2)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = 3 * ℓ - k := ⟨(3 * ℓ - k).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact horiz_mem hℓ k ℓ i (by omega) (Or.inr ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) (by linarith) (by linarith)
  · -- the top side, `u ≤ -1/2`, steps `3ℓ + 2 - k` (to the left)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := -(ℓ : ℤ)) (d := 0) (by omega) (x := u + 1 / 2)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = 3 * ℓ + 2 - k := ⟨(3 * ℓ + 2 - k).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact horiz_mem hℓ k ℓ i (by omega) (Or.inr ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) (by linarith) (by linarith)
  · -- the bottom side, `u ≤ -1/2`, steps `k + 7ℓ + 3` (to the right)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := -(ℓ : ℤ)) (d := 0) (by omega) (x := u + 1 / 2)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k + 7 * ℓ + 3 := ⟨(k + 7 * ℓ + 3).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact horiz_mem hℓ k (-(ℓ : ℤ)) i (by omega) (Or.inl ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) (by linarith) (by linarith)
  · -- the bottom side, `u ≥ 1/2`, steps `k + 7ℓ + 5` (to the right)
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := exists_int_unit (c := 1) (d := (ℓ : ℤ) + 1) (by omega) (x := u + 1 / 2)
      (by push_cast; linarith) (by push_cast; linarith)
    obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = k + 7 * ℓ + 5 := ⟨(k + 7 * ℓ + 5).toNat, Int.toNat_of_nonneg (by omega)⟩
    exact horiz_mem hℓ k (-(ℓ : ℤ)) i (by omega) (Or.inl ⟨by cyc_val ℓ i, by cyc_val ℓ (i + 1)⟩)
      (by push_cast; ring) (by linarith) (by linarith)
  · -- the top of the top notch, step `3ℓ + 1`
    exact horiz_mem hℓ 0 ((ℓ : ℤ) + 1) (3 * ℓ + 1) (by omega)
      (Or.inr ⟨by cyc_val ℓ (3 * ℓ + 1), by cyc_val ℓ (3 * ℓ + 1 + 1)⟩) (by push_cast; ring)
      (by push_cast; linarith) (by push_cast; linarith)
  · -- the bottom of the bottom notch, step `7ℓ + 4`
    exact horiz_mem hℓ 0 (-(ℓ : ℤ) - 1) (7 * ℓ + 4) (by omega)
      (Or.inl ⟨by cyc_val ℓ (7 * ℓ + 4), by cyc_val ℓ (7 * ℓ + 4 + 1)⟩) (by push_cast; ring)
      (by push_cast; linarith) (by push_cast; linarith)
  · -- the right side of the top notch, step `3ℓ`
    exact vert_mem hℓ 1 ℓ (3 * ℓ) (by omega) (Or.inl ⟨by cyc_val ℓ (3 * ℓ), by cyc_val ℓ (3 * ℓ + 1)⟩)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; linarith)
  · -- the left side of the top notch, step `3ℓ + 2`
    exact vert_mem hℓ 0 ℓ (3 * ℓ + 2) (by omega)
      (Or.inr ⟨by cyc_val ℓ (3 * ℓ + 2), by cyc_val ℓ (3 * ℓ + 2 + 1)⟩)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; linarith)
  · -- the left side of the bottom notch, step `7ℓ + 3`
    exact vert_mem hℓ 0 (-(ℓ : ℤ) - 1) (7 * ℓ + 3) (by omega)
      (Or.inr ⟨by cyc_val ℓ (7 * ℓ + 3), by cyc_val ℓ (7 * ℓ + 3 + 1)⟩)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; linarith)
  · -- the right side of the bottom notch, step `7ℓ + 5`
    exact vert_mem hℓ 1 (-(ℓ : ℤ) - 1) (7 * ℓ + 5) (by omega)
      (Or.inl ⟨by cyc_val ℓ (7 * ℓ + 5), by cyc_val ℓ (7 * ℓ + 5 + 1)⟩)
      (by push_cast; ring) (by push_cast; linarith) (by push_cast; linarith)

/-- The cycle surrounds the origin (`chapter-solutions.tex` at 65beea4, line 5275: "which surrounds the origin since the
replacements only enlarge the region inside the rectangle"). The region inside the rectangle `|u| ≤ ℓ + 1/2`,
`|v| ≤ ℓ`, enlarged by the replacements, is `notchedBox ℓ`: open, bounded, containing the origin, with its frontier on
the curve (`frontier_sub_curve`); the origin is not on the curve, since `ℓ < |u| + |v|` there (`smallCycle_shell`); so the
component of the origin in the complement of the curve lies in that region (`surrounds_of_region`). -/
theorem smallCycle_surrounds {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : (smallCycle ℓ hℓ).Surrounds := by
  have hL : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have h0 : ((0 : ℝ), (0 : ℝ)) ∉ (smallCycle ℓ hℓ).curve :=
    origin_not_mem (ℓ := (ℓ : ℤ)) (by exact_mod_cast hℓ) fun z hz => by
      have := (smallCycle_shell hℓ z hz).1
      rw [Int.cast_natCast]
      linarith
  exact surrounds_of_region _ (notchedBox_open _) (notchedBox_bounded _) (zero_mem_notchedBox hL)
    (frontier_sub_curve hℓ) h0

/-- The set of edges of the cycle. -/
noncomputable def cycEdges (ℓ : ℕ) : Finset Edge := (range (8 * ℓ + 6)).image fun t => edgeOf (cyc ℓ t) (cyc ℓ (t + 1))

theorem cycEdges_card (ℓ : ℕ) : (cycEdges ℓ).card ≤ 8 * ℓ + 6 := by
  unfold cycEdges
  exact (Finset.card_image_le).trans (by simp)

theorem smallCycle_open {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {ω : Config} (h : ∀ e ∈ cycEdges ℓ, ω e = true) : (smallCycle ℓ hℓ).IsOpenFor ω := by
  intro i
  have : edgeOf ((smallCycle ℓ hℓ).vtx i) ((smallCycle ℓ hℓ).vtx (finRotate (smallCycle ℓ hℓ).len i)) = edgeOf (cyc ℓ i.val) (cyc ℓ (i.val + 1)) := by
    show edgeOf (cyc ℓ i.val) (cyc ℓ (finRotate (8 * ℓ + 5 + 1) i).val) = _
    rw [cyc_rot]
  rw [this]
  exact h _ (Finset.mem_image.2 ⟨i.val, Finset.mem_range.2 (by have : i.val < 8 * ℓ + 5 + 1 := i.2; omega), rfl⟩)

/-! ### The probability that all the edges are open -/

theorem percLaw_allOpen (E : Finset Edge) : percLaw (1 / 2) {ω | ∀ e ∈ E, ω e = true} = (ENNReal.ofReal (1 / 2)) ^ E.card := by
  have h : {ω : Config | ∀ e ∈ E, ω e = true} = Set.pi (E : Set Edge) (fun _ => ({true} : Set Bool)) := by
    ext ω; simp [Set.mem_pi]
  rw [h]
  unfold percLaw
  haveI : IsProbabilityMeasure (bernoulliLaw (1 / 2)) := bernoulliLaw_isProb (by norm_num) (by norm_num)
  rw [Measure.infinitePi_pi (fun _ : Edge => bernoulliLaw (1 / 2)) (s := E) (t := fun _ => ({true} : Set Bool)) (fun _ _ => measurableSet_singleton true)]
  simp [bernoulliLaw]

/-- Step 8 without the ray parity (not used by `latticeLayer`, which goes through `smallAnnuli_odd`). -/
theorem smallAnnuli {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ32 : ℓ < 32) : ENNReal.ofReal ((1 / 2 : ℝ) ^ 254) ≤ percLaw (1 / 2)
    {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  refine le_trans ?_ (measure_mono (s := {ω | ∀ e ∈ cycEdges ℓ, ω e = true}) ?_)
  · rw [percLaw_allOpen, ENNReal.ofReal_pow (by norm_num)]
    refine pow_le_pow_right_of_le_one' (by simp) ?_
    have := cycEdges_card ℓ
    omega
  · intro ω hω
    refine ⟨smallCycle ℓ hℓ, smallCycle_open hℓ hω, smallCycle_surrounds hℓ, fun z hz => ?_⟩
    have := smallCycle_shell hℓ z hz
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    constructor <;> linarith [this.1, this.2]



/-! ### Steps 7 and 8 with the ray parity at the origin (for Step 1 of `t.square-recurrence`) -/

/-- The cycle of Step 8 crosses the upward ray from the origin once (`cyc_rr_sum`). -/
theorem smallCycle_rr {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ i : Fin (smallCycle ℓ hℓ).len, rr ((smallCycle ℓ hℓ).vtx i) ((smallCycle ℓ hℓ).vtx (finRotate (smallCycle ℓ hℓ).len i)) = 1 := by
  show ∑ i : Fin (8 * ℓ + 5 + 1), rr (cyc ℓ i.val) (cyc ℓ (finRotate (8 * ℓ + 5 + 1) i).val) = 1
  simp only [cyc_rot]
  rw [Fin.sum_univ_eq_sum_range (fun t => rr (cyc ℓ t) (cyc ℓ (t + 1))) (8 * ℓ + 5 + 1)]
  exact cyc_rr_sum hℓ

/-- Step 8 (`chapter-solutions.tex` at 65beea4, line 5275), recording also the odd ray parity at the origin of the cycle, as
`latticeLayer_odd` does for Step 7. `Surrounds` comes from the region argument (`smallCycle_surrounds`); the parity only
feeds `layer_odd` (E-067). -/
theorem smallAnnuli_odd {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ32 : ℓ < 32) : ENNReal.ofReal ((1 / 2 : ℝ) ^ 254) ≤ percLaw (1 / 2)
    {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ Λ.inn 0 0 = 1 ∧
      ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  refine le_trans ?_ (measure_mono (s := {ω | ∀ e ∈ cycEdges ℓ, ω e = true}) ?_)
  · rw [percLaw_allOpen, ENNReal.ofReal_pow (by norm_num)]
    refine pow_le_pow_right_of_le_one' (by simp) ?_
    have := cycEdges_card ℓ
    omega
  · intro ω hω
    refine ⟨smallCycle ℓ hℓ, smallCycle_open hℓ hω, smallCycle_surrounds hℓ, (smallCycle ℓ hℓ).inn_zero_of_odd (smallCycle_rr hℓ),
      fun z hz => ?_⟩
    have := smallCycle_shell hℓ z hz
    have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    constructor <;> linarith [this.1, this.2]

/-- Steps 7 and 8 together (`chapter-solutions.tex` at 65beea4, line 5275, `δ = min {c⁴, 2^{-254}}`), for every `ℓ ≥ 1`, recording also
the odd ray parity at the origin of the cycle. -/
theorem latticeLayer_odd_all : ∃ δ : ℝ, 0 < δ ∧ ∀ ℓ : ℕ, 1 ≤ ℓ → ENNReal.ofReal δ ≤ percLaw (1 / 2)
    {ω | ∃ Λ : LatCycle, Λ.IsOpenFor ω ∧ Λ.Surrounds ∧ Λ.inn 0 0 = 1 ∧
      ∀ z ∈ Λ.curve, (ℓ : ℝ) < |z.1| + |z.2| ∧ |z.1| + |z.2| < 3 * ℓ} := by
  obtain ⟨δ₁, h₁, hℓ₁⟩ := latticeLayer_odd
  refine ⟨min δ₁ ((1 / 2 : ℝ) ^ 254), lt_min h₁ (by positivity), fun ℓ hℓ => ?_⟩
  by_cases h : 32 ≤ ℓ
  · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (hℓ₁ ℓ h)
  · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (smallAnnuli_odd hℓ (by omega))

/-- Steps 7 and 8 together: the lattice statement of Step 6 (`chapter-solutions.tex` at 65beea4, line 5275,
`δ = min {c⁴, 2^{-254}}`). It is `latticeLayer_odd_all` with the ray parity dropped: the cycles of Step 7 (`ℓ ≥ 32`)
surround the origin by `LatCycle.surrounds_of_odd` (line 5273), those of Step 8 (`ℓ < 32`) by the region argument
`surrounds_of_region` (line 5275); `t.layer` and Step 1 of `t.square-recurrence` rest on one proof
(DIFFERENCE OF FORM (E-067)). -/
theorem latticeLayer : LatticeLayer := by
  obtain ⟨δ, hδ, h⟩ := latticeLayer_odd_all
  exact ⟨δ, hδ, fun ℓ hℓ => (h ℓ hℓ).trans (measure_mono fun ω ⟨Λ, h1, h2, _, h4⟩ => ⟨Λ, h1, h2, h4⟩)⟩

end LaplacianGrowth.Percolation
