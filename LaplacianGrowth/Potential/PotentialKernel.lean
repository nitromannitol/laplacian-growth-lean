import LaplacianGrowth.Potential.DiagonalPotential
import LaplacianGrowth.Potential.Polya

/-!
# The potential kernel of `ℤ²` (`l.potential-kernel`)

`chapter-discrete-potential-theory.tex`, lines 677-771, building on the rotated walks and the diagonal values of
`LaplacianGrowth.DiagonalPotential`.
-/

open MeasureTheory Filter Topology Finset
open scoped ENNReal

namespace LaplacianGrowth.PotentialKernel

open DiagonalPotential

/-! ### The binomial form of `p_m(j)` and the ratios `p_m(j+1)/p_m(j) = (m - j)/(m + j + 1)` (book lines 695-700, display 697) -/

theorem srw_choose (k : ℕ) : ∀ i : ℕ, srw k (2 * (i : ℤ) - k) = (k.choose i : ℝ) / 2 ^ k := by
  induction k with
  | zero =>
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [srw]
    · have : (2 * (i : ℤ) - ((0 : ℕ) : ℤ)) ≠ 0 := by omega
      simp [srw, Nat.choose_eq_zero_of_lt hi]
      omega
  | succ k ih =>
    intro i
    simp only [srw]
    rcases i with _ | j
    · have h1 : srw k (2 * ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1) = 0 :=
        srw_eq_zero_of_out _ _ (Or.inl (by push_cast; omega))
      have h2 : (2 * ((0 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = 2 * ((0 : ℕ) : ℤ) - k := by push_cast; ring
      rw [h1, h2, ih 0]
      simp [pow_succ]
      field_simp
    · have e1 : (2 * ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) - 1) = 2 * (j : ℤ) - k := by push_cast; ring
      have e2 : (2 * ((j + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ) + 1) = 2 * ((j + 1 : ℕ) : ℤ) - k := by push_cast; ring
      rw [e1, e2, ih j, ih (j + 1), Nat.choose_succ_succ', Nat.cast_add, pow_succ]
      field_simp

theorem pp_choose (m j : ℕ) : pp m j = ((2 * m).choose (m + j) : ℝ) / 4 ^ m := by
  have := srw_choose (2 * m) (m + j)
  have e : (2 * ((m + j : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ)) = 2 * (j : ℤ) := by push_cast; ring
  rw [e] at this
  rw [pp, this, pow_mul]
  norm_num

theorem pp_nonneg (m : ℕ) (j : ℤ) : 0 ≤ pp m j := srw_nonneg _ _

/-- The binomial identity `(m + j + 1) p_m(j+1) = (m - j) p_m(j)` behind the ratios of book line 697 (FILL: the
computation `C(2m, m+j+1)(m+j+1) = C(2m, m+j)(m-j)`). -/
theorem pp_succ_mul (m j : ℕ) : ((m : ℝ) + j + 1) * pp m ((j + 1 : ℕ) : ℤ) = ((m : ℝ) - j) * pp m j := by
  rw [pp_choose, pp_choose]
  by_cases hj : j ≤ m
  · have h := Nat.choose_succ_right_eq (2 * m) (m + j)
    have h' : ((2 * m).choose (m + j + 1) : ℝ) * ((m : ℝ) + j + 1) = ((2 * m).choose (m + j) : ℝ) * ((m : ℝ) - j) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at this
      rw [Nat.cast_sub (by omega)] at this
      push_cast at this
      linarith
    rw [show m + (j + 1) = m + j + 1 by ring]
    field_simp
    linarith
  · have h1 : (2 * m).choose (m + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (2 * m).choose (m + (j + 1)) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem pp_succ_le (m j : ℕ) : pp m ((j + 1 : ℕ) : ℤ) ≤ pp m j := by
  have h := pp_succ_mul m j
  have hp := pp_nonneg m (j : ℤ)
  have hp' := pp_nonneg m ((j + 1 : ℕ) : ℤ)
  have hpos : (0 : ℝ) < (m : ℝ) + j + 1 := by positivity
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have : ((m : ℝ) + j + 1) * pp m ((j + 1 : ℕ) : ℤ) ≤ ((m : ℝ) + j + 1) * pp m j := by
    rw [h]; nlinarith
  exact le_of_mul_le_mul_left this hpos

/-- `p_m(j) ≤ b_m` (unimodality). -/
theorem pp_le_bb (m : ℕ) : ∀ j : ℕ, pp m j ≤ bb m := by
  intro j
  induction j with
  | zero => simp [bb_eq_pp]
  | succ j ih => exact (pp_succ_le m j).trans ih

/-- `p_m(j) > 0` for `0 ≤ j ≤ m`, so that the ratios of book line 697 are defined. -/
theorem pp_pos (m j : ℕ) (hj : j ≤ m) : 0 < pp m j := by
  rw [pp_choose]
  have h : 0 < (2 * m).choose (m + j) := Nat.choose_pos (by omega)
  exact div_pos (by exact_mod_cast h) (by positivity)

/-- The ratios (book lines 695-699): `p_m(j+1)/p_m(j) = (m-j)/(m+j+1)` for `0 ≤ j ≤ m`. -/
theorem pp_ratio (m j : ℕ) (hj : j ≤ m) :
    pp m ((j + 1 : ℕ) : ℤ) / pp m j = ((m : ℝ) - (j : ℕ)) / ((m : ℝ) + (j : ℕ) + 1) := by
  have h := pp_succ_mul m j
  have hp := pp_pos m j hj
  rw [div_eq_div_iff hp.ne' (by positivity)]
  linear_combination h

/-- Book lines 699-700: the ratios `(m-j)/(m+j+1)` "decrease with $j$". -/
theorem ratio_anti (m : ℕ) {i j : ℕ} (hij : i ≤ j) (_hj : j ≤ m) :
    ((m : ℝ) - (j : ℕ)) / ((m : ℝ) + (j : ℕ) + 1) ≤ ((m : ℝ) - (i : ℕ)) / ((m : ℝ) + (i : ℕ) + 1) := by
  have hi' : (i : ℝ) ≤ j := by exact_mod_cast hij
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hm0 (sub_nonneg.2 hi')]

/-- Book lines 700-702, the product of `s` successive ratios starting from `j = r`:
`p_m(r+s)/p_m(r) = ∏_{i<s} (m-(r+i))/(m+(r+i)+1)` when `r + s ≤ m`. -/
theorem pp_div_eq_prod (m r s : ℕ) (h : r + s ≤ m) :
    pp m ((r + s : ℕ) : ℤ) / pp m r = ∏ i ∈ range s, ((m : ℝ) - (r + i : ℕ)) / ((m : ℝ) + (r + i : ℕ) + 1) := by
  induction s with
  | zero => rw [Nat.add_zero, prod_range_zero, div_self (pp_pos m r (by omega)).ne']
  | succ s ih =>
    rw [prod_range_succ, ← ih (by omega), ← pp_ratio m (r + s) (by omega)]
    have hp1 := (pp_pos m (r + s) (by omega)).ne'
    rw [show r + (s + 1) = r + s + 1 by ring]
    generalize pp m ((r + s + 1 : ℕ) : ℤ) = a
    generalize pp m ((r + s : ℕ) : ℤ) = b at hp1 ⊢
    field_simp

/-- Book lines 700-702: "If $r+s\leq m$, then multiplying $s$ successive ratios, starting from $j=r$ and from $j=0$,
gives $p_m(r+s)/p_m(r)\leq p_m(s)/b_m$" (factor by factor, `ratio_anti`). -/
theorem pp_div_le (m r s : ℕ) (h : r + s ≤ m) : pp m ((r + s : ℕ) : ℤ) / pp m r ≤ pp m s / bb m := by
  have e0 := pp_div_eq_prod m 0 s (by omega)
  simp only [zero_add, Nat.cast_zero] at e0
  rw [← bb_eq_pp] at e0
  rw [pp_div_eq_prod m r s h, e0]
  refine Finset.prod_le_prod (fun i hi => ?_) (fun i hi => ?_)
  · have hi := Finset.mem_range.1 hi
    have h1 : ((r + i : ℕ) : ℝ) ≤ m := by exact_mod_cast (show r + i ≤ m by omega)
    exact div_nonneg (by linarith) (by positivity)
  · have hi := Finset.mem_range.1 hi
    exact ratio_anti m (show i ≤ r + i by omega) (by omega)

/-- Book lines 702-708: "Thus $b_m\,p_m(r+s)\leq p_m(r)\,p_m(s)$", from `pp_div_le` when `r + s ≤ m`; "the first
inequality also holds when $r+s>m$, because its left side is then zero". -/
theorem bb_mul_pp_le (m r : ℕ) : ∀ s : ℕ, bb m * pp m ((r + s : ℕ) : ℤ) ≤ pp m r * pp m s := by
  intro s
  by_cases hle : r + s ≤ m
  · have h := pp_div_le m r s hle
    have hr := pp_pos m r (by omega)
    have hb : 0 < bb m := by
      have := pp_pos m 0 (Nat.zero_le _)
      simpa [bb_eq_pp] using this
    rw [div_le_div_iff₀ hr hb] at h
    rw [mul_comm (bb m), mul_comm (pp m r)]
    exact h
  · have hz : pp m ((r + s : ℕ) : ℤ) = 0 := pp_eq_zero m _ (Or.inr (by push_cast; omega))
    rw [hz, mul_zero]
    exact mul_nonneg (pp_nonneg m _) (pp_nonneg m _)

theorem pp_le_bb_int (m : ℕ) (j : ℤ) : pp m j ≤ bb m := by
  rcases le_or_gt 0 j with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    exact pp_le_bb m n
  · have : -j = ((-j).toNat : ℕ) := by omega
    rw [← pp_neg, this]
    exact pp_le_bb m _

/-! ### `A_M(k, l)` increases with `M`, and the sandwich `eq:rotated-sandwich` (`A_M` and `eq:rotated-truncation` are in
`DiagonalPotential`: `Am`, `green_diff_eq`) -/

theorem Am_term_nonneg (m : ℕ) (k l : ℤ) : 0 ≤ bb m ^ 2 - pp m k * pp m l := by
  have h1 := pp_le_bb_int m k
  have h2 := pp_le_bb_int m l
  have := pp_nonneg m k
  have := pp_nonneg m l
  nlinarith [bb_nonneg m]

theorem Am_mono (k l : ℤ) : Monotone fun M => Am M k l := by
  refine monotone_nat_of_le_succ fun M => ?_
  unfold Am
  rw [Finset.sum_range_succ _ (M + 1)]
  have := Am_term_nonneg (M + 1) k l
  linarith

theorem Dm_mono (n : ℕ) : Monotone fun M => Dm M n := by
  intro a b hab
  simp only [Dm_eq_Am]
  exact Am_mono _ _ hab

/-- The sandwich `D_M(r) ≤ A_M(r, s) ≤ D_M(r + s)` (book `eq:rotated-sandwich`). -/
theorem Am_sandwich (M r s : ℕ) : Dm M r ≤ Am M r s ∧ Am M r s ≤ Dm M (r + s) := by
  unfold Dm Am
  constructor
  · rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 4)]
    refine Finset.sum_le_sum fun m _ => ?_
    have := pp_le_bb_int m s
    have := pp_nonneg m (r : ℤ)
    nlinarith [bb_nonneg m]
  · rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 1 / 4)]
    refine Finset.sum_le_sum fun m _ => ?_
    have := bb_mul_pp_le m r s
    nlinarith [sq_nonneg (bb m)]

/-! ### The truncated Laplacian identity (book `eq:truncated-green-laplacian`) -/

/-- The sum over the four neighbors of `∑_{k ≤ n} P_0{X_k = ·}`, by the first-step identity `rot_succ`. -/
theorem sum_rot_neighbors (n : ℕ) (x : Fin 2 → ℤ) :
    (∑ k ∈ range (n + 1), rot k (x + Pi.single 0 1)) + (∑ k ∈ range (n + 1), rot k (x - Pi.single 0 1)) +
      ((∑ k ∈ range (n + 1), rot k (x + Pi.single 1 1)) + (∑ k ∈ range (n + 1), rot k (x - Pi.single 1 1))) =
    4 * (∑ k ∈ range (n + 1), rot k x + rot (n + 1) x - rot 0 x) := by
  have h : ∀ k : ℕ, rot k (x + Pi.single 0 1) + rot k (x - Pi.single 0 1) +
      (rot k (x + Pi.single 1 1) + rot k (x - Pi.single 1 1)) = 4 * rot (k + 1) x := by
    intro k
    rw [rot_succ]
    ring
  simp only [← Finset.sum_add_distrib, h, ← Finset.mul_sum]
  rw [Finset.sum_range_succ' (fun k => rot k x), Finset.sum_range_succ (fun k => rot (k + 1) x)]
  ring

/-- `Δ a_n = δ_0 - P_0{X_{n+1} = ·}` for `a_n = 𝒢_n(0) - 𝒢_n` (book `eq:truncated-green-laplacian`, lines 419-427). -/
theorem laplacian_aN (n : ℕ) (x : Fin 2 → ℤ) :
    (zd 2).laplacian (fun y => zdGreenN 2 n 0 - zdGreenN 2 n y) x = (if x = 0 then 1 else 0) - rot (n + 1) x := by
  rw [zd_laplacian_apply, Fin.sum_univ_two]
  have e : ∀ y : Fin 2 → ℤ, zdGreenN 2 n y = (1 / 4) * ∑ k ∈ range (n + 1), rot k y := by
    intro y
    unfold zdGreenN
    simp only [walk_prob, sub_zero]
    norm_num
  simp only [e]
  have := sum_rot_neighbors n x
  rw [rot_zero] at this
  linear_combination (-1 / 4 : ℝ) * this

/-! ### The point mass tends to zero (book `eq:point-mass-bound`, `Polya.point_mass_bound` for `d = 2`) -/

/-- Book lines 555-557 and 750: `P_0{X_{n+1} = x} → 0` by `eq:point-mass-bound` (book lines 474-481),
`Polya.point_mass_bound` with `d = 2`, read through `eq:rotated-walks` (`walk_prob`). -/
theorem tendsto_rot (x : ℕ → Fin 2 → ℤ) : Tendsto (fun n : ℕ => rot (n + 1) (x n)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Polya.point_mass_bound (d := 2) (by norm_num)
  have h : Tendsto (fun n : ℕ => C * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun n => mul_nonneg (srw_nonneg _ _) (srw_nonneg _ _))
    (Eventually.of_forall fun n => ?_) h
  have h1 := hC (n + 1) (by omega) (x n)
  rw [walk_prob (n + 1) 0 (x n), sub_zero] at h1
  refine h1.trans (le_of_eq ?_)
  push_cast
  rw [show (-2 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]

/-! ### The limit at the sites with `x₁ + x₂` even (book lines 722-740) -/

open Real in
/-- The diagonal values `a(n, n) = (1/π) ∑_{j=1}^n 1/(2j-1)` of `l.diagonal-potential`. -/
noncomputable def dd (n : ℕ) : ℝ := (1 / π) * ∑ j ∈ Icc 1 n, 1 / (2 * (j : ℝ) - 1)

theorem dd_succ (n : ℕ) : dd (n + 1) = dd n + 1 / (Real.pi * (2 * n + 1)) := by
  unfold dd
  rw [Finset.sum_Icc_succ_top (by omega)]
  push_cast
  have : 2 * ((n : ℝ) + 1) - 1 = 2 * n + 1 := by ring
  rw [this]
  field_simp

/-- `a(r + s, r + s) - a(r, r)` is a sum of `s` terms each at most `1/(π(2r+1))` (book lines 738-740). -/
theorem dd_add_le (r : ℕ) : ∀ s : ℕ, dd (r + s) ≤ dd r + s / (Real.pi * (2 * r + 1)) := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, dd_succ]
    push_cast
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have : 1 / (Real.pi * (2 * ((r + s : ℕ) : ℝ) + 1)) ≤ 1 / (Real.pi * (2 * r + 1)) := by
      apply one_div_le_one_div_of_le (by positivity)
      push_cast
      nlinarith [Real.pi_pos]
    push_cast at this
    have e : ((s : ℝ) + 1) / (Real.pi * (2 * r + 1)) = s / (Real.pi * (2 * r + 1)) + 1 / (Real.pi * (2 * r + 1)) := by
      ring
    rw [e]
    linarith

theorem dd_nonneg (n : ℕ) : 0 ≤ dd n := by
  unfold dd
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj => ?_)
  have : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.1 hj).1
  apply div_nonneg zero_le_one
  linarith

theorem dd_pos {n : ℕ} (hn : 1 ≤ n) : 0 < dd n := by
  have := dd_succ (n - 1)
  rw [Nat.sub_add_cancel hn] at this
  rw [this]
  have := dd_nonneg (n - 1)
  have : 0 < 1 / (Real.pi * (2 * ((n - 1 : ℕ) : ℝ) + 1)) := by positivity
  linarith

theorem Dm_le_dd (M n : ℕ) : Dm M n ≤ dd n := (Dm_mono n).ge_of_tendsto (tendsto_Dm n) M

theorem pp_natAbs (m : ℕ) (k : ℤ) : pp m k = pp m (k.natAbs : ℤ) := by
  rcases Int.natAbs_eq k with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [pp_neg]

theorem Am_comm (M : ℕ) (k l : ℤ) : Am M k l = Am M l k := by
  unfold Am
  congr 1
  exact Finset.sum_congr rfl fun m _ => by ring

/-- `r = max {|k|, |l|}` and `s = min {|k|, |l|}` (book lines 694-695). -/
def rr (k l : ℤ) : ℕ := max k.natAbs l.natAbs
def ss (k l : ℤ) : ℕ := min k.natAbs l.natAbs

theorem ss_le_rr (k l : ℤ) : ss k l ≤ rr k l := (min_le_left _ _).trans (le_max_left _ _)

theorem Am_eq_rr_ss (M : ℕ) (k l : ℤ) : Am M k l = Am M (rr k l) (ss k l) := by
  have h : Am M k l = Am M (k.natAbs : ℤ) (l.natAbs : ℤ) := by
    unfold Am
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [pp_natAbs m k, pp_natAbs m l]
  rw [h]
  rcases le_total k.natAbs l.natAbs with h1 | h1
  · rw [Am_comm]; simp [rr, ss, h1]
  · simp [rr, ss, h1]

/-- The sums `A_M(k, l)` increase with `M` and are bounded by `a(r+s, r+s)`, so they converge; the limit lies in
`[a(r, r), a(r+s, r+s)]` (book `eq:rotated-sandwich`, `eq:diagonal-sandwich`). -/
theorem Am_tendsto (k l : ℤ) :
    ∃ L : ℝ, Tendsto (fun M => Am M k l) atTop (𝓝 L) ∧ dd (rr k l) ≤ L ∧ L ≤ dd (rr k l + ss k l) := by
  have hbdd : BddAbove (Set.range fun M => Am M k l) := by
    refine ⟨dd (rr k l + ss k l), ?_⟩
    rintro _ ⟨M, rfl⟩
    show Am M k l ≤ dd (rr k l + ss k l)
    rw [Am_eq_rr_ss]
    exact (Am_sandwich M _ _).2.trans (Dm_le_dd _ _)
  have ht := tendsto_atTop_ciSup (Am_mono k l) hbdd
  refine ⟨_, ht, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' (tendsto_Dm _) ht fun M => ?_
    show Dm M (rr k l) ≤ Am M k l
    rw [Am_eq_rr_ss]
    exact (Am_sandwich M _ _).1
  · refine le_of_tendsto_of_tendsto' ht tendsto_const_nhds fun M => ?_
    show Am M k l ≤ dd (rr k l + ss k l)
    rw [Am_eq_rr_ss]
    exact (Am_sandwich M _ _).2.trans (Dm_le_dd _ _)

theorem tendsto_even (x : Fin 2 → ℤ) (k l : ℤ) (h1 : x 0 + x 1 = 2 * k) (h2 : x 0 - x 1 = 2 * l) :
    ∃ L : ℝ, Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J x) atTop (𝓝 L) ∧
      dd (rr k l) ≤ L ∧ L ≤ dd (rr k l + ss k l) := by
  obtain ⟨L, hL, hl, hu⟩ := Am_tendsto k l
  refine ⟨L, ?_, hl, hu⟩
  have e : (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J x) = fun J => Am (J / 2) k l :=
    funext fun J => green_diff_eq J x k l h1 h2
  rw [e]
  exact hL.comp (Nat.tendsto_div_const_atTop (by norm_num))

/-! ### The limit at every site, `Δa = δ_0`, symmetry and positivity (book lines 741-761) -/

theorem tendsto_even' (y : Fin 2 → ℤ) (hy : (y 0 + y 1) % 2 = 0) :
    ∃ L : ℝ, Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J y) atTop (𝓝 L) ∧
      dd (rr ((y 0 + y 1) / 2) ((y 0 - y 1) / 2)) ≤ L ∧
      L ≤ dd (rr ((y 0 + y 1) / 2) ((y 0 - y 1) / 2) + ss ((y 0 + y 1) / 2) ((y 0 - y 1) / 2)) :=
  tendsto_even y _ _ (by omega) (by omega)

/-- At a site `x ≠ 0`, `4(𝒢_n(0) - 𝒢_n(x)) = ∑_{y ∼ x} (𝒢_n(0) - 𝒢_n(y)) + P_0{X_{n+1} = x}` (book lines 741-749, display 743-748). -/
theorem aN_nbr (n : ℕ) (x : Fin 2 → ℤ) (hx : x ≠ 0) :
    4 * (zdGreenN 2 n 0 - zdGreenN 2 n x) =
      ((zdGreenN 2 n 0 - zdGreenN 2 n (x + Pi.single 0 1)) + (zdGreenN 2 n 0 - zdGreenN 2 n (x - Pi.single 0 1))) +
      ((zdGreenN 2 n 0 - zdGreenN 2 n (x + Pi.single 1 1)) + (zdGreenN 2 n 0 - zdGreenN 2 n (x - Pi.single 1 1))) +
      rot (n + 1) x := by
  have h := laplacian_aN n x
  rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg hx] at h
  linarith

theorem exists_tendsto (x : Fin 2 → ℤ) :
    ∃ L : ℝ, Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J x) atTop (𝓝 L) := by
  by_cases hx : (x 0 + x 1) % 2 = 0
  · obtain ⟨L, hL, -⟩ := tendsto_even' x hx
    exact ⟨L, hL⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    obtain ⟨L1, h1, -⟩ := tendsto_even' (x + Pi.single 0 1) (by simp; omega)
    obtain ⟨L2, h2, -⟩ := tendsto_even' (x - Pi.single 0 1) (by simp; omega)
    obtain ⟨L3, h3, -⟩ := tendsto_even' (x + Pi.single 1 1) (by simp; omega)
    obtain ⟨L4, h4, -⟩ := tendsto_even' (x - Pi.single 1 1) (by simp; omega)
    refine ⟨((L1 + L2) + (L3 + L4) + 0) / 4, ?_⟩
    have ht := (((h1.add h2).add (h3.add h4)).add (tendsto_rot fun _ => x)).div_const 4
    refine ht.congr fun n => ?_
    have := aN_nbr n x hx0
    linarith

theorem tendsto_potentialKernel (x : Fin 2 → ℤ) :
    Tendsto (fun J : ℕ => zdGreenN 2 J 0 - zdGreenN 2 J x) atTop (𝓝 (potentialKernel 2 x)) :=
  tendsto_nhds_limUnder (exists_tendsto x)

/-- `Δ a = δ_0` (book lines 555-557 and 750, also 753), from `Δ a_n = δ_0 - P_0{X_{n+1} = ·} → δ_0`. -/
theorem laplacian_potentialKernel (x : Fin 2 → ℤ) :
    (zd 2).laplacian (potentialKernel 2) x = if x = 0 then 1 else 0 := by
  have h1 : Tendsto (fun n : ℕ => (zd 2).laplacian (fun y => zdGreenN 2 n 0 - zdGreenN 2 n y) x) atTop
      (𝓝 ((zd 2).laplacian (potentialKernel 2) x)) := by
    simp only [zd_laplacian_apply, Fin.sum_univ_two]
    have t := tendsto_potentialKernel
    exact ((((t _).add (t _)).sub (tendsto_const_nhds.mul (t x))).add
      (((t _).add (t _)).sub (tendsto_const_nhds.mul (t x)))
      : _)
  have h2 : Tendsto (fun n : ℕ => (zd 2).laplacian (fun y => zdGreenN 2 n 0 - zdGreenN 2 n y) x) atTop
      (𝓝 ((if x = 0 then 1 else 0) - 0)) := by
    simp only [laplacian_aN]
    exact tendsto_const_nhds.sub (tendsto_rot fun _ => x)
  rw [sub_zero] at h2
  exact tendsto_nhds_unique h1 h2

theorem rot_neg (k : ℕ) (z : Fin 2 → ℤ) : rot k (-z) = rot k z := by
  simp only [rot, Pi.neg_apply]
  have e1 : -z 0 + -z 1 = -(z 0 + z 1) := by ring
  have e2 : -z 0 - -z 1 = -(z 0 - z 1) := by ring
  rw [e1, e2, srw_neg, srw_neg]

theorem zdGreenN_neg (n : ℕ) (x : Fin 2 → ℤ) : zdGreenN 2 n (-x) = zdGreenN 2 n x := by
  unfold zdGreenN
  simp only [walk_prob, sub_zero, rot_neg]

/-- The kernel is even (book lines 754-755). -/
theorem potentialKernel_neg (x : Fin 2 → ℤ) : potentialKernel 2 (-x) = potentialKernel 2 x := by
  unfold potentialKernel
  simp only [zdGreenN_neg]

theorem potentialKernel_zero : potentialKernel 2 0 = 0 := by
  unfold potentialKernel
  simp only [sub_self]
  exact (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))).limUnder_eq

theorem zdGreenN_swap (n : ℕ) : zdGreenN 2 n (Pi.single 0 1) = zdGreenN 2 n (Pi.single 1 1) := by
  unfold zdGreenN
  simp only [walk_prob, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [rot, srw_neg]

theorem potentialKernel_swap : potentialKernel 2 (Pi.single 0 1) = potentialKernel 2 (Pi.single 1 1) := by
  unfold potentialKernel
  simp only [zdGreenN_swap]

theorem pk_even_bounds (x : Fin 2 → ℤ) (k l : ℤ) (h1 : x 0 + x 1 = 2 * k) (h2 : x 0 - x 1 = 2 * l) :
    dd (rr k l) ≤ potentialKernel 2 x ∧ potentialKernel 2 x ≤ dd (rr k l + ss k l) := by
  obtain ⟨L, hL, hl, hu⟩ := tendsto_even x k l h1 h2
  rw [tendsto_nhds_unique (tendsto_potentialKernel x) hL]
  exact ⟨hl, hu⟩

theorem pk_even (x : Fin 2 → ℤ) (hx : (x 0 + x 1) % 2 = 0) :
    0 ≤ potentialKernel 2 x ∧ (x ≠ 0 → 0 < potentialKernel 2 x) := by
  obtain ⟨hl, -⟩ := pk_even_bounds x ((x 0 + x 1) / 2) ((x 0 - x 1) / 2) (by omega) (by omega)
  refine ⟨(dd_nonneg _).trans hl, fun hne => ?_⟩
  refine lt_of_lt_of_le (dd_pos ?_) hl
  by_contra hr
  apply hne
  have hr0 : rr ((x 0 + x 1) / 2) ((x 0 - x 1) / 2) = 0 := by omega
  unfold rr at hr0
  ext i
  fin_cases i <;> simp <;> omega

/-- The kernel is nonnegative everywhere and positive off the origin (book lines 755-759). -/
theorem pk_pos (x : Fin 2 → ℤ) : 0 ≤ potentialKernel 2 x ∧ (x ≠ 0 → 0 < potentialKernel 2 x) := by
  by_cases hx : (x 0 + x 1) % 2 = 0
  · exact pk_even x hx
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hΔ := laplacian_potentialKernel x
    rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg hx0] at hΔ
    have p1 := pk_even (x + Pi.single 0 1) (by simp; omega)
    have p2 := pk_even (x - Pi.single 0 1) (by simp; omega)
    have p3 := pk_even (x + Pi.single 1 1) (by simp; omega)
    have p4 := pk_even (x - Pi.single 1 1) (by simp; omega)
    have hne : x + Pi.single 0 1 ≠ 0 ∨ x - Pi.single 0 1 ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      have a1 := congrFun hc.1 0
      have a2 := congrFun hc.2 0
      simp at a1 a2
      omega
    have h0 : 0 ≤ potentialKernel 2 x := by
      rcases hne with h | h
      · linarith [p1.1, p2.1, p3.1, p4.1, p1.2 h]
      · linarith [p1.1, p2.1, p3.1, p4.1, p2.2 h]
    refine ⟨h0, fun _ => ?_⟩
    rcases hne with h | h
    · linarith [p1.1, p2.1, p3.1, p4.1, p1.2 h]
    · linarith [p1.1, p2.1, p3.1, p4.1, p2.2 h]

theorem potentialKernel_basis : potentialKernel 2 ![1, 0] = 1 / 4 := by
  have e : (![1, 0] : Fin 2 → ℤ) = Pi.single 0 1 := by
    ext i
    fin_cases i <;> simp
  have hΔ := laplacian_potentialKernel 0
  rw [zd_laplacian_apply, Fin.sum_univ_two, if_pos rfl] at hΔ
  simp only [zero_add, zero_sub, potentialKernel_neg, potentialKernel_zero, ← potentialKernel_swap] at hΔ
  rw [e]
  linarith

/-! ### Comparison with the logarithm (book lines 763-771) -/

/-- The sum `∑_{j=1}^r 1/(2j-1)` compared with an integral: `½ log(2r+1) ≤ ∑ ≤ 1 + ½ log(2r+1)`. -/
theorem integral_inv_two_mul_add_one (r : ℕ) :
    ∫ t in (0 : ℝ)..(r : ℝ), 1 / (2 * t + 1) = (1 / 2) * Real.log (2 * r + 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r, HasDerivAt (fun t : ℝ => (1 / 2) * Real.log (2 * t + 1)) (1 / (2 * t + 1)) t := by
    intro t ht
    rw [Set.uIcc_of_le (Nat.cast_nonneg r)] at ht
    have h1 : (2 * t + 1) ≠ 0 := by linarith [ht.1]
    have := ((((hasDerivAt_id t).const_mul 2).add_const 1).log h1).const_mul (1 / 2)
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  have hc : ContinuousOn (fun t : ℝ => 1 / (2 * t + 1)) (Set.uIcc 0 (r : ℝ)) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht => ?_
    rw [Set.uIcc_of_le (Nat.cast_nonneg r)] at ht
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  simp

theorem sum_odd_bounds (r : ℕ) :
    (1 / 2) * Real.log (2 * r + 1) ≤ ∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) ∧
      ∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) ≤ 1 + (1 / 2) * Real.log (2 * r + 1) := by
  have hS : ∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) = ∑ i ∈ range r, 1 / (2 * (i : ℝ) + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  rw [hS]
  have hanti : AntitoneOn (fun t : ℝ => 1 / (2 * t + 1)) (Set.Icc 0 (0 + (r : ℝ))) := by
    intro a ha b hb hab
    simp only [zero_add] at ha hb
    apply one_div_le_one_div_of_le (by linarith [ha.1]) (by linarith)
  have h1 := hanti.integral_le_sum
  have h2 := hanti.sum_le_integral
  rw [zero_add, integral_inv_two_mul_add_one] at h1 h2
  simp only [zero_add] at h1 h2
  constructor
  · exact h1
  · have e : ∑ i ∈ range r, 1 / (2 * (i : ℝ) + 1) = 1 + ∑ i ∈ range r, 1 / (2 * ((i + 1 : ℕ) : ℝ) + 1) - 1 / (2 * (r : ℝ) + 1) := by
      have := Finset.sum_range_succ (fun i : ℕ => 1 / (2 * (i : ℝ) + 1)) r
      have h' := Finset.sum_range_succ' (fun i : ℕ => 1 / (2 * (i : ℝ) + 1)) r
      simp only [Nat.cast_zero, mul_zero, zero_add, div_one] at h'
      linarith
    have : 0 ≤ 1 / (2 * (r : ℝ) + 1) := by positivity
    linarith

theorem dd_log (r : ℕ) :
    0 ≤ dd r - (1 / (2 * Real.pi)) * Real.log (1 + r) ∧
      dd r - (1 / (2 * Real.pi)) * Real.log (1 + r) ≤ (1 + Real.log 2) / Real.pi := by
  obtain ⟨h1, h2⟩ := sum_odd_bounds r
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have l1 : Real.log (1 + r) ≤ Real.log (2 * r + 1) := Real.log_le_log (by positivity) (by linarith)
  have l2 : Real.log (2 * r + 1) ≤ Real.log 2 + Real.log (1 + r) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hpi := Real.pi_pos
  have hdd : dd r = (1 / Real.pi) * ∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) := rfl
  have e : (1 / (2 * Real.pi)) * Real.log (1 + r) = (1 / Real.pi) * ((1 / 2) * Real.log (1 + r)) := by
    field_simp
  rw [hdd, e]
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  constructor
  · rw [← mul_sub]
    exact mul_nonneg (by positivity) (by linarith)
  · rw [← mul_sub]
    have : ∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) - (1 / 2) * Real.log (1 + r) ≤ 1 + Real.log 2 := by linarith
    calc (1 / Real.pi) * (∑ j ∈ Icc 1 r, 1 / (2 * (j : ℝ) - 1) - (1 / 2) * Real.log (1 + r))
        ≤ (1 / Real.pi) * (1 + Real.log 2) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = (1 + Real.log 2) / Real.pi := by ring

theorem zdNorm_nonneg' (z : Fin 2 → ℤ) : 0 ≤ zdNorm z := Real.sqrt_nonneg _

theorem zdNorm_sq (z : Fin 2 → ℤ) : zdNorm z ^ 2 = ((z 0 : ℤ) : ℝ) ^ 2 + ((z 1 : ℤ) : ℝ) ^ 2 := by
  unfold zdNorm
  rw [Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

/-- `|z'| ≤ |z| + 1` when `z'` is a nearest neighbor of `z` (the norms of neighbors differ by at most one). -/
theorem zdNorm_le_add (z z' : Fin 2 → ℤ) (h : (z' 0 - z 0) ^ 2 + (z' 1 - z 1) ^ 2 ≤ 1) :
    zdNorm z' ≤ zdNorm z + 1 := by
  have hz := zdNorm_sq z
  have hz' := zdNorm_sq z'
  have hn := zdNorm_nonneg' z
  have h' : (((z' 0 : ℤ) : ℝ) - z 0) ^ 2 + (((z' 1 : ℤ) : ℝ) - z 1) ^ 2 ≤ 1 := by exact_mod_cast h
  have cs : (((z 0 : ℤ) : ℝ) * (z' 0 - z 0) + (z 1 : ℝ) * (z' 1 - z 1)) ^ 2 ≤ zdNorm z ^ 2 := by
    rw [hz]
    nlinarith [sq_nonneg (((z 0 : ℤ) : ℝ) * (z' 1 - z 1) - (z 1 : ℝ) * (z' 0 - z 0)),
      mul_nonneg (add_nonneg (sq_nonneg ((z 0 : ℤ) : ℝ)) (sq_nonneg ((z 1 : ℤ) : ℝ))) (sub_nonneg.2 h')]
  have hle := (abs_le_of_sq_le_sq' cs hn).2
  rw [← sq_le_sq₀ (zdNorm_nonneg' z') (by linarith)]
  nlinarith

theorem zdNorm_nbr (x y : Fin 2 → ℤ) (h : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≤ 1) :
    zdNorm y ≤ zdNorm x + 1 ∧ zdNorm x ≤ zdNorm y + 1 := by
  refine ⟨zdNorm_le_add x y h, zdNorm_le_add y x ?_⟩
  have e0 : (x 0 - y 0) ^ 2 = (y 0 - x 0) ^ 2 := by ring
  have e1 : (x 1 - y 1) ^ 2 = (y 1 - x 1) ^ 2 := by ring
  linarith

theorem log_le_of_le_add_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ 2 * b + 1) :
    Real.log (1 + a) ≤ Real.log 2 + Real.log (1 + b) := by
  rw [← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

theorem rr_ss_sq (k l : ℤ) : ((rr k l : ℕ) : ℤ) ^ 2 + ((ss k l : ℕ) : ℤ) ^ 2 = k ^ 2 + l ^ 2 := by
  have hk : ((k.natAbs : ℕ) : ℤ) ^ 2 = k ^ 2 := Int.natAbs_sq k
  have hl : ((l.natAbs : ℕ) : ℤ) ^ 2 = l ^ 2 := Int.natAbs_sq l
  unfold rr ss
  rcases le_total k.natAbs l.natAbs with h | h
  · rw [max_eq_right h, min_eq_left h]; linarith
  · rw [max_eq_left h, min_eq_right h]; linarith

/-- The bound at the sites with `x₁ + x₂` even (book lines 765-768). -/
theorem log_bound_even (x : Fin 2 → ℤ) (hx : (x 0 + x 1) % 2 = 0) :
    |potentialKernel 2 x - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤
      2 * (1 / (2 * Real.pi)) * (1 + Real.log 2) + 1 / (2 * Real.pi) + (1 / (2 * Real.pi)) * Real.log 2 := by
  set k : ℤ := (x 0 + x 1) / 2 with hk
  set l : ℤ := (x 0 - x 1) / 2 with hl
  have h1 : x 0 + x 1 = 2 * k := by omega
  have h2 : x 0 - x 1 = 2 * l := by omega
  obtain ⟨hlo, hup⟩ := pk_even_bounds x k l h1 h2
  set r := rr k l with hr
  set s := ss k l with hs
  have hsr : s ≤ r := ss_le_rr k l
  have hadd := dd_add_le r s
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  have hsd : (s : ℝ) / (Real.pi * (2 * r + 1)) ≤ 1 / (2 * Real.pi) := by
    have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
    have := Real.pi_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    nlinarith
  -- the norm of `x`
  have hsq := rr_ss_sq k l
  have hsqR : ((r : ℝ)) ^ 2 + (s : ℝ) ^ 2 = (k : ℝ) ^ 2 + (l : ℝ) ^ 2 := by exact_mod_cast hsq
  have hx0 : ((x 0 : ℤ) : ℝ) = k + l := by
    have : x 0 = k + l := by omega
    rw [this]; push_cast; ring
  have hx1 : ((x 1 : ℤ) : ℝ) = k - l := by
    have : x 1 = k - l := by omega
    rw [this]; push_cast; ring
  have hN : zdNorm x ^ 2 = 2 * ((r : ℝ) ^ 2 + (s : ℝ) ^ 2) := by
    rw [zdNorm_sq, hx0, hx1, hsqR]; ring
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
  have hN0 := zdNorm_nonneg' x
  -- `|x|² = 2(k² + l²)`, so `√2 r ≤ |x| ≤ 2r` (book line 766)
  have hsqrt : Real.sqrt 2 * r ≤ zdNorm x := by
    rw [← sq_le_sq₀ (by positivity) hN0, mul_pow, Real.sq_sqrt (by norm_num), hN]; nlinarith
  have hrN : (r : ℝ) ≤ zdNorm x := by
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
      rwa [Real.sqrt_one] at this
    exact le_trans (le_mul_of_one_le_left hr0 h2) hsqrt
  have hNr : zdNorm x ≤ 2 * r := by
    rw [← sq_le_sq₀ hN0 (by linarith), hN]; nlinarith
  have lg1 : Real.log (1 + r) ≤ Real.log (1 + zdNorm x) := Real.log_le_log (by positivity) (by linarith)
  have lg2 : Real.log (1 + zdNorm x) ≤ Real.log 2 + Real.log (1 + r) :=
    log_le_of_le_add_one hN0 hr0 (by linarith)
  obtain ⟨hd0, hd1⟩ := dd_log r
  have hK : (1 + Real.log 2) / Real.pi = 2 * (1 / (2 * Real.pi)) * (1 + Real.log 2) := by
    have := Real.pi_pos; field_simp
  rw [hK] at hd1
  have m1 := mul_le_mul_of_nonneg_left lg1 hc.le
  have m2 := mul_le_mul_of_nonneg_left lg2 hc.le
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have m3 : 0 ≤ (1 / (2 * Real.pi)) * Real.log 2 := mul_nonneg hc.le hl2
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- The bound at a neighbor `y` of `x` with `y₁ + y₂` even, for the logarithm at `x` (book lines 769-771). -/
theorem log_bound_nbr (x y : Fin 2 → ℤ) (hy : (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 ≤ 1) (hye : (y 0 + y 1) % 2 = 0) :
    |potentialKernel 2 y - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤
      2 * (1 / (2 * Real.pi)) * (1 + Real.log 2) + 1 / (2 * Real.pi) + (1 / (2 * Real.pi)) * Real.log 2 +
        (1 / (2 * Real.pi)) * Real.log 2 := by
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  obtain ⟨hn1, hn2⟩ := zdNorm_nbr x y hy
  have g1 := log_le_of_le_add_one (zdNorm_nonneg' y) (zdNorm_nonneg' x) (by linarith [zdNorm_nonneg' x])
  have g2 := log_le_of_le_add_one (zdNorm_nonneg' x) (zdNorm_nonneg' y) (by linarith [zdNorm_nonneg' y])
  have m1 := mul_le_mul_of_nonneg_left g1 hc.le
  have m2 := mul_le_mul_of_nonneg_left g2 hc.le
  have := abs_le.1 (log_bound_even y hye)
  rw [abs_le]
  constructor <;> nlinarith [this.1, this.2]

/-- `|a(x) - (1/2π) log(1 + |x|)| ≤ C` (book lines 763-771). -/
theorem log_bound : ∃ C : ℝ, ∀ x : Fin 2 → ℤ, |potentialKernel 2 x - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤ C := by
  refine ⟨2 * (1 / (2 * Real.pi)) * (1 + Real.log 2) + 1 / (2 * Real.pi) + (1 / (2 * Real.pi)) * Real.log 2 +
        (1 / (2 * Real.pi)) * Real.log 2, fun x => ?_⟩
  have hc : (0 : ℝ) < 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  by_cases hx : (x 0 + x 1) % 2 = 0
  · have := log_bound_even x hx
    have : 0 ≤ (1 / (2 * Real.pi)) * Real.log 2 := mul_nonneg hc.le hl2
    linarith [log_bound_even x hx]
  · have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hΔ := laplacian_potentialKernel x
    rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg hx0] at hΔ
    have b1 := abs_le.1 (log_bound_nbr x (x + Pi.single 0 1) (by simp) (by simp; omega))
    have b2 := abs_le.1 (log_bound_nbr x (x - Pi.single 0 1) (by simp) (by simp; omega))
    have b3 := abs_le.1 (log_bound_nbr x (x + Pi.single 1 1) (by simp) (by simp; omega))
    have b4 := abs_le.1 (log_bound_nbr x (x - Pi.single 1 1) (by simp) (by simp; omega))
    rw [abs_le]
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2]

/-- `l.potential-kernel` (book lines 677-771). -/
theorem potential_kernel :
    (∀ x : Fin 2 → ℤ, ∃ L : ℝ, Tendsto (fun m : ℕ => zdGreenN 2 m 0 - zdGreenN 2 m x) atTop (𝓝 L)) ∧
    (∀ x : Fin 2 → ℤ, potentialKernel 2 (-x) = potentialKernel 2 x) ∧ potentialKernel 2 0 = 0 ∧
    (∀ x : Fin 2 → ℤ, x ≠ 0 → 0 < potentialKernel 2 x) ∧
    (∀ x : Fin 2 → ℤ, (zd 2).laplacian (potentialKernel 2) x = if x = 0 then 1 else 0) ∧
    potentialKernel 2 ![1, 0] = 1 / 4 ∧
    ∃ C : ℝ, ∀ x : Fin 2 → ℤ, |potentialKernel 2 x - (1 / (2 * Real.pi)) * Real.log (1 + zdNorm x)| ≤ C :=
  ⟨exists_tendsto, potentialKernel_neg, potentialKernel_zero, fun x hx => (pk_pos x).2 hx,
    laplacian_potentialKernel, potentialKernel_basis, log_bound⟩

end LaplacianGrowth.PotentialKernel
