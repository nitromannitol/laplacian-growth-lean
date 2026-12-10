import LaplacianGrowth.Rotor.ExercisesCombLopsided

/-!
# The comb with lopsided cyclic orders (`x.comb-lopsided`): the shape theorem

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.comb-lopsided`, lines 5375-5426. With
`q_{j,s} = 1 - m_{j,s} / (2(d - j + 1))` and `F(x) = ∑_j q_{j,s_j} |x_j|` (here `j` is `0`-based, so the degree of a
vertex with top index `j` is `2(d - j)`), so that `{F ≤ t} = tK`:

* `lopF_eq_sum`: `F(x)` is the sum of the weights of the `‖x‖₁` steps of the path from the root to `x`;
* `lop_mean_close`, `lop_mean_bound`: pairing each indicator of `eq:comb-first-circuit` with the step leaving its
  vertex, `|𝔼 h(x) - F(x)| ≤ d`;
* `lop_conc`: Hoeffding (`l.comb-concentration`, `hoeffding_coords`): `ℙ{|h(x) - F(x)| > u + d} ≤ 2 exp(-2u²/‖x‖₁)`;
* `lop_union`, `lop_ae_eventually`: with `u = r^{3/4}`, the union over the at most `(2r+1)^d` vertices of norm `r`, and
  Borel-Cantelli;
* `lop_squeeze_det`, `lop_shape`: `𝖠_n = {h ≤ n}` (`l.comb-circuits`) and `(1-ε)nK ∩ ℤ^d ⊆ 𝖠_n ⊆ (1+ε)nK ∩ ℤ^d`.
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace LaplacianGrowth

namespace CombLopsided

variable {d : ℕ}

/-- The weight `q_{j,s} = 1 - m_{j,s} / (2(d - j + 1))` (with `0`-based `j`: `1 - m_{j,s} / (2(d - j))`). -/
noncomputable def lopQ (m : Fin d → Bool → ℕ) (j : Fin d) (s : Bool) : ℝ :=
  1 - (m j s : ℝ) / (2 * ((d : ℝ) - j.val))

/-- `F(x) = ∑_j q_{j,s_j} |x_j|` at a lattice point (`s_j = +` iff `0 < x_j`). -/
noncomputable def lopF (m : Fin d → Bool → ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ j, lopQ m j (decide (0 < x j)) * |(x j : ℝ)|

/-- The set `K = {x ∈ ℝ^d : ∑_j q_{j,s_j} |x_j| ≤ 1}`. -/
def lopK (m : Fin d → Bool → ℕ) : Set (Fin d → ℝ) :=
  {x | ∑ j, lopQ m j (decide (0 < x j)) * |x j| ≤ 1}

/-- The weight of the step from `par y` to `y`: `F(y) - F(par y)`. -/
noncomputable def stepW (m : Fin d → Bool → ℕ) (y : Fin d → ℤ) : ℝ := lopF m y - lopF m (combPar y)

/-- The offsets `m_{j,s}`, as in the statement of `x.comb-lopsided` (b): `1 ≤ m_{j,s} < 2(d - j + 1)`, and at every `x`
with top index `j` and `x_j` of sign `s`, the edge to `2x - par x` is `m_{j,s}` places after the edge to `par x`. -/
def LopOffsets (G : Digraph (Fin d → ℤ)) (m : Fin d → Bool → ℕ) : Prop :=
  ∀ (j : Fin d) (s : Bool), 1 ≤ m j s ∧ m j s < 2 * (d - j.val) ∧
    ∀ x : Fin d → ℤ, x j ≠ 0 → (∀ k, j < k → x k = 0) → (0 < x j ↔ s = true) →
      ∀ i i' : Fin (G.deg x), G.head x i = combPar x → G.head x i' = x + x - combPar x →
        (i'.val + G.deg x - i.val) % G.deg x = m j s

/-! ### The weights -/

theorem lopQ_bounds (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) (j : Fin d) (s : Bool) :
    0 < lopQ m j s ∧ lopQ m j s ≤ 1 := by
  obtain ⟨-, h2⟩ := hb j s
  have hj := j.isLt
  have hjd : (j.val : ℝ) < d := by exact_mod_cast hj
  have hpos : (0 : ℝ) < 2 * ((d : ℝ) - j.val) := by linarith
  have hc : ((2 * (d - j.val) : ℕ) : ℝ) = 2 * ((d : ℝ) - j.val) := by
    rw [Nat.cast_mul, Nat.cast_sub hj.le]; norm_num
  have h2' : (m j s : ℝ) < 2 * ((d : ℝ) - j.val) := by rw [← hc]; exact_mod_cast h2
  unfold lopQ
  constructor
  · have : (m j s : ℝ) / (2 * ((d : ℝ) - j.val)) < 1 := (div_lt_one hpos).2 h2'
    linarith
  · have : 0 ≤ (m j s : ℝ) / (2 * ((d : ℝ) - j.val)) := div_nonneg (Nat.cast_nonneg _) hpos.le
    linarith

theorem lopF_zero (m : Fin d → Bool → ℕ) : lopF m 0 = 0 := by simp [lopF]

/-- Solution line 5395: moving from `par y` to `y` along the top direction `j` adds the weight `q_{j,s}` of that step. -/
theorem lopF_par (m : Fin d → Bool → ℕ) {y : Fin d → ℤ} {j : Fin d} (hj : IsTop y j) :
    lopF m y = lopF m (combPar y) + lopQ m j (decide (0 < y j)) := by
  rw [par_of_top hj]
  unfold lopF
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hrest : ∑ l ∈ Finset.univ.erase j, lopQ m l (decide (0 < Function.update y j (y j - (y j).sign) l)) *
        |((Function.update y j (y j - (y j).sign) l : ℤ) : ℝ)| =
      ∑ l ∈ Finset.univ.erase j, lopQ m l (decide (0 < y l)) * |(y l : ℝ)| :=
    Finset.sum_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest, Function.update_self]
  have habs : |((y j - (y j).sign : ℤ) : ℝ)| = |(y j : ℝ)| - 1 := by
    rw [← Int.cast_abs, ← Int.cast_abs]
    rcases lt_or_gt_of_ne hj.1 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h, abs_of_neg h, abs_of_nonpos (by omega)]; push_cast; ring
    · rw [Int.sign_eq_one_of_pos h, abs_of_pos h, abs_of_nonneg (by omega)]; push_cast; ring
  have key : lopQ m j (decide (0 < y j - (y j).sign)) * |((y j - (y j).sign : ℤ) : ℝ)| =
      lopQ m j (decide (0 < y j)) * (|(y j : ℝ)| - 1) := by
    by_cases hz : y j - (y j).sign = 0
    · have h0 : |(y j : ℝ)| - 1 = 0 := by rw [← habs, hz]; simp
      rw [habs, h0, mul_zero, mul_zero]
    · have hiff : (0 < y j - (y j).sign ↔ 0 < y j) := by
        rcases lt_or_gt_of_ne hj.1 with h | h
        · rw [Int.sign_eq_neg_one_of_neg h] at hz ⊢; omega
        · rw [Int.sign_eq_one_of_pos h] at hz ⊢; omega
      rw [habs, decide_eq_decide.2 hiff]
  rw [key]
  ring

theorem stepW_top (m : Fin d → Bool → ℕ) {y : Fin d → ℤ} {j : Fin d} (hj : IsTop y j) :
    stepW m y = lopQ m j (decide (0 < y j)) := by
  unfold stepW; rw [lopF_par m hj]; ring

theorem stepW_mem (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) {y : Fin d → ℤ}
    (hy : y ≠ 0) : stepW m y ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨j, hj⟩ := exists_top hy
  rw [stepW_top m hj]
  have := lopQ_bounds m hb j (decide (0 < y j))
  exact ⟨this.1.le, this.2⟩

/-- Solution lines 5395-5397: `F(x)` is the sum of the weights of the `‖x‖₁` steps of the path from the root to `x`
(FILL: the book states it; here by telescoping `lopF_par` along the path). -/
theorem lopF_eq_sum (m : Fin d → Bool → ℕ) (x : Fin d → ℤ) :
    lopF m x = ∑ k ∈ Finset.range (combDist x), stepW m (combPar^[k] x) := by
  generalize hn : combDist x = n
  induction n generalizing x with
  | zero =>
    rw [(combDist_eq_zero_iff x).1 hn, lopF_zero]; simp
  | succ n ih =>
    have hp : combDist (combPar x) = n := by rw [combDist_par, hn]; rfl
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
    rw [← ih (combPar x) hp]
    unfold stepW; ring

/-! ### The degree of a vertex of the comb -/

theorem single_sign_eq {v : Fin d → ℤ} {j : Fin d} (hj : IsTop v j) :
    combPar v = v + Pi.single j (-(v j).sign) ∧ v + v - combPar v = v + Pi.single j ((v j).sign) := by
  have hpv := par_of_top hj
  constructor
  · funext l
    by_cases hl : l = j
    · subst hl; rw [hpv]; simp [sub_eq_add_neg]
    · rw [hpv]; simp [hl]
  · funext l
    by_cases hl : l = j
    · subst hl; rw [hpv]; simp
    · rw [hpv]; simp [hl]

theorem int_sign_cases {a : ℤ} (ha : a ≠ 0) : a.sign = 1 ∨ a.sign = -1 := by
  rcases lt_or_gt_of_ne ha with h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact Or.inl (Int.sign_eq_one_of_pos h)

/-- The neighbours of a vertex `v ≠ 0` with top index `j` are the `v ± 𝐞_k`, `k ≥ j` (`chapter-rotor-basic.tex`
lines 2109-2111). -/
theorem comb_adj_iff_top {v a : Fin d → ℤ} {j : Fin d} (hj : IsTop v j) :
    CombAdj v a ↔ ∃ k : Fin d, ∃ s : ℤ, j ≤ k ∧ (s = 1 ∨ s = -1) ∧ a = v + Pi.single k s := by
  have hv : v ≠ 0 := fun h => hj.1 (by simp [h])
  obtain ⟨hpar, hstr⟩ := single_sign_eq hj
  have hsg := int_sign_cases hj.1
  constructor
  · rintro (⟨-, rfl⟩ | ⟨ha, hp⟩)
    · refine ⟨j, -(v j).sign, le_rfl, ?_, hpar⟩
      rcases hsg with h | h <;> simp [h]
    · obtain ⟨k, hk⟩ := exists_top ha
      rcases step_top ha hv hp.symm hj hk with ⟨hs, -⟩ | ⟨hjk, -, hc | hc⟩
      · exact ⟨j, (v j).sign, le_rfl, hsg, hs.trans hstr⟩
      · exact ⟨k, 1, hjk.le, Or.inl rfl, hc⟩
      · refine ⟨k, -1, hjk.le, Or.inr rfl, ?_⟩
        rw [hc, Pi.single_neg]; abel
  · rintro ⟨k, s, hjk, hs, rfl⟩
    rcases hjk.lt_or_eq with hlt | heq
    · obtain ⟨h1, h2⟩ := comb_par_add_single hj hlt hs
      exact Or.inr ⟨h2, h1.symm⟩
    · subst heq
      have : s = (v j).sign ∨ s = -(v j).sign := by
        rcases hs with h | h <;> rcases hsg with h' | h' <;> simp [h, h']
      rcases this with h | h
      · rw [h, ← hstr]
        exact Or.inr ⟨(comb_par_straight hj).2, (comb_par_straight hj).1.symm⟩
      · rw [h, ← hpar]
        exact Or.inl ⟨hv, rfl⟩

/-- Solution lines 5390-5393 (FILL: the book uses the degree without proof): a vertex `v ≠ 0` of the comb with top index
`j` (`0`-based) has degree `2(d - j)` (the book's `2(d - j + 1)`). -/
theorem comb_deg_top (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) {v : Fin d → ℤ} {j : Fin d}
    (hj : IsTop v j) : G.deg v = 2 * (d - j.val) := by
  classical
  have hcard : (Finset.univ.image (G.head v)).card = G.deg v := by
    rw [Finset.card_image_of_injective _ (hG.1.2 v)]; simp
  let f : Fin d × ℤ → (Fin d → ℤ) := fun p => v + Pi.single p.1 p.2
  have hset : Finset.univ.image (G.head v) = (Finset.Ici j ×ˢ ({1, -1} : Finset ℤ)).image f := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_Ici,
      Finset.mem_insert, Finset.mem_singleton, Prod.exists, f]
    rw [show (∃ i, G.head v i = a) ↔ G.Adj v a from Iff.rfl, hG.2, comb_adj_iff_top hj]
    constructor
    · rintro ⟨k, s, hk, hs, rfl⟩; exact ⟨k, s, ⟨hk, hs⟩, rfl⟩
    · rintro ⟨k, s, ⟨hk, hs⟩, rfl⟩; exact ⟨k, s, hk, hs, rfl⟩
  have hinj : Set.InjOn f ↑(Finset.Ici j ×ˢ ({1, -1} : Finset ℤ)) := by
    rintro ⟨k, s⟩ hks ⟨k', s'⟩ - h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_insert,
      Finset.mem_singleton] at hks
    have h' : (Pi.single k s : Fin d → ℤ) = Pi.single k' s' := add_left_cancel h
    have hs0 : s ≠ 0 := by rcases hks.2 with h | h <;> simp [h]
    have hkk : k = k' := by
      by_contra hne
      have := congrFun h' k
      rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
      exact hs0 this
    subst hkk
    have := congrFun h' k
    rw [Pi.single_eq_same, Pi.single_eq_same] at this
    rw [this]
  rw [← hcard, hset, Finset.card_image_of_injOn hinj, Finset.card_product, Fin.card_Ici,
    Finset.card_pair (by norm_num : (1 : ℤ) ≠ -1), mul_comm]

/-! ### The mean of the label -/

open Classical in
/-- Solution lines 5389-5401, one pair: at `v = par y ≠ 0`, the indicator of `eq:comb-first-circuit` has mean the
weight `q_{j,s}` of the step from `v` to `y` when the path goes straight on at `v` (lines 5389-5395, with
`edgeInd_mean_offset`); in every case both lie in `[0, 1]`, so they differ by at most `1`. -/
theorem lop_mean_close (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) {y : Fin d → ℤ} (hy : y ≠ 0) (hpy : combPar y ≠ 0) :
    |∫ r, edgeInd G (combPar y) (combPar (combPar y)) y r ∂(uniformLaw (G.deg (combPar y))) - stepW m y| ≤
      if ¬ CombStraight y then 1 else 0 := by
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  obtain ⟨jy, hjy⟩ := exists_top hy
  by_cases hs : CombStraight y
  · rw [if_neg (not_not.2 hs)]
    obtain ⟨jv, hjv⟩ := exists_top hpy
    have hjj : jy = jv := by
      rcases step_top hy hpy rfl hjv hjy with ⟨-, h⟩ | ⟨-, hne, -⟩
      · exact h
      · exact absurd hs hne
    subst hjj
    have hvj : combPar y jy = y jy - Int.sign (y jy) := by rw [par_of_top hjy]; simp
    have hsg : (0 < combPar y jy ↔ 0 < y jy) := by
      have h1 := hjv.1
      rw [hvj] at h1 ⊢
      rcases lt_or_gt_of_ne hjy.1 with h | h
      · rw [Int.sign_eq_neg_one_of_neg h] at h1 ⊢; omega
      · rw [Int.sign_eq_one_of_pos h] at h1 ⊢; omega
    have hdeg := comb_deg_top G hG hjv
    have hmean := edgeInd_mean_offset G hG hy hpy (m jy (decide (0 < combPar y jy)))
      (hm jy _).1 (by rw [hdeg]; exact (hm jy _).2.1)
      (fun i i' hi hi' => (hm jy _).2.2 (combPar y) hjv.1 hjv.2 (by simp) i i' hi (hi'.trans hs))
    rw [hmean, stepW_top m hjy, hdeg, decide_eq_decide.2 hsg.symm]
    have hc : ((2 * (d - jy.val) : ℕ) : ℝ) = 2 * ((d : ℝ) - jy.val) := by
      rw [Nat.cast_mul, Nat.cast_sub jy.isLt.le]; norm_num
    rw [hc]
    unfold lopQ
    rw [sub_self, abs_zero]
  · rw [if_pos hs]
    have hpos : 1 ≤ G.deg (combPar y) := by
      obtain ⟨i, -⟩ : G.Adj (combPar y) (combPar (combPar y)) := (hG.2 _ _).2 (Or.inl ⟨hpy, rfl⟩)
      have := i.2; omega
    have h1 := integral_edgeInd_mem _ hpos _ (fun r => edgeInd_mem G (combPar y) (combPar (combPar y)) y r)
    have h2 := stepW_mem m hb hy
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Solution lines 5397-5401: pairing each indicator with the step leaving its vertex and the constant `1` with the
first step, the pairs agree in mean and weight except the first and the at most `d - 1` changes of direction, so
`|𝔼 h(x) - F(x)| ≤ d`. Here `𝔼 h(x) = 1 + E` with `E` the sum of the means of the `N = ‖x‖₁ - 1` indicators. -/
theorem lop_mean_bound (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) {x : Fin d → ℤ} (hx : x ≠ 0) (N : ℕ) (hN : combDist x = N + 1) :
    |1 + ∑ k : Fin N, ∫ r, edgeInd G (combPar (combPar^[k.val] x)) (combPar (combPar (combPar^[k.val] x)))
        (combPar^[k.val] x) r ∂(uniformLaw (G.deg (combPar (combPar^[k.val] x)))) - lopF m x| ≤ d := by
  classical
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  set μk : ℕ → ℝ := fun k => ∫ r, edgeInd G (combPar (combPar^[k] x)) (combPar (combPar (combPar^[k] x)))
        (combPar^[k] x) r ∂(uniformLaw (G.deg (combPar (combPar^[k] x)))) with hμk
  set W : ℕ → ℝ := fun k => stepW m (combPar^[k] x) with hW
  have hclose : ∀ k, k < N → |μk k - W k| ≤ if ¬ CombStraight (combPar^[k] x) then 1 else 0 := by
    intro k hk
    have hy : combPar^[k] x ≠ 0 := iter_ne_zero (by omega)
    have hpy : combPar (combPar^[k] x) ≠ 0 := by
      rw [← Function.iterate_succ_apply' combPar k x]
      exact iter_ne_zero (by omega)
    exact lop_mean_close G hG m hm hy hpy
  have hF : lopF m x = ∑ k ∈ Finset.range N, W k + W N := by
    rw [lopF_eq_sum, hN, Finset.sum_range_succ]
  have hWN : W N ∈ Set.Icc (0 : ℝ) 1 := stepW_mem m hb (iter_ne_zero (by omega))
  have hsumE : ∑ k : Fin N, ∫ r, edgeInd G (combPar (combPar^[k.val] x)) (combPar (combPar (combPar^[k.val] x)))
        (combPar^[k.val] x) r ∂(uniformLaw (G.deg (combPar (combPar^[k.val] x)))) =
      ∑ k ∈ Finset.range N, μk k := Fin.sum_univ_eq_sum_range μk N
  rw [hsumE, hF]
  have hcard := comb_nonstraight_count hd hx
  rw [hN, Nat.add_sub_cancel] at hcard
  have hsum : |∑ k ∈ Finset.range N, (μk k - W k)| ≤ (d : ℝ) - 1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk =>
      hclose k (Finset.mem_range.1 hk)).trans ?_)
    rw [Finset.sum_boole]
    have h3 : ((Finset.filter (fun k => ¬ CombStraight (combPar^[k] x)) (Finset.range N)).card : ℝ) ≤
        ((d - 1 : ℕ) : ℝ) := by exact_mod_cast hcard
    rw [Nat.cast_sub hd] at h3
    simpa using h3
  have e : 1 + ∑ k ∈ Finset.range N, μk k - (∑ k ∈ Finset.range N, W k + W N) =
      (1 - W N) + ∑ k ∈ Finset.range N, (μk k - W k) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [e]
  have h1 : |1 - W N| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hWN.1, hWN.2]
  calc |(1 - W N) + ∑ k ∈ Finset.range N, (μk k - W k)| ≤ |1 - W N| + |∑ k ∈ Finset.range N, (μk k - W k)| :=
        abs_add_le _ _
    _ ≤ 1 + ((d : ℝ) - 1) := add_le_add h1 hsum
    _ = d := by ring

/-! ### Concentration of a label -/

/-- Solution lines 5401-5406: by Hoeffding (`l.comb-concentration`, `hoeffding_coords` with `N = ‖x‖₁ - 1`
indicators), `ℙ{|h(x) - F(x)| > u + d} ≤ 2 exp(-2u² / ‖x‖₁)`. -/
theorem lop_conc (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) {x : Fin d → ℤ} (hx : x ≠ 0) (u : ℝ) (hu : 0 ≤ u) :
    G.uniformRotorLaw {ρ | u + (d : ℝ) < |(G.combLabel ρ x : ℝ) - lopF m x|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * u ^ 2 / (combDist x : ℝ))) := by
  classical
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  have hpos : ∀ v, 1 ≤ G.deg v := comb_deg_pos hd G hG
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨N, hN⟩ : ∃ N, combDist x = N + 1 := ⟨combDist x - 1, by have := combDist_pos hx; omega⟩
  rcases Nat.eq_zero_or_pos N with h0 | hN0
  · subst h0
    refine (measure_mono (t := ∅) ?_).trans (by simp)
    intro ρ hρ
    simp only [Set.mem_setOf_eq] at hρ
    have h1 : G.combLabel ρ x = 1 := by simpa using comb_label_eq_sum G ρ 0 hN
    have hF : lopF m x = stepW m x := by
      rw [lopF_eq_sum, hN, Finset.sum_range_one, Function.iterate_zero_apply]
    have hw := stepW_mem m hb hx
    rw [h1, hF] at hρ
    have : |((1 : ℕ) : ℝ) - stepW m x| ≤ 1 := by
      rw [abs_le]; push_cast; constructor <;> linarith [hw.1, hw.2]
    linarith
  · let vs : Fin N → (Fin d → ℤ) := fun k => combPar (combPar^[k.val] x)
    have hdist : ∀ k : Fin N, combDist (vs k) = N - k.val := by
      intro k
      have := combDist_iterate_par x (k.val + 1)
      show combDist (combPar (combPar^[k.val] x)) = _
      rw [← Function.iterate_succ_apply' combPar k.val x, this, hN]
      omega
    have hinj : Function.Injective vs := by
      intro k k' h
      have h1 := hdist k
      have h2 := hdist k'
      rw [h] at h1
      apply Fin.ext
      have := k.2
      have := k'.2
      omega
    let f : ∀ k : Fin N, Fin (G.deg (vs k)) → ℝ :=
      fun k => edgeInd G (vs k) (combPar (vs k)) (combPar^[k.val] x)
    have hf : ∀ k r, f k r ∈ Set.Icc (0 : ℝ) 1 := fun k r => edgeInd_mem G _ _ _ r
    have hH1 := hoeffding_coords G hpos hN0 vs hinj f hf u hu
    have hS : ∀ ρ : G.RotorConfig (∅ : Set (Fin d → ℤ)),
        (G.combLabel ρ x : ℝ) = 1 + ∑ k : Fin N, f k (ρ ⟨vs k, Set.notMem_empty _⟩) := by
      intro ρ
      rw [comb_label_eq_sum G ρ N hN]
      push_cast
      congr 1
      rw [← Fin.sum_univ_eq_sum_range (fun k => (combInd G ρ (combPar^[k] x) : ℝ)) N]
      exact Finset.sum_congr rfl fun k _ => combInd_eq_edgeInd G ρ _
    set E : ℝ := ∑ k : Fin N, ∫ r, f k r ∂(uniformLaw (G.deg (vs k))) with hEdef
    have hEbound : |1 + E - lopF m x| ≤ d := lop_mean_bound hd G hG m hm hx N hN
    have hcd : (combDist x : ℝ) = (N : ℝ) + 1 := by rw [hN]; push_cast; ring
    refine (measure_mono ?_).trans (hH1.trans ?_)
    · intro ρ hρ
      simp only [Set.mem_setOf_eq] at hρ ⊢
      rw [hS ρ] at hρ
      have h4 : |1 + ∑ k : Fin N, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - lopF m x| ≤
          |∑ k : Fin N, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - E| + |1 + E - lopF m x| := by
        have : 1 + ∑ k : Fin N, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - lopF m x =
            (∑ k : Fin N, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - E) + (1 + E - lopF m x) := by ring
        rw [this]
        exact abs_add_le _ _
      linarith
    · apply ENNReal.ofReal_le_ofReal
      rw [hcd]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.2
      have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
      rw [neg_mul, neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity) hN0' (by linarith)

/-! ### Union bound and Borel-Cantelli -/

/-- The lattice points of norm `r` lie in the box `[-r, r]^d`, which has `(2r+1)^d` points. -/
theorem shell_subset_box (r : ℕ) {x : Fin d → ℤ} (hx : combDist x = r) :
    x ∈ Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r := by
  rw [Fintype.mem_piFinset]
  intro j
  have hnn : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hsum : ∑ i, |x i| = (r : ℤ) := by
    rw [← hx]; unfold combDist; rw [Int.toNat_of_nonneg hnn]
  have h2 : |x j| ≤ ∑ i, |x i| :=
    Finset.single_le_sum (f := fun i => |x i|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
  rw [Finset.mem_Icc]
  exact abs_le.1 (hsum ▸ h2)

theorem card_box (r : ℕ) :
    (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r).card = (2 * r + 1) ^ d := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((r : ℤ) + 1 - -(r : ℤ)) = ((2 * r + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

/-- Solution lines 5401-5408: with `u = r^{3/4}` the bound of `lop_conc` is `2 exp(-2√r)`, and a union over the at
most `(2r+1)^d` vertices of norm `r`. Line 5404 prints the bound `2e^{-√r/4}`; Hoeffding with `N = r`, `u = r^{3/4}`
gives the stronger `2e^{-2√r}`, which is used here, and the printed bound follows from it (`2√r ≥ √r/4`). -/
theorem lop_union (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) (r : ℕ) :
    G.uniformRotorLaw {ρ | ∃ x : Fin d → ℤ, x ≠ 0 ∧ combDist x = r ∧
        (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|} ≤
      ENNReal.ofReal (((2 * r + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-2 * Real.sqrt r))) := by
  classical
  set T := (Fintype.piFinset fun _ : Fin d => Finset.Icc (-(r : ℤ)) r).filter
    (fun x => x ≠ 0 ∧ combDist x = r) with hT
  have hsub : {ρ | ∃ x : Fin d → ℤ, x ≠ 0 ∧ combDist x = r ∧
        (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|} ⊆
      ⋃ x ∈ T, {ρ | (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|} := by
    rintro ρ ⟨x, hx0, hxr, hxl⟩
    simp only [Set.mem_iUnion]
    exact ⟨x, by simp [hT, shell_subset_box r hxr, hx0, hxr], hxl⟩
  have hterm : ∀ x ∈ T, G.uniformRotorLaw
      {ρ | (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * Real.sqrt r)) := by
    intro x hx
    obtain ⟨-, hx0, hxr⟩ := Finset.mem_filter.1 hx
    have hr1 : 1 ≤ r := hxr ▸ combDist_pos hx0
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    refine (lop_conc hd G hG m hm hx0 _ (by positivity)).trans (le_of_eq ?_)
    rw [hxr]
    congr 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le, Real.sqrt_eq_rpow, mul_div_assoc,
      ← Real.rpow_sub_one hr0.ne']
    norm_num
  calc G.uniformRotorLaw _ ≤ G.uniformRotorLaw
          (⋃ x ∈ T, {ρ | (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|}) := measure_mono hsub
    _ ≤ ∑ x ∈ T, G.uniformRotorLaw {ρ | (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|} :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ _x ∈ T, ENNReal.ofReal (2 * Real.exp (-2 * Real.sqrt r)) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal ((T.card : ℝ) * (2 * Real.exp (-2 * Real.sqrt r))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : T.card ≤ (2 * r + 1) ^ d := (Finset.card_filter_le _ _).trans (card_box r).le
        rw [← Nat.cast_pow]
        exact_mod_cast this

/-- Solution lines 5407-5408 (FILL: the book states the finite sum; here via `x^n/n! ≤ e^x`): the bounds
`(2r+1)^d · 2e^{-2√r}` are at most `C / r²`, so they have a finite sum. -/
theorem lop_exp_bound (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 1 ≤ r →
    ((2 * r + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-2 * Real.sqrt r)) ≤ C * (1 / (r : ℝ) ^ 2) := by
  refine ⟨2 * 3 ^ d * ((2 * (d + 2)).factorial : ℝ) / 4 ^ (d + 2), by positivity, fun r hr => ?_⟩
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx : (0 : ℝ) < 2 * Real.sqrt r := by positivity
  have hpow : (2 * Real.sqrt r) ^ (2 * (d + 2)) = (4 * r) ^ (d + 2) := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hr0.le]; norm_num
  have hexp : Real.exp (-2 * Real.sqrt r) ≤ ((2 * (d + 2)).factorial : ℝ) / (4 * r) ^ (d + 2) := by
    have h := Real.pow_div_factorial_le_exp (x := 2 * Real.sqrt r) hx.le (2 * (d + 2))
    rw [hpow] at h
    rw [neg_mul, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact h
  have hbase : ((2 * r + 1 : ℕ) : ℝ) ^ d ≤ (3 * r) ^ d := by
    apply pow_le_pow_left₀ (by positivity)
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr
    push_cast; linarith
  calc ((2 * r + 1 : ℕ) : ℝ) ^ d * (2 * Real.exp (-2 * Real.sqrt r))
      ≤ (3 * r) ^ d * (2 * (((2 * (d + 2)).factorial : ℝ) / (4 * r) ^ (d + 2))) :=
        mul_le_mul hbase (by linarith) (by positivity) (by positivity)
    _ = 2 * 3 ^ d * ((2 * (d + 2)).factorial : ℝ) / 4 ^ (d + 2) * (1 / (r : ℝ) ^ 2) := by
        rw [mul_pow, mul_pow, pow_add (r : ℝ) d 2]
        field_simp

/-- Solution lines 5407-5410 (Borel-Cantelli): almost surely `|h(x) - F(x)| ≤ ‖x‖₁^{3/4} + d` for all but finitely
many `x`, that is, for all `x` of norm at least some `R`. -/
theorem lop_ae_eventually (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, ∃ R : ℕ, ∀ x : Fin d → ℤ, x ≠ 0 → R ≤ combDist x →
      |(G.combLabel ρ x : ℝ) - lopF m x| ≤ (combDist x : ℝ) ^ ((3 : ℝ) / 4) + d := by
  obtain ⟨C, hC0, hC⟩ := lop_exp_bound d
  let s : ℕ → Set (G.RotorConfig (∅ : Set (Fin d → ℤ))) := fun r =>
    {ρ | ∃ x : Fin d → ℤ, x ≠ 0 ∧ combDist x = r ∧
        (r : ℝ) ^ ((3 : ℝ) / 4) + d < |(G.combLabel ρ x : ℝ) - lopF m x|}
  have hs : ∀ r, G.uniformRotorLaw (s r) ≤ ENNReal.ofReal (C * (1 / (r : ℝ) ^ 2)) := by
    intro r
    rcases Nat.eq_zero_or_pos r with h0 | hr
    · refine (measure_mono (t := ∅) ?_).trans (by simp)
      rintro ρ ⟨x, hx0, hxr, -⟩
      have := combDist_pos hx0
      omega
    · exact (lop_union hd G hG m hm r).trans (ENNReal.ofReal_le_ofReal (hC r hr))
  have hsum : Summable (fun r : ℕ => C * (1 / (r : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left C
  have hfin : (∑' r, G.uniformRotorLaw (s r)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' r : ℕ, ENNReal.ofReal (C * (1 / (r : ℝ) ^ 2))) ?_
      (ENNReal.tsum_le_tsum hs)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ρ hρ
  obtain ⟨R, hR⟩ := eventually_atTop.1 hρ
  refine ⟨R, fun x hx hRx => ?_⟩
  have h1 := hR (combDist x) hRx
  simp only [s, Set.mem_setOf_eq, not_exists, not_and, not_lt] at h1
  exact h1 x hx rfl

/-! ### The squeeze -/

theorem combBall_finite (R : ℝ) : (combBall d R).Finite := by
  refine (combS d ⌈R⌉₊).finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, mem_combS]
  have hx' : ((∑ j, |x j| : ℤ) : ℝ) ≤ R := hx
  have h2 : ((∑ j, |x j| : ℤ) : ℝ) ≤ ((⌈R⌉₊ : ℕ) : ℝ) := hx'.trans (Nat.le_ceil R)
  exact_mod_cast h2

theorem combDist_real (x : Fin d → ℤ) : (combDist x : ℝ) = ∑ j, |(x j : ℝ)| := by
  rw [combDist_cast]; push_cast; rfl

/-- `F(x)/‖x‖₁` lies between the smallest weight `c > 0` and `1`. -/
theorem lopF_bounds (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin d → ℤ, c * combDist x ≤ lopF m x ∧ lopF m x ≤ combDist x := by
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ (fun p : Fin d × Bool => lopQ m p.1 p.2)
    ⟨(⟨0, hd⟩, true), Finset.mem_univ _⟩
  refine ⟨lopQ m p.1 p.2, (lopQ_bounds m hb _ _).1, fun x => ⟨?_, ?_⟩⟩
  · rw [combDist_real, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hp (j, decide (0 < x j)) (Finset.mem_univ _)) (abs_nonneg _)
  · rw [combDist_real]
    refine Finset.sum_le_sum fun j _ => ?_
    have := (lopQ_bounds m hb j (decide (0 < x j))).2
    have h0 : 0 ≤ |(x j : ℝ)| := abs_nonneg _
    nlinarith

/-- `r^{3/4} + D ≤ a r` for all large `r`. -/
theorem lop_eventually_small (a : ℝ) (ha : 0 < a) (D : ℝ) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ r : ℕ, R ≤ r → (r : ℝ) ^ ((3 : ℝ) / 4) + D ≤ a * r := by
  have h1 : Tendsto (fun x : ℝ => x ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by norm_num)
  have h2 : ∀ᶠ x : ℝ in atTop, x ^ (-(1 / 4 : ℝ)) ≤ a / 2 :=
    h1 (Iic_mem_nhds (by linarith : (0 : ℝ) < a / 2))
  have h3 : ∀ᶠ x : ℝ in atTop, D ≤ a / 2 * x :=
    (tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < a / 2)).eventually_ge_atTop D
  have h4 : ∀ᶠ x : ℝ in atTop, (1 : ℝ) ≤ x := eventually_ge_atTop 1
  obtain ⟨R, hR⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually (h2.and (h3.and h4)))
  refine ⟨max R 1, le_max_right _ _, fun r hr => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hR r (le_trans (le_max_left _ _) hr)
  have hr0 : (0 : ℝ) < r := by linarith
  have e : (r : ℝ) ^ ((3 : ℝ) / 4) = r * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [show (3 : ℝ) / 4 = 1 + -(1 / 4) by norm_num, Real.rpow_add hr0, Real.rpow_one]
  rw [e]
  have : (r : ℝ) * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤ r * (a / 2) := mul_le_mul_of_nonneg_left e1 hr0.le
  linarith

/-- Solution lines 5410-5426, for one rotor configuration: if `|h(x) - F(x)| ≤ ‖x‖₁^{3/4} + d` for all `x` of norm at
least `R`, then every `{h ≤ n}` is finite, and for all large `n`, `F ≤ (1-ε)n` implies `h ≤ n`, and `h ≤ n` implies
`F ≤ (1+ε)n`. -/
theorem lop_squeeze_det (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (m : Fin d → Bool → ℕ)
    (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (R : ℕ)
    (H : ∀ x : Fin d → ℤ, x ≠ 0 → R ≤ combDist x →
      |(G.combLabel ρ x : ℝ) - lopF m x| ≤ (combDist x : ℝ) ^ ((3 : ℝ) / 4) + d)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∀ n : ℕ, {x | G.combLabel ρ x ≤ n}.Finite) ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ x : Fin d → ℤ, lopF m x ≤ (1 - ε) * n → G.combLabel ρ x ≤ n) ∧
      (∀ x : Fin d → ℤ, G.combLabel ρ x ≤ n → lopF m x ≤ (1 + ε) * n) := by
  classical
  obtain ⟨c, hc0, hcF⟩ := lopF_bounds hd m hb
  obtain ⟨R1, hR1, hsmall⟩ := lop_eventually_small (ε / 2 * c) (by positivity) d
  set R2 := max R R1 with hR2
  have hF0 : ∀ x, 0 ≤ lopF m x := fun x => le_trans (by positivity) (hcF x).1
  -- solution lines 5410-5412: outside the ball of radius `R2`, `|h - F| ≤ (ε/2) F`
  have hclose : ∀ x : Fin d → ℤ, R2 ≤ combDist x →
      (1 - ε / 2) * lopF m x ≤ G.combLabel ρ x ∧ (G.combLabel ρ x : ℝ) ≤ (1 + ε / 2) * lopF m x := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h; rw [h, combDist_zero] at hx; have := le_max_right R R1; omega
    have h1 := H x hx0 (le_trans (le_max_left _ _) hx)
    have h2 := hsmall (combDist x) (le_trans (le_max_right _ _) hx)
    have h3 : ε / 2 * c * (combDist x : ℝ) ≤ ε / 2 * lopF m x := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hcF x).1 (by positivity)
    have h4 := abs_le.1 (h1.trans (h2.trans h3))
    constructor <;> nlinarith [h4.1, h4.2]
  -- the finitely many `x` of norm below `R2`
  have hsmallx : ∀ x : Fin d → ℤ, combDist x < R2 → x ∈ combS d R2 := by
    intro x hx
    rw [mem_combS]
    have h1 : (combDist x : ℝ) = ((∑ j, |x j| : ℤ) : ℝ) := combDist_cast x
    have h2 : (combDist x : ℝ) < R2 := by exact_mod_cast hx
    have h3 : ((∑ j, |x j| : ℤ) : ℝ) ≤ (R2 : ℝ) := by linarith
    exact_mod_cast h3
  refine ⟨fun n => ?_, ⟨max ((combS d R2).sup (G.combLabel ρ)) R2, fun n hn => ⟨fun x hx => ?_, fun x hx => ?_⟩⟩⟩
  · -- solution lines 5413-5418: `{h ≤ n}` lies in a ball, hence is finite
    refine (combBall_finite (max (R2 : ℝ) (2 * n / c))).subset fun x hx => ?_
    rw [mem_combBall_iff]
    have hx' : (G.combLabel ρ x : ℝ) ≤ n := by exact_mod_cast (hx : G.combLabel ρ x ≤ n)
    by_cases hxR : combDist x < R2
    · have : (combDist x : ℝ) ≤ R2 := by exact_mod_cast hxR.le
      exact this.trans (le_max_left _ _)
    · have h1 := (hclose x (not_lt.1 hxR)).1
      have h2 : lopF m x ≤ 2 * n := by nlinarith [hF0 x, mul_nonneg (sub_nonneg.2 hε1.le) (hF0 x)]
      have h3 : (combDist x : ℝ) ≤ 2 * n / c := by
        rw [le_div_iff₀ hc0]; nlinarith [(hcF x).1]
      exact h3.trans (le_max_right _ _)
  · -- `F ≤ (1-ε)n` implies `h ≤ n` (solution lines 5418-5425)
    by_cases hxR : combDist x < R2
    · exact (Finset.le_sup (f := G.combLabel ρ) (hsmallx x hxR)).trans ((le_max_left _ _).trans hn)
    · have h1 := (hclose x (not_lt.1 hxR)).2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h2 : (G.combLabel ρ x : ℝ) ≤ n := by
        have h5 : (1 + ε / 2) * lopF m x ≤ (1 + ε / 2) * ((1 - ε) * n) :=
          mul_le_mul_of_nonneg_left hx (by linarith)
        have h6 : (1 + ε / 2) * ((1 - ε) * n) ≤ n := by
          nlinarith [mul_nonneg (mul_nonneg hε0.le hε0.le) hn0, mul_nonneg hε0.le hn0]
        linarith
      exact_mod_cast h2
  · -- `h ≤ n` implies `F ≤ (1+ε)n` (solution lines 5418-5425)
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    by_cases hxR : combDist x < R2
    · have h1 : (combDist x : ℝ) ≤ n := by
        have : combDist x ≤ n := le_trans hxR.le ((le_max_right _ _).trans hn)
        exact_mod_cast this
      nlinarith [(hcF x).2, mul_nonneg hε0.le hn0]
    · have h1 := (hclose x (not_lt.1 hxR)).1
      have hx' : (G.combLabel ρ x : ℝ) ≤ n := by exact_mod_cast hx
      have h7 : (1 - ε / 2) * lopF m x ≤ n := by linarith
      have h8 : lopF m x ≤ (1 + ε) * ((1 - ε / 2) * lopF m x) := by
        nlinarith [mul_nonneg (mul_nonneg hε0.le (sub_nonneg.2 hε1.le)) (hF0 x)]
      exact h8.trans (mul_le_mul_of_nonneg_left h7 (by linarith))

/-- A lattice point lies in `t K` (`t > 0`) exactly when `F(x) ≤ t` (solution line 5380: `{F ≤ t} = tK`). -/
theorem mem_lopK_smul (m : Fin d → Bool → ℕ) {t : ℝ} (ht : 0 < t) (x : Fin d → ℤ) :
    (fun i => (x i : ℝ)) ∈ t • lopK m ↔ lopF m x ≤ t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have e : ∀ j, lopQ m j (decide (0 < t⁻¹ * (x j : ℝ))) * |t⁻¹ * (x j : ℝ)| =
      t⁻¹ * (lopQ m j (decide (0 < x j)) * |(x j : ℝ)|) := by
    intro j
    have hiff : (0 < t⁻¹ * (x j : ℝ)) ↔ 0 < x j := by
      rw [mul_pos_iff_of_pos_left (inv_pos.2 ht)]; exact Int.cast_pos
    rw [decide_eq_decide.2 hiff, abs_mul, abs_of_pos (inv_pos.2 ht)]
    ring
  show ∑ j, lopQ m j (decide (0 < t⁻¹ * (x j : ℝ))) * |t⁻¹ * (x j : ℝ)| ≤ 1 ↔ _
  simp only [e, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ ht, mul_one]
  rfl

/-- `x.comb-lopsided` (b), the shape theorem (solution lines 5375-5426): for `0 < ε < 1`, almost surely, for all large
`n`, `(1-ε) n K ∩ ℤ^d ⊆ 𝖠_n ⊆ (1+ε) n K ∩ ℤ^d`. -/
theorem lop_shape (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (m : Fin d → Bool → ℕ)
    (hm : LopOffsets G m) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᵐ ρ ∂G.uniformRotorLaw, ∀ᶠ n : ℕ in atTop,
      (∀ x : Fin d → ℤ, (fun i => (x i : ℝ)) ∈ ((1 - ε) * n) • lopK m → x ∈ G.circuitRange ρ 0 n) ∧
      (∀ x ∈ G.circuitRange ρ 0 n, (fun i => (x i : ℝ)) ∈ ((1 + ε) * n) • lopK m) := by
  have hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val) := fun j s => ⟨(hm j s).1, (hm j s).2.1⟩
  filter_upwards [lop_ae_eventually hd G hG m hm] with ρ hρ
  obtain ⟨R, hR⟩ := hρ
  obtain ⟨hfin, N, hN⟩ := lop_squeeze_det hd G m hb ρ R hR ε hε0 hε1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn0 : (0 : ℝ) < n := by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this
  -- solution lines 5416-5418: `𝖠_n = {h ≤ n}` by `l.comb-circuits`
  have hcr : G.circuitRange ρ 0 n = {x | G.combLabel ρ x ≤ n} :=
    (comb_circuits G hG ρ n (hfin n)).2.1 n le_rfl
  have hNn := hN n (le_trans (le_max_left _ _) hn)
  rw [hcr]
  constructor
  · intro x hx
    rw [mem_lopK_smul m (by nlinarith) x] at hx
    exact hNn.1 x hx
  · intro x hx
    rw [mem_lopK_smul m (by nlinarith) x]
    exact hNn.2 x hx

end CombLopsided

end LaplacianGrowth
