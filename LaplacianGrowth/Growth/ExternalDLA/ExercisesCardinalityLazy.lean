import LaplacianGrowth.Growth.ExternalDLA.HighDimHarmonic

/-!
# `x.hd-cardinality-sharp` (b), the walk of the last `d - 1` coordinates

`chapter-solutions.tex` (pin `65beea4`) lines 3904-3910. Write `d = m + 1`. Under `P_x`, the last `m` coordinates of
simple random walk on `ℤ^{m+1}` do not change with probability `1/(m + 1)` at each step (the two steps `±e_1`), and
otherwise move like simple random walk on `ℤ^m`, which is transient since `m ≥ 3`. So with a probability `c_1 > 0`
depending only on `d`, this walk leaves `0` at time `1` and never returns, and on this event the walk avoids the line
`{t e_1}` at all positive times.

* `lazyZd m`: the walk of the last `m` coordinates, a digraph on `ℤ^m` with the `2(m + 1)` steps of `ℤ^{m+1}`
  projected; `tail_walkPath`: the last `m` coordinates of the walk on `ℤ^{m+1}` are this walk.
* `sum_lazyZd_head`: two of its steps stay put, and the others are the `2m` steps of `ℤ^m` ("otherwise move like simple
  random walk on `ℤ^m`").
* `lazy_visits_le`: the expected number of visits of the lazy walk is at most `(m + 1)/m` times that of simple random
  walk on `ℤ^m` (FILL: this is the mixture of the lazy walk over the numbers of moves, summed over the times; it is
  proved by induction on the time horizon from the first step of both walks).
* `tsum_pj_lazyZd_lt_top`: transience, from `∑_j P_0{S_j = 0} = 2m 𝒢(0) < ∞` on `ℤ^m`, `m ≥ 3` (library
  `tsum_walk_prob_eq`).
* `exists_avoid_line`: the probability `c_1 = 1 - P_0{the lazy walk returns to 0} > 0` (library
  `Polya.visits_eq_top_of_eq_one`: a sure return gives infinitely many expected visits).
-/

namespace LaplacianGrowth.ExternalDLA.ExercisesCardinality

open MeasureTheory
open scoped ENNReal
open LaplacianGrowth DiracPlusOne

/-- Lines 3904-3907: the walk of the last `m` coordinates of simple random walk on `ℤ^{m+1}`. At each step one of the
`2(m + 1)` steps `e` of `ℤ^{m+1}` is chosen uniformly, and the walk moves by the last `m` coordinates of `e`. -/
def lazyZd (m : ℕ) : Digraph (Fin m → ℤ) where
  deg _ := 2 * (m + 1)
  head y k := y + Fin.tail ((zd (m + 1)).head 0 k)

/-- A step of `ℤ^n` from `x` is `x` plus the same step from `0`. -/
theorem zd_head_eq_add (n : ℕ) (x : Fin n → ℤ) (k : Fin (2 * n)) : (zd n).head x k = x + (zd n).head 0 k := by
  have hk : k.val < 2 * n := k.isLt
  show (if h : k.val < n then x + Pi.single ⟨k.val, h⟩ 1 else x - Pi.single ⟨k.val - n, by omega⟩ 1) =
    x + (if h : k.val < n then (0 : Fin n → ℤ) + Pi.single ⟨k.val, h⟩ 1
      else 0 - Pi.single ⟨k.val - n, by omega⟩ 1)
  split_ifs <;> simp [sub_eq_add_neg]

/-- The coordinates of the step of index `k` of `ℤ^n`: `+1` in coordinate `k` for `k < n`, `-1` in coordinate `k - n`
for `k ≥ n`. -/
theorem zd_head_zero_apply (n : ℕ) (k : Fin (2 * n)) (j : Fin n) :
    (zd n).head 0 k j = if k.val = j.val then 1 else if k.val = n + j.val then -1 else 0 := by
  have hk : k.val < 2 * n := k.isLt
  show (if h : k.val < n then (0 : Fin n → ℤ) + (Pi.single (⟨k.val, h⟩ : Fin n) (1 : ℤ) : Fin n → ℤ)
      else (0 : Fin n → ℤ) - (Pi.single (⟨k.val - n, by omega⟩ : Fin n) (1 : ℤ) : Fin n → ℤ)) j = _
  by_cases h : k.val < n
  · rw [dif_pos h, zero_add, Pi.single_apply]
    by_cases hj : j.val = k.val
    · rw [if_pos (Fin.ext hj), if_pos hj.symm]
    · rw [if_neg (fun h' => hj (congrArg Fin.val h')), if_neg (Ne.symm hj), if_neg (by omega)]
  · rw [dif_neg h, zero_sub, Pi.neg_apply, Pi.single_apply]
    by_cases hj : j.val = k.val - n
    · rw [if_pos (Fin.ext hj), if_neg (by omega), if_pos (by omega)]
    · rw [if_neg (fun h' => hj (congrArg Fin.val h')), if_neg (by omega), if_neg (by omega), neg_zero]

/-- Lines 3904-3907: the last `m` coordinates of simple random walk on `ℤ^{m+1}` from `x` are the walk `lazyZd m` from the
last `m` coordinates of `x`, driven by the same instructions (both digraphs have `2(m + 1)` out-edges at each site, so
the same out-edge index is selected). -/
theorem tail_walkPath (m : ℕ) (x : Fin (m + 1) → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    Fin.tail ((zd (m + 1)).walkPath x ω n) = (lazyZd m).walkPath (Fin.tail x) ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 0 < (zd (m + 1)).deg ((zd (m + 1)).walkPath x ω n) := by show 0 < 2 * (m + 1); omega
    have h2 : 0 < (lazyZd m).deg ((lazyZd m).walkPath (Fin.tail x) ω n) := by show 0 < 2 * (m + 1); omega
    show Fin.tail ((zd (m + 1)).stepTo ((zd (m + 1)).walkPath x ω n) (ω n)) =
      (lazyZd m).stepTo ((lazyZd m).walkPath (Fin.tail x) ω n) (ω n)
    unfold Digraph.stepTo
    rw [dif_pos h1, dif_pos h2, zd_head_eq_add]
    change Fin.tail ((zd (m + 1)).walkPath x ω n) + Fin.tail ((zd (m + 1)).head 0 _) =
      (lazyZd m).walkPath (Fin.tail x) ω n + Fin.tail ((zd (m + 1)).head 0 _)
    rw [ih]
    rfl

/-- Lines 3905-3907: of the `2(m + 1)` steps of the lazy walk, the two of index `0` and `m + 1` (the steps `±e_1` of
`ℤ^{m+1}`) stay put, and the others are the `2m` steps of `ℤ^m`. -/
theorem sum_lazyZd_head (m : ℕ) (hm : 0 < m) (f : (Fin m → ℤ) → ℝ≥0∞) (y : Fin m → ℤ) :
    ∑ k : Fin (2 * (m + 1)), f ((lazyZd m).head y k) = 2 * f y + ∑ i : Fin (2 * m), f ((zd m).head y i) := by
  classical
  set P : Fin (2 * (m + 1)) → Prop := fun k => k.val = 0 ∨ k.val = m + 1 with hP
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ P]
  congr 1
  · -- the two lazy steps
    have hstay : ∀ k ∈ Finset.univ.filter P, f ((lazyZd m).head y k) = f y := by
      intro k hk
      have hk' : k.val = 0 ∨ k.val = m + 1 := (Finset.mem_filter.1 hk).2
      have hkl : k.val < 2 * (m + 1) := k.isLt
      congr 1
      show y + Fin.tail ((zd (m + 1)).head 0 k) = y
      conv_rhs => rw [← add_zero y]
      congr 1
      funext j
      rw [Fin.tail, zd_head_zero_apply, Fin.val_succ, if_neg (by omega), if_neg (by omega)]
      rfl
    have hcard : Finset.univ.filter P = {⟨0, by omega⟩, ⟨m + 1, by omega⟩} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, hP]
    rw [Finset.sum_congr rfl hstay, Finset.sum_const, hcard,
      Finset.card_pair (by simp only [ne_eq, Fin.ext_iff]; omega), nsmul_eq_mul, Nat.cast_ofNat]
  · -- the moving steps
    refine Finset.sum_nbij' (fun k => ⟨min (if k.val < m + 1 then k.val - 1 else k.val - 2) (2 * m - 1), by omega⟩)
      (fun i => ⟨if i.val < m then i.val + 1 else i.val + 2, by split_ifs <;> omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro k _
      exact Finset.mem_univ _
    · intro i _
      have hil : i.val < 2 * m := i.isLt
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      show ¬ ((⟨if i.val < m then i.val + 1 else i.val + 2, _⟩ : Fin (2 * (m + 1))).val = 0 ∨
        (⟨if i.val < m then i.val + 1 else i.val + 2, _⟩ : Fin (2 * (m + 1))).val = m + 1)
      have h1 : (if i.val < m then i.val + 1 else i.val + 2) ≠ 0 := by split_ifs <;> omega
      have h2 : (if i.val < m then i.val + 1 else i.val + 2) ≠ m + 1 := by split_ifs <;> omega
      exact fun h => h.elim h1 h2
    · intro k hk
      have hk' : ¬ (k.val = 0 ∨ k.val = m + 1) := (Finset.mem_filter.1 hk).2
      have hkl : k.val < 2 * (m + 1) := k.isLt
      ext
      simp only
      split_ifs <;> omega
    · intro i _
      have hil : i.val < 2 * m := i.isLt
      ext
      simp only
      split_ifs <;> omega
    · intro k hk
      have hk' : ¬ (k.val = 0 ∨ k.val = m + 1) := (Finset.mem_filter.1 hk).2
      have hkl : k.val < 2 * (m + 1) := k.isLt
      congr 1
      rw [zd_head_eq_add]
      show y + Fin.tail ((zd (m + 1)).head 0 k) = _
      congr 1
      funext j
      have hj : j.val < m := j.isLt
      rw [Fin.tail, zd_head_zero_apply, zd_head_zero_apply, Fin.val_succ]
      simp only
      split_ifs <;> omega

/-- FILL (lines 3905-3907, the comparison of the two walks): `m ∑_{n < N} P_y{Y_n = v} ≤ (m + 1) ∑_j P_y{S_j = v}` for
the lazy walk `Y` and simple random walk `S` on `ℤ^m`. By induction on `N`, from the first step of both walks: a step
of `Y` stays put with probability `1/(m + 1)` and is otherwise a step of `S`. -/
theorem lazy_visits_le (m : ℕ) (hm : 0 < m) (v : Fin m → ℤ) (N : ℕ) : ∀ y : Fin m → ℤ,
    (m : ℝ≥0∞) * ∑ n ∈ Finset.range N, pj (lazyZd m) n y v ≤ ((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j y v := by
  induction N with
  | zero => intro y; simp
  | succ N ih =>
    intro y
    have hD0 : (2 * ((m : ℝ≥0∞) + 1)) ≠ 0 := by positivity
    have hDt : (2 * ((m : ℝ≥0∞) + 1)) ≠ ⊤ := by
      rw [show (2 * ((m : ℝ≥0∞) + 1)) = ((2 * (m + 1) : ℕ) : ℝ≥0∞) by push_cast; ring]
      exact ENNReal.natCast_ne_top _
    -- the first step of the lazy walk
    have hL : ∀ n, (2 * ((m : ℝ≥0∞) + 1)) * pj (lazyZd m) (n + 1) y v =
        2 * pj (lazyZd m) n y v + ∑ i : Fin (2 * m), pj (lazyZd m) n ((zd m).head y i) v := by
      intro n
      rw [pj_succ (lazyZd m) n y v (by show 0 < 2 * (m + 1); omega), ← Finset.mul_sum, ← mul_assoc]
      have hinv : (2 * ((m : ℝ≥0∞) + 1)) * (((lazyZd m).deg y : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
        show (2 * ((m : ℝ≥0∞) + 1)) * (((2 * (m + 1) : ℕ)) : ℝ≥0∞)⁻¹ = 1
        rw [show ((2 * (m + 1) : ℕ) : ℝ≥0∞) = 2 * ((m : ℝ≥0∞) + 1) by push_cast; ring]
        exact ENNReal.mul_inv_cancel hD0 hDt
      rw [hinv, one_mul]
      exact sum_lazyZd_head m hm (fun z => pj (lazyZd m) n z v) y
    -- the first step of simple random walk on `ℤ^m`
    have hB : ∀ z : Fin m → ℤ, (2 * (m : ℝ≥0∞)) * ∑' j, pj (zd m) j z v =
        2 * m * pj (zd m) 0 z v + ∑ i : Fin (2 * m), ∑' j, pj (zd m) j ((zd m).head z i) v := by
      intro z
      have hstep : ∀ j, (2 * (m : ℝ≥0∞)) * pj (zd m) (j + 1) z v =
          ∑ i : Fin (2 * m), pj (zd m) j ((zd m).head z i) v := by
        intro j
        rw [pj_succ (zd m) j z v (by show 0 < 2 * m; omega), ← Finset.mul_sum, ← mul_assoc]
        have hinv : (2 * (m : ℝ≥0∞)) * (((zd m).deg z : ℕ) : ℝ≥0∞)⁻¹ = 1 := by
          show (2 * (m : ℝ≥0∞)) * (((2 * m : ℕ)) : ℝ≥0∞)⁻¹ = 1
          rw [show ((2 * m : ℕ) : ℝ≥0∞) = 2 * (m : ℝ≥0∞) by push_cast; ring]
          exact ENNReal.mul_inv_cancel (by positivity) (by
            rw [show (2 * (m : ℝ≥0∞)) = ((2 * m : ℕ) : ℝ≥0∞) by push_cast; ring]
            exact ENNReal.natCast_ne_top _)
        rw [hinv, one_mul]
        rfl
      rw [tsum_eq_zero_add' ENNReal.summable, mul_add, ← ENNReal.tsum_mul_left, tsum_congr hstep,
        Summable.tsum_finsetSum fun i _ => ENNReal.summable]
    have ha0 : pj (lazyZd m) 0 y v = pj (zd m) 0 y v := by rw [pj_zero, pj_zero]
    have hS : (2 * ((m : ℝ≥0∞) + 1)) * ∑ n ∈ Finset.range N, pj (lazyZd m) (n + 1) y v =
        2 * ∑ n ∈ Finset.range N, pj (lazyZd m) n y v +
          ∑ i : Fin (2 * m), ∑ n ∈ Finset.range N, pj (lazyZd m) n ((zd m).head y i) v := by
      rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hL n, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_comm]
    refine (ENNReal.mul_le_mul_iff_right hD0 hDt).1 ?_
    calc (2 * ((m : ℝ≥0∞) + 1)) * ((m : ℝ≥0∞) * ∑ n ∈ Finset.range (N + 1), pj (lazyZd m) n y v)
        = (m : ℝ≥0∞) * ((2 * ((m : ℝ≥0∞) + 1)) * ∑ n ∈ Finset.range N, pj (lazyZd m) (n + 1) y v) +
            ((m : ℝ≥0∞) + 1) * (2 * m * pj (zd m) 0 y v) := by
          rw [Finset.sum_range_succ', ha0]
          ring
      _ = 2 * ((m : ℝ≥0∞) * ∑ n ∈ Finset.range N, pj (lazyZd m) n y v) +
            ∑ i : Fin (2 * m), (m : ℝ≥0∞) * ∑ n ∈ Finset.range N, pj (lazyZd m) n ((zd m).head y i) v +
            ((m : ℝ≥0∞) + 1) * (2 * m * pj (zd m) 0 y v) := by
          rw [hS, ← Finset.mul_sum]
          ring
      _ ≤ 2 * (((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j y v) +
            ∑ i : Fin (2 * m), ((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j ((zd m).head y i) v +
            ((m : ℝ≥0∞) + 1) * (2 * m * pj (zd m) 0 y v) := by
          exact add_le_add (add_le_add (mul_le_mul_right (ih y) 2) (Finset.sum_le_sum fun i _ => ih _)) le_rfl
      _ = (2 * ((m : ℝ≥0∞) + 1)) * (((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j y v) := by
          rw [show (2 * ((m : ℝ≥0∞) + 1)) * (((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j y v) =
              2 * (((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j y v) +
                ((m : ℝ≥0∞) + 1) * ((2 * (m : ℝ≥0∞)) * ∑' j, pj (zd m) j y v) by ring, hB y, ← Finset.mul_sum]
          ring

/-- Line 3907: the lazy walk is transient, `∑_n P_0{Y_n = 0} < ∞` for `m ≥ 3`: by `lazy_visits_le` it is at most
`(m + 1)/m` times `∑_j P_0{S_j = 0} = 2m 𝒢(0)` (library `tsum_walk_prob_eq`, `l.polya` on `ℤ^m`, `m ≥ 3`). -/
theorem tsum_pj_lazyZd_lt_top (m : ℕ) (hm : 3 ≤ m) : ∑' n, pj (lazyZd m) n 0 0 < ⊤ := by
  have hB : ∑' j, pj (zd m) j 0 0 = ENNReal.ofReal (2 * m * zdGreen m (0 - 0)) := HighDimHarmonic.tsum_walk_prob_eq hm 0 0
  have hle : (m : ℝ≥0∞) * ∑' n, pj (lazyZd m) n 0 0 ≤ ((m : ℝ≥0∞) + 1) * ∑' j, pj (zd m) j 0 0 := by
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.mul_iSup]
    exact iSup_le fun N => lazy_visits_le m (by omega) 0 N 0
  rw [hB] at hle
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.2 (by omega))] at hle
  exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top (top_le_iff.1 hle)

/-- Lines 3907-3910: there is `c_1 > 0` depending only on `d = m + 1 ≥ 4` such that, for every `x` on the line
`{t e_1}`, with probability at least `c_1` the last `m` coordinates of the walk from `x` are nonzero at all times
`k ≥ 1`, that is, the walk avoids the line at all positive times. `c_1 = 1 - P_0{the lazy walk returns to 0}`, which is
positive by transience (`tsum_pj_lazyZd_lt_top`, library `Polya.visits_eq_top_of_eq_one`). -/
theorem exists_avoid_line (m : ℕ) (hm : 3 ≤ m) : ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ x : Fin (m + 1) → ℤ, Fin.tail x = 0 →
    c₁ ≤ (driverLaw {ω | ∀ k, 1 ≤ k → Fin.tail ((zd (m + 1)).walkPath x ω k) ≠ 0}).toReal := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set A : Set (ℕ → ℝ) := {ω | ∃ k, 1 ≤ k ∧ (lazyZd m).walkPath 0 ω k = 0} with hA
  have hρ : driverLaw A ≠ 1 := fun h =>
    (tsum_pj_lazyZd_lt_top m hm).ne (Polya.visits_eq_top_of_eq_one (lazyZd m) 0 h)
  have hρ1 : (driverLaw A).toReal < 1 := by
    have hlt : driverLaw A < 1 := lt_of_le_of_ne prob_le_one hρ
    have := (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.one_ne_top).2 hlt
    rwa [ENNReal.toReal_one] at this
  refine ⟨1 - (driverLaw A).toReal, by linarith, fun x hx => ?_⟩
  have hset : {ω | ∀ k, 1 ≤ k → Fin.tail ((zd (m + 1)).walkPath x ω k) ≠ 0} = Aᶜ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, hA, not_exists, not_and, tail_walkPath, hx]
  rw [hset]
  have h1 : (1 : ℝ) ≤ (driverLaw A).toReal + (driverLaw Aᶜ).toReal := by
    have h := measure_union_le (μ := driverLaw) A Aᶜ
    rw [Set.union_compl_self, measure_univ] at h
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h
    rwa [ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h'
  linarith

end LaplacianGrowth.ExternalDLA.ExercisesCardinality
