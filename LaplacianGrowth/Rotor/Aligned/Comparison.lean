/-
Signed counts of departures: the comparison of two counts with the same inflow, and the aggregate.
-/
import LaplacianGrowth.Rotor.Aligned.Field
import LaplacianGrowth.Rotor.Aligned.Process

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack

/-! ### Departure counts and top arrows -/

theorem dep_mono (d : Fin 4) {m m' : ℤ} (h : m ≤ m') : dep d m ≤ dep d m' :=
  Int.ediv_le_ediv (by norm_num) (by omega)

/-- The last departure is one of those counted in the direction of the top arrow. -/
theorem dep_topDir_sub_one (m : ℤ) : dep (topDir m) (m - 1) + 1 = dep (topDir m) m := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h <;> simp [topDir, dep, h] <;> omega

theorem dep_topDir_lt {m m' : ℤ} (h : m' < m) : dep (topDir m) m' < dep (topDir m) m := by
  have h1 := dep_mono (topDir m) (show m' ≤ m - 1 by omega)
  have h2 := dep_topDir_sub_one m
  omega

theorem step_add_two (d : Fin 4) : step (d + 2) = -step d := by
  revert d
  decide

/-! ### Comparison -/

theorem Comparison_holds : Comparison := by
  intro R u v hL hac k S hne hsub hgt hbd
  -- the difference of the departure counts in direction `d` at `y`
  set Δ : Fin 4 → Z2 → ℤ := fun d y => dep d (u y) - dep d (v y + 4 * k) with hΔ
  have hΔin : ∀ d, ∀ y ∈ S, 0 ≤ Δ d y := fun d y hy =>
    sub_nonneg.2 (dep_mono d (hgt y hy).le)
  have hΔout : ∀ d, ∀ x ∈ S, x - step d ∉ S → Δ d (x - step d) ≤ 0 := by
    intro d x hx hn
    have e : x + step (d + 2) = x - step d := by rw [step_add_two, sub_eq_add_neg]
    have h := hbd x hx (d + 2) (by rwa [e])
    rw [e] at h
    exact sub_nonpos.2 (dep_mono d h)
  -- the equal inflows, summed over `S`
  have hin : ∑ x ∈ S, ∑ d, Δ d (x - step d) = ∑ x ∈ S, ∑ d, Δ d x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have h := hL x (hsub hx)
    unfold inflow at h
    simp only [hΔ, Finset.sum_sub_distrib, sum_dep, dep_add_four, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    omega
  -- in each direction, only the steps that stay in `S` can bring a positive difference
  have hdir : ∀ d, ∑ x ∈ S, Δ d (x - step d) ≤ ∑ y ∈ S with y + step d ∈ S, Δ d y := by
    intro d
    have h1 : ∑ x ∈ S, Δ d (x - step d) ≤ ∑ x ∈ S with x - step d ∈ S, Δ d (x - step d) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => x - step d ∈ S)]
      refine add_le_of_nonpos_right (Finset.sum_nonpos fun x hx => ?_)
      rw [Finset.mem_filter] at hx
      exact hΔout d x hx.1 hx.2
    refine h1.trans_eq (Finset.sum_nbij' (fun x => x - step d) (fun y => y + step d) ?_ ?_ ?_ ?_ ?_)
    · intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.2, by simpa using hx.1⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.2, by simpa using hy.1⟩
    · intro x _
      simp
    · intro y _
      simp
    · intro x _
      rfl
  -- hence no extra departure leaves `S`
  have hzero : ∀ d, ∀ y ∈ S, y + step d ∉ S → Δ d y = 0 := by
    have hsplit : ∀ d, ∑ y ∈ S, Δ d y
        = ∑ y ∈ S with y + step d ∈ S, Δ d y + ∑ y ∈ S with y + step d ∉ S, Δ d y := fun d =>
      (Finset.sum_filter_add_sum_filter_not S _ _).symm
    have hnn : ∀ d, 0 ≤ ∑ y ∈ S with y + step d ∉ S, Δ d y := fun d =>
      Finset.sum_nonneg fun y hy => hΔin d y (Finset.mem_filter.1 hy).1
    have htot : ∑ d, ∑ y ∈ S with y + step d ∉ S, Δ d y ≤ 0 := by
      have h1 : ∑ d, ∑ x ∈ S, Δ d (x - step d) = ∑ d, ∑ y ∈ S, Δ d y := by
        rw [Finset.sum_comm, hin, Finset.sum_comm]
      have h2 := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hdir d
      rw [h1, Finset.sum_congr rfl fun d _ => hsplit d, Finset.sum_add_distrib] at h2
      omega
    intro d y hy hn
    have h0 : ∑ d, ∑ y ∈ S with y + step d ∉ S, Δ d y = 0 :=
      le_antisymm htot (Finset.sum_nonneg fun d _ => hnn d)
    have hd := (Finset.sum_eq_zero_iff_of_nonneg fun d _ => hnn d).1 h0 d (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hΔin d y (Finset.mem_filter.1 hy).1).1 hd y
      (Finset.mem_filter.2 ⟨hy, hn⟩)
  -- so the top arrows stay in `S`, and there is a cycle
  have htop : ∀ y ∈ S, topSite u y ∈ S := by
    intro y hy
    by_contra hn
    have h1 := hzero (topDir (u y)) y hy hn
    have h2 := dep_topDir_lt (hgt y hy)
    simp only [hΔ] at h1
    omega
  obtain ⟨x₀, hx₀⟩ := hne
  have hit : ∀ n, (topSite u)^[n] x₀ ∈ S := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact htop _ ih
  have hpath : ∀ z ∈ S, ∀ n, Relation.TransGen (fun a b => a ∈ R ∧ b ∈ R ∧ b = topSite u a) z
      ((topSite u)^[n + 1] z) := by
    intro z hz
    have hz' : ∀ n, (topSite u)^[n] z ∈ S := by
      intro n
      induction n with
      | zero => exact hz
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact htop _ ih
    have hstep : ∀ n, (topSite u)^[n] z ∈ R ∧ (topSite u)^[n + 1] z ∈ R ∧
        (topSite u)^[n + 1] z = topSite u ((topSite u)^[n] z) := fun n =>
      ⟨hsub (hz' n), hsub (hz' (n + 1)), Function.iterate_succ_apply' _ _ _⟩
    intro n
    induction n with
    | zero => exact Relation.TransGen.single (hstep 0)
    | succ n ih => exact ih.tail (hstep (n + 1))
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ (topSite u)^[i] x₀ = (topSite u)^[j] x₀ := by
    obtain ⟨i, j, hne, h⟩ := Finite.exists_ne_map_eq_of_infinite fun n => (⟨_, hit n⟩ : S)
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ⟨i, j, h', congrArg Subtype.val h⟩
    · exact ⟨j, i, h', (congrArg Subtype.val h).symm⟩
  have h := hpath _ (hit i) (j - i - 1)
  rw [← Function.iterate_add_apply, show j - i - 1 + 1 + i = j by omega, ← heq] at h
  exact hac _ h

/-! ### The aggregate: departures and arrivals -/

/-- The unit steps of `zd 2` are `step`. -/
theorem zd_head_eq_add_step (y : Z2) (d : Fin 4) : (zd 2).head y d = y + step d := by
  fin_cases d
  · show y + Pi.single (0 : Fin 2) 1 = y + ![1, 0]
    congr 1; funext i; fin_cases i <;> rfl
  · show y + Pi.single (1 : Fin 2) 1 = y + ![0, 1]
    congr 1; funext i; fin_cases i <;> rfl
  · show y - Pi.single (0 : Fin 2) 1 = y + ![-1, 0]
    rw [sub_eq_add_neg]; congr 1; funext i; fin_cases i <;> rfl
  · show y - Pi.single (1 : Fin 2) 1 = y + ![0, -1]
    rw [sub_eq_add_neg]; congr 1; funext i; fin_cases i <;> rfl

theorem step_injective : Function.Injective step := by
  unfold Function.Injective
  decide

theorem step_ne_zero (d : Fin 4) : step d ≠ 0 := by
  revert d
  decide

/-- The direction of the `j`-th departure, in the numbering of `step`. -/
def departureDir (j : ℕ) : Fin 4 := (![0, 3, 2, 1] : Fin 4 → Fin 4) ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩

theorem head_alignedStack (y : Z2) (j : ℕ) : (zd 2).head y (alignedStack y j) = y + step (departureDir j) := by
  rw [alignedStack_eq y j ⟨j % 4, Nat.mod_lt _ (by norm_num)⟩ rfl]
  exact zd_head_eq_add_step y _

theorem dep_succ (d : Fin 4) (m : ℕ) : dep d (m + 1 : ℕ) = dep d m + if departureDir m = d then 1 else 0 := by
  have h : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases h with h | h | h | h <;> fin_cases d <;> simp [departureDir, dep, h] <;> omega

/-- `dep d m` counts the departures in direction `d` among the first `m`. -/
theorem card_departureDir (d : Fin 4) (m : ℕ) : (((Finset.range m).filter (departureDir · = d)).card : ℤ) = dep d m := by
  induction m with
  | zero => revert d; decide
  | succ m ih =>
    rw [dep_succ, ← ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, Nat.cast_one]
    · rw [add_zero]

theorem arrowCount_alignedStack (x y : Z2) (m : ℕ) :
    (arrowCount alignedStack y x m : ℤ) = ∑ d : Fin 4, if y = x - step d then dep d m else 0 := by
  unfold arrowCount
  simp only [head_alignedStack]
  by_cases h : ∃ d, y = x - step d
  · obtain ⟨d, rfl⟩ := h
    have h1 : ∀ j, x - step d + step (departureDir j) = x ↔ departureDir j = d := by
      intro j
      rw [sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj, step_injective.eq_iff]
    have h2 : ∀ e, x - step d = x - step e ↔ e = d := by
      intro e
      rw [sub_right_inj, step_injective.eq_iff, eq_comm]
    simp only [h1, h2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact card_departureDir d m
  · push Not at h
    rw [Finset.filter_false_of_mem, Finset.sum_eq_zero fun d _ => if_neg (h d), Finset.card_empty, Nat.cast_zero]
    intro j _ hj
    exact h (departureDir j) (eq_sub_of_add_eq hj)

theorem AggregateInflow_holds : AggregateInflow := by
  intro n A v hagg x
  obtain ⟨l, hl, hc, hA, rfl⟩ := hagg
  have h01 := moveList_σ_eq_zero_or_one alignedStack (init_single_nonneg n) hl hc x
  have hind : (moveList alignedStack (StackState.init (Pi.single 0 (n : ℤ))) l).σ x
      = A.indicator (fun _ => (1 : ℤ)) x := by
    by_cases hx : x ∈ A
    · rw [Set.indicator_of_mem hx]
      rw [hA] at hx
      exact hx
    · rw [Set.indicator_of_notMem hx]
      rw [hA] at hx
      exact h01.resolve_right hx
  set S : Finset Z2 := l.toFinset ∪ Finset.univ.image (fun d => x - step d) with hS
  have hsum := moveList_σ_eq_sum alignedStack (Pi.single 0 (n : ℤ)) l S
    (fun y hy => Finset.mem_union_left _ (List.mem_toFinset.2 hy)) x
  have harr : ∑ y ∈ S, (arrowCount alignedStack y x (odometer l y) : ℤ)
      = ∑ d : Fin 4, dep d (odometer l (x - step d)) := by
    simp only [arrowCount_alignedStack]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_ite_eq', if_pos]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
  rw [hind, harr, Pi.single_apply] at hsum
  unfold inflow
  beta_reduce
  omega

/-! ### The aggregate: no cycle of top arrows -/

/-- Moves elsewhere do not take particles away. -/
theorem le_moveList_σ_of_notMem (s : StackState Z2) (l : List Z2) (y : Z2) (hy : y ∉ l) :
    s.σ y ≤ (moveList alignedStack s l).σ y := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons z l ih =>
    rw [List.mem_cons, not_or] at hy
    rw [moveList_cons]
    refine le_trans ?_ (ih _ hy.2)
    show s.σ y ≤ s.σ y - (Pi.single z 1 : Z2 → ℤ) y + (Pi.single ((zd 2).head z (alignedStack z (s.used z))) 1 : Z2 → ℤ) y
    rw [Pi.single_eq_of_ne hy.1, sub_zero, le_add_iff_nonneg_right]
    exact (Pi.single_nonneg.2 zero_le_one : (0 : Z2 → ℤ) ≤ Pi.single _ 1) y

/-- A list split at the last occurrence of one of its entries. -/
theorem exists_eq_append_cons_last {l : List Z2} {x : Z2} (h : x ∈ l) :
    ∃ l₁ l₂, l = l₁ ++ x :: l₂ ∧ x ∉ l₂ := by
  obtain ⟨s, t, hst, hs⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 h)
  refine ⟨t.reverse, s.reverse, ?_, by simpa using hs⟩
  have := congrArg List.reverse hst
  simpa using this

/-- The direction of the departure number `j`, counted from `0`, is that of the top arrow at count `j + 1`. -/
theorem departureDir_eq_topDir (j : ℕ) : departureDir j = topDir (j + 1 : ℕ) := by
  have e : (⟨(((j + 1 : ℕ) : ℤ) % 4).toNat, by omega⟩ : Fin 4)
      = (⟨j % 4, Nat.mod_lt _ (by norm_num)⟩ : Fin 4) + 1 := by
    apply Fin.ext
    rw [Fin.val_add]
    show (((j + 1 : ℕ) : ℤ) % 4).toNat = (j % 4 + 1) % 4
    omega
  have h : ∀ r : Fin 4, (![0, 3, 2, 1] : Fin 4 → Fin 4) r = (![1, 0, 3, 2] : Fin 4 → Fin 4) (r + 1) := by decide
  unfold topDir departureDir
  rw [e]
  exact h _

/-- After its last departure, at a site `x` the top arrow points to a site that departs later, if it departs at all. -/
theorem idxOf_reverse_topSite_lt (σ₀ : Z2 → ℤ) (l : List Z2) (hl : IsLegalSeq alignedStack (StackState.init σ₀) l)
    (hc : IsCompleteSeq alignedStack (StackState.init σ₀) l) (x y : Z2) (hx : x ∈ l) (hy : y ∈ l)
    (hxy : y = topSite (fun z => (odometer l z : ℤ)) x) : l.reverse.idxOf y < l.reverse.idxOf x := by
  obtain ⟨l₁, l₂, rfl, hx2⟩ := exists_eq_append_cons_last hx
  -- the last departure from `x` goes to `y`
  have hodo : odometer (l₁ ++ x :: l₂) x = odometer l₁ x + 1 := by
    simp [odometer, List.count_append, List.count_eq_zero.2 hx2]
  have hhead : (zd 2).head x (alignedStack x (odometer l₁ x)) = y := by
    rw [head_alignedStack, hxy, topSite, hodo]
    rw [departureDir_eq_topDir]
  have hne : y ≠ x := by
    rw [hxy, topSite, Ne, add_eq_left]
    exact step_ne_zero _
  -- if `y` did not depart later, it would end with two particles
  have hy2 : y ∈ l₂ := by
    by_contra hy2
    have hy1 : y ∈ l₁ := by
      simpa [hne, hy2] using hy
    obtain ⟨l₃, l₄, rfl, hy4⟩ := exists_eq_append_cons_last hy1
    have hfin := hc y
    rw [isLegalSeq_append] at hl
    obtain ⟨hl1, -⟩ := hl
    rw [isLegalSeq_append] at hl1
    have h2 : 2 ≤ (moveList alignedStack (StackState.init σ₀) l₃).σ y := hl1.2.1
    have h3 : 1 ≤ (moveList alignedStack (StackState.init σ₀) (l₃ ++ y :: l₄)).σ y := by
      rw [moveList_append, moveList_cons]
      refine le_trans ?_ (le_moveList_σ_of_notMem _ _ _ hy4)
      set s := moveList alignedStack (StackState.init σ₀) l₃
      show 1 ≤ s.σ y - (Pi.single y 1 : Z2 → ℤ) y + (Pi.single ((zd 2).head y (alignedStack y (s.used y))) 1 : Z2 → ℤ) y
      have h0 : (0 : ℤ) ≤ (Pi.single ((zd 2).head y (alignedStack y (s.used y))) 1 : Z2 → ℤ) y :=
        (Pi.single_nonneg.2 zero_le_one : (0 : Z2 → ℤ) ≤ Pi.single _ 1) y
      rw [Pi.single_eq_same]
      omega
    have hused : (moveList alignedStack (StackState.init σ₀) (l₃ ++ y :: l₄)).used x
        = odometer (l₃ ++ y :: l₄) x := by
      rw [moveList_used]
      exact Nat.zero_add _
    rw [moveList_append, moveList_cons] at hfin
    refine absurd (le_trans ?_ (le_trans (le_moveList_σ_of_notMem _ _ _ hy2) hfin)) (by norm_num : ¬ (2 : ℤ) ≤ 1)
    set s := moveList alignedStack (StackState.init σ₀) (l₃ ++ y :: l₄)
    show 2 ≤ s.σ y - (Pi.single x 1 : Z2 → ℤ) y + (Pi.single ((zd 2).head x (alignedStack x (s.used x))) 1 : Z2 → ℤ) y
    rw [hused, hhead, Pi.single_eq_of_ne hne, Pi.single_eq_same]
    omega
  simp only [List.reverse_append, List.reverse_cons, List.append_assoc]
  rw [List.idxOf_append_of_mem (List.mem_reverse.2 hy2), List.idxOf_append_of_notMem (by simpa using hx2)]
  have := List.idxOf_lt_length_of_mem (List.mem_reverse.2 hy2)
  omega

theorem AggregateAcyclic_holds : AggregateAcyclic := by
  intro n A v hagg x h
  obtain ⟨l, hl, hc, -, rfl⟩ := hagg
  have key : ∀ a b : Z2, Relation.TransGen (fun a b => a ∈ {x | 0 < odometer l x} ∧ b ∈ {x | 0 < odometer l x} ∧
      b = topSite (fun y => (odometer l y : ℤ)) a) a b → l.reverse.idxOf b < l.reverse.idxOf a := by
    intro a b hab
    induction hab with
    | single h =>
      exact idxOf_reverse_topSite_lt _ l hl hc _ _ (List.count_pos_iff.1 h.1) (List.count_pos_iff.1 h.2.1) h.2.2
    | tail _ h ih =>
      exact (idxOf_reverse_topSite_lt _ l hl hc _ _ (List.count_pos_iff.1 h.1) (List.count_pos_iff.1 h.2.1)
        h.2.2).trans ih
  exact lt_irrefl _ (key x x h)

end AlignedRotor
