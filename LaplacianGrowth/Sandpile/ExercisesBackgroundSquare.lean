import LaplacianGrowth.Sandpile.GrowthCubic
import LaplacianGrowth.Sandpile.RobustCriteria

/-!
# The square background `2 + n δ_0` on `ℤ^2` (`x.square-background`)

`chapter-solutions.tex` (pin `65beea4`), lines 4274-4325: a second proof of the case `d = 2` of
`p.cubic-limitshape-redig` that does not choose a toppling order, in four steps.

* Step 1 (lines 4278-4295): `g = ∑_{j=1}^K (j - |x|_∞)^+` with `K = ⌈(n - 1)/4⌉` has `σ + Δg ≤ 3`; by the least action
  principle `σ` stabilizes and its odometer is at most `g`, so the toppled set `U` is finite (`step1_isStable`,
  `step1_stabilizes`, `step1_odometer_le`, `step1_bound`).
* Step 2 (lines 4297-4301): `U` contains the origin, is connected, and a site outside `U` has at most one neighbour in
  `U` (`step2_origin`, `step2_conn`, `step2_one_nbr`).
* Step 3 (lines 4303-4313): `U` is a rectangle: a maximal rectangle `B ⊆ U` equals `U` (`step3_extend`, `step3_rect`).
* Step 4 (lines 4315-4324): `U` is invariant under the symmetries of `ℤ^2` fixing the origin, by
  `l.toppling-sequence-comparison` (b) applied to the image of a legal stabilizing sequence (`step4_symm`); a rectangle
  with these symmetries is a square (`rect_square`).

The lemmas are stated on `ℤ^d` where the argument does not use `d = 2`.
-/

namespace LaplacianGrowth

namespace SquareBackground

open Digraph

variable {d : ℕ}

/-- The initial sandpile `σ = 2 + n δ_0` on `ℤ^2` of `x.square-background` (solution line 4276). -/
def sqPile (n : ℕ) : (Fin 2 → ℤ) → ℤ := (fun _ => (2 : ℤ)) + Pi.single 0 (n : ℤ)

theorem sqPile_zero (n : ℕ) : sqPile n 0 = 2 + n := by simp [sqPile]

theorem sqPile_ne (n : ℕ) {x : Fin 2 → ℤ} (hx : x ≠ 0) : sqPile n x = 2 := by
  simp [sqPile, hx]

theorem two_le_sqPile (n : ℕ) (x : Fin 2 → ℤ) : 2 ≤ sqPile n x := by
  by_cases hx : x = 0
  · rw [hx, sqPile_zero]; omega
  · rw [sqPile_ne n hx]

theorem deg_two (x : Fin 2 → ℤ) : (((zd 2).deg x : ℕ) : ℤ) = 4 := by
  rw [zd_deg]; norm_num

/-! ### Step 1: the function `g` and the least action principle -/

/-- The function `g(x) = ∑_{j=1}^K (j - |x|_∞)^+` of Step 1 (solution lines 4281-4284). -/
def stepG (K : ℕ) (x : Fin 2 → ℤ) : ℕ := ∑ j ∈ Finset.range K, gN (j + 1) x

/-- Step 1 (solution `chapter-solutions.tex` lines 4285-4289 at `65beea4`): "the function `(j - |x|_∞)^+` has Laplacian
`-4` at the origin" (`lapZ_gN_origin` with `d = 2`, the computation in the proof of `l.lemma:robust-criteria`), "Hence
`Δg(0) = -4K`". -/
theorem lapZ_stepG_origin (K : ℕ) : lapZ (stepG K) 0 = -(4 * (K : ℤ)) := by
  have hs : lapZ (fun x => ∑ j ∈ Finset.range K, gN (j + 1) x) (0 : Fin 2 → ℤ) =
      ∑ j ∈ Finset.range K, lapZ (gN (j + 1)) 0 := lapZ_sum (fun j => gN (j + 1)) K 0
  unfold stepG
  rw [hs]
  have h : ∀ j ∈ Finset.range K, lapZ (gN (j + 1)) (0 : Fin 2 → ℤ) = -4 := by
    intro j _
    have := lapZ_gN_origin (d := 2) (N := j + 1) (by omega)
    push_cast at this
    linarith
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Step 1 (solution lines 4287-4289 at `65beea4`): `Δg ≤ 1` everywhere: each `(j - |x|_∞)^+` has Laplacian at most `1` on the
shell `|x|_∞ = j` and at most `0` off it (`lapZ_gN_shell`, `lapZ_gN_of_ne`), and the shells are disjoint. -/
theorem lapZ_stepG_le_one (K : ℕ) (w : Fin 2 → ℤ) : lapZ (stepG K) w ≤ 1 := by
  have hs : lapZ (fun x => ∑ j ∈ Finset.range K, gN (j + 1) x) w =
      ∑ j ∈ Finset.range K, lapZ (gN (j + 1)) w := lapZ_sum (fun j => gN (j + 1)) K w
  unfold stepG
  rw [hs]
  by_cases hex : ∃ j ∈ Finset.range K, nrm w = j + 1
  · obtain ⟨j, hj, hjn⟩ := hex
    have hsum : ∑ l ∈ Finset.range K, lapZ (gN (l + 1)) w ≤
        ∑ l ∈ Finset.range K, (if l = j then (1 : ℤ) else 0) := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hlj : l = j
      · subst hlj
        rw [if_pos rfl]
        exact lapZ_gN_shell (by norm_num) hjn
      · rw [if_neg hlj]
        exact lapZ_gN_of_ne (by norm_num) (fun h => hlj (by omega))
    rw [Finset.sum_ite_eq' (Finset.range K) j (fun _ => (1 : ℤ)), if_pos hj] at hsum
    exact hsum
  · push Not at hex
    have hsum : ∑ l ∈ Finset.range K, lapZ (gN (l + 1)) w ≤ 0 :=
      Finset.sum_nonpos fun l hl => lapZ_gN_of_ne (by norm_num) (hex l hl)
    omega

/-- Step 1 (solution lines 4289-4291): with `K = ⌈(n - 1)/4⌉ = ⌊(n + 2)/4⌋`, the sandpile `σ + Δg` (toppling each `x`
exactly `g(x)` times) is at most `3`, hence stable; at the origin `2 + n - 4K ≤ 3`. -/
theorem step1_isStable (n : ℕ) :
    (zd 2).IsStable ((zd 2).toppleBy (zdSandpile (sqPile n)) (fun v => stepG ((n + 2) / 4) v.1)) := by
  intro w
  rw [toppleBy_zd (by norm_num), deg_two]
  by_cases hw : w.1 = 0
  · have h1 := lapZ_stepG_origin ((n + 2) / 4)
    have hs : zdSandpile (sqPile n) w = 2 + n := by
      show sqPile n w.1 = _
      rw [hw, sqPile_zero]
    rw [hs, hw]
    have : (n : ℤ) ≤ 4 * (((n + 2) / 4 : ℕ) : ℤ) + 1 := by omega
    linarith
  · have h1 := lapZ_stepG_le_one ((n + 2) / 4) w.1
    have hs : zdSandpile (sqPile n) w = 2 := sqPile_ne n hw
    rw [hs]
    linarith

theorem step1_support_finite (K : ℕ) :
    (Function.support fun v : (zd 2).NonSink => stepG K v.1).Finite :=
  finite_support_sum_gN K (fun j => j + 1)

/-- Step 1 (solution lines 4291-4295), the least action principle (`c.corollary:least-action-principle`, library
`toppleBy_count` and `stabilizes_of_isStable_toppleList`): `σ` stabilizes. -/
theorem step1_stabilizes (n : ℕ) : (zd 2).Stabilizes (zdSandpile (sqPile n)) := by
  obtain ⟨l, hl⟩ := (zd 2).exists_list_count _ (step1_support_finite ((n + 2) / 4))
  refine (zd 2).stabilizes_of_isStable_toppleList _ l ?_
  have hfun : (fun v : (zd 2).NonSink => stepG ((n + 2) / 4) v.1) = fun v => l.count v :=
    funext fun v => (hl v).symm
  rw [← (zd 2).toppleBy_count, ← hfun]
  exact step1_isStable n

/-- Step 1 (solution lines 4291-4295), the least action principle (`c.corollary:least-action-principle`, library
`odometer_le_of_isStable_toppleBy`): every legal toppling sequence from `σ` has odometer `u ≤ g`. -/
theorem step1_odometer_le (n : ℕ) (l : List (zd 2).NonSink) (hl : (zd 2).IsLegal (zdSandpile (sqPile n)) l)
    (v : (zd 2).NonSink) : (zd 2).odometer l v ≤ stepG ((n + 2) / 4) v.1 :=
  (zd 2).odometer_le_of_isStable_toppleBy _ _ (step1_support_finite _) (step1_isStable n) l hl v

/-- Step 1 (solution lines 4294-4295): the set `U = {u > 0}` is finite: it lies in `{|x|_∞ ≤ K}`. -/
theorem step1_bound (n : ℕ) (l : List (zd 2).NonSink) (hl : (zd 2).IsLegal (zdSandpile (sqPile n)) l)
    (v : (zd 2).NonSink) (hv : 0 < (zd 2).odometer l v) : ∀ i, |v.1 i| ≤ (((n + 2) / 4 : ℕ) : ℤ) := by
  have h1 := step1_odometer_le n l hl v
  have hpos : ∑ j ∈ Finset.range ((n + 2) / 4), gN (j + 1) v.1 ≠ 0 := by unfold stepG at h1; omega
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos
  have hlt : nrm v.1 < j + 1 := by unfold gN at hne; omega
  have hjK : j + 1 ≤ (n + 2) / 4 := Finset.mem_range.1 hj
  intro i
  have := le_nrm v.1 i
  have h2 : ((v.1 i).natAbs : ℤ) ≤ (((n + 2) / 4 : ℕ) : ℤ) := by exact_mod_cast (by omega : (v.1 i).natAbs ≤ (n + 2) / 4)
  rw [Int.abs_eq_natAbs]
  exact h2

/-! ### Step 2: the origin, connectedness, and at most one neighbour in `U` -/

/-- Step 2 (solution lines 4297-4298): the origin, which starts with `n + 2 ≥ 4` grains, topples (FILL: the book
states it; here, if the origin never topples, its final height is at least `n + 2 ≥ 4`, against stability). -/
theorem step2_origin (n : ℕ) (hn : 2 ≤ n) (l : List (zd 2).NonSink)
    (hst : (zd 2).IsStable ((zd 2).toppleList (zdSandpile (sqPile n)) l)) : 0 < zdCnt l 0 := by
  by_contra h
  have h0 : zdCnt l 0 = 0 := by omega
  have hs := hst ⟨0, zd_deg_ne_zero (by norm_num) 0⟩
  rw [height_eq] at hs
  dsimp only at hs
  rw [deg_two, h0, sqPile_zero] at hs
  have hnn : 0 ≤ ∑ y ∈ zdNbrs 2 (0 : Fin 2 → ℤ), (zdCnt l y : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  push_cast at hs
  omega

/-- A site `v` with fewer than `2d` grains that topples for the first time has a neighbour that toppled earlier
(the first-toppling argument of Step 2, solution lines 4298-4300). -/
theorem first_topple_nbr (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink) (v : (zd d).NonSink)
    (hv : ((zd d).deg v.1 : ℤ) ≤ (zd d).toppleList (zdSandpile σ) l v) (hnot : v.1 ∉ l.map Subtype.val)
    (hσv : σ v.1 < 2 * d) : ∃ w ∈ l.map Subtype.val, (zd d).Adj v.1 w := by
  by_contra hcon
  push Not at hcon
  rw [height_eq] at hv
  have hcnt : ∀ y, y ∉ l.map Subtype.val → zdCnt l y = 0 := fun y hy => List.count_eq_zero.2 hy
  have h1 : ∑ y ∈ zdNbrs d v.1, ((zdCnt l y : ℕ) : ℤ) = 0 := by
    apply Finset.sum_eq_zero
    intro y hy
    have : y ∉ l.map Subtype.val := fun hyl => hcon y hyl (mem_zdNbrs.1 hy)
    simp [hcnt y this]
  rw [h1, hcnt _ hnot, zd_deg] at hv
  push_cast at hv
  omega

/-- Step 2 (solution lines 4298-4300): the toppled set is connected: for every set `B` containing the origin, if some
toppled site lies outside `B`, then some toppled site outside `B` is adjacent to a toppled site in `B`. Proof: the
first site outside `B` to topple received a grain from a neighbour that toppled earlier. -/
theorem step2_conn (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x < 2 * d) (B : Set (Fin d → ℤ))
    (h0 : (0 : Fin d → ℤ) ∈ B) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l) :
    ∀ x ∈ l.map Subtype.val, x ∉ B →
      ∃ y ∈ l.map Subtype.val, y ∉ B ∧ ∃ z ∈ l.map Subtype.val, z ∈ B ∧ (zd d).Adj y z := by
  classical
  induction l using List.reverseRecOn with
  | nil => intro x hx; simp at hx
  | append_singleton l v ih =>
    rw [Digraph.isLegal_append] at hl
    have ih' := ih hl.1
    intro x hx hxB
    have hsub : ∀ u ∈ l.map Subtype.val, u ∈ (l ++ [v]).map Subtype.val := fun u hu => by
      rw [List.map_append]; exact List.mem_append_left _ hu
    by_cases hout : ∃ x' ∈ l.map Subtype.val, x' ∉ B
    · obtain ⟨x', hx', hx'B⟩ := hout
      obtain ⟨y, hy, hyB, z, hz, hzB, hyz⟩ := ih' x' hx' hx'B
      exact ⟨y, hsub y hy, hyB, z, hsub z hz, hzB, hyz⟩
    · push Not at hout
      have hxv : x = v.1 := by
        rw [List.map_append, List.mem_append] at hx
        rcases hx with hx | hx
        · exact absurd (hout x hx) hxB
        · simpa using hx
      subst hxv
      have hv0 : v.1 ≠ 0 := fun h => hxB (h ▸ h0)
      have hvl : v.1 ∉ l.map Subtype.val := fun h => hxB (hout _ h)
      obtain ⟨w, hw, hadj⟩ := first_topple_nbr σ l v hl.2.1 hvl (hσ _ hv0)
      exact ⟨v.1, by simp, hxB, w, hsub w hw, hout w hw, hadj⟩

/-- Step 2 (solution lines 4300-4301): a site `x ∉ U` ends with `2 + ∑_{y ∼ x} u(y) ≤ 3` grains, so it has at most one
neighbour in `U`. -/
theorem step2_one_nbr (n : ℕ) (l : List (zd 2).NonSink)
    (hst : (zd 2).IsStable ((zd 2).toppleList (zdSandpile (sqPile n)) l)) (x : Fin 2 → ℤ) (hx : zdCnt l x = 0)
    (y₁ : Fin 2 → ℤ) (h₁ : y₁ ∈ zdNbrs 2 x) (y₂ : Fin 2 → ℤ) (h₂ : y₂ ∈ zdNbrs 2 x)
    (hc₁ : 0 < zdCnt l y₁) (hc₂ : 0 < zdCnt l y₂) : y₁ = y₂ := by
  by_contra hne
  have hs := hst ⟨x, zd_deg_ne_zero (by norm_num) x⟩
  rw [height_eq] at hs
  dsimp only at hs
  rw [deg_two, hx] at hs
  have hsub : ({y₁, y₂} : Finset (Fin 2 → ℤ)) ⊆ zdNbrs 2 x := by
    intro y hy
    rw [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact h₁
    · exact h₂
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun y => ((zdCnt l y : ℕ) : ℤ)) (fun _ _ _ => by positivity)
  rw [Finset.sum_pair hne] at hle
  have h2 := two_le_sqPile n x
  push_cast at hs
  omega

/-! ### Step 3: `U` is a rectangle -/

/-- Two adjacent sites of `ℤ^d` differ by `±1` in one coordinate and agree in the others. -/
theorem adj_coord {y z : Fin d → ℤ} (h : (zd d).Adj y z) :
    ∃ j, |y j - z j| = 1 ∧ ∀ i, i ≠ j → y i = z i := by
  rw [zd_adj_iff] at h
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ z j := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => |y i - z i|) (Finset.mem_univ j)
  have hpos : 1 ≤ |y j - z j| := by
    have : y j - z j ≠ 0 := sub_ne_zero.2 hj
    have := abs_pos.2 this
    omega
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, |y i - z i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨j, by omega, fun i hi => ?_⟩
  have h0 : ∑ i ∈ Finset.univ.erase j, |y i - z i| = 0 := by omega
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).1 h0 i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  exact sub_eq_zero.1 (abs_eq_zero.1 this)

/-- Step 3 (solution lines 4306-4313): let `B = [a, b] ⊆ U` be a rectangle and `y ∈ U ∖ B` adjacent to `z ∈ B`. The set
`F` of sites outside `B` adjacent to the side of `B` facing `y` (the box with the `j`-th coordinate fixed to `y_j`) lies
in `U`: otherwise, `F` being a box that meets `U` (at `y`), `F ∖ U` contains a site with a neighbour in `F ∩ U`
(`box_conn`) and another neighbour in `B ⊆ U`, against Step 2. So `B ∪ F`, a rectangle (`box_union`), lies in `U`. -/
theorem step3_extend (c : (Fin d → ℤ) → ℕ)
    (P : ∀ x, c x = 0 → ∀ y₁ ∈ zdNbrs d x, ∀ y₂ ∈ zdNbrs d x, 0 < c y₁ → 0 < c y₂ → y₁ = y₂)
    (a b : Fin d → ℤ) (hab : ∀ i, a i ≤ b i) (hB : ∀ x, (∀ i, a i ≤ x i ∧ x i ≤ b i) → 0 < c x)
    (y z : Fin d → ℤ) (hy : 0 < c y) (hyB : ¬ ∀ i, a i ≤ y i ∧ y i ≤ b i) (hzB : ∀ i, a i ≤ z i ∧ z i ≤ b i)
    (hadj : (zd d).Adj y z) :
    ∃ j c', (c' = a j - 1 ∨ c' = b j + 1) ∧
      ∀ x, (∀ i, Function.update a j (min (a j) c') i ≤ x i ∧ x i ≤ Function.update b j (max (b j) c') i) →
        0 < c x := by
  classical
  obtain ⟨j, hj1, hjo⟩ := adj_coord hadj
  have hyj : ¬ (a j ≤ y j ∧ y j ≤ b j) := by
    intro h
    apply hyB
    intro i
    by_cases hi : i = j
    · rw [hi]; exact h
    · rw [hjo i hi]; exact hzB i
  have hc' : y j = a j - 1 ∨ y j = b j + 1 := by
    have := hzB j
    rw [abs_eq (by norm_num)] at hj1
    omega
  refine ⟨j, y j, hc', fun x hx => ?_⟩
  rcases (box_union a b j (y j) (hab j) hc' x).2 hx with hxB | hxF
  · exact hB x hxB
  -- the face `F` is the box `[p, q]`
  set p := Function.update a j (y j) with hp
  set q := Function.update b j (y j) with hq
  have hyF : ∀ i, p i ≤ y i ∧ y i ≤ q i := by
    intro i
    by_cases hi : i = j
    · rw [hi]; simp [hp, hq]
    · simp only [hp, hq, Function.update_of_ne hi]; rw [hjo i hi]; exact hzB i
  by_contra hcx
  have hcx0 : c x = 0 := by omega
  set W : Finset (Fin d → ℤ) :=
    (Fintype.piFinset fun i => Finset.Icc (p i) (q i)).filter (fun w => 0 < c w) with hW
  have hWbox : ∀ w ∈ W, ∀ i, p i ≤ w i ∧ w i ≤ q i := by
    intro w hw i
    rw [hW, Finset.mem_filter, Fintype.mem_piFinset] at hw
    exact Finset.mem_Icc.1 (hw.1 i)
  have hyW : y ∈ W := by
    rw [hW, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => Finset.mem_Icc.2 (hyF i), hy⟩
  have hxW : x ∉ W := by
    rw [hW, Finset.mem_filter]
    omega
  obtain ⟨u, hu, huW, w, hw, huw⟩ := box_conn p q W hWbox x hxF hxW (∑ k, |y k - x k|).toNat y hyW
    (by rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)])
  have hcu : c u = 0 := by
    by_contra h
    apply huW
    rw [hW, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => Finset.mem_Icc.2 (hu i), by omega⟩
  -- the neighbour of `u` in `B`
  have huj : u j = y j := by have := hu j; simp [hp, hq] at this; omega
  have hinB : ∀ i, a i ≤ Function.update u j (z j) i ∧ Function.update u j (z j) i ≤ b i := by
    intro i
    by_cases hi : i = j
    · rw [hi]; simp only [Function.update_self]; exact hzB j
    · simp only [Function.update_of_ne hi]
      have := hu i
      simpa [hp, hq, Function.update_of_ne hi] using this
  have hadj' : (zd d).Adj u (Function.update u j (z j)) := adj_update u j (z j) (by rw [huj]; exact hj1)
  have hwj : w j = y j := by have := hWbox w hw j; simp [hp, hq] at this; omega
  have hne : w ≠ Function.update u j (z j) := by
    intro h
    have := congrFun h j
    rw [Function.update_self, hwj] at this
    rw [this, sub_self, abs_zero] at hj1
    exact absurd hj1 (by norm_num)
  have hcw : 0 < c w := by
    rw [hW, Finset.mem_filter] at hw
    exact hw.2
  exact hne (P u hcu w (mem_zdNbrs.2 huw) _ (mem_zdNbrs.2 hadj') hcw (hB _ hinB))

/-- Step 3 (solution lines 4304-4313): choose a rectangle `B = [a, b] ⊆ U` containing the origin that is maximal (here:
of maximal `∑_i (b_i - a_i)`, among the finitely many in `[-K, K]^d`); if `B ≠ U`, connectedness gives a site of
`U ∖ B` adjacent to `B`, and `step3_extend` a strictly larger rectangle in `U`. Hence `U = B`. -/
theorem step3_rect (c : (Fin d → ℤ) → ℕ) (K : ℕ) (hfin : ∀ x, 0 < c x → ∀ i, |x i| ≤ K) (h0 : 0 < c 0)
    (P : ∀ x, c x = 0 → ∀ y₁ ∈ zdNbrs d x, ∀ y₂ ∈ zdNbrs d x, 0 < c y₁ → 0 < c y₂ → y₁ = y₂)
    (hconn : ∀ B : Set (Fin d → ℤ), (0 : Fin d → ℤ) ∈ B → ∀ x, 0 < c x → x ∉ B →
      ∃ y, 0 < c y ∧ y ∉ B ∧ ∃ z, z ∈ B ∧ (zd d).Adj y z) :
    ∃ a b : Fin d → ℤ, ∀ x, 0 < c x ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  classical
  set I : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(K : ℤ)) K with hI
  set S := (I ×ˢ I).filter (fun ab : (Fin d → ℤ) × (Fin d → ℤ) =>
    (∀ i, ab.1 i ≤ 0 ∧ 0 ≤ ab.2 i) ∧ ∀ x, (∀ i, ab.1 i ≤ x i ∧ x i ≤ ab.2 i) → 0 < c x) with hS
  have hmemI : ∀ v : Fin d → ℤ, 0 < c v → v ∈ I := by
    intro v hv
    rw [hI, Fintype.mem_piFinset]
    intro i
    exact Finset.mem_Icc.2 (abs_le.1 (hfin v hv i))
  have hne : S.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [hS, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmemI 0 h0, hmemI 0 h0⟩, fun i => ⟨le_rfl, le_rfl⟩, fun x hx => ?_⟩
    have : x = 0 := funext fun i => le_antisymm (hx i).2 (hx i).1
    rw [this]; exact h0
  obtain ⟨⟨a, b⟩, hab, hmax⟩ := Finset.exists_max_image S (fun ab => ∑ i, (ab.2 i - ab.1 i)) hne
  rw [hS, Finset.mem_filter] at hab
  obtain ⟨-, hab0, hB⟩ := hab
  refine ⟨a, b, fun x => ⟨fun hx => ?_, hB x⟩⟩
  by_contra hxB
  obtain ⟨y, hy, hyB, z, hzB, hyz⟩ := hconn {x | ∀ i, a i ≤ x i ∧ x i ≤ b i}
    (by simp only [Set.mem_setOf_eq]; intro i; simpa using hab0 i) x hx hxB
  have hab' : ∀ i, a i ≤ b i := fun i => le_trans (hab0 i).1 (hab0 i).2
  obtain ⟨j, c', hc', hnew⟩ := step3_extend c P a b hab' hB y z hy hyB hzB hyz
  set a' := Function.update a j (min (a j) c') with ha'
  set b' := Function.update b j (max (b j) c') with hb'
  have hab'' : ∀ i, a' i ≤ b' i := by
    intro i
    by_cases hi : i = j
    · rw [hi, ha', hb', Function.update_self, Function.update_self]; have := hab' j; omega
    · rw [ha', hb', Function.update_of_ne hi, Function.update_of_ne hi]; exact hab' i
  have hmem : (a', b') ∈ S := by
    rw [hS, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hmemI a' (hnew a' fun i => ⟨le_rfl, hab'' i⟩), hmemI b' (hnew b' fun i => ⟨hab'' i, le_rfl⟩)⟩,
      fun i => ?_, hnew⟩
    show a' i ≤ 0 ∧ 0 ≤ b' i
    by_cases hi : i = j
    · rw [hi, ha', hb', Function.update_self, Function.update_self]; have := hab0 j; simp only at this; omega
    · rw [ha', hb', Function.update_of_ne hi, Function.update_of_ne hi]; simpa using hab0 i
  have hlt : ∑ i, (b i - a i) < ∑ i, (b' i - a' i) := by
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · by_cases hi : i = j
      · rw [hi, ha', hb', Function.update_self, Function.update_self]; omega
      · rw [ha', hb', Function.update_of_ne hi, Function.update_of_ne hi]
    · rw [ha', hb', Function.update_self, Function.update_self]; omega
  exact absurd (hmax _ hmem) (not_le.2 hlt)

/-! ### Step 4: symmetry, and the square -/

/-- An automorphism of `ℤ^d` acting on non-sink vertices. -/
def autNS (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (v : (zd d).NonSink) : (zd d).NonSink :=
  ⟨φ v.1, zd_deg_ne_zero hd _⟩

theorem zdCnt_map_aut (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (l : List (zd d).NonSink) (x : Fin d → ℤ) :
    zdCnt (l.map (autNS hd φ)) (φ x) = zdCnt l x := by
  unfold zdCnt
  rw [List.map_map]
  have : (Subtype.val ∘ autNS hd φ) = φ ∘ Subtype.val := rfl
  rw [this, ← List.map_map, List.count_map_of_injective _ _ φ.injective]

/-- Applying an automorphism `φ` to a toppling sequence: the heights of `l.map φ` from `σ` at `φ x` are those of `l`
from `σ ∘ φ` at `x`. -/
theorem toppleList_map_aut (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink) (v : (zd d).NonSink) :
    (zd d).toppleList (zdSandpile σ) (l.map (autNS hd φ)) (autNS hd φ v) =
      (zd d).toppleList (zdSandpile (σ ∘ φ)) l v := by
  rw [zd_toppleList_apply, zd_toppleList_apply]
  show σ (φ v.1) + _ = σ (φ v.1) + _
  congr 1
  rw [show (autNS hd φ v).1 = φ v.1 from rfl, zd_laplacianZ_comp φ hφ]
  congr 1
  funext y
  simp only [Function.comp_apply, zdCnt_map_aut]

theorem isLegal_map_aut (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ : (Fin d → ℤ) → ℤ) (hσ : σ ∘ φ = σ) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l) :
    (zd d).IsLegal (zdSandpile σ) (l.map (autNS hd φ)) := by
  induction l using List.reverseRecOn with
  | nil => trivial
  | append_singleton l v ih =>
    rw [Digraph.isLegal_append] at hl
    rw [List.map_append, Digraph.isLegal_append]
    refine ⟨ih hl.1, ?_⟩
    simp only [List.map_cons, List.map_nil, Digraph.isLegal_cons, Digraph.isLegal_nil, and_true]
    have h := hl.2.1
    unfold Digraph.IsUnstable at h ⊢
    rw [toppleList_map_aut hd φ hφ σ l v, hσ]
    exact h

theorem isStable_map_aut (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ : (Fin d → ℤ) → ℤ) (hσ : σ ∘ φ = σ) (l : List (zd d).NonSink)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) :
    (zd d).IsStable ((zd d).toppleList (zdSandpile σ) (l.map (autNS hd φ))) := by
  intro w
  have hw : w = autNS hd φ ⟨φ.symm w.1, zd_deg_ne_zero hd _⟩ := Subtype.ext (by simp [autNS])
  rw [hw, toppleList_map_aut hd φ hφ σ l, hσ]
  exact hst _

/-- Step 4 (solution lines 4315-4321): if `φ` is a symmetry of `ℤ^d` with `σ ∘ φ = σ`, applying `φ` to a legal
stabilizing sequence gives another one, so by `l.toppling-sequence-comparison` (b) (library
`odometer_eq_of_isLegal_of_isStable`) `u ∘ φ = u`. -/
theorem step4_symm (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ : (Fin d → ℤ) → ℤ) (hσ : σ ∘ φ = σ) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) (x : Fin d → ℤ) :
    zdCnt l (φ x) = zdCnt l x := by
  have heq := (zd d).odometer_eq_of_isLegal_of_isStable (zdSandpile σ) l (l.map (autNS hd φ)) hl
    (isLegal_map_aut hd φ hφ σ hσ l hl) hst (isStable_map_aut hd φ hφ σ hσ l hst) ⟨φ x, zd_deg_ne_zero hd _⟩
  have h1 : zdCnt l (φ x) = l.count ⟨φ x, zd_deg_ne_zero hd _⟩ := zdCnt_eq_count l ⟨φ x, zd_deg_ne_zero hd _⟩
  have h2 : zdCnt (l.map (autNS hd φ)) (φ x) = (l.map (autNS hd φ)).count ⟨φ x, zd_deg_ne_zero hd _⟩ :=
    zdCnt_eq_count _ ⟨φ x, zd_deg_ne_zero hd _⟩
  rw [zdCnt_map_aut] at h2
  unfold Digraph.odometer at heq
  omega

/-- Step 4 (solution lines 4321-4324): a rectangle that contains the origin and is invariant under the reflections in
the coordinate hyperplanes and the exchanges of coordinates is a cube `{|x|_∞ ≤ k}`. -/
theorem rect_square (hd : 1 ≤ d) (c : (Fin d → ℤ) → ℕ) (hflip : ∀ i x, c (zdFlip i x) = c x)
    (hswap : ∀ i j x, c (zdSwap i j x) = c x) (h0 : 0 < c 0) (a b : Fin d → ℤ)
    (hbox : ∀ x, 0 < c x ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i) : ∃ K : ℕ, ∀ x, 0 < c x ↔ ∀ i, |x i| ≤ K := by
  have hb0 := (hbox 0).1 h0
  have E1 : ∀ i t, 0 < c (Pi.single i t) ↔ a i ≤ t ∧ t ≤ b i := by
    intro i t
    rw [hbox]
    constructor
    · intro H
      simpa using H i
    · intro H j
      by_cases hj : j = i
      · subst hj
        simpa using H
      · simpa [Pi.single_apply, hj] using hb0 j
  have hsw : ∀ i j t, zdSwap i j (Pi.single i t) = (Pi.single j t : Fin d → ℤ) := by
    intro i j t
    funext k
    show (Pi.single i t : Fin d → ℤ) (Equiv.swap i j k) = _
    simp only [Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  have E2 : ∀ i t, (a i ≤ t ∧ t ≤ b i) ↔ (a ⟨0, hd⟩ ≤ t ∧ t ≤ b ⟨0, hd⟩) := by
    intro i t
    rw [← E1, ← E1, ← hsw i ⟨0, hd⟩ t, hswap]
  have E3 : ∀ i t, (a i ≤ t ∧ t ≤ b i) ↔ (a i ≤ -t ∧ -t ≤ b i) := by
    intro i t
    rw [← E1, ← E1]
    have : zdFlip i (Pi.single i t) = Pi.single i (-t) := by
      funext k
      show (if k = i then -(Pi.single i t : Fin d → ℤ) k else (Pi.single i t : Fin d → ℤ) k) = _
      by_cases hk : k = i
      · subst hk
        simp
      · simp [hk]
    rw [← this, hflip]
  set i0 : Fin d := ⟨0, hd⟩ with hi0
  have hab0 : a i0 ≤ 0 ∧ 0 ≤ b i0 := by
    have := hb0 i0
    simpa using this
  have hbb : a i0 ≤ b i0 := by omega
  have hflip' : a i0 ≤ -(b i0) := ((E3 i0 (b i0)).1 ⟨hbb, le_refl _⟩).1
  refine ⟨(b i0).toNat, fun x => ?_⟩
  rw [hbox]
  have hK : (((b i0).toNat : ℕ) : ℤ) = b i0 := Int.toNat_of_nonneg hab0.2
  refine forall_congr' fun i => ?_
  rw [E2 i, hK]
  constructor
  · intro H
    have H' := (E3 i0 (x i)).1 H
    rw [abs_le]
    constructor <;> omega
  · intro H
    rw [abs_le] at H
    constructor <;> omega

/-! ### The four steps together -/

theorem sqPile_comp (φ : (Fin 2 → ℤ) ≃ (Fin 2 → ℤ)) (h0 : φ 0 = 0) (n : ℕ) : sqPile n ∘ φ = sqPile n :=
  zd_src_comp φ h0 2 n

/-- `x.square-background` (solution lines 4274-4325): the four steps. -/
theorem square_background (n : ℕ) (hn : 2 ≤ n) :
    (zd 2).Stabilizes (zdSandpile (sqPile n)) ∧
      ∀ l : List (zd 2).NonSink, (zd 2).IsLegal (zdSandpile (sqPile n)) l →
        (zd 2).IsStable ((zd 2).toppleList (zdSandpile (sqPile n)) l) →
          ∃ k : ℕ, ∀ v : (zd 2).NonSink, 0 < (zd 2).odometer l v ↔ ∀ i : Fin 2, |v.1 i| ≤ (k : ℤ) := by
  refine ⟨step1_stabilizes n, fun l hl hst => ?_⟩
  have hd : 1 ≤ 2 := by norm_num
  have hodo : ∀ v : (zd 2).NonSink, (zd 2).odometer l v = zdCnt l v.1 := fun v => (zdCnt_eq_count l v).symm
  have hmem : ∀ x, x ∈ l.map Subtype.val ↔ 0 < zdCnt l x := fun x => (List.count_pos_iff).symm
  -- Step 1
  have hfin : ∀ x, 0 < zdCnt l x → ∀ i, |x i| ≤ (((n + 2) / 4 : ℕ) : ℤ) := by
    intro x hx
    have := step1_bound n l hl ⟨x, zd_deg_ne_zero hd x⟩ (by rw [hodo]; exact hx)
    exact this
  -- Step 2
  have h0 := step2_origin n hn l hst
  have hσ : ∀ x : Fin 2 → ℤ, x ≠ 0 → sqPile n x < 2 * ((2 : ℕ) : ℤ) := by
    intro x hx; rw [sqPile_ne n hx]; norm_num
  have hconn : ∀ B : Set (Fin 2 → ℤ), (0 : Fin 2 → ℤ) ∈ B → ∀ x, 0 < zdCnt l x → x ∉ B →
      ∃ y, 0 < zdCnt l y ∧ y ∉ B ∧ ∃ z, z ∈ B ∧ (zd 2).Adj y z := by
    intro B hB0 x hx hxB
    obtain ⟨y, hy, hyB, z, _, hzB, hyz⟩ := step2_conn (sqPile n) hσ B hB0 l hl x ((hmem x).2 hx) hxB
    exact ⟨y, (hmem y).1 hy, hyB, z, hzB, hyz⟩
  -- Step 3
  obtain ⟨a, b, hbox⟩ := step3_rect (zdCnt l) ((n + 2) / 4) hfin h0
    (fun x hx y₁ h₁ y₂ h₂ hc₁ hc₂ => step2_one_nbr n l hst x hx y₁ h₁ y₂ h₂ hc₁ hc₂) hconn
  -- Step 4
  obtain ⟨k, hk⟩ := rect_square hd (zdCnt l)
    (fun i x => step4_symm hd _ (zdFlip_aut i) _ (sqPile_comp _ (zdFlip_zero i) n) l hl hst x)
    (fun i j x => step4_symm hd _ (zdSwap_aut i j) _ (sqPile_comp _ (zdSwap_zero i j) n) l hl hst x) h0 a b hbox
  exact ⟨k, fun v => by rw [hodo]; exact hk v.1⟩

end SquareBackground

end LaplacianGrowth
