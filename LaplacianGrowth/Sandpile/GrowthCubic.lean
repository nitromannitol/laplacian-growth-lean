import LaplacianGrowth.Sandpile.GrowthRates

/-!
# `p.cubic-limitshape-redig`

Proof of `p.cubic-limitshape-redig` (`chapter-sandpile.tex`, lines 1793-1850), following the book: part (a) of
`p.compact-growth-sandpile` gives the stabilization; then one topples in an order in which the set of sites toppled so
far is a box after each batch of topplings (`box_step`): if the unstable site `v` lies in the box `B`, topple it; otherwise
`v` lies in the box `F` obtained from `B` by fixing one coordinate one step beyond its interval in `B`, every site of `F`
holds `2d - 1` grains, and `v` followed by the untoppled sites of `F` adjacent to a toppled one (`batch`, using that a box
is connected, `box_conn`) topples all of `F`. The final toppled set is a box. The sandpile is invariant under
reflections and permutations of the coordinates, and the final odometer does not depend on the toppling order
(`l.toppling-sequence-comparison`(b), `odometer_eq_of_isLegal_of_isStable`), so the box is invariant under the same
symmetries (`zdCnt_aut_of_stable`), and it is a cube (`box_sym_cube`).
-/

namespace LaplacianGrowth

section Cubic

variable {d : ℕ}

theorem l1_update (y z : Fin d → ℤ) (j : Fin d) (t : ℤ) :
    ∑ k, |Function.update y j t k - z k| + |y j - z j| = ∑ k, |y k - z k| + |t - z j| := by
  rw [← Finset.add_sum_erase Finset.univ (fun k => |Function.update y j t k - z k|) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun k => |y k - z k|) (Finset.mem_univ j)]
  have : ∑ k ∈ Finset.univ.erase j, |Function.update y j t k - z k| = ∑ k ∈ Finset.univ.erase j, |y k - z k| :=
    Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [this, Function.update_self]
  ring

theorem adj_update (y : Fin d → ℤ) (j : Fin d) (t : ℤ) (h : |y j - t| = 1) :
    (zd d).Adj y (Function.update y j t) := by
  rw [zd_adj_iff]
  rw [Finset.sum_congr rfl fun k _ => abs_sub_comm (y k) (Function.update y j t k)]
  have h1 := l1_update y y j t
  simp only [sub_self, abs_zero, Finset.sum_const_zero, add_zero, zero_add] at h1
  rw [h1, abs_sub_comm]
  exact h

/-- A box is connected: a proper nonempty subset `W` of a box has a site of the box outside `W` adjacent to `W`. -/
theorem box_conn (p q : Fin d → ℤ) (W : Finset (Fin d → ℤ)) (hW : ∀ w ∈ W, ∀ j, p j ≤ w j ∧ w j ≤ q j)
    (z : Fin d → ℤ) (hz : ∀ j, p j ≤ z j ∧ z j ≤ q j) (hzW : z ∉ W) :
    ∀ (n : ℕ) (y : Fin d → ℤ), y ∈ W → ∑ k, |y k - z k| ≤ n →
      ∃ x, (∀ j, p j ≤ x j ∧ x j ≤ q j) ∧ x ∉ W ∧ ∃ w ∈ W, (zd d).Adj x w := by
  intro n
  induction n with
  | zero =>
    intro y hy hs
    exfalso
    have hnn : 0 ≤ ∑ k, |y k - z k| := Finset.sum_nonneg fun k _ => abs_nonneg _
    have heq : ∑ k, |y k - z k| = 0 := by
      simp only [Nat.cast_zero] at hs
      omega
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (y k - z k))).1 heq
    have : y = z := funext fun k => sub_eq_zero.1 (abs_eq_zero.1 (h0 k (Finset.mem_univ k)))
    exact hzW (this ▸ hy)
  | succ n ih =>
    intro y hy hs
    by_cases hyz : y = z
    · exact absurd (hyz ▸ hy) hzW
    · obtain ⟨j, hj⟩ : ∃ j, y j ≠ z j := by
        by_contra h
        push Not at h
        exact hyz (funext h)
      obtain ⟨t, ht1, ht2, ht3⟩ : ∃ t : ℤ, |y j - t| = 1 ∧ |t - z j| + 1 = |y j - z j| ∧
          ((p j ≤ y j ∧ y j ≤ q j) → (p j ≤ z j ∧ z j ≤ q j) → p j ≤ t ∧ t ≤ q j) := by
        by_cases h : y j < z j
        · refine ⟨y j + 1, ?_, ?_, ?_⟩
          · rw [show y j - (y j + 1) = -1 by ring]; simp
          · rw [abs_of_nonpos (by omega : y j + 1 - z j ≤ 0), abs_of_neg (by omega : y j - z j < 0)]; ring
          · intro h1 h2; omega
        · refine ⟨y j - 1, ?_, ?_, ?_⟩
          · rw [show y j - (y j - 1) = 1 by ring]; simp
          · rw [abs_of_nonneg (by omega : 0 ≤ y j - 1 - z j), abs_of_pos (by omega : 0 < y j - z j)]; ring
          · intro h1 h2; omega
      have hbox : ∀ k, p k ≤ Function.update y j t k ∧ Function.update y j t k ≤ q k := by
        intro k
        by_cases hk : k = j
        · subst hk
          rw [Function.update_self]
          exact ht3 (hW y hy k) (hz k)
        · rw [Function.update_of_ne hk]
          exact hW y hy k
      have hlt : ∑ k, |Function.update y j t k - z k| ≤ n := by
        have h1 := l1_update y z j t
        push_cast at hs
        omega
      by_cases hmem : Function.update y j t ∈ W
      · exact ih _ hmem hlt
      · exact ⟨_, hbox, hmem, y, hy, (zd_isSymmetric d _ _).1 (adj_update y j t ht1)⟩

/-- The height of a site in terms of the toppling count. -/
theorem height_eq (σ : (Fin d → ℤ) → ℤ) (l : List (zd d).NonSink) (x : (zd d).NonSink) :
    (zd d).toppleList (zdSandpile σ) l x =
      σ x.1 + ∑ y ∈ zdNbrs d x.1, (zdCnt l y : ℤ) - 2 * d * (zdCnt l x.1 : ℤ) := by
  rw [zd_toppleList_apply, zd_laplacianZ_nbrs]
  show σ x.1 + (∑ y ∈ zdNbrs d x.1, (zdCnt l y : ℤ) - 2 * d * (zdCnt l x.1 : ℤ)) = _
  ring

/-- Batch step of the book's procedure: topple `v` and then the sites of `F` adjacent to a toppled site. -/
theorem batch (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 2 * (d : ℤ) - 2) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) (p q : Fin d → ℤ) (F : Finset (Fin d → ℤ))
    (hF : ∀ x, x ∈ F ↔ ∀ j, p j ≤ x j ∧ x j ≤ q j)
    (hF0 : ∀ x ∈ F, zdCnt l x = 0 ∧ x ≠ 0 ∧ ∃ z ∈ zdNbrs d x, 0 < zdCnt l z)
    (v : (zd d).NonSink) (hvF : v.1 ∈ F)
    (hvu : (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) l) v) :
    ∃ m : List (zd d).NonSink, m ≠ [] ∧ (zd d).IsLegal (zdSandpile σ) (l ++ m) ∧
      ∀ x, 0 < zdCnt m x ↔ x ∈ F := by
  classical
  have key : ∀ k : ℕ, ∀ m : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) (l ++ m) → 0 < zdCnt m v.1 →
      (∀ x, 0 < zdCnt m x → x ∈ F) → F.card ≤ (F.filter fun x => 0 < zdCnt m x).card + k →
      ∃ m' : List (zd d).NonSink, (zd d).IsLegal (zdSandpile σ) (l ++ m') ∧ 0 < zdCnt m' v.1 ∧
        ∀ x, 0 < zdCnt m' x ↔ x ∈ F := by
    intro k
    induction k with
    | zero =>
      intro m hm hv hsub hcard
      refine ⟨m, hm, hv, fun x => ⟨hsub x, fun hx => ?_⟩⟩
      have : F.filter (fun x => 0 < zdCnt m x) = F :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simpa using hcard)
      have hx' : x ∈ F.filter (fun x => 0 < zdCnt m x) := by rw [this]; exact hx
      exact (Finset.mem_filter.1 hx').2
    | succ k ih =>
      intro m hm hv hsub hcard
      by_cases hall : ∀ x ∈ F, 0 < zdCnt m x
      · exact ⟨m, hm, hv, fun x => ⟨hsub x, hall x⟩⟩
      · push Not at hall
        obtain ⟨z0, hz0F, hz0⟩ := hall
        have hz0' : zdCnt m z0 = 0 := by omega
        obtain ⟨x, hxbox, hxW, y, hyW, hadj⟩ := box_conn p q (F.filter fun x => 0 < zdCnt m x)
          (fun w hw => (hF w).1 (Finset.mem_filter.1 hw).1) z0 ((hF z0).1 hz0F)
          (fun h => by have := (Finset.mem_filter.1 h).2; omega)
          (∑ k, |v.1 k - z0 k|).toNat v.1 (Finset.mem_filter.2 ⟨hvF, hv⟩) (Int.self_le_toNat _)
        have hxF : x ∈ F := (hF x).2 hxbox
        have hxc : zdCnt m x = 0 := by
          by_contra h
          exact hxW (Finset.mem_filter.2 ⟨hxF, by omega⟩)
        have hyc : 0 < zdCnt m y := (Finset.mem_filter.1 hyW).2
        obtain ⟨hcl, hx0, z, hzn, hzc⟩ := hF0 x hxF
        obtain ⟨xN, hxN⟩ : ∃ xN : (zd d).NonSink, xN.1 = x := ⟨⟨x, v.2⟩, rfl⟩
        have hlegal : (zd d).IsLegal (zdSandpile σ) (l ++ (m ++ [xN])) := by
          rw [← List.append_assoc, Digraph.isLegal_append]
          refine ⟨hm, (Digraph.isLegal_cons _ _ _ _).2 ⟨?_, trivial⟩⟩
          show ((zd d).deg xN.1 : ℤ) ≤ (zd d).toppleList (zdSandpile σ) (l ++ m) xN
          rw [height_eq, hxN]
          have h1 : (1 : ℤ) ≤ ∑ w ∈ zdNbrs d x, (zdCnt l w : ℤ) :=
            le_trans (by exact_mod_cast hzc) (Finset.single_le_sum (f := fun w => (zdCnt l w : ℤ))
              (fun w _ => by positivity) hzn)
          have h2 : (1 : ℤ) ≤ ∑ w ∈ zdNbrs d x, (zdCnt m w : ℤ) :=
            le_trans (by exact_mod_cast hyc) (Finset.single_le_sum (f := fun w => (zdCnt m w : ℤ))
              (fun w _ => by positivity) (mem_zdNbrs.2 hadj))
          have h3 : ∑ w ∈ zdNbrs d x, (zdCnt (l ++ m) w : ℤ) =
              ∑ w ∈ zdNbrs d x, (zdCnt l w : ℤ) + ∑ w ∈ zdNbrs d x, (zdCnt m w : ℤ) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun w _ => by rw [zdCnt_append]; push_cast; ring
          have h4 : zdCnt (l ++ m) x = 0 := by rw [zdCnt_append]; omega
          have h5 := hσ x hx0
          rw [h3, h4, zd_deg]
          push_cast
          omega
        have hlt : (F.filter fun w => 0 < zdCnt m w).card <
            (F.filter fun w => 0 < zdCnt (m ++ [xN]) w).card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨x, ?_, hxW⟩
            refine Finset.mem_filter.2 ⟨hxF, ?_⟩
            rw [zdCnt_append, zdCnt_single, hxN]
            simp
          · intro w hw
            refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hw).1, ?_⟩
            rw [zdCnt_append]
            have := (Finset.mem_filter.1 hw).2
            omega
        refine ih (m ++ [xN]) hlegal ?_ ?_ ?_
        · rw [zdCnt_append]; omega
        · intro w hw
          rw [zdCnt_append, zdCnt_single] at hw
          by_cases hwx : w = xN.1
          · rw [hwx, hxN]; exact hxF
          · simp only [hwx, if_false] at hw
            exact hsub w (by omega)
        · omega
  obtain ⟨m, hm, hv, hmF⟩ := key F.card [v]
    (by
      rw [Digraph.isLegal_append]
      exact ⟨hl, (Digraph.isLegal_cons _ _ _ _).2 ⟨hvu, trivial⟩⟩)
    (by rw [zdCnt_single]; simp)
    (by
      intro x hx
      rw [zdCnt_single] at hx
      by_cases hxv : x = v.1
      · rw [hxv]; exact hvF
      · simp [hxv] at hx)
    (Nat.le_add_left _ _)
  refine ⟨m, ?_, hm, hmF⟩
  rintro rfl
  simp [zdCnt] at hv

/-- A site of `ℤ^d` determines the new box: `B ∪ F` is again a box. -/
theorem box_union (a b : Fin d → ℤ) (i : Fin d) (c : ℤ) (hab : a i ≤ b i) (hc : c = a i - 1 ∨ c = b i + 1)
    (x : Fin d → ℤ) :
    ((∀ j, a j ≤ x j ∧ x j ≤ b j) ∨ (∀ j, Function.update a i c j ≤ x j ∧ x j ≤ Function.update b i c j)) ↔
      ∀ j, Function.update a i (min (a i) c) j ≤ x j ∧ x j ≤ Function.update b i (max (b i) c) j := by
  constructor
  · rintro (h | h) j
    · rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        have := h j
        omega
      · simp only [Function.update_of_ne hj]
        exact h j
    · rcases eq_or_ne j i with rfl | hj
      · have := h j
        simp only [Function.update_self] at this ⊢
        omega
      · have := h j
        simp only [Function.update_of_ne hj] at this ⊢
        exact this
  · intro h
    have hi := h i
    simp only [Function.update_self] at hi
    by_cases hx : a i ≤ x i ∧ x i ≤ b i
    · left
      intro j
      rcases eq_or_ne j i with rfl | hj
      · exact hx
      · have := h j
        simp only [Function.update_of_ne hj] at this
        exact this
    · right
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Function.update_self]
        omega
      · have := h j
        simp only [Function.update_of_ne hj] at this ⊢
        exact this

/-- The toppled set of `l` is a box containing the origin. -/
def Boxy (l : List (zd d).NonSink) : Prop :=
  ∃ a b : Fin d → ℤ, 0 < zdCnt l 0 ∧ ∀ x, 0 < zdCnt l x ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i

/-- Proof of `p.cubic-limitshape-redig`, `chapter-sandpile.tex` lines 1818-1820 ("Otherwise the unstable site $v$ lies
outside $B$. It was stable initially, so it has received a grain from a neighbor in $B$"): an unstable untoppled site
`v ≠ 0` has a toppled neighbour. -/
theorem box_step_exists_toppled_nbr (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 2 * (d : ℤ) - 2)
    (l : List (zd d).NonSink) (v : (zd d).NonSink) (hv : (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) l) v)
    (hcv : zdCnt l v.1 = 0) (hv0 : v.1 ≠ 0) : ∃ y ∈ zdNbrs d v.1, 0 < zdCnt l y := by
  have hsum : 2 ≤ ∑ y ∈ zdNbrs d v.1, (zdCnt l y : ℤ) := by
    have h1 : ((zd d).deg v.1 : ℤ) ≤ (zd d).toppleList (zdSandpile σ) l v := hv
    rw [height_eq, hcv, zd_deg] at h1
    have := hσ _ hv0
    push_cast at h1
    omega
  obtain ⟨y, hyn, hyc⟩ : ∃ y ∈ zdNbrs d v.1, 0 < zdCnt l y := by
    by_contra hcon
    push Not at hcon
    have : ∑ y ∈ zdNbrs d v.1, (zdCnt l y : ℤ) = 0 :=
      Finset.sum_eq_zero fun y hy => by
        have : zdCnt l y = 0 := by have := hcon y hy; omega
        simp [this]
    omega
  exact ⟨y, hyn, hyc⟩

/-- FILL (proof of `p.cubic-limitshape-redig`, `chapter-sandpile.tex` lines 1821-1823, "it lies in a box $F$ obtained
from $B$ by fixing one coordinate one step beyond its interval in $B$"): neighbours `v`, `y` of `ℤ^d` that differ in the
coordinate `i` differ by one there and agree in every other coordinate. -/
theorem abs_sub_eq_one_of_mem_zdNbrs {v y : Fin d → ℤ} (hyn : y ∈ zdNbrs d v) (i : Fin d) (hvi_ne : v i ≠ y i) :
    |v i - y i| = 1 ∧ ∀ j, j ≠ i → v j = y j := by
  have hadj1 : ∑ k, |v k - y k| = 1 := (zd_adj_iff d _ _).1 (mem_zdNbrs.1 hyn)
  have habs_i : |v i - y i| = 1 := by
    have h1 : 1 ≤ |v i - y i| := Int.one_le_abs (sub_ne_zero.2 hvi_ne)
    have h2 : |v i - y i| ≤ ∑ k, |v k - y k| :=
      Finset.single_le_sum (f := fun k => |v k - y k|) (fun k _ => abs_nonneg _) (Finset.mem_univ i)
    omega
  have hrest : ∀ j, j ≠ i → v j = y j := by
    intro j hj
    have h1 : |v i - y i| + ∑ k ∈ Finset.univ.erase i, |v k - y k| = ∑ k, |v k - y k| :=
      Finset.add_sum_erase _ (fun k => |v k - y k|) (Finset.mem_univ i)
    have hz : ∑ k ∈ Finset.univ.erase i, |v k - y k| = 0 := by omega
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => abs_nonneg (v k - y k))).1 hz j
      (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
    exact sub_eq_zero.1 (abs_eq_zero.1 this)
  exact ⟨habs_i, hrest⟩

/-- Proof of `p.cubic-limitshape-redig`, `chapter-sandpile.tex` lines 1823-1825 ("Every site of $F$ differs from the
origin, has not toppled, and has received a grain from its neighbor in $B$"): `F` is the box `B` with the interval of the
coordinate `i` replaced by the value `c` one step beyond it, next to the toppled site `y`. -/
theorem box_step_face_facts (l : List (zd d).NonSink) (a b : Fin d → ℤ) (h0 : 0 < zdCnt l 0)
    (hbox : ∀ x, 0 < zdCnt l x ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i) (y : Fin d → ℤ) (hyB : ∀ i, a i ≤ y i ∧ y i ≤ b i)
    (i : Fin d) (c : ℤ) (hci : ¬ (a i ≤ c ∧ c ≤ b i)) (habs : |c - y i| = 1) (x : Fin d → ℤ)
    (hx' : ∀ j, Function.update a i c j ≤ x j ∧ x j ≤ Function.update b i c j) :
    zdCnt l x = 0 ∧ x ≠ 0 ∧ ∃ z ∈ zdNbrs d x, 0 < zdCnt l z := by
  have hb0 := (hbox 0).1 h0
  have xi : x i = c := by
    have := hx' i
    simp only [Function.update_self] at this
    omega
  have xj : ∀ j, j ≠ i → a j ≤ x j ∧ x j ≤ b j := by
    intro j hj
    have := hx' j
    simp only [Function.update_of_ne hj] at this
    exact this
  have hxnot : ¬ ∀ j, a j ≤ x j ∧ x j ≤ b j := by
    intro h
    have := h i
    rw [xi] at this
    exact hci this
  refine ⟨?_, ?_, Function.update x i (y i), ?_, ?_⟩
  · by_contra hne
    exact hxnot ((hbox x).1 (by omega))
  · intro h
    rw [h] at hxnot
    exact hxnot hb0
  · refine mem_zdNbrs.2 (adj_update x i (y i) ?_)
    rw [xi]
    exact habs
  · apply (hbox _).2
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]
      exact hyB j
    · rw [Function.update_of_ne hj]
      exact xj j hj

/-- One step of the book's procedure (`chapter-sandpile.tex` lines 1816-1829): from a legal sequence with box toppled
set and an unstable site, extend by a batch of topplings keeping the toppled set a box. The unstable site `v` in `B` is
toppled (lines 1817-1818); otherwise `v` has a toppled neighbour (`box_step_exists_toppled_nbr`, lines 1818-1820), lies
in the face `F` (`abs_sub_eq_one_of_mem_zdNbrs`, lines 1821-1823), every site of `F` is ready (`box_step_face_facts`,
lines 1823-1825), and `batch` topples `F` (lines 1825-1829). -/
theorem box_step (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 2 * (d : ℤ) - 2) (l : List (zd d).NonSink)
    (hl : (zd d).IsLegal (zdSandpile σ) l) (hB : Boxy l)
    (hns : ¬ (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) :
    ∃ m : List (zd d).NonSink, m ≠ [] ∧ (zd d).IsLegal (zdSandpile σ) (l ++ m) ∧ Boxy (l ++ m) := by
  classical
  obtain ⟨a, b, h0, hbox⟩ := hB
  obtain ⟨v, hv⟩ : ∃ v, (zd d).IsUnstable ((zd d).toppleList (zdSandpile σ) l) v := by
    by_contra h
    push Not at h
    exact hns fun v => lt_of_not_ge (h v)
  by_cases hvB : 0 < zdCnt l v.1
  · refine ⟨[v], by simp, ?_, a, b, ?_, ?_⟩
    · rw [Digraph.isLegal_append]
      exact ⟨hl, (Digraph.isLegal_cons _ _ _ _).2 ⟨hv, trivial⟩⟩
    · rw [zdCnt_append]; omega
    · intro x
      rw [← hbox x, zdCnt_append, zdCnt_single]
      by_cases hx : x = v.1
      · simp [hx, hvB]
      · simp [hx]
  · have hcv : zdCnt l v.1 = 0 := by omega
    have hv0 : v.1 ≠ 0 := by
      intro h
      rw [h] at hcv
      omega
    -- it was stable initially, so it received a grain from a toppled neighbour `y`
    obtain ⟨y, hyn, hyc⟩ := box_step_exists_toppled_nbr σ hσ l v hv hcv hv0
    have hyB := (hbox y).1 hyc
    have hb0 := (hbox 0).1 h0
    obtain ⟨i, hi⟩ : ∃ i, ¬ (a i ≤ v.1 i ∧ v.1 i ≤ b i) := by
      by_contra h
      push Not at h
      have := (hbox v.1).2 h
      omega
    have hvi_ne : v.1 i ≠ y i := fun h => hi (by rw [h]; exact hyB i)
    obtain ⟨habs_i, hrest⟩ := abs_sub_eq_one_of_mem_zdNbrs hyn i hvi_ne
    obtain ⟨c, hcdef⟩ : ∃ c, c = v.1 i := ⟨_, rfl⟩
    have hc : c = a i - 1 ∨ c = b i + 1 := by
      have h1 := (abs_eq (zero_le_one' ℤ)).1 habs_i
      have h2 := hyB i
      rw [← hcdef] at h1 hi
      omega
    have hab : a i ≤ b i := by have := hb0 i; simp only [Pi.zero_apply] at this; omega
    let p : Fin d → ℤ := Function.update a i c
    let q : Fin d → ℤ := Function.update b i c
    let F : Finset (Fin d → ℤ) := Fintype.piFinset fun j => Finset.Icc (p j) (q j)
    have hF : ∀ x, x ∈ F ↔ ∀ j, p j ≤ x j ∧ x j ≤ q j := by
      intro x
      simp [F, Fintype.mem_piFinset, Finset.mem_Icc]
    have hvF : v.1 ∈ F := by
      rw [hF]
      intro j
      rcases eq_or_ne j i with rfl | hj
      · simp only [p, q, Function.update_self]
        omega
      · simp only [p, q, Function.update_of_ne hj]
        rw [hrest j hj]
        exact hyB j
    -- every site of `F` is untoppled, differs from the origin, and has a toppled neighbour
    have hF0 : ∀ x ∈ F, zdCnt l x = 0 ∧ x ≠ 0 ∧ ∃ z ∈ zdNbrs d x, 0 < zdCnt l z :=
      fun x hx => box_step_face_facts l a b h0 hbox y hyB i c (by rw [hcdef]; exact hi)
        (by rw [hcdef]; exact habs_i) x ((hF x).1 hx)
    obtain ⟨m, hmne, hlm, hmF⟩ := batch σ hσ l hl p q F hF hF0 v hvF hv
    refine ⟨m, hmne, hlm, Function.update a i (min (a i) c), Function.update b i (max (b i) c), ?_, ?_⟩
    · rw [zdCnt_append]; omega
    · intro x
      rw [← box_union a b i c hab hc x, zdCnt_append]
      have e1 := hbox x
      have e2 := hmF x
      have e3 := hF x
      constructor
      · intro h
        by_cases h1 : 0 < zdCnt l x
        · exact Or.inl (e1.1 h1)
        · exact Or.inr (e3.1 (e2.1 (by omega)))
      · rintro (h | h)
        · have := e1.2 h
          omega
        · have := e2.2 (e3.2 h)
          omega

theorem length_le_of_stable (σ : (zd d).Sandpile) (l0 l : List (zd d).NonSink)
    (hst0 : (zd d).IsStable ((zd d).toppleList σ l0)) (hl : (zd d).IsLegal σ l) : l.length ≤ l0.length :=
  (List.subperm_ext_iff.2 fun x _ => (zd d).count_le_of_isStable_of_isLegal σ l0 l hst0 hl x).length_le

/-- The book's procedure reaches a stable sandpile through sequences whose toppled sets are boxes. -/
theorem exists_box_stable (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℤ) (hσ : ∀ x, x ≠ 0 → σ x = 2 * (d : ℤ) - 2)
    (hσ0 : 2 * (d : ℤ) ≤ σ 0) (l0 : List (zd d).NonSink) (hst0 : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l0)) :
    ∃ l', (zd d).IsLegal (zdSandpile σ) l' ∧ (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l') ∧ Boxy l' := by
  have hdeg : (zd d).deg 0 ≠ 0 := by rw [zd_deg]; omega
  let o : (zd d).NonSink := ⟨0, hdeg⟩
  have hstart : (zd d).IsLegal (zdSandpile σ) [o] := by
    refine (Digraph.isLegal_cons _ _ _ _).2 ⟨?_, trivial⟩
    show ((zd d).deg 0 : ℤ) ≤ σ 0
    rw [zd_deg]
    push_cast
    exact hσ0
  have hstartB : Boxy [o] := by
    refine ⟨0, 0, by rw [zdCnt_single]; simp [o], fun x => ?_⟩
    rw [zdCnt_single]
    constructor
    · intro hx
      have : x = 0 := by
        by_contra h
        simp [o, h] at hx
      intro i
      simp [this]
    · intro h
      have : x = 0 := funext fun i => le_antisymm (h i).2 (h i).1
      simp [o, this]
  have main : ∀ k : ℕ, ∀ l, (zd d).IsLegal (zdSandpile σ) l → Boxy l → l0.length ≤ l.length + k →
      ∃ l', (zd d).IsLegal (zdSandpile σ) l' ∧ (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l') ∧ Boxy l' := by
    intro k
    induction k with
    | zero =>
      intro l hl hB hlen
      by_cases hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)
      · exact ⟨l, hl, hst, hB⟩
      · exfalso
        obtain ⟨m, hmne, hlm, _⟩ := box_step σ hσ l hl hB hst
        have h1 := length_le_of_stable _ l0 _ hst0 hlm
        rw [List.length_append] at h1
        have : 0 < m.length := List.length_pos_iff.2 hmne
        omega
    | succ k ih =>
      intro l hl hB hlen
      by_cases hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)
      · exact ⟨l, hl, hst, hB⟩
      · obtain ⟨m, hmne, hlm, hBm⟩ := box_step σ hσ l hl hB hst
        have : 0 < m.length := List.length_pos_iff.2 hmne
        exact ih (l ++ m) hlm hBm (by rw [List.length_append]; omega)
  exact main l0.length [o] hstart hstartB (by omega)

/-- A site of `ℤ^d` moved by a lattice automorphism `φ`, as a non-sink vertex (every out-degree is `2d`). -/
def zdAutSite (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (w : (zd d).NonSink) : (zd d).NonSink := ⟨φ w.1, w.2⟩

theorem zdAutSite_inj (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) {v w : (zd d).NonSink} :
    zdAutSite φ v = zdAutSite φ w ↔ v = w := by
  constructor
  · intro h
    exact Subtype.ext (φ.injective (congrArg Subtype.val h))
  · rintro rfl
    rfl

/-- Toppling commutes with a lattice automorphism `φ`: if `τ' ∘ φ = τ`, toppling `φ v` in `τ'` gives the image of toppling
`v` in `τ`. Part of the FILL in `zdCnt_aut_of_stable`. -/
theorem topple_zdAutSite (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ) (τ τ' : (zd d).Sandpile)
    (hτ : ∀ w, τ' (zdAutSite φ w) = τ w) (v w : (zd d).NonSink) :
    (zd d).topple τ' (zdAutSite φ v) (zdAutSite φ w) = (zd d).topple τ v w := by
  have hadj : (zd d).adj (φ v.1) (φ w.1) = (zd d).adj v.1 w.1 := by
    rw [Digraph.adj_eq_ite_of_simple _ (zd_isSimple d), Digraph.adj_eq_ite_of_simple _ (zd_isSimple d)]
    by_cases h : (zd d).Adj v.1 w.1
    · rw [if_pos h, if_pos ((hφ _ _).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((hφ _ _).2 h'))]
  show τ' (zdAutSite φ w) + ((zd d).adj (φ v.1) (φ w.1) : ℤ) -
      (if zdAutSite φ w = zdAutSite φ v then ((zd d).deg (φ v.1) : ℤ) else 0) =
    τ w + ((zd d).adj v.1 w.1 : ℤ) - (if w = v then ((zd d).deg v.1 : ℤ) else 0)
  rw [hτ, hadj]
  simp only [zdAutSite_inj, zd_deg]

/-- The image under a lattice automorphism `φ` of a legal toppling sequence from `τ` is a legal toppling sequence from
`τ'` when `τ' ∘ φ = τ`, and the heights it reaches are the images of the heights reached by the first one. Part of the FILL
in `zdCnt_aut_of_stable`. -/
theorem isLegal_map_zdAutSite (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ) :
    ∀ (l : List (zd d).NonSink) (τ τ' : (zd d).Sandpile), (∀ w, τ' (zdAutSite φ w) = τ w) → (zd d).IsLegal τ l →
      (zd d).IsLegal τ' (l.map (zdAutSite φ)) ∧
        ∀ w, (zd d).toppleList τ' (l.map (zdAutSite φ)) (zdAutSite φ w) = (zd d).toppleList τ l w := by
  intro l
  induction l with
  | nil =>
    intro τ τ' hτ _
    exact ⟨trivial, hτ⟩
  | cons v l ih =>
    intro τ τ' hτ hl
    rw [Digraph.isLegal_cons] at hl
    obtain ⟨h1, h2⟩ := ih ((zd d).topple τ v) ((zd d).topple τ' (zdAutSite φ v))
      (topple_zdAutSite φ hφ τ τ' hτ v) hl.2
    refine ⟨?_, fun w => ?_⟩
    · rw [List.map_cons, Digraph.isLegal_cons]
      refine ⟨?_, h1⟩
      have hv := hl.1
      show ((zd d).deg (φ v.1) : ℤ) ≤ τ' (zdAutSite φ v)
      rw [hτ, zd_deg]
      exact hv
    · rw [List.map_cons, Digraph.toppleList_cons, Digraph.toppleList_cons]
      exact h2 w

/-- The number of topplings at `φ x` in the image sequence is the number of topplings at `x`. -/
theorem zdCnt_map_zdAutSite (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (l : List (zd d).NonSink) (x : Fin d → ℤ) :
    zdCnt (l.map (zdAutSite φ)) (φ x) = zdCnt l x := by
  unfold zdCnt
  rw [List.map_map]
  have h : (Subtype.val ∘ zdAutSite φ : (zd d).NonSink → Fin d → ℤ) = φ ∘ Subtype.val := rfl
  rw [h, ← List.map_map, List.count_map_of_injective _ φ φ.injective x]

/-- `chapter-sandpile.tex` (65beea4) lines 1841-1848: if the sandpile `σ` is invariant under a lattice automorphism `φ`
(a reflection or a permutation of the coordinates), the final odometer of a legal stabilizing sequence `l` is invariant
under `φ`, since the final odometer does not depend on the toppling order, by `l.toppling-sequence-comparison`(b)
(`odometer_eq_of_isLegal_of_isStable`).

FILL (the book does not spell out which second toppling sequence is compared): the image `l.map (zdAutSite φ)` of `l` is
a legal stabilizing sequence from `σ ∘ φ = σ` (`isLegal_map_zdAutSite`), and it topples `φ x` as often as `l` topples `x`
(`zdCnt_map_zdAutSite`). -/
theorem zdCnt_aut_of_stable (hd : 1 ≤ d) (φ : (Fin d → ℤ) ≃ (Fin d → ℤ)) (hφ : (zd d).IsAutomorphism φ)
    (σ : (Fin d → ℤ) → ℤ) (hσ : σ ∘ φ = σ) (l : List (zd d).NonSink) (hl : (zd d).IsLegal (zdSandpile σ) l)
    (hst : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) l)) (x : Fin d → ℤ) : zdCnt l (φ x) = zdCnt l x := by
  have hτ : ∀ w, zdSandpile σ (zdAutSite φ w) = zdSandpile σ w := fun w => congrFun hσ w.1
  obtain ⟨hl', hres⟩ := isLegal_map_zdAutSite φ hφ l _ _ hτ hl
  have hst' : (zd d).IsStable ((zd d).toppleList (zdSandpile σ) (l.map (zdAutSite φ))) := by
    intro w'
    obtain ⟨w, rfl⟩ : ∃ w, zdAutSite φ w = w' := ⟨zdAutSite φ.symm w', Subtype.ext (φ.apply_symm_apply w'.1)⟩
    rw [hres w]
    exact hst w
  have hxns : (zd d).deg (φ x) ≠ 0 := by
    rw [zd_deg]
    omega
  have h := (zd d).odometer_eq_of_isLegal_of_isStable (zdSandpile σ) l (l.map (zdAutSite φ)) hl hl' hst hst'
    ⟨φ x, hxns⟩
  rw [← zdCnt_map_zdAutSite φ l x, zdCnt_eq_count l ⟨φ x, hxns⟩, zdCnt_eq_count _ ⟨φ x, hxns⟩]
  exact h.symm

/-- `chapter-sandpile.tex` (65beea4) lines 1848-1849: a box invariant under reflections (sign changes) and permutations
of the coordinates is a cube `{|x|_∞ ≤ K}`. FILL (the book states it): the interval of each coordinate is that of the
first one (a permutation) and is symmetric about `0` (a reflection). -/
theorem box_sym_cube (hd : 1 ≤ d) (c : (Fin d → ℤ) → ℕ) (hflip : ∀ (i : Fin d) (x : Fin d → ℤ), c (zdFlip i x) = c x)
    (hswap : ∀ (i j : Fin d) (x : Fin d → ℤ), c (zdSwap i j x) = c x) (a b : Fin d → ℤ) (h0 : 0 < c 0)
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
  have E2 : ∀ i t, (a i ≤ t ∧ t ≤ b i) ↔ (a ⟨0, hd⟩ ≤ t ∧ t ≤ b ⟨0, hd⟩) := by
    intro i t
    have hsw : zdSwap i ⟨0, hd⟩ (Pi.single ⟨0, hd⟩ t) = Pi.single i t := by
      funext k
      show (Pi.single ⟨0, hd⟩ t : Fin d → ℤ) (Equiv.swap i ⟨0, hd⟩ k) = (Pi.single i t : Fin d → ℤ) k
      by_cases hk : k = i
      · subst hk
        simp
      · by_cases hk0 : k = ⟨0, hd⟩
        · subst hk0
          simp [Equiv.swap_apply_right, hk]
        · simp [Equiv.swap_apply_of_ne_of_ne hk hk0, hk, hk0]
    rw [← E1, ← E1, ← hsw, hswap]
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
  have hflip : a i0 ≤ -(b i0) := ((E3 i0 (b i0)).1 ⟨hbb, le_refl _⟩).1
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

/-- `p.cubic-limitshape-redig` (`chapter-sandpile.tex` (65beea4), lines 1793-1850): part (a) of
`p.compact-growth-sandpile` with `b = 2d - 2` gives the stabilization (lines 1806-1808); the procedure of
`exists_box_stable` gives a legal stabilizing sequence whose toppled set is a box (lines 1813-1841); every legal
stabilizing sequence topples each site as often (`l.toppling-sequence-comparison`(b), lines 1842-1847, `hcnt`); the box is
invariant under reflections and permutations of the coordinates (`zdCnt_aut_of_stable`, lines 1841-1848), so it is a cube
(`box_sym_cube`, lines 1848-1849). -/
theorem zd_cubic (d n : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ n) :
    (zd d).Stabilizes (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) ∧
      ∀ l : List (zd d).NonSink,
        (zd d).IsLegal (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) l →
        (zd d).IsStable ((zd d).toppleList (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) l) →
          ∃ K : ℕ, ∀ v : (zd d).NonSink, 0 < (zd d).odometer l v ↔ ∀ i : Fin d, |v.1 i| ≤ (K : ℤ) := by
  have hb0 : (0 : ℤ) ≤ 2 * (d : ℤ) - 2 := by omega
  have hstab : (zd d).Stabilizes (zdSandpile ((fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ))) := by
    obtain ⟨l0, _, hst0⟩ := zd_stabilize_delta hd n
    obtain ⟨K, hK⟩ := zd_exists_support_bound l0
    exact (zd_compare hd (2 * (d : ℤ) - 2) hb0 le_rfl n K l0 hst0 hK (fun _ => 2 * (d : ℤ) - 2)
      (fun _ => le_rfl)).1
  refine ⟨hstab, fun l hl hst => ?_⟩
  set σ : (Fin d → ℤ) → ℤ := (fun _ => 2 * (d : ℤ) - 2) + Pi.single 0 (n : ℤ) with hσdef
  have hσ' : ∀ x, σ x = (2 * (d : ℤ) - 2) + (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x := fun x => rfl
  have hσne : ∀ x, x ≠ 0 → σ x = 2 * (d : ℤ) - 2 := by
    intro x hx
    rw [hσ', Pi.single_apply, if_neg hx, add_zero]
  have hσ0 : 2 * (d : ℤ) ≤ σ 0 := by
    rw [hσ']
    simp only [Pi.single_eq_same]
    omega
  obtain ⟨lS, _, hstS⟩ := hstab
  obtain ⟨l', hl', hst', a, b, h0, hbox⟩ := exists_box_stable hd σ hσne hσ0 lS hstS
  -- lines 1841-1848: the sandpile is invariant under reflections and permutations of the coordinates, and the final
  -- odometer does not depend on the toppling order, so it is invariant under the same symmetries
  have hσφ : ∀ φ : (Fin d → ℤ) ≃ (Fin d → ℤ), φ 0 = 0 → σ ∘ φ = σ := by
    intro φ h0
    funext x
    have := congrFun (zd_src_comp φ h0 (2 * (d : ℤ) - 2) n) x
    simp only [Function.comp_apply] at this ⊢
    rw [hσ', hσ']
    exact this
  have hflip : ∀ (i : Fin d) (x : Fin d → ℤ), zdCnt l (zdFlip i x) = zdCnt l x := fun i x =>
    zdCnt_aut_of_stable hd (zdFlip i) (zdFlip_aut i) σ (hσφ _ (zdFlip_zero i)) l hl hst x
  have hswap : ∀ (i j : Fin d) (x : Fin d → ℤ), zdCnt l (zdSwap i j x) = zdCnt l x := fun i j x =>
    zdCnt_aut_of_stable hd (zdSwap i j) (zdSwap_aut i j) σ (hσφ _ (zdSwap_zero i j)) l hl hst x
  have hcnt : ∀ x, zdCnt l x = zdCnt l' x := by
    intro x
    have hxns : (zd d).deg x ≠ 0 := by rw [zd_deg]; omega
    rw [zdCnt_eq_count l ⟨x, hxns⟩, zdCnt_eq_count l' ⟨x, hxns⟩]
    exact le_antisymm ((zd d).count_le_of_isStable_of_isLegal _ l' l hst' hl ⟨x, hxns⟩)
      ((zd d).count_le_of_isStable_of_isLegal _ l l' hst hl' ⟨x, hxns⟩)
  obtain ⟨K, hK⟩ := box_sym_cube hd (zdCnt l) hflip hswap a b (by rw [hcnt]; exact h0)
    (fun x => by rw [hcnt]; exact hbox x)
  refine ⟨K, fun v => ?_⟩
  rw [show (zd d).odometer l v = zdCnt l v.1 from (zdCnt_eq_count l v).symm]
  exact hK v.1

end Cubic

end LaplacianGrowth
