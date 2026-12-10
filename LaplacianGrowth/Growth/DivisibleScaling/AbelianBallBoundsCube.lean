import LaplacianGrowth.Growth.DivisibleScaling.Defs
import LaplacianGrowth.Growth.DivisibleScaling.FiniteSourceTopplings
import LaplacianGrowth.Lattice.Properties

/-!
# `p.abelian-ball-bounds`, Step 2: averages over cubes

`chapter-divisible-zd-scaling.tex` (book pin `65beea4`), proof of `p.abelian-ball-bounds` (proof lines 499-632), Step 2
(lines 527-601): the averages `f^{(k)}` over the cubes `𝒬(x, k)` (lines 530-534), the count of the internal edges of a
cube (lines 540-541), the bound `u(y) + 1 ≤ 2d (u(x) + 1)` between neighbours and its iteration along a path in a cube
(lines 573-586), and the comparison `u^{(k)} ≤ v^{(k)} + C₀` by the minimum principle (lines 592-601).

The comparison `cubeAverage_le_add` is stated for real functions `u`, `σ°`, `s` and `v` with the properties the proof
uses: `u ≥ 0`, the mass balance `Δu = σ° - s` (`eq:abelian-mass-balance`, with `s = n δ₀`), `σ° ≤ 2d - 1` (stability),
`s ≥ 0`, the cube count `eq:abelian-cube-count` on the set `A` of centres of cubes of toppled sites, `v ≥ 0` and
`Δv ≤ a - s`. The main file `AbelianBallBounds.lean` applies it to the abelian sandpile and the divisible sandpile.

Norms of sites used in Step 3 are also here: `|y| ≤ |x| + 1` for neighbours, `|y - x| ≤ √d k` on `𝒬(x, k)` (lines 609-610), and
the neighbour `x ± e_1` of larger norm (lines 614-615).

FILLs (steps the book leaves out): the cube average of `f` at `x` is the sum of `f(x + z)` over `z ∈ 𝒬(0, k)`, and the
neighbours of `x + z` are the neighbours of `x` shifted by `z`, which gives "averaging commutes with `Δ`" (line 563); the
path of at most `2dk` steps in a cube (lines 583-585) is the path that corrects one coordinate at a time, so the iteration is an
induction on the `ℓ¹` distance `∑ᵢ |yᵢ - wᵢ|`, which is at most `2dk` in the cube.
-/

namespace LaplacianGrowth.DivisibleScaling

open LaplacianGrowth Digraph

namespace AbelianBall

variable {d : ℕ}

/-! ### Norms of sites -/

/-- The triangle inequality `|x| ≤ |y| + |y - x|`. -/
theorem zdNorm_le_add_zdNorm_sub (x y : Fin d → ℤ) : zdNorm x ≤ zdNorm y + zdNorm (y - x) := by
  rw [zdNorm_eq_norm_zdToEuc, zdNorm_eq_norm_zdToEuc, zdNorm_eq_norm_zdToEuc]
  have h : zdToEuc d x = zdToEuc d y - zdToEuc d (y - x) := by
    ext i
    simp [zdToEuc]
  rw [h]
  exact norm_sub_le _ _

/-- Lines 609-610: every site of `𝒬(x, k)` lies within distance `√d k` of `x`. -/
theorem zdNorm_sub_le_of_mem_zdCube {x y : Fin d → ℤ} {k : ℕ} (hy : y ∈ zdCube d x k) :
    zdNorm (y - x) ≤ Real.sqrt d * k := by
  rw [mem_zdCube] at hy
  have hsum : ∑ i, (((y - x) i : ℤ) : ℝ) ^ 2 ≤ d * (k : ℝ) ^ 2 := by
    calc ∑ i, (((y - x) i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin d, (k : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi : |(((y - x) i : ℤ) : ℝ)| ≤ (k : ℝ) := by
            rw [Pi.sub_apply]
            exact_mod_cast hy i
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = d * (k : ℝ) ^ 2 := by simp
  calc zdNorm (y - x) = Real.sqrt (∑ i, (((y - x) i : ℤ) : ℝ) ^ 2) := rfl
    _ ≤ Real.sqrt (d * (k : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt d * k := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (Nat.cast_nonneg k)]

/-- Lines 614-615: one of the neighbours `x ± e_1` of `x` has larger norm. FILL (the book gives no reason):
`|x ± e_1|² = |x|² ± 2x_1 + 1`, so `x + e_1` has larger norm if `x_1 ≥ 0`, and `x - e_1` if `x_1 < 0`. -/
theorem zdNorm_lt_add_single_or_sub_single (hd : 0 < d) (x : Fin d → ℤ) :
    zdNorm x < zdNorm (x + Pi.single (⟨0, hd⟩ : Fin d) 1) ∨ zdNorm x < zdNorm (x - Pi.single (⟨0, hd⟩ : Fin d) 1) := by
  have key : ∀ y : Fin d → ℤ, (∀ j, j ≠ (⟨0, hd⟩ : Fin d) → y j = x j) → x ⟨0, hd⟩ ^ 2 < y ⟨0, hd⟩ ^ 2 →
      zdNorm x < zdNorm y := by
    intro y hy hlt
    unfold zdNorm
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) ?_
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨⟨0, hd⟩, Finset.mem_univ _, by exact_mod_cast hlt⟩
    by_cases hj : j = ⟨0, hd⟩
    · rw [hj]
      exact_mod_cast hlt.le
    · rw [hy j hj]
  rcases le_or_gt 0 (x ⟨0, hd⟩) with hpos | hneg
  · refine Or.inl (key _ (fun j hj => ?_) ?_)
    · simp [hj]
    · simp only [Pi.add_apply, Pi.single_eq_same]
      nlinarith
  · refine Or.inr (key _ (fun j hj => ?_) ?_)
    · simp [hj]
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      nlinarith

/-! ### The Laplacian through the neighbours -/

/-- `Δf(x) = ∑_{y∼x} f(y) - 2d f(x)`. -/
theorem laplacian_eq_sum_nbrs (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian f x = ∑ y ∈ zdNbrs d x, f y - 2 * d * f x := by
  unfold Digraph.laplacian
  rw [Finset.sum_sub_distrib, zd_sum_head_nbrs f x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, zd_deg,
    nsmul_eq_mul]
  push_cast
  ring

/-! ### Averages over cubes (lines 530-534) -/

/-- The average `f^{(k)}(x) = (2k+1)^{-d} ∑_{y ∈ 𝒬(x,k)} f(y)` of `f` over the cube `𝒬(x, k)` (lines 530-534). -/
noncomputable def cubeAverage (k : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  (∑ y ∈ zdCube d x k, f y) / (2 * k + 1 : ℝ) ^ d

theorem cube_card_pos (k : ℕ) : (0 : ℝ) < (2 * k + 1 : ℝ) ^ d := by positivity

theorem self_mem_zdCube (x : Fin d → ℤ) (k : ℕ) : x ∈ zdCube d x k := by
  rw [mem_zdCube]
  intro i
  simp

/-- FILL (line 563): the sum over `𝒬(x, k)` is the sum over `𝒬(0, k)` shifted by `x`. -/
theorem sum_zdCube_eq_sum_shift (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) (k : ℕ) :
    ∑ y ∈ zdCube d x k, f y = ∑ z ∈ zdCube d 0 k, f (x + z) := by
  refine Finset.sum_nbij' (fun y => y - x) (fun z => x + z) ?_ ?_ ?_ ?_ ?_
  · intro y hy
    rw [mem_zdCube] at hy ⊢
    intro i
    simpa using hy i
  · intro z hz
    rw [mem_zdCube] at hz ⊢
    intro i
    simpa using hz i
  · intro y _
    simp
  · intro z _
    simp
  · intro y _
    simp

/-- FILL (line 563): the neighbours of `x + z` are the neighbours of `x` shifted by `z`. -/
theorem zd_head_add (x z : Fin d → ℤ) (i : Fin (2 * d)) : (zd d).head x i + z = (zd d).head (x + z) i := by
  by_cases h : (i : ℕ) < d
  · have e1 : (zd d).head x i = x + Pi.single ⟨i, h⟩ 1 := zdAux_head_lt x i i.isLt h
    have e2 : (zd d).head (x + z) i = x + z + Pi.single ⟨i, h⟩ 1 := zdAux_head_lt (x + z) i i.isLt h
    rw [e1, e2]
    abel
  · have e1 : (zd d).head x i = x - Pi.single ⟨i - d, by omega⟩ 1 := zdAux_head_ge x i i.isLt h
    have e2 : (zd d).head (x + z) i = x + z - Pi.single ⟨i - d, by omega⟩ 1 := zdAux_head_ge (x + z) i i.isLt h
    rw [e1, e2]
    abel

/-- Line 563: averaging over cubes commutes with `Δ`. -/
theorem laplacian_cubeAverage (k : ℕ) (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    (zd d).laplacian (cubeAverage k f) x = cubeAverage k ((zd d).laplacian f) x := by
  have h1 : ∀ w, cubeAverage k f w = (∑ z ∈ zdCube d 0 k, f (w + z)) / (2 * k + 1 : ℝ) ^ d :=
    fun w => by rw [cubeAverage, sum_zdCube_eq_sum_shift f w k]
  have h2 : cubeAverage k ((zd d).laplacian f) x =
      (∑ z ∈ zdCube d 0 k, (zd d).laplacian f (x + z)) / (2 * k + 1 : ℝ) ^ d := by
    rw [cubeAverage, sum_zdCube_eq_sum_shift _ x k]
  rw [h2]
  unfold Digraph.laplacian
  simp only [h1, Finset.sum_div, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_div, zd_head_add]

/-- Line 563: averaging preserves inequalities. -/
theorem cubeAverage_le_cubeAverage (k : ℕ) {f g : (Fin d → ℤ) → ℝ} (x : Fin d → ℤ)
    (h : ∀ y ∈ zdCube d x k, f y ≤ g y) : cubeAverage k f x ≤ cubeAverage k g x :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (cube_card_pos k).le

/-- Line 563: averaging maps constants to themselves. -/
theorem cubeAverage_const (k : ℕ) (c : ℝ) (x : Fin d → ℤ) : cubeAverage k (fun _ => c) x = c := by
  unfold cubeAverage
  rw [Finset.sum_const, card_zdCube, nsmul_eq_mul]
  push_cast
  field_simp

theorem cubeAverage_sub (k : ℕ) (f g : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) :
    cubeAverage k (fun y => f y - g y) x = cubeAverage k f x - cubeAverage k g x := by
  unfold cubeAverage
  rw [Finset.sum_sub_distrib, sub_div]

theorem cubeAverage_nonneg (k : ℕ) {f : (Fin d → ℤ) → ℝ} (hf : 0 ≤ f) (x : Fin d → ℤ) : 0 ≤ cubeAverage k f x :=
  div_nonneg (Finset.sum_nonneg fun y _ => hf y) (cube_card_pos k).le

/-- An average of values at most `M` is at most `M`. -/
theorem cubeAverage_le_of_forall (k : ℕ) {f : (Fin d → ℤ) → ℝ} (x : Fin d → ℤ) {M : ℝ}
    (h : ∀ y ∈ zdCube d x k, f y ≤ M) : cubeAverage k f x ≤ M := by
  calc cubeAverage k f x ≤ cubeAverage k (fun _ => M) x := cubeAverage_le_cubeAverage k x h
    _ = M := cubeAverage_const k M x

/-- Lines 611-612: for `f ≥ 0`, `f(x) ≤ (2k+1)^d f^{(k)}(x)`. -/
theorem le_mul_cubeAverage (k : ℕ) {f : (Fin d → ℤ) → ℝ} (hf : 0 ≤ f) (x : Fin d → ℤ) :
    f x ≤ (2 * k + 1 : ℝ) ^ d * cubeAverage k f x := by
  unfold cubeAverage
  rw [mul_div_cancel₀ _ (cube_card_pos k).ne']
  exact Finset.single_le_sum (fun y _ => hf y) (self_mem_zdCube x k)

/-! ### The internal edges of a cube (lines 540-541) -/

/-- Lines 540-541: in the coordinate direction `i`, the sites `y` of `𝒬(x, k)` with `yᵢ < xᵢ + k` (the lower endpoints
of the `2k` edges on each of the `(2k+1)^{d-1}` lines) number `2k (2k+1)^{d-1}`. -/
theorem card_filter_zdCube_lt (x : Fin d → ℤ) (k : ℕ) (i : Fin d) :
    ((zdCube d x k).filter (fun y => y i < x i + k)).card = 2 * k * (2 * k + 1) ^ (d - 1) := by
  classical
  have hF : (zdCube d x k).filter (fun y => y i < x i + k) =
      Fintype.piFinset (Function.update (fun j => Finset.Icc (x j - k) (x j + k)) i
        (Finset.Icc (x i - k) (x i + k - 1))) := by
    ext y
    simp only [zdCube, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, hi⟩ j
      by_cases hj : j = i
      · rw [hj, Function.update_self, Finset.mem_Icc]
        have := h i
        rw [Finset.mem_Icc] at this
        omega
      · rw [Function.update_of_ne hj]
        exact h j
    · intro h
      have hi := h i
      rw [Function.update_self, Finset.mem_Icc] at hi
      refine ⟨fun j => ?_, by omega⟩
      by_cases hj : j = i
      · rw [hj, Finset.mem_Icc]
        omega
      · have := h j
        rwa [Function.update_of_ne hj] at this
  rw [hF, Fintype.card_piFinset, Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  have h1 : (Finset.Icc (x i - k) (x i + k - 1)).card = 2 * k := by
    rw [Int.card_Icc]
    omega
  have h2 : ∀ j ∈ ({i}ᶜ : Finset (Fin d)), (Function.update (fun j => Finset.Icc (x j - k) (x j + k)) i
      (Finset.Icc (x i - k) (x i + k - 1)) j).card = 2 * k + 1 := by
    intro j hj
    rw [Finset.mem_compl, Finset.mem_singleton] at hj
    rw [Function.update_of_ne hj, Int.card_Icc]
    omega
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- Lines 540-541: the cube `𝒬(x, k)` has exactly `2dk(2k+1)^{d-1}` internal edges: `2k` on each of its `(2k+1)^{d-1}`
lines in each of the `d` coordinate directions. The edge `{y, y + eᵢ}` is attached to the pair `(i, y)` with `y, y + eᵢ ∈ 𝒬(x, k)`
(that is, `yᵢ < xᵢ + k`); this map is injective, and onto the internal edges, since every edge of `ℤ^d` is `{y, y + eᵢ}` for one
of its endpoints `y` and one direction `i`. -/
theorem card_internal_edges_zdCube (x : Fin d → ℤ) (k : ℕ) :
    2 * d * k * (2 * k + 1) ^ (d - 1) = ((zdCube d x k).sym2.filter (· ∈ (zdGraph d).edgeSet)).card := by
  classical
  have hT : ((Finset.univ : Finset (Fin d)).sigma
      fun i => (zdCube d x k).filter (fun y => y i < x i + k)).card = 2 * d * k * (2 * k + 1) ^ (d - 1) := by
    rw [Finset.card_sigma]
    simp only [card_filter_zdCube_lt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    ring
  rw [← hT]
  refine le_antisymm (Finset.card_le_card_of_injOn (fun p => s(p.2, p.2 + Pi.single p.1 1)) ?_ ?_)
    (Finset.card_le_card_of_surjOn (fun p => s(p.2, p.2 + Pi.single p.1 1)) ?_)
  · rintro ⟨i, y⟩ hp
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_univ, Set.mem_univ, Finset.coe_filter,
      Set.mem_setOf_eq, true_and] at hp
    obtain ⟨hy, hyi⟩ := hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
    refine ⟨⟨hy, ?_⟩, PolynomialGrowth.adj_add_single y i⟩
    rw [mem_zdCube] at hy ⊢
    intro j
    by_cases hj : j = i
    · rw [hj]
      have := hy i
      simp only [Pi.add_apply, Pi.single_eq_same]
      rw [abs_le] at this ⊢
      omega
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero]
      exact hy j
  · rintro ⟨i, y⟩ _ ⟨j, z⟩ _ h
    simp only at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      have hij : i = j := zdAux_single_eq i j (add_left_cancel h2)
      subst hij
      rfl
    · exfalso
      have h3 := congrFun h2 i
      rw [h1] at h3
      simp only [Pi.add_apply, Pi.single_eq_same] at h3
      rw [Pi.single_apply] at h3
      split_ifs at h3 <;> omega
  · intro e he
    rw [Finset.coe_filter, Set.mem_setOf_eq] at he
    obtain ⟨he1, he2⟩ := he
    induction e using Sym2.inductionOn with
    | hf a b =>
    rw [Finset.mk_mem_sym2_iff] at he1
    obtain ⟨⟨kk, hkk⟩, hb⟩ := (SimpleGraph.mem_edgeSet _).1 he2
    have hkk' : kk < 2 * d := hkk
    by_cases h : kk < d
    · rw [zdAux_head_lt a kk hkk h] at hb
      refine ⟨⟨⟨kk, h⟩, a⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨he1.1, ?_⟩⟩),
        by simp only [hb]⟩
      have := mem_zdCube.1 he1.2 ⟨kk, h⟩
      rw [← hb] at this
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      rw [abs_le] at this
      show a ⟨kk, h⟩ < x ⟨kk, h⟩ + k
      omega
    · rw [zdAux_head_ge a kk hkk h] at hb
      have ha : b + Pi.single ⟨kk - d, by omega⟩ 1 = a := by rw [← hb, sub_add_cancel]
      refine ⟨⟨⟨kk - d, by omega⟩, b⟩, Finset.mem_coe.2 (Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_filter.2 ⟨he1.2, ?_⟩⟩),
        by simp only [ha, Sym2.eq_swap]⟩
      have := mem_zdCube.1 he1.1 ⟨kk - d, by omega⟩
      rw [← ha] at this
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      rw [abs_le] at this
      show b ⟨kk - d, by omega⟩ < x ⟨kk - d, by omega⟩ + k
      omega

/-! ### Step 2: the bound outside `A` (lines 573-591) -/

section Comparison

variable {u σ s : (Fin d → ℤ) → ℝ}

/-- Lines 573-582: for neighbours `x ∼ y`, `u ≥ 0`, the mass balance and stability give
`u(y) ≤ ∑_{z∼x} u(z) = 2d u(x) + σ°(x) - nδ₀(x) ≤ 2d u(x) + 2d - 1`, so `u(y) + 1 ≤ 2d (u(x) + 1)`. -/
theorem add_one_le_of_adj (hu : 0 ≤ u) (hbal : ∀ x, (zd d).laplacian u x = σ x - s x)
    (hσ : ∀ x, σ x ≤ 2 * d - 1) (hs : 0 ≤ s) {x y : Fin d → ℤ} (hxy : (zd d).Adj x y) :
    u y + 1 ≤ 2 * d * (u x + 1) := by
  have h1 : u y ≤ ∑ z ∈ zdNbrs d x, u z :=
    Finset.single_le_sum (fun z _ => hu z) (mem_zdNbrs.2 hxy)
  have h2 := hbal x
  rw [laplacian_eq_sum_nbrs] at h2
  have h3 := hσ x
  have h4 : 0 ≤ s x := hs x
  linarith

/-- Lines 582-585, iterating `u(y) + 1 ≤ 2d (u(x) + 1)` along a path: if `∑ᵢ |yᵢ - wᵢ| ≤ L`, then
`u(y) + 1 ≤ (2d)^L (u(w) + 1)`. FILL: the path from `w` to `y` corrects one coordinate at a time, so this is an
induction on `L`, a step to a neighbour `y'` of `y` one unit closer to `w`. -/
theorem add_one_le_pow (hd : 1 ≤ d) (hu : 0 ≤ u) (hstep : ∀ x y, (zd d).Adj x y → u y + 1 ≤ 2 * d * (u x + 1))
    (w : Fin d → ℤ) : ∀ L : ℕ, ∀ y : Fin d → ℤ, ∑ i, |y i - w i| ≤ L → u y + 1 ≤ (2 * d : ℝ) ^ L * (u w + 1) := by
  have h2d : (1 : ℝ) ≤ 2 * d := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  intro L
  induction L with
  | zero =>
    intro y hy
    have hyw : y = w := by
      funext i
      have h0 : ∀ i ∈ Finset.univ, 0 ≤ |y i - w i| := fun i _ => abs_nonneg _
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg h0).1
        (le_antisymm (by exact_mod_cast hy) (Finset.sum_nonneg h0)) i (Finset.mem_univ _)
      rw [abs_eq_zero, sub_eq_zero] at h1
      exact h1
    rw [hyw, pow_zero, one_mul]
  | succ L ih =>
    intro y hy
    by_cases hyw : y = w
    · rw [hyw]
      have huw : 0 ≤ u w := hu w
      have : 0 ≤ u w + 1 := by linarith
      calc u w + 1 = 1 * (u w + 1) := (one_mul _).symm
        _ ≤ (2 * d : ℝ) ^ (L + 1) * (u w + 1) := mul_le_mul_of_nonneg_right (one_le_pow₀ h2d) this
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hyw
      have he : ∀ e : Fin d → ℤ, (∀ j, j ≠ i → e j = 0) →
          ∑ j, |(y + e) j - w j| = |y i + e i - w i| + ∑ j ∈ Finset.univ.erase i, |y j - w j| := by
        intro e he
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Pi.add_apply, he j (Finset.ne_of_mem_erase hj), add_zero]
      have hy0 := Finset.add_sum_erase Finset.univ (fun j => |y j - w j|) (Finset.mem_univ i)
      -- the neighbour `y'` of `y` one unit closer to `w` in the coordinate `i`
      obtain ⟨y', hadj, hy'⟩ : ∃ y', (zd d).Adj y' y ∧ ∑ j, |y' j - w j| + 1 = ∑ j, |y j - w j| := by
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hadj := adj_sub_single (y + Pi.single i 1) i
          rw [add_sub_cancel_right] at hadj
          refine ⟨y + Pi.single i 1, hadj, ?_⟩
          rw [he _ fun j hj => Pi.single_eq_of_ne hj _, Pi.single_eq_same, ← hy0]
          have : |y i + 1 - w i| + 1 = |y i - w i| := by
            rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]
            ring
          linarith
        · have hadj := PolynomialGrowth.adj_add_single (y - Pi.single i 1) i
          rw [sub_add_cancel, sub_eq_add_neg] at hadj
          refine ⟨y + -Pi.single i 1, hadj, ?_⟩
          rw [he _ fun j hj => by simp [Pi.single_eq_of_ne hj], Pi.neg_apply, Pi.single_eq_same, ← hy0]
          have : |y i + -1 - w i| + 1 = |y i - w i| := by
            rw [abs_of_nonneg (by omega), abs_of_pos (by omega)]
            ring
          linarith
      have hL : ∑ j, |y' j - w j| ≤ L := by
        push_cast at hy
        linarith
      calc u y + 1 ≤ 2 * d * (u y' + 1) := hstep y' y hadj
        _ ≤ 2 * d * ((2 * d : ℝ) ^ L * (u w + 1)) := mul_le_mul_of_nonneg_left (ih y' hL) (by positivity)
        _ = (2 * d : ℝ) ^ (L + 1) * (u w + 1) := by ring

/-- Lines 582-586: if `x ∉ A`, then `𝒬(x, k)` contains a site `w` where `u` vanishes, every site of the cube is joined
to `w` by a path of at most `2dk` steps, and so `u ≤ C₀ = (2d)^{2dk} - 1` on `𝒬(x, k)`. -/
theorem le_of_not_forall_pos (hd : 1 ≤ d) (hu : 0 ≤ u)
    (hstep : ∀ x y, (zd d).Adj x y → u y + 1 ≤ 2 * d * (u x + 1)) {x : Fin d → ℤ} {k : ℕ}
    (hx : ¬ ∀ y ∈ zdCube d x k, 0 < u y) : ∀ y ∈ zdCube d x k, u y ≤ (2 * d : ℝ) ^ (2 * d * k) - 1 := by
  simp only [not_forall, not_lt] at hx
  obtain ⟨w, hw, hw0⟩ := hx
  have hw0' : u w = 0 := le_antisymm hw0 (hu w)
  intro y hy
  have hsum : ∑ i, |y i - w i| ≤ ((2 * d * k : ℕ) : ℤ) := by
    rw [mem_zdCube] at hy hw
    calc ∑ i, |y i - w i| ≤ ∑ _i : Fin d, (2 * k : ℤ) := Finset.sum_le_sum fun i _ => by
          have h1 := hy i
          have h2 := hw i
          rw [abs_le] at h1 h2 ⊢
          constructor <;> omega
      _ = ((2 * d * k : ℕ) : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  have := add_one_le_pow hd hu hstep w (2 * d * k) y hsum
  rw [hw0', zero_add, mul_one] at this
  linarith

/-- Step 2 (lines 561-601): with `A = {x : 𝒬(x, k) ⊆ {u > 0}}` finite and the cube count `a ≤ σ°^{(k)}` on `A`
(`eq:abelian-cube-count`), and `v ≥ 0` with `Δv ≤ a - nδ₀`, we have `u^{(k)} ≤ v^{(k)} + C₀` on `ℤ^d`,
`C₀ = (2d)^{2dk} - 1`. Averaging the mass balance and the inequality for `v` and subtracting gives
`Δ(u^{(k)} - v^{(k)}) ≥ σ°^{(k)} - a ≥ 0` on `A` (lines 561-571); outside `A`, `u^{(k)} - v^{(k)} ≤ C₀`
(lines 573-591); on `A`, the minimum principle (`l.discreteMP`, `zd_discreteMP`) applied to the superharmonic function
`v^{(k)} - u^{(k)}` (lines 592-601). -/
theorem cubeAverage_le_add (hd : 1 ≤ d) (k : ℕ) (a : ℝ) (hu : 0 ≤ u)
    (hbal : ∀ x, (zd d).laplacian u x = σ x - s x) (hσ : ∀ x, σ x ≤ 2 * d - 1) (hs : 0 ≤ s)
    (hA : {x | ∀ y ∈ zdCube d x k, 0 < u y}.Finite)
    (hcount : ∀ x, (∀ y ∈ zdCube d x k, 0 < u y) → a ≤ cubeAverage k σ x)
    {v : (Fin d → ℤ) → ℝ} (hv : 0 ≤ v) (hΔv : ∀ x, (zd d).laplacian v x ≤ a - s x) (x : Fin d → ℤ) :
    cubeAverage k u x ≤ cubeAverage k v x + ((2 * d : ℝ) ^ (2 * d * k) - 1) := by
  set A := {x | ∀ y ∈ zdCube d x k, 0 < u y} with hAdef
  have hstep : ∀ x y, (zd d).Adj x y → u y + 1 ≤ 2 * d * (u x + 1) :=
    fun _ _ hxy => add_one_le_of_adj hu hbal hσ hs hxy
  -- outside `A` (lines 573-591)
  have hout : ∀ y, y ∉ A → cubeAverage k u y - cubeAverage k v y ≤ (2 * d : ℝ) ^ (2 * d * k) - 1 := by
    intro y hy
    have h1 := cubeAverage_le_of_forall k y (le_of_not_forall_pos hd hu hstep hy)
    have h2 := cubeAverage_nonneg k hv y
    linarith
  by_cases hx : x ∈ A
  · -- `v^{(k)} - u^{(k)}` is superharmonic on `A` (lines 561-571)
    have hsuper : ∀ z ∈ A, (zd d).laplacian (fun y => cubeAverage k v y - cubeAverage k u y) z ≤ 0 := by
      intro z hz
      rw [KilledGreen.laplacian_sub_apply, laplacian_cubeAverage, laplacian_cubeAverage]
      have h1 : cubeAverage k ((zd d).laplacian v) z ≤ cubeAverage k (fun y => a - s y) z :=
        cubeAverage_le_cubeAverage k z fun y _ => hΔv y
      have h2 : cubeAverage k ((zd d).laplacian u) z = cubeAverage k (fun y => σ y - s y) z := by
        unfold cubeAverage
        congr 1
        exact Finset.sum_congr rfl fun y _ => hbal y
      rw [cubeAverage_sub k (fun _ => a) s, cubeAverage_const] at h1
      rw [cubeAverage_sub] at h2
      have h3 := hcount z hz
      linarith
    obtain ⟨-, hmin⟩ := zd_discreteMP d hd A hA ⟨x, hx⟩ _ hsuper
    obtain ⟨y, hy, hyx⟩ := hmin x (Or.inl hx)
    have hyx' : cubeAverage k v y - cubeAverage k u y ≤ cubeAverage k v x - cubeAverage k u x := hyx
    have := hout y hy.1
    linarith
  · have := hout x hx
    linarith

end Comparison

end AbelianBall

end LaplacianGrowth.DivisibleScaling
