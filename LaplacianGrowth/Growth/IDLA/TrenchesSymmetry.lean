import LaplacianGrowth.Walk.StrongMarkov
import LaplacianGrowth.Potential.KilledGreenFacts
import LaplacianGrowth.Growth.DivisibleScaling.Defs

/-! # Steps, hitting times and symmetries of the walk on `ℤ^d`, and the event of `l.thetrenches`

Part of `LaplacianGrowth.Growth.IDLA.Trenches` (split along its sections; the main results are in that module). -/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.Trenches

variable {d : ℕ}

/-! ### Steps of the walk on `ℤ^d` -/

/-- The out-edges at `0`: `head 0 k` is `𝐞_k` for `k < d` and `-𝐞_{k-d}` otherwise. -/
theorem head_zero (k : Fin (2 * d)) :
    (zd d).head 0 k = if h : k.val < d then Pi.single ⟨k.val, h⟩ 1 else -Pi.single ⟨k.val - d, by omega⟩ 1 := by
  show (if h : k.val < d then (0 : Fin d → ℤ) + Pi.single ⟨k.val, h⟩ 1 else 0 - Pi.single ⟨k.val - d, by omega⟩ 1) = _
  split_ifs <;> simp

/-- The out-edge `k` at `x` goes to `x + head 0 k`. -/
theorem head_eq_head_zero_add (x : Fin d → ℤ) (k : Fin (2 * d)) : (zd d).head x k = (zd d).head 0 k + x := by
  have h := KilledGreenFacts.head_add (0 : Fin d → ℤ) x k
  rwa [zero_add] at h

/-- One step of the lattice changes each coordinate by at most one. -/
theorem abs_head_sub_le (x : Fin d → ℤ) (k : Fin (2 * d)) (j : Fin d) : |(zd d).head x k j - x j| ≤ 1 := by
  rw [head_eq_head_zero_add, Pi.add_apply, add_sub_cancel_right, head_zero]
  split_ifs
  · simp only [Pi.single_apply]
    split_ifs <;> simp
  · simp only [Pi.neg_apply, abs_neg, Pi.single_apply]
    split_ifs <;> simp

/-- One step of simple random walk on `ℤ^d` changes each coordinate by at most one. -/
theorem abs_walkPath_succ_sub_le (x : Fin d → ℤ) (ω : ℕ → ℝ) (n : ℕ) (j : Fin d) :
    |(zd d).walkPath x ω (n + 1) j - (zd d).walkPath x ω n j| ≤ 1 := by
  show |(zd d).stepTo ((zd d).walkPath x ω n) (ω n) j - (zd d).walkPath x ω n j| ≤ 1
  unfold Digraph.stepTo
  split_ifs
  · exact abs_head_sub_le _ _ j
  · simp

/-- A path whose coordinate `j` moves by at most one at each step, starting at or above `a` and at or below `a` at time
`m`, takes the value `a` in coordinate `j` at some time `k ≤ m`. -/
theorem exists_coord_eq_of_le (p : ℕ → Fin d → ℤ) (j : Fin d) (hp : ∀ n, |p (n + 1) j - p n j| ≤ 1) (a : ℤ)
    (h0 : a ≤ p 0 j) : ∀ m, p m j ≤ a → ∃ k ≤ m, p k j = a := by
  intro m
  induction m with
  | zero => intro hm; exact ⟨0, le_rfl, le_antisymm hm h0⟩
  | succ m ih =>
    intro hm
    by_cases hlt : p m j ≤ a
    · obtain ⟨k, hk, hka⟩ := ih hlt
      exact ⟨k, by omega, hka⟩
    · have := abs_le.1 (hp m)
      exact ⟨m + 1, le_rfl, by omega⟩

/-- The site where a path whose coordinates move by at most one at each step first enters the cube `𝒬(0, R)`, from a
start outside it, lies on the boundary of the cube: one of its coordinates is `±R`. -/
theorem exists_abs_eq_of_hitTime (p : ℕ → Fin d → ℤ) (hp : ∀ n j, |p (n + 1) j - p n j| ≤ 1) (R : ℕ)
    (h0 : p 0 ∉ zdCube d 0 R) (m : ℕ) (hm : Digraph.hitTime ↑(zdCube d 0 R) p = m) :
    ∃ i, |p m i| = R := by
  rw [Digraph.hitT_eq_nat_iff] at hm
  obtain ⟨hmQ, hbefore⟩ := hm
  have hmQ' : ∀ i, |p m i| ≤ R := by
    intro i
    simpa using mem_zdCube.1 (Finset.mem_coe.1 hmQ) i
  cases m with
  | zero => exact absurd hmQ h0
  | succ m =>
    have hout : p m ∉ zdCube d 0 R := fun h => hbefore m (Nat.lt_succ_self m) (Finset.mem_coe.2 h)
    rw [mem_zdCube] at hout
    simp only [not_forall, not_le] at hout
    obtain ⟨i, hi⟩ := hout
    simp only [Pi.zero_apply, sub_zero] at hi
    refine ⟨i, le_antisymm (hmQ' i) ?_⟩
    have h1 := hp m i
    have h2 := abs_sub_abs_le_abs_sub (p m i) (p (m + 1) i)
    rw [abs_sub_comm (p m i)] at h2
    omega

/-! ### Hitting times along transformed paths -/

/-- The hitting time of `A` along the image path `σ ∘ p` is the hitting time of `A'` along `p`, when `σ x ∈ A ↔ x ∈ A'`. -/
theorem hitTime_comp {V W : Type*} (A : Set W) (A' : Set V) (σ : V → W) (h : ∀ x, σ x ∈ A ↔ x ∈ A')
    (p : ℕ → V) : Digraph.hitTime A (fun n => σ (p n)) = Digraph.hitTime A' p := by
  unfold Digraph.hitTime
  simp only [h]

/-- If the path avoids `A` before time `k`, then its hitting time of `A` is `k` plus the hitting time of `A` by the path
after time `k`. -/
theorem hitTime_eq_add_shift {V : Type*} (A : Set V) (p : ℕ → V) (k : ℕ) (h : ∀ j < k, p j ∉ A) :
    Digraph.hitTime A p = k + Digraph.hitTime A (fun n => p (k + n)) := by
  by_cases hT : Digraph.hitTime A (fun n => p (k + n)) = ⊤
  · rw [hT, add_top, hitTime_eq_top_iff]
    intro j hj
    by_cases hjk : j < k
    · exact h j hjk hj
    · have := (hitTime_eq_top_iff A _).1 hT (j - k)
      rw [show k + (j - k) = j by omega] at this
      exact this hj
  · obtain ⟨m, hm, hmT⟩ := Digraph.hitT_attain A _ hT
    rw [hmT, show ((k : ℕ∞) + (m : ℕ∞)) = ((k + m : ℕ) : ℕ∞) by push_cast; rfl, Digraph.hitT_eq_nat_iff]
    refine ⟨hm, fun j hj hjA => ?_⟩
    by_cases hjk : j < k
    · exact h j hjk hjA
    · have hm' := ((Digraph.hitT_eq_nat_iff A _ m).1 hmT).2 (j - k) (by omega)
      rw [show k + (j - k) = j by omega] at hm'
      exact hm' hjA

/-! ### Translations -/

/-- Translation invariance of the hitting distribution: `P_{y+c}{X_{τ_K} = z + c} = P_y{X_{τ_{K - c}} = z}`. FILL: the
walk from `y + c` is the walk from `y` shifted by `c` (`KilledGreenFacts.walkPath_add`). -/
theorem zdHitProb_add (K : Set (Fin d → ℤ)) (y z c : Fin d → ℤ) :
    zdHitProb d K (y + c) (z + c) = zdHitProb d {w | w + c ∈ K} y z := by
  unfold zdHitProb
  congr 2
  ext ω
  simp only [Set.mem_setOf_eq, KilledGreenFacts.walkPath_add_fun]
  have hT : Digraph.hitTime K (fun n => (zd d).walkPath y ω n + c) =
      Digraph.hitTime {w | w + c ∈ K} ((zd d).walkPath y ω) :=
    hitTime_comp K {w | w + c ∈ K} (fun w => w + c) (fun _ => Iff.rfl) _
  rw [hT, add_left_inj]

/-! ### Permutations of the coordinates and reflections in the coordinate hyperplanes

The book (lines 574-576) uses that these symmetries preserve the cubes, the hypothesis on `O`, and the law of the walk.
FILL: the law of the walk is preserved because the map `σ` sends the out-edge `k` at `x` to the out-edge `τ k` at `σ x`
for a permutation `τ` of the `2d` out-edge labels, and the instruction map `cellMap` that permutes the `2d` cells of
`[0, 1)` accordingly preserves the uniform law (`stepLaw_map_cellMap`). -/

/-- The symmetry `x ↦ (s_j x_{π j})_j` of `ℤ^d` with signs `s_j = ±1`: a permutation of the coordinates followed by
reflections in coordinate hyperplanes. -/
def permReflect (s : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (x : Fin d → ℤ) : Fin d → ℤ := fun j => s j * x (π j)

theorem permReflect_add (s : Fin d → ℤ) (π : Equiv.Perm (Fin d)) (x y : Fin d → ℤ) :
    permReflect s π (x + y) = permReflect s π x + permReflect s π y := by
  funext j
  simp [permReflect, mul_add]

theorem abs_permReflect {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (x : Fin d → ℤ) (j : Fin d) :
    |permReflect s π x j| = |x (π j)| := by
  simp [permReflect, abs_mul, hs j]

theorem permReflect_injective {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) :
    Function.Injective (permReflect s π) := by
  intro x y hxy
  funext m
  have h := congrFun hxy (π.symm m)
  simp only [permReflect, Equiv.apply_symm_apply] at h
  have hs0 : s (π.symm m) ≠ 0 := fun h0 => by simpa [h0] using hs (π.symm m)
  exact mul_left_cancel₀ hs0 h

theorem sum_abs_permReflect {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (x : Fin d → ℤ) :
    ∑ j, |permReflect s π x j| = ∑ j, |x j| := by
  simp_rw [abs_permReflect hs]
  exact Equiv.sum_comp π (fun j => |x j|)

/-- The symmetries preserve the cubes `𝒬(0, k)` (line 575). -/
theorem permReflect_mem_zdCube_iff {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (k : ℕ) : permReflect s π x ∈ zdCube d 0 k ↔ x ∈ zdCube d 0 k := by
  simp only [mem_zdCube, Pi.zero_apply, sub_zero, abs_permReflect hs]
  constructor
  · intro h m
    simpa using h (π.symm m)
  · intro h j
    exact h (π j)

theorem sum_abs_head_zero (k : Fin (2 * d)) : ∑ j, |(zd d).head 0 k j| = 1 := by
  rw [head_zero]
  split_ifs <;> simp [Pi.single_apply, apply_ite]

theorem head_zero_injective : Function.Injective ((zd d).head 0) := by
  intro k₁ k₂ h
  rw [head_zero, head_zero] at h
  apply Fin.ext
  by_cases h₁ : k₁.val < d <;> by_cases h₂ : k₂.val < d
  · rw [dif_pos h₁, dif_pos h₂] at h
    have := congrFun h ⟨k₁.val, h₁⟩
    simp only [Pi.single_apply, Fin.mk.injEq] at this
    split_ifs at this <;> omega
  · rw [dif_pos h₁, dif_neg h₂] at h
    have := congrFun h ⟨k₁.val, h₁⟩
    simp only [Pi.neg_apply, Pi.single_apply, Fin.mk.injEq] at this
    split_ifs at this <;> omega
  · rw [dif_neg h₁, dif_pos h₂] at h
    have := congrFun h ⟨k₂.val, h₂⟩
    simp only [Pi.neg_apply, Pi.single_apply, Fin.mk.injEq] at this
    split_ifs at this
    omega
  · rw [dif_neg h₁, dif_neg h₂] at h
    have := congrFun h ⟨k₁.val - d, by have : k₁.val < 2 * d := k₁.isLt; omega⟩
    simp only [Pi.neg_apply, Pi.single_apply, Fin.mk.injEq] at this
    split_ifs at this <;> omega

/-- The sites `v` with `∑_j |v_j| = 1` are the out-edges at `0`. -/
theorem exists_head_zero_eq (v : Fin d → ℤ) (hv : ∑ j, |v j| = 1) : ∃ k, (zd d).head 0 k = v := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp [hcon] at hv
  have hsplit : |v j| + ∑ i ∈ Finset.univ.erase j, |v i| = ∑ i, |v i| :=
    Finset.add_sum_erase Finset.univ (fun i => |v i|) (Finset.mem_univ j)
  have hj1 : 1 ≤ |v j| := Int.one_le_abs hj
  have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase j, |v i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hrest : ∑ i ∈ Finset.univ.erase j, |v i| = 0 := by linarith
  have hzero : ∀ i, i ≠ j → v i = 0 := by
    intro i hi
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg (v i)).1 hrest i
      (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
    exact abs_eq_zero.1 this
  have hvj : |v j| = 1 := by linarith
  have hv_eq : v = Pi.single j (v j) := by
    funext i
    by_cases hi : i = j
    · subst hi; simp
    · simp [hi, hzero i hi]
  rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hvj with h1 | h1
  · refine ⟨⟨j.val, show j.val < 2 * d by have := j.isLt; omega⟩, ?_⟩
    rw [head_zero, hv_eq, h1]
    funext i
    split_ifs with hlt
    · simp only [Pi.single_apply, Fin.ext_iff]
    · exact absurd j.isLt hlt
  · refine ⟨⟨j.val + d, show j.val + d < 2 * d by have := j.isLt; omega⟩, ?_⟩
    rw [head_zero, hv_eq, h1]
    funext i
    split_ifs with hlt
    · simp at hlt
    · simp only [Pi.neg_apply, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega

/-- The out-edge label `τ k` at `σ x` of the image of the out-edge `k` at `x` (independent of `x`). -/
noncomputable def edgePerm {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (k : Fin (2 * d)) :
    Fin (2 * d) :=
  Classical.choose (exists_head_zero_eq (permReflect s π ((zd d).head 0 k))
    (by rw [sum_abs_permReflect hs, sum_abs_head_zero]))

theorem head_zero_edgePerm {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (k : Fin (2 * d)) :
    (zd d).head 0 (edgePerm hs π k) = permReflect s π ((zd d).head 0 k) :=
  Classical.choose_spec (exists_head_zero_eq (permReflect s π ((zd d).head 0 k))
    (by rw [sum_abs_permReflect hs, sum_abs_head_zero]))

theorem edgePerm_injective {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) :
    Function.Injective (edgePerm hs π) := by
  intro k₁ k₂ h
  have h' := congrArg ((zd d).head 0) h
  rw [head_zero_edgePerm, head_zero_edgePerm] at h'
  exact head_zero_injective (permReflect_injective hs π h')

/-- The permutation of the `2d` out-edge labels induced by `permReflect s π`. -/
noncomputable def edgeEquiv {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (2 * d)) :=
  Equiv.ofBijective (edgePerm hs π) (Finite.injective_iff_bijective.1 (edgePerm_injective hs π))

/-- `permReflect s π` sends the out-edge `k` at `x` to the out-edge `edgeEquiv k` at its image. -/
theorem permReflect_head {s : Fin d → ℤ} (hs : ∀ j, |s j| = 1) (π : Equiv.Perm (Fin d)) (x : Fin d → ℤ)
    (k : Fin (2 * d)) :
    permReflect s π ((zd d).head x k) = (zd d).head (permReflect s π x) (edgeEquiv hs π k) := by
  rw [head_eq_head_zero_add x, permReflect_add, head_eq_head_zero_add (permReflect s π x)]
  congr 1
  exact (head_zero_edgePerm hs π k).symm

/-! ### The instruction map permuting the cells of `[0, 1)` -/

/-- The cell `min ⌊D u⌋ (D - 1)` of the instruction `u`: the out-edge it selects at a vertex of degree `D`. -/
noncomputable def cellIdx (D : ℕ) (hD : 0 < D) (u : ℝ) : Fin D :=
  ⟨min ⌊(D : ℝ) * u⌋₊ (D - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hD Nat.one_pos)⟩

/-- The instruction map that moves the cell `k` of `[0, 1)` onto the cell `τ k` by a translation (and sends the
instructions outside `[0, 1)` to the middle of the cell `τ k`). -/
noncomputable def cellMap (D : ℕ) (hD : 0 < D) (τ : Equiv.Perm (Fin D)) (u : ℝ) : ℝ :=
  if u ∈ Set.Ico (0 : ℝ) 1 then u + (((τ (cellIdx D hD u) : ℕ) : ℝ) - ((cellIdx D hD u : ℕ) : ℝ)) / D
  else (((τ (cellIdx D hD u) : ℕ) : ℝ) + 1 / 2) / D

theorem measurable_cellIdx (D : ℕ) (hD : 0 < D) : Measurable (cellIdx D hD) := by
  refine measurable_to_countable' fun i => ?_
  have hm : Measurable fun u : ℝ => min ⌊(D : ℝ) * u⌋₊ (D - 1) :=
    Measurable.min (Nat.measurable_floor.comp (measurable_const.mul measurable_id)) measurable_const
  have hset : cellIdx D hD ⁻¹' {i} = (fun u : ℝ => min ⌊(D : ℝ) * u⌋₊ (D - 1)) ⁻¹' {(i : ℕ)} := by
    ext u
    simp [cellIdx, Fin.ext_iff]
  rw [hset]
  exact hm (measurableSet_singleton _)

theorem measurable_cellMap (D : ℕ) (hD : 0 < D) (τ : Equiv.Perm (Fin D)) : Measurable (cellMap D hD τ) := by
  have hc : Measurable (cellIdx D hD) := measurable_cellIdx D hD
  refine Measurable.ite measurableSet_Ico (measurable_id.add ?_) ?_
  · exact (measurable_of_countable (fun k : Fin D => (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D)).comp hc
  · exact (measurable_of_countable (fun k : Fin D => (((τ k : ℕ) : ℝ) + 1 / 2) / D)).comp hc

/-- The cell of `u ∈ [0, 1)` is `⌊D u⌋`. -/
theorem cellIdx_val_of_mem (D : ℕ) (hD : 0 < D) {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (cellIdx D hD u : ℕ) = ⌊(D : ℝ) * u⌋₊ := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hlt : ⌊(D : ℝ) * u⌋₊ < D := (Nat.floor_lt (mul_nonneg hDr.le hu.1)).2 (mul_lt_of_lt_one_right hDr hu.2)
  show min ⌊(D : ℝ) * u⌋₊ (D - 1) = ⌊(D : ℝ) * u⌋₊
  exact min_eq_left (by omega)

/-- The cell `k` of `[0, 1)` is the interval `[k/D, (k+1)/D)`. -/
theorem mem_cell_iff (D : ℕ) (hD : 0 < D) (k : Fin D) (u : ℝ) :
    u ∈ Set.Ico ((k : ℝ) / D) (((k : ℝ) + 1) / D) ↔ u ∈ Set.Ico (0 : ℝ) 1 ∧ cellIdx D hD u = k := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hk : (k : ℕ) < D := k.isLt
  constructor
  · rintro ⟨h1, h2⟩
    have hu0 : 0 ≤ u := le_trans (div_nonneg (Nat.cast_nonneg _) hDr.le) h1
    have hle : ((k : ℝ) + 1) / D ≤ 1 := (div_le_one hDr).2 (by exact_mod_cast Nat.succ_le_of_lt hk)
    have hu : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu0, lt_of_lt_of_le h2 hle⟩
    refine ⟨hu, Fin.ext ?_⟩
    rw [cellIdx_val_of_mem D hD hu]
    refine (Nat.floor_eq_iff (mul_nonneg hDr.le hu0)).2 ⟨?_, ?_⟩
    · have := (div_le_iff₀ hDr).1 h1; linarith
    · have := (lt_div_iff₀ hDr).1 h2; linarith
  · rintro ⟨hu, hc⟩
    have hval : ⌊(D : ℝ) * u⌋₊ = (k : ℕ) := by rw [← cellIdx_val_of_mem D hD hu, hc]
    obtain ⟨h1, h2⟩ := (Nat.floor_eq_iff (mul_nonneg hDr.le hu.1)).1 hval
    refine ⟨?_, ?_⟩
    · rw [div_le_iff₀ hDr]; linarith
    · rw [lt_div_iff₀ hDr]; linarith

/-- `cellMap` sends the cell `k` to the cell `τ k`: the out-edge selected by the image instruction is `τ` of the
out-edge selected by the instruction, for every instruction. -/
theorem cellIdx_cellMap (D : ℕ) (hD : 0 < D) (τ : Equiv.Perm (Fin D)) (u : ℝ) :
    cellIdx D hD (cellMap D hD τ u) = τ (cellIdx D hD u) := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set k := cellIdx D hD u with hk
  set j := τ k with hj
  have hjD : (j : ℕ) ≤ D - 1 := by have := j.isLt; omega
  -- `D · cellMap u ∈ [j, j + 1)`
  have hkey : (j : ℝ) ≤ D * cellMap D hD τ u ∧ D * cellMap D hD τ u < (j : ℝ) + 1 := by
    unfold cellMap
    rw [← hk, ← hj]
    split_ifs with hu
    · have hkv : (k : ℕ) = ⌊(D : ℝ) * u⌋₊ := cellIdx_val_of_mem D hD hu
      have h1 : ((k : ℕ) : ℝ) ≤ D * u := by rw [hkv]; exact Nat.floor_le (mul_nonneg hDr.le hu.1)
      have h2 : D * u < ((k : ℕ) : ℝ) + 1 := by rw [hkv]; exact Nat.lt_floor_add_one _
      have heq : (D : ℝ) * (u + (((j : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D) = D * u + ((j : ℕ) : ℝ) - ((k : ℕ) : ℝ) := by
        field_simp
        ring
      rw [heq]
      constructor <;> linarith
    · have heq : (D : ℝ) * ((((j : ℕ) : ℝ) + 1 / 2) / D) = ((j : ℕ) : ℝ) + 1 / 2 := by
        field_simp
      rw [heq]
      constructor <;> linarith
  have hnn : 0 ≤ (D : ℝ) * cellMap D hD τ u := le_trans (Nat.cast_nonneg _) hkey.1
  have hfl : ⌊(D : ℝ) * cellMap D hD τ u⌋₊ = (j : ℕ) := (Nat.floor_eq_iff hnn).2 hkey
  apply Fin.ext
  show min ⌊(D : ℝ) * cellMap D hD τ u⌋₊ (D - 1) = (j : ℕ)
  rw [hfl]
  exact min_eq_left hjD

/-- `cellMap` preserves the uniform law on `[0, 1)`: it translates the cell `k` onto the cell `τ k`. -/
theorem stepLaw_map_cellMap (D : ℕ) (hD : 0 < D) (τ : Equiv.Perm (Fin D)) :
    stepLaw.map (cellMap D hD τ) = stepLaw := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  let I : Fin D → Set ℝ := fun k => Set.Ico ((k : ℝ) / D) (((k : ℝ) + 1) / D)
  have hI : ∀ k, MeasurableSet (I k) := fun k => measurableSet_Ico
  have hU : Set.Ico (0 : ℝ) 1 = ⋃ k, I k := by
    ext u
    simp only [Set.mem_iUnion, I, mem_cell_iff D hD]
    exact ⟨fun hu => ⟨_, hu, rfl⟩, fun ⟨_, hu, _⟩ => hu⟩
  have hdisj : Pairwise (Function.onFun Disjoint I) := by
    intro k k' hkk'
    refine Set.disjoint_left.2 fun u hu hu' => hkk' ?_
    exact ((mem_cell_iff D hD k u).1 hu).2.symm.trans ((mem_cell_iff D hD k' u).1 hu').2
  -- on the cell `k`, `cellMap` is the translation by `c k`
  let c : Fin D → ℝ := fun k => (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D
  have hpre : ∀ (A : Set ℝ) (k : Fin D),
      cellMap D hD τ ⁻¹' A ∩ I k = (fun u => u + c k) ⁻¹' (A ∩ I (τ k)) := by
    intro A k
    ext u
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    have hshift : u + c k ∈ I (τ k) ↔ u ∈ I k := by
      simp only [I, Set.mem_Ico, c]
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · have : ((k : ℕ) : ℝ) / D = ((τ k : ℕ) : ℝ) / D - (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D := by ring
          rw [this]; linarith
        · have : (((k : ℕ) : ℝ) + 1) / D = (((τ k : ℕ) : ℝ) + 1) / D - (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D := by ring
          rw [this]; linarith
      · rintro ⟨h1, h2⟩
        constructor
        · have : ((τ k : ℕ) : ℝ) / D = ((k : ℕ) : ℝ) / D + (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D := by ring
          rw [this]; linarith
        · have : (((τ k : ℕ) : ℝ) + 1) / D = (((k : ℕ) : ℝ) + 1) / D + (((τ k : ℕ) : ℝ) - ((k : ℕ) : ℝ)) / D := by
            ring
          rw [this]; linarith
    constructor
    · rintro ⟨hA, hk⟩
      obtain ⟨hu, hcu⟩ := (mem_cell_iff D hD k u).1 hk
      have hmap : cellMap D hD τ u = u + c k := by
        unfold cellMap
        rw [if_pos hu, hcu]
      rw [← hmap]
      exact ⟨hA, hmap ▸ hshift.2 hk⟩
    · rintro ⟨hA, hk⟩
      have hk' := hshift.1 hk
      obtain ⟨hu, hcu⟩ := (mem_cell_iff D hD k u).1 hk'
      have hmap : cellMap D hD τ u = u + c k := by
        unfold cellMap
        rw [if_pos hu, hcu]
      exact ⟨hmap ▸ hA, hk'⟩
  ext A hA
  rw [Measure.map_apply (measurable_cellMap D hD τ) hA]
  unfold stepLaw
  rw [Measure.restrict_apply (measurable_cellMap D hD τ hA), Measure.restrict_apply hA, hU, Set.inter_iUnion,
    Set.inter_iUnion, measure_iUnion (fun k k' hkk' => (hdisj hkk').mono Set.inter_subset_right
      Set.inter_subset_right) fun k => (measurable_cellMap D hD τ hA).inter (hI k),
    measure_iUnion (fun k k' hkk' => (hdisj hkk').mono Set.inter_subset_right Set.inter_subset_right)
      fun k => hA.inter (hI k), tsum_fintype, tsum_fintype, ← Equiv.sum_comp τ (fun k => volume (A ∩ I k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpre A k, measure_preimage_add_right]

/-- `cellMap`, applied to each instruction, preserves the driver law. -/
theorem driverLaw_map_cellMap (D : ℕ) (hD : 0 < D) (τ : Equiv.Perm (Fin D)) :
    driverLaw.map (fun ω n => cellMap D hD τ (ω n)) = driverLaw := by
  unfold driverLaw
  rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => stepLaw) (fun _ => measurable_cellMap D hD τ),
    stepLaw_map_cellMap]

/-! ### The law of the walk under the symmetries -/

/-- If `σ` sends the out-edge `k` at `x` to the out-edge `τ k` at `σ x`, then the walk from `σ y` driven by the
instructions `cellMap τ (ω n)` is the image under `σ` of the walk from `y` driven by `ω`. -/
theorem walkPath_cellMap (hd : 0 < 2 * d) (σ : (Fin d → ℤ) → Fin d → ℤ) (τ : Equiv.Perm (Fin (2 * d)))
    (hσ : ∀ x k, σ ((zd d).head x k) = (zd d).head (σ x) (τ k)) (y : Fin d → ℤ) (ω : ℕ → ℝ) (n : ℕ) :
    (zd d).walkPath (σ y) (fun n => cellMap (2 * d) hd τ (ω n)) n = σ ((zd d).walkPath y ω n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (zd d).stepTo ((zd d).walkPath (σ y) (fun n => cellMap (2 * d) hd τ (ω n)) n) (cellMap (2 * d) hd τ (ω n)) =
      σ ((zd d).stepTo ((zd d).walkPath y ω n) (ω n))
    rw [ih]
    unfold Digraph.stepTo
    rw [dif_pos (show 0 < (zd d).deg (σ ((zd d).walkPath y ω n)) from hd),
      dif_pos (show 0 < (zd d).deg ((zd d).walkPath y ω n) from hd), hσ]
    congr 1
    exact cellIdx_cellMap (2 * d) hd τ (ω n)

/-- The probability that the walk from `σ y` lies in `B` is the probability that the image under `σ` of the walk from
`y` lies in `B`. -/
theorem driverLaw_walkPath_symm (hd : 0 < 2 * d) (σ : (Fin d → ℤ) → Fin d → ℤ) (τ : Equiv.Perm (Fin (2 * d)))
    (hσ : ∀ x k, σ ((zd d).head x k) = (zd d).head (σ x) (τ k)) (y : Fin d → ℤ) (B : Set (ℕ → Fin d → ℤ))
    (hB : MeasurableSet B) :
    driverLaw {ω | (zd d).walkPath (σ y) ω ∈ B} = driverLaw {ω | (fun n => σ ((zd d).walkPath y ω n)) ∈ B} := by
  have hΦ : Measurable fun (ω : ℕ → ℝ) n => cellMap (2 * d) hd τ (ω n) :=
    measurable_pi_lambda _ fun n => (measurable_cellMap (2 * d) hd τ).comp (measurable_pi_apply n)
  have hS : MeasurableSet {ω | (zd d).walkPath (σ y) ω ∈ B} := Digraph.measurable_walkPath (zd d) (σ y) hB
  calc driverLaw {ω | (zd d).walkPath (σ y) ω ∈ B}
      = (driverLaw.map fun (ω : ℕ → ℝ) n => cellMap (2 * d) hd τ (ω n)) {ω | (zd d).walkPath (σ y) ω ∈ B} := by
        rw [driverLaw_map_cellMap]
    _ = driverLaw ((fun (ω : ℕ → ℝ) n => cellMap (2 * d) hd τ (ω n)) ⁻¹' {ω | (zd d).walkPath (σ y) ω ∈ B}) :=
        Measure.map_apply hΦ hS
    _ = driverLaw {ω | (fun n => σ ((zd d).walkPath y ω n)) ∈ B} := by
        congr 1
        ext ω
        simp only [Set.mem_preimage, Set.mem_setOf_eq]
        rw [show (zd d).walkPath (σ y) (fun n => cellMap (2 * d) hd τ (ω n)) =
          fun n => σ ((zd d).walkPath y ω n) from funext (walkPath_cellMap hd σ τ hσ y ω)]

/-! ### The event of the lemma -/

/-- The paths that visit `𝒬(0, ρ)` by the time they first reach `ℤ^d ∖ O`: `τ_{𝒬(0,ρ)} < ∞` and
`τ_{𝒬(0,ρ)} ≤ τ_{ℤ^d∖O}` (lines 548-549). -/
def trenchEvent (d ρ : ℕ) (O : Set (Fin d → ℤ)) : Set (ℕ → Fin d → ℤ) :=
  {p | Digraph.hitTime ↑(zdCube d 0 ρ) p ≠ ⊤ ∧ Digraph.hitTime ↑(zdCube d 0 ρ) p ≤ Digraph.hitTime Oᶜ p}

theorem measurableSet_trenchEvent (d ρ : ℕ) (O : Set (Fin d → ℤ)) : MeasurableSet (trenchEvent d ρ O) := by
  have h1 := Digraph.measurable_hitTime (V := Fin d → ℤ) (↑(zdCube d 0 ρ) : Set (Fin d → ℤ))
  have h2 := Digraph.measurable_hitTime (V := Fin d → ℤ) Oᶜ
  have hset : trenchEvent d ρ O = (fun p => (Digraph.hitTime ↑(zdCube d 0 ρ) p, Digraph.hitTime Oᶜ p)) ⁻¹'
      {q : ℕ∞ × ℕ∞ | q.1 ≠ ⊤ ∧ q.1 ≤ q.2} := rfl
  rw [hset]
  exact (h1.prodMk h2) (Set.to_countable _).measurableSet

end LaplacianGrowth.IDLA.Trenches
