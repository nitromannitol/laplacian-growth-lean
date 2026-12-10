import LaplacianGrowth.Rotor.ExercisesCombLopsidedShape
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The comb with lopsided cyclic orders (`x.comb-lopsided`): the volume of `K` and the lattice-point count

`chapter-solutions.tex` (book pin `65beea4`), solution of `x.comb-lopsided`, lines 5428-5436.

* Lines 5428-5434: "In each orthant `K` is a simplex with intercepts `q_{j,s_j}⁻¹`, and summing their volumes over the
  `2^d` orthants gives `Leb(K) = (1/d!) ∏_j (q_{j,+}⁻¹ + q_{j,-}⁻¹)`." Here: `measure_eq_sum_orth` (the `2^d` orthants
  `orth s`, `s_j = +` iff `x_j > 0`), `lopK_inter_orth` (in the orthant `s`, `K` is the image of the piece of the
  `ℓ¹` ball under the diagonal map with entries `q_{j,s_j}⁻¹`), `volume_l1_orth` (each piece of the `ℓ¹` ball, a
  simplex with unit intercepts, has volume `1/d!`), and `volume_lopK`.
* Line 5435: "`#(tK ∩ ℤ^d) = Leb(K) t^d (1 + o(1))` by Riemann sums." FILL: the convergence of the Riemann sum is
  proved here for this `K`. The Riemann sum is the union of the unit cubes `x + [0,1)^d` over the lattice points of
  `tK`; it lies in `(t+d)K` and contains `(t-d)K` (`lattice_count_bounds`), whence the limit
  (`lattice_count_tendsto`).
-/

open MeasureTheory Filter Topology
open scoped Pointwise

namespace LaplacianGrowth

namespace CombLopsided

variable {d : ℕ}

/-! ### `F` on `ℝ^d` -/

/-- `F(y) = ∑_j q_{j,s_j} |y_j|` on `ℝ^d`, so that `K = {F ≤ 1}`. -/
noncomputable def lopFR (m : Fin d → Bool → ℕ) (y : Fin d → ℝ) : ℝ :=
  ∑ j, lopQ m j (decide (0 < y j)) * |y j|

theorem lopF_eq_lopFR (m : Fin d → Bool → ℕ) (x : Fin d → ℤ) : lopF m x = lopFR m (fun j => (x j : ℝ)) := by
  unfold lopF lopFR
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [decide_eq_decide.2 (Int.cast_pos (R := ℝ)).symm]

/-- Each coordinate term of `F` is `max(q_{j,+} u, -q_{j,-} u)`, so `F` is subadditive. -/
theorem lopFR_add_le (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val))
    (a b : Fin d → ℝ) : lopFR m (a + b) ≤ lopFR m a + lopFR m b := by
  unfold lopFR
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := (lopQ_bounds m hb j true).1
  have h2 := (lopQ_bounds m hb j false).1
  have key : ∀ u : ℝ, lopQ m j (decide (0 < u)) * |u| = max (lopQ m j true * u) (-(lopQ m j false * u)) := by
    intro u
    by_cases hu : 0 < u
    · rw [decide_eq_true hu, abs_of_pos hu, max_eq_left (by nlinarith)]
    · rw [decide_eq_false hu, abs_of_nonpos (not_lt.1 hu), max_eq_right (by nlinarith)]
      ring
  simp only [Pi.add_apply, key]
  refine max_le ?_ ?_
  · rw [mul_add]; exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · rw [mul_add, neg_add]; exact add_le_add (le_max_right _ _) (le_max_right _ _)

theorem lopFR_le_of_abs_le (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val))
    (z : Fin d → ℝ) (hz : ∀ j, |z j| ≤ 1) : lopFR m z ≤ d := by
  unfold lopFR
  calc ∑ j, lopQ m j (decide (0 < z j)) * |z j| ≤ ∑ _j : Fin d, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ =>
          mul_le_one₀ (lopQ_bounds m hb j _).2 (abs_nonneg _) (hz j)
    _ = d := by simp

/-- `y ∈ t K` (`t > 0`) exactly when `F(y) ≤ t` (solution line 5380: `{F ≤ t} = tK`). -/
theorem mem_smul_lopK (m : Fin d → Bool → ℕ) {t : ℝ} (ht : 0 < t) (y : Fin d → ℝ) :
    y ∈ t • lopK m ↔ lopFR m y ≤ t := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne']
  have e : ∀ j, lopQ m j (decide (0 < t⁻¹ * y j)) * |t⁻¹ * y j| = t⁻¹ * (lopQ m j (decide (0 < y j)) * |y j|) := by
    intro j
    rw [decide_eq_decide.2 (mul_pos_iff_of_pos_left (inv_pos.2 ht)), abs_mul, abs_of_pos (inv_pos.2 ht)]
    ring
  show ∑ j, lopQ m j (decide (0 < t⁻¹ * y j)) * |t⁻¹ * y j| ≤ 1 ↔ _
  simp only [e, ← Finset.mul_sum]
  rw [inv_mul_le_iff₀ ht, mul_one]
  rfl

/-! ### The `2^d` orthants -/

/-- The orthant of the sign pattern `s`: `y_j > 0` exactly when `s_j = +`. -/
def orth (s : Fin d → Bool) : Set (Fin d → ℝ) := {y | ∀ j, (0 < y j ↔ s j = true)}

/-- The closed orthant of the sign pattern `s`. -/
def corth (s : Fin d → Bool) : Set (Fin d → ℝ) := {y | ∀ j, if s j = true then 0 ≤ y j else y j ≤ 0}

/-- The `ℓ¹` ball `{∑_j |y_j| ≤ 1}`. -/
def l1Ball (d : ℕ) : Set (Fin d → ℝ) := {y | ∑ j, |y j| ≤ 1}

theorem measurableSet_orth (s : Fin d → Bool) : MeasurableSet (orth s) := by
  have : orth s = ⋂ j, {y : Fin d → ℝ | (0 < y j ↔ s j = true)} := by ext y; simp [orth]
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  cases h : s j
  · simp only [Bool.false_eq_true, iff_false]
    exact (measurableSet_lt measurable_const (measurable_pi_apply j)).compl
  · simp only [iff_true]
    exact measurableSet_lt measurable_const (measurable_pi_apply j)

theorem measurableSet_l1Ball (d : ℕ) : MeasurableSet (l1Ball d) :=
  measurableSet_le (continuous_finsetSum _ fun j _ => (continuous_apply j).abs).measurable measurable_const

/-- Solution lines 5429-5430: the volume of a set is the sum of the volumes of its parts in the `2^d` orthants. -/
theorem measure_eq_sum_orth (A : Set (Fin d → ℝ)) (hA : ∀ s, MeasurableSet (A ∩ orth s)) :
    volume A = ∑ s : Fin d → Bool, volume (A ∩ orth s) := by
  have hU : A = ⋃ s : Fin d → Bool, A ∩ orth s := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨fun j => decide (0 < y j), h, fun j => by simp⟩, fun ⟨_, h, _⟩ => h⟩
  conv_lhs => rw [hU]
  rw [measure_iUnion ?_ hA, tsum_fintype]
  intro s s' hss'
  show Disjoint (A ∩ orth s) (A ∩ orth s')
  refine Set.disjoint_left.2 fun y hy hy' => hss' (funext fun j => ?_)
  exact Bool.eq_iff_iff.2 ((hy.2 j).symm.trans (hy'.2 j))

/-! ### Diagonal linear maps -/

/-- The diagonal linear map with entries `w`. -/
noncomputable def diagMap (w : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := Matrix.toLin' (Matrix.diagonal w)

theorem diagMap_apply (w y : Fin d → ℝ) (j : Fin d) : diagMap w y j = w j * y j := by
  rw [diagMap, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

theorem volume_diag_preimage (w : Fin d → ℝ) (hw : ∀ j, w j ≠ 0) (S : Set (Fin d → ℝ)) :
    volume (diagMap w ⁻¹' S) = ENNReal.ofReal |(∏ j, w j)⁻¹| * volume S := by
  have hdet : LinearMap.det (diagMap w) = ∏ j, w j := by
    rw [diagMap, LinearMap.det_toLin', Matrix.det_diagonal]
  rw [MeasureTheory.Measure.addHaar_preimage_linearMap (μ := volume)
    (by rw [hdet]; exact Finset.prod_ne_zero_iff.2 fun j _ => hw j), hdet]

theorem measurableSet_diag_preimage (w : Fin d → ℝ) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (diagMap w ⁻¹' S) :=
  hS.preimage (LinearMap.continuous_of_finiteDimensional (diagMap w)).measurable

/-- Solution line 5428: in the orthant `s`, `K` is the preimage of the piece of the `ℓ¹` ball under the diagonal map
with entries `q_{j,s_j}`, i.e. its image under the map with entries `q_{j,s_j}⁻¹`: a simplex with intercepts
`q_{j,s_j}⁻¹`. -/
theorem lopK_inter_orth (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val))
    (s : Fin d → Bool) :
    lopK m ∩ orth s = diagMap (fun j => lopQ m j (s j)) ⁻¹' (l1Ball d ∩ orth s) := by
  have hq : ∀ j, 0 < lopQ m j (s j) := fun j => (lopQ_bounds m hb j (s j)).1
  have ha : ∀ j, |lopQ m j (s j)| = lopQ m j (s j) := fun j => abs_of_pos (hq j)
  have hpos : ∀ j (u : ℝ), (0 < lopQ m j (s j) * u ↔ 0 < u) := fun j u => mul_pos_iff_of_pos_left (hq j)
  ext y
  simp only [Set.mem_inter_iff, Set.mem_preimage, diagMap_apply, lopK, l1Ball, orth, Set.mem_setOf_eq, hpos,
    abs_mul, ha]
  constructor
  · rintro ⟨h1, h2⟩
    have e : ∀ j, decide (0 < y j) = s j := fun j => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (h2 j))
    simp only [e] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    have e : ∀ j, decide (0 < y j) = s j := fun j => Bool.eq_iff_iff.2 (decide_eq_true_iff.trans (h2 j))
    refine ⟨?_, h2⟩
    simp only [e]
    exact h1

/-! ### The simplex with unit intercepts -/

theorem volume_hyperplane (j : Fin d) : volume {y : Fin d → ℝ | y j = 0} = 0 := by
  have e : {y : Fin d → ℝ | y j = 0} = (LinearMap.ker (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ) : Set _) := by
    ext y; simp
  rw [e]
  refine MeasureTheory.Measure.addHaar_submodule volume _ fun h => ?_
  have : (Pi.single j (1 : ℝ) : Fin d → ℝ) ∈ LinearMap.ker (LinearMap.proj j : (Fin d → ℝ) →ₗ[ℝ] ℝ) := by
    rw [h]; trivial
  simp at this

/-- The open and closed orthant pieces of the `ℓ¹` ball differ by a null set (the coordinate hyperplanes). -/
theorem volume_l1_orth_eq_corth (s : Fin d → Bool) :
    volume (l1Ball d ∩ orth s) = volume (l1Ball d ∩ corth s) := by
  classical
  have hsub1 : l1Ball d ∩ orth s ⊆ l1Ball d ∩ corth s := by
    rintro y ⟨hB, hy⟩
    refine ⟨hB, fun j => ?_⟩
    cases h : s j
    · simp only [Bool.false_eq_true, if_false]
      have := (hy j).not.2 (by simp [h])
      exact not_lt.1 this
    · simp only [if_true]
      exact ((hy j).2 h).le
  have hsub2 : l1Ball d ∩ corth s ⊆ (l1Ball d ∩ orth s) ∪ ⋃ j, {y : Fin d → ℝ | y j = 0} := by
    rintro y ⟨hB, hy⟩
    by_cases hz : ∃ j, y j = 0
    · obtain ⟨j, hj⟩ := hz
      exact Or.inr (Set.mem_iUnion.2 ⟨j, hj⟩)
    · push Not at hz
      refine Or.inl ⟨hB, fun j => ?_⟩
      have hyj := hy j
      cases h : s j
      · simp only [h, Bool.false_eq_true, if_false] at hyj
        simp only [Bool.false_eq_true, iff_false, not_lt]
        exact hyj
      · simp only [h, if_true] at hyj
        simp only [iff_true]
        exact lt_of_le_of_ne hyj (hz j).symm
  refine le_antisymm (measure_mono hsub1) ((measure_mono hsub2).trans ?_)
  refine (measure_union_le _ _).trans ?_
  rw [measure_iUnion_null fun j => volume_hyperplane j, add_zero]

/-- The reflection `y_j ↦ ±y_j` (sign `+` where `s_j = +`) maps the positive closed orthant piece of the `ℓ¹` ball
onto the piece of the orthant `s`, and preserves volume. -/
theorem volume_l1_corth (s : Fin d → Bool) :
    volume (l1Ball d ∩ corth s) = volume (l1Ball d ∩ corth (fun _ => true)) := by
  set r : Fin d → ℝ := fun j => if s j = true then 1 else -1 with hr
  have hr1 : ∀ j, |r j| = 1 := fun j => by simp only [hr]; split_ifs <;> simp
  have hpre : diagMap r ⁻¹' (l1Ball d ∩ corth s) = l1Ball d ∩ corth (fun _ => true) := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage, diagMap_apply, l1Ball, corth, Set.mem_setOf_eq, abs_mul, hr1,
      one_mul, if_true]
    refine and_congr Iff.rfl (forall_congr' fun j => ?_)
    simp only [hr]
    cases s j <;> simp
  have hne : ∀ j, r j ≠ 0 := fun j => by
    intro h; have := hr1 j; rw [h, abs_zero] at this; exact zero_ne_one this
  have habs : |(∏ j, r j)⁻¹| = 1 := by
    rw [abs_inv, Finset.abs_prod, Finset.prod_eq_one fun j _ => hr1 j, inv_one]
  rw [← hpre, volume_diag_preimage r hne, habs, ENNReal.ofReal_one, one_mul]

theorem volume_l1Ball (hd : 1 ≤ d) : volume (l1Ball d) = ENNReal.ofReal (2 ^ d / (d.factorial : ℝ)) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have h := MeasureTheory.volume_sum_rpow_le (Fin d) (p := 1) le_rfl 1
  have hset : {x : Fin d → ℝ | (∑ i, |x i| ^ (1 : ℝ)) ^ (1 / (1 : ℝ)) ≤ 1} = l1Ball d := by
    ext x; simp [l1Ball]
  rw [hset] at h
  rw [h, Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul]
  simp only [div_one, one_add_one_eq_two, Real.Gamma_two, mul_one, Real.Gamma_nat_eq_factorial]

/-- Solution lines 5428-5429 (FILL: the book uses the volume `1/d!` without proof): the simplex
`{y ≥ 0, ∑ y_j ≤ 1}` (and so every orthant piece of the `ℓ¹` ball) has volume `1/d!`: the `2^d` pieces have the same
volume and together make up the `ℓ¹` ball, of volume `2^d/d!`. -/
theorem volume_l1_orth (hd : 1 ≤ d) (s : Fin d → Bool) :
    volume (l1Ball d ∩ orth s) = ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
  set S := volume (l1Ball d ∩ corth (fun _ : Fin d => true)) with hS
  have hall : ∀ s : Fin d → Bool, volume (l1Ball d ∩ orth s) = S := fun s => by
    rw [volume_l1_orth_eq_corth, volume_l1_corth]
  have e : ENNReal.ofReal (2 ^ d / (d.factorial : ℝ)) =
      ((2 ^ d : ℕ) : ENNReal) * ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hsum : ((2 ^ d : ℕ) : ENNReal) * S = ((2 ^ d : ℕ) : ENNReal) * ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
    rw [← e, ← volume_l1Ball hd,
      measure_eq_sum_orth (l1Ball d) fun s => (measurableSet_l1Ball d).inter (measurableSet_orth s)]
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul]
  have h0 : ((2 ^ d : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos (two_pos : (0 : ℕ) < 2) d).ne'
  rw [hall s]
  exact (ENNReal.mul_right_inj h0 (ENNReal.natCast_ne_top _)).1 hsum

/-! ### The volume of `K` -/

/-- Solution lines 5428-5434: `Leb(K) = (1/d!) ∏_j (q_{j,+}⁻¹ + q_{j,-}⁻¹)`. -/
theorem volume_lopK (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    volume (lopK m) = ENNReal.ofReal (1 / (d.factorial : ℝ) * ∏ j, ((lopQ m j true)⁻¹ + (lopQ m j false)⁻¹)) := by
  have hq : ∀ j b, 0 < lopQ m j b := fun j b => (lopQ_bounds m hb j b).1
  have hmeas : ∀ s, MeasurableSet (lopK m ∩ orth s) := fun s => by
    rw [lopK_inter_orth m hb s]
    exact measurableSet_diag_preimage _ ((measurableSet_l1Ball d).inter (measurableSet_orth s))
  have habs : ∀ s : Fin d → Bool, |(∏ j, lopQ m j (s j))⁻¹| = ∏ j, (lopQ m j (s j))⁻¹ := fun s => by
    rw [abs_of_pos (inv_pos.2 (Finset.prod_pos fun j _ => hq j (s j))), Finset.prod_inv_distrib]
  have hprod : ∑ s : Fin d → Bool, ∏ j, (lopQ m j (s j))⁻¹ = ∏ j, ((lopQ m j true)⁻¹ + (lopQ m j false)⁻¹) := by
    have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset Bool)) (fun j b => (lopQ m j b)⁻¹)
    rw [Fintype.piFinset_univ] at h
    rw [← h]
    exact Finset.prod_congr rfl fun j _ => Fintype.sum_bool _
  have hnn : ∀ s : Fin d → Bool, 0 ≤ ∏ j, (lopQ m j (s j))⁻¹ := fun s =>
    Finset.prod_nonneg fun j _ => (inv_pos.2 (hq j (s j))).le
  calc volume (lopK m) = ∑ s : Fin d → Bool, volume (lopK m ∩ orth s) := measure_eq_sum_orth _ hmeas
    _ = ∑ s : Fin d → Bool, ENNReal.ofReal (∏ j, (lopQ m j (s j))⁻¹) * ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [lopK_inter_orth m hb s, volume_diag_preimage _ (fun j => (hq j (s j)).ne'), habs s,
          volume_l1_orth hd s]
    _ = ENNReal.ofReal (∑ s : Fin d → Bool, ∏ j, (lopQ m j (s j))⁻¹) * ENNReal.ofReal (1 / (d.factorial : ℝ)) := by
        rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun s _ => hnn s]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun s _ => hnn s), hprod, mul_comm]

theorem volume_lopK_ne_top (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    volume (lopK m) ≠ ⊤ := by
  rw [volume_lopK hd m hb]; exact ENNReal.ofReal_ne_top

/-! ### The lattice-point count -/

/-- The unit cube `x + [0,1)^d` of a lattice point. -/
def cube (x : Fin d → ℤ) : Set (Fin d → ℝ) := Set.univ.pi fun j => Set.Ico (x j : ℝ) (x j + 1)

theorem volume_cube (x : Fin d → ℤ) : volume (cube x) = 1 := by
  rw [cube, Real.volume_pi_Ico (a := fun j => (x j : ℝ)) (b := fun j => (x j : ℝ) + 1)]
  simp

theorem measurableSet_cube (x : Fin d → ℤ) : MeasurableSet (cube x) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

theorem mem_cube_floor (z : Fin d → ℝ) : z ∈ cube (fun j => ⌊z j⌋) :=
  Set.mem_univ_pi.2 fun _ => ⟨Int.floor_le _, Int.lt_floor_add_one _⟩

theorem eq_of_mem_cube {x : Fin d → ℤ} {z : Fin d → ℝ} (h : z ∈ cube x) : x = fun j => ⌊z j⌋ :=
  funext fun j => ((Int.floor_eq_iff.2 (Set.mem_univ_pi.1 h j)).symm)

theorem lattice_finite (hd : 1 ≤ d) (m : Fin d → Bool → ℕ) (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val))
    (t : ℝ) : {x : Fin d → ℤ | lopF m x ≤ t}.Finite := by
  obtain ⟨c, hc0, hcF⟩ := lopF_bounds hd m hb
  refine (combBall_finite (t / c)).subset fun x hx => ?_
  rw [mem_combBall_iff, le_div_iff₀ hc0]
  have := (hcF x).1
  have hx' : lopF m x ≤ t := hx
  linarith

/-- Solution line 5435 (Riemann sums; FILL: the cube comparison is not in the book): for `t ≥ d`, the unit cubes of
the lattice points of `tK` are disjoint, lie in `(t+d)K` and cover `(t-d)K`, so `(t-d)^d Leb(K) ≤ #(tK ∩ ℤ^d) ≤ (t+d)^d Leb(K)`. -/
theorem lattice_count_bounds (hd : 1 ≤ d) (m : Fin d → Bool → ℕ)
    (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) (t : ℝ) (ht : (d : ℝ) ≤ t) :
    (t - d) ^ d * (volume (lopK m)).toReal ≤ ({x : Fin d → ℤ | lopF m x ≤ t}.ncard : ℝ) ∧
      ({x : Fin d → ℤ | lopF m x ≤ t}.ncard : ℝ) ≤ (t + d) ^ d * (volume (lopK m)).toReal := by
  classical
  have hfin := lattice_finite hd m hb t
  set T := hfin.toFinset with hT
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hV := volume_lopK_ne_top hd m hb
  have hcard : ({x : Fin d → ℤ | lopF m x ≤ t}.ncard : ℝ) = (volume (⋃ x ∈ T, cube x)).toReal := by
    rw [measure_biUnion_finset ?_ fun x _ => measurableSet_cube x]
    · simp only [volume_cube, Finset.sum_const, nsmul_eq_mul, mul_one, ENNReal.toReal_natCast]
      rw [Set.ncard_eq_toFinset_card _ hfin]
    · intro x _ x' _ hxx'
      refine Set.disjoint_left.2 fun z hz hz' => hxx' ?_
      rw [eq_of_mem_cube hz, eq_of_mem_cube hz']
  have hmemT : ∀ x, x ∈ T ↔ lopF m x ≤ t := fun x => by rw [hT, Set.Finite.mem_toFinset]; rfl
  have hvol : ∀ r : ℝ, 0 ≤ r → (volume (r • lopK m)).toReal = r ^ d * (volume (lopK m)).toReal := by
    intro r hr
    rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume hr, Module.finrank_fin_fun, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hU : volume (⋃ x ∈ T, cube x) ≠ ⊤ := by
    rw [measure_biUnion_finset ?_ fun x _ => measurableSet_cube x]
    · simp [volume_cube]
    · intro x _ x' _ hxx'
      refine Set.disjoint_left.2 fun z hz hz' => hxx' ?_
      rw [eq_of_mem_cube hz, eq_of_mem_cube hz']
  constructor
  · -- `(t-d)K ⊆ ⋃ cubes`
    rcases ht.lt_or_eq with hlt | heq
    · have hsub : (t - d) • lopK m ⊆ ⋃ x ∈ T, cube x := by
        intro z hz
        rw [mem_smul_lopK m (by linarith)] at hz
        refine Set.mem_iUnion₂.2 ⟨fun j => ⌊z j⌋, (hmemT _).2 ?_, mem_cube_floor z⟩
        rw [lopF_eq_lopFR]
        have hsplit : (fun j => ((⌊z j⌋ : ℤ) : ℝ)) = z + (fun j => ((⌊z j⌋ : ℤ) : ℝ) - z j) := by
          funext j; simp
        rw [hsplit]
        have h1 := lopFR_add_le m hb z (fun j => ((⌊z j⌋ : ℤ) : ℝ) - z j)
        have h2 := lopFR_le_of_abs_le m hb (fun j => ((⌊z j⌋ : ℤ) : ℝ) - z j) fun j => by
          rw [abs_le]
          constructor <;> linarith [Int.floor_le (z j), Int.lt_floor_add_one (z j)]
        linarith
      rw [hcard, ← hvol (t - d) (by linarith)]
      exact ENNReal.toReal_mono hU (measure_mono hsub)
    · rw [← heq, sub_self, zero_pow (by omega), zero_mul]
      exact Nat.cast_nonneg _
  · -- `⋃ cubes ⊆ (t+d)K`
    have hsub : (⋃ x ∈ T, cube x) ⊆ (t + d) • lopK m := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.1 hz
      rw [mem_smul_lopK m (by linarith)]
      have hsplit : z = (fun j => (x j : ℝ)) + (z - fun j => (x j : ℝ)) := by abel
      rw [hsplit]
      have h1 := lopFR_add_le m hb (fun j => (x j : ℝ)) (z - fun j => (x j : ℝ))
      have h2 := lopFR_le_of_abs_le m hb (z - fun j => (x j : ℝ)) fun j => by
        have := Set.mem_univ_pi.1 hzx j
        simp only [Pi.sub_apply]
        rw [abs_le]
        constructor <;> linarith [this.1, this.2]
      have h3 : lopFR m (fun j => (x j : ℝ)) ≤ t := by rw [← lopF_eq_lopFR]; exact (hmemT x).1 hx
      linarith
    rw [hcard, ← hvol (t + d) (by linarith)]
    have htop : volume ((t + d) • lopK m) ≠ ⊤ := by
      rw [MeasureTheory.Measure.addHaar_smul_of_nonneg volume (by linarith)]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV
    exact ENNReal.toReal_mono htop (measure_mono hsub)

/-- Solution line 5435: `#(tK ∩ ℤ^d) = Leb(K) t^d (1 + o(1))` (FILL: from `lattice_count_bounds`). -/
theorem lattice_count_tendsto (hd : 1 ≤ d) (m : Fin d → Bool → ℕ)
    (hb : ∀ j s, 1 ≤ m j s ∧ m j s < 2 * (d - j.val)) :
    Tendsto (fun t : ℝ => ({x : Fin d → ℤ | lopF m x ≤ t}.ncard : ℝ) / t ^ d) atTop
      (𝓝 (volume (lopK m)).toReal) := by
  set V := (volume (lopK m)).toReal with hVdef
  have h0 : Tendsto (fun t : ℝ => (d : ℝ) / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hlo : Tendsto (fun t : ℝ => (1 - (d : ℝ) / t) ^ d * V) atTop (𝓝 V) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).pow d |>.mul_const V
    simpa using h
  have hhi : Tendsto (fun t : ℝ => (1 + (d : ℝ) / t) ^ d * V) atTop (𝓝 V) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow d |>.mul_const V
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop (d : ℝ), eventually_gt_atTop (0 : ℝ)] with t ht ht0
    have h := (lattice_count_bounds hd m hb t ht).1
    rw [le_div_iff₀ (pow_pos ht0 d)]
    have e : (1 - (d : ℝ) / t) ^ d * V * t ^ d = (t - d) ^ d * V := by
      rw [mul_right_comm, ← mul_pow, sub_mul, one_mul, div_mul_cancel₀ _ ht0.ne']
    rw [e]; exact h
  · filter_upwards [eventually_ge_atTop (d : ℝ), eventually_gt_atTop (0 : ℝ)] with t ht ht0
    have h := (lattice_count_bounds hd m hb t ht).2
    rw [div_le_iff₀ (pow_pos ht0 d)]
    have e : (1 + (d : ℝ) / t) ^ d * V * t ^ d = (t + d) ^ d * V := by
      rw [mul_right_comm, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ ht0.ne']
    rw [e]; exact h

end CombLopsided

end LaplacianGrowth
