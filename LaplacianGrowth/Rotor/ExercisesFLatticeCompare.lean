import LaplacianGrowth.Rotor.ExercisesFLatticeMirror
import LaplacianGrowth.Rotor.ExercisesFLatticeCylinder
import LaplacianGrowth.Rotor.ExercisesFLatticeQuant

/-!
# Uniform rotor walk on the `F`-lattice: the comparison of the cylinder with the plane, and the no-return bound

Exercise `x.f-lattice-no-return`, `chapter-rotor-basic.tex` lines 2505-2518; solution `chapter-solutions.tex` (book `65beea4`), lines
5301-5311 ("S"), the third paragraph:

> Label the columns `-(t-1), …, t-1`. During its first `t-1` steps a path from `(0,0)` cannot reach the top or wrap
> around the cylinder (either takes at least `t` steps). With the same mirrors, the walk in the plane therefore follows
> this path until time `t-1` or until it returns to the line `{y = 0}`. On the event that `(0,0)` is joined to a top end,
> the path stays above the bottom during these steps, so the walk in the plane avoids `0` at the times `1, …, t-1`, hence
> `ℙ{u_t(0) = 1} ≥ 1/(2t-1)`.

* `cylMirrors` (S 5301): the plane mirrors placed on the cylinder, column `c` labelled by `c.valMinAbs ∈ [-(t-1), t-1]`;
  `percHalf_map_cyl`: they are independent with both orientations equally likely (`uniformMirrors`, FILL).
* `valMinAbs_cast`, `mirror_cylMirrors`: with the same mirrors (S 5303-5304).
* `cyl_follows` (S 5301-5305): until time `t - 1`, and while the cylinder path has not reached an end, the cylinder path
  is the projection of the walk in the plane (no wrap-around: `|x| ≤ i` after `i` steps).
* `le_hit_of_top` (S 5301-5303): a path from `(0,0)` that reaches the top takes at least `t - 1` darts before its last one
  (z24's `row_head_path_le`).
* `avoid_of_top` (S 5305-5307): on the event that `(0,0)` is joined to a top end, the walk in the plane avoids `0` at the
  times `1, …, t - 1`.
* `plane_bound`, `noReturnBound` (S 5307-5311): `ℙ{u_t(0) = 1} ≥ 1/(2t-1)` (with z23's `prob_noReturn_eq_north` and z24's
  `cylinder_bound_uniform`).
-/

open MeasureTheory

namespace LaplacianGrowth.ExercisesFLattice

open Digraph Cylinder

/-! ### The plane mirrors on the cylinder -/

/-- S 5301: the mirrors of the plane on the cylinder with `n` columns and height `h`; the column `c` is labelled by
`c.valMinAbs`, which for `n = 2t - 1` runs over `-(t-1), …, t-1`, and the vertex `(c, i)` of `Cyl` is at height `i + 1`. -/
def cylMirrors (n h : ℕ) (m : (Fin 2 → ℤ) → Bool) : Config n h :=
  fun q => m ![q.1.valMinAbs, (q.2 : ℤ) + 1]

/-- The projection of the plane on the cylinder. -/
def proj (n : ℕ) (p : Fin 2 → ℤ) : ZMod n × ℤ := ((p 0 : ZMod n), p 1)

variable {n : ℕ}

/-- The columns `-(t-1), …, t-1`: for `n = 2t - 1`, `|x| ≤ t - 1` is recovered from its class mod `n`. -/
theorem valMinAbs_cast [NeZero n] {t : ℕ} (hn : n = 2 * t - 1) (ht : 1 ≤ t) {x : ℤ} (hx : |x| ≤ (t : ℤ) - 1) :
    ((x : ZMod n)).valMinAbs = x := by
  have hnz : (n : ℤ) = 2 * t - 1 := by rw [hn]; push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * t)]; ring
  rw [ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_, ?_⟩ <;> · rw [abs_le] at hx; omega

/-- S 5303-5304, "with the same mirrors": at an interior vertex of a column `|x| ≤ t - 1`, the mirror of the cylinder is
the mirror of the plane. -/
theorem mirror_cylMirrors [NeZero n] {t : ℕ} (hn : n = 2 * t - 1) (ht : 1 ≤ t) (m : (Fin 2 → ℤ) → Bool)
    {p : Fin 2 → ℤ} (hx : |p 0| ≤ (t : ℤ) - 1) (h1 : 1 ≤ p 1) (h2 : p 1 < t) :
    mirror (cylMirrors n t m) (proj n p) = m p := by
  unfold mirror
  rw [dif_pos ⟨h1, h2⟩]
  simp only [cylMirrors, proj]
  congr 1
  funext i
  fin_cases i
  · simp [valMinAbs_cast hn ht hx]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    omega

/-- The law of the plane mirrors on the cylinder (FILL): independent, both orientations equally likely, i.e. the uniform
law `uniformMirrors` of z24 (`cylMirrors` reads the fair coins at the distinct sites `(c.valMinAbs, i + 1)`). -/
theorem percHalf_map_cyl [NeZero n] (h : ℕ) : percHalf.map (cylMirrors n h) = uniformMirrors n h := by
  classical
  have hmeas : Measurable (cylMirrors n h) := measurable_pi_lambda _ fun q => measurable_pi_apply _
  let emb : Cyl n h → (Fin 2 → ℤ) := fun q => ![q.1.valMinAbs, (q.2 : ℤ) + 1]
  have hinj : Function.Injective emb := by
    intro q q' hq
    have h0 := congrFun hq 0
    have h1 := congrFun hq 1
    simp only [emb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    exact Prod.ext (ZMod.valMinAbs_inj.1 h0) (Fin.ext (by omega))
  refine Measure.ext_of_singleton fun c => ?_
  rw [Measure.map_apply hmeas (measurableSet_singleton c)]
  have hset : cylMirrors n h ⁻¹' {c} =
      Set.pi ↑(Finset.univ.image emb) (fun v => {Function.extend emb c (fun _ => false) v}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_image, Finset.coe_univ,
      Set.image_univ]
    constructor
    · rintro rfl v ⟨q, rfl⟩
      rw [hinj.extend_apply]
      rfl
    · intro hω
      funext q
      have := hω (emb q) ⟨q, rfl⟩
      rwa [hinj.extend_apply] at this
  rw [hset, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Finset.prod_image (fun x _ y _ hxy => hinj hxy)]
  simp only [bernoulliLaw_half_singleton, Finset.prod_const, Finset.card_univ]
  unfold uniformMirrors
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, ENNReal.inv_pow]
  rfl

/-! ### The comparison -/

/-- The plane walk among the mirrors `m` leaving `0` northward: state (position, direction of the next step). -/
def planeState (m : (Fin 2 → ℤ) → Bool) (i : ℕ) : (Fin 2 → ℤ) × (Fin 2 → ℤ) := (planeStep m)^[i] (0, north)

theorem dir_abs_le : ∀ d ∈ dirs, |d 0| ≤ 1 := by decide

theorem head_proj (p d : Fin 2 → ℤ) : Cylinder.head ((proj n p, d) : Dart n) = proj n (p + d) := by
  simp [Cylinder.head, move, proj]

/-- S 5301-5305: during its first `t - 1` steps, and while the path from `(0,0)` has not reached an end, the path on the
cylinder is the projection of the walk in the plane, and the plane walk has not wrapped around (`|x| ≤ i`). -/
theorem cyl_follows [NeZero n] {t : ℕ} (hn : n = 2 * t - 1) (ht : 1 ≤ t) (m : (Fin 2 → ℤ) → Bool) :
    ∀ i, i ≤ t - 1 → i ≤ hit (cylMirrors n t m) (0, false) →
      path (cylMirrors n t m) (start t (0, false)) i = (proj n (planeState m i).1, (planeState m i).2) ∧
        |(planeState m i).1 0| ≤ i ∧ (planeState m i).2 ∈ dirs := by
  intro i
  induction i with
  | zero =>
    intro _ _
    refine ⟨?_, by simp [planeState], by simp [planeState, north, dirs]⟩
    simp [path_zero, start, planeState, proj, north]
  | succ i ih =>
    intro hi hhit
    obtain ⟨hp, hx, hd⟩ := ih (by omega) (by omega)
    set p := (planeState m i).1
    set δ := (planeState m i).2
    have hS : planeState m (i + 1) = (p + δ, reflectAlong (m (p + δ)) δ) := by
      simp only [planeState, Function.iterate_succ_apply']
      rfl
    have hint := hit_min (cylMirrors n t m) (0, false) i (by omega)
    rw [hp, head_proj] at hint
    have hδ := dir_abs_le δ hd
    have hx' : |(p + δ) 0| ≤ (t : ℤ) - 1 := by
      simp only [Pi.add_apply]
      have := abs_add_le (p 0) (δ 0)
      have : (i : ℤ) + 1 ≤ (t : ℤ) - 1 := by omega
      linarith
    refine ⟨?_, ?_, ?_⟩
    · rw [path_succ, hp, hS]
      simp only [next, head_proj]
      rw [mirror_cylMirrors hn ht m hx' hint.1 hint.2]
    · rw [hS]
      simp only [Pi.add_apply]
      have := abs_add_le (p 0) (δ 0)
      push_cast
      linarith
    · rw [hS]
      exact reflect_mem _ _ hd

/-- S 5301-5303: a path from `(0,0)` that is joined to a top end takes at least `t - 1` darts before its last one
(the height grows by at most `1` per step, z24's `row_head_path_le`). -/
theorem le_hit_of_top [NeZero n] {t : ℕ} (c : Config n t) (htop : (partner c (0, false)).2 = true) :
    t - 1 ≤ hit c (0, false) := by
  have h1 : (head (path c (start t (0, false)) (hit c (0, false)))).2 = t := by
    simpa [partner, endOf] using htop
  have h2 := row_head_path_le c 0 (hit c (0, false))
  omega

/-- S 5305-5307: on the event that `(0,0)` is joined to a top end, the path stays above the bottom during the first
`t - 1` steps, so the walk in the plane avoids `0` at the times `1, …, t - 1`. -/
theorem avoid_of_top [NeZero n] {t : ℕ} (hn : n = 2 * t - 1) (ht : 1 ≤ t) (m : (Fin 2 → ℤ) → Bool)
    (htop : (partner (cylMirrors n t m) (0, false)).2 = true) : m ∈ avoidSet north t := by
  intro r hr1 hrt
  have hhit := le_hit_of_top (cylMirrors n t m) htop
  obtain ⟨hp, -, -⟩ := cyl_follows hn ht m (r - 1) (by omega) (by omega)
  have hint := hit_min (cylMirrors n t m) (0, false) (r - 1) (by omega)
  rw [hp, head_proj] at hint
  have hr : planePath m north r = (planeState m (r - 1)).1 + (planeState m (r - 1)).2 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [planePath, planeState, Nat.add_sub_cancel, Function.iterate_succ_apply']
    rfl
  intro h0
  have := hint.1
  simp only [proj] at this
  rw [← hr, h0] at this
  simp at this

/-- S 5307-5311: `ℙ{the walk in the plane leaving `0` northward avoids `0` at the times `1, …, t-1`} ≥ 1/(2t-1)`. -/
theorem plane_bound (t : ℕ) (ht : 2 ≤ t) :
    ENNReal.ofReal (1 / (2 * (t : ℝ) - 1)) ≤ percHalf (avoidSet north t) := by
  haveI : NeZero (2 * t - 1) := ⟨by omega⟩
  have hmeas : Measurable (cylMirrors (2 * t - 1) t) := measurable_pi_lambda _ fun q => measurable_pi_apply _
  calc ENNReal.ofReal (1 / (2 * (t : ℝ) - 1))
      ≤ uniformMirrors (2 * t - 1) t {c | (partner c (0, false)).2 = true} :=
        cylinder_bound_uniform t ht rfl
    _ = percHalf (cylMirrors (2 * t - 1) t ⁻¹' {c | (partner c (0, false)).2 = true}) := by
        rw [← percHalf_map_cyl, Measure.map_apply hmeas (Set.toFinite _).measurableSet]
    _ ≤ percHalf (avoidSet north t) :=
        measure_mono fun m hm => avoid_of_top rfl (by omega) m hm

/-- The bound of the exercise (S 5278-5311): `ℙ{u_t(0) = 1} ≥ 1/(2t-1)` for every integer `t ≥ 2`. -/
theorem noReturnBound : NoReturnBound := fun t ht => by
  rw [prob_noReturn_eq_north (by omega)]
  exact plane_bound t ht

end LaplacianGrowth.ExercisesFLattice
