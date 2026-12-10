import LaplacianGrowth.Potential.GreenZd
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Limits of sets of points of the lattices `r⁻¹ℤ^d`

Library lemmas for the exercise `x.limitdeterminesclosure` of `chapter-guided-tour.tex` (book pin `65beea4`; the
solution is `chapter-solutions.tex`, lines 112-123, cited below as "solution"). The convergence `D_r → Ω` of the
exercise is written out here by its two clauses, for sets `D r` of points of `ℝ^d = EucSpace d`:

* inner clause: for all `ε > 0` and all sufficiently large `r`, `D r` contains every point `x` of `r⁻¹ℤ^d`
  (`latticeDelta d r⁻¹`) whose closed ball of radius `ε` is contained in `Ω`;
* outer clause: for all `ε > 0` and all sufficiently large `r`, every point of `D r` lies at distance less than `ε`
  from `Ω`.
-/

namespace LaplacianGrowth.LatticeSetLimit

/-- The Euclidean norm of a vector of `ℝ^d` all of whose coordinates are at most `c` in absolute value is at most
`d c` (a crude bound, enough for rounding; FILL for solution line 115, "rounding the coordinates of `x` gives a point
`x_r` with `|x_r - x| < ε`"). -/
theorem norm_le_card_mul {d : ℕ} (v : EucSpace d) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, |v i| ≤ c) : ‖v‖ ≤ d * c := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : ∑ i : Fin d, ‖v i‖ ^ 2 ≤ ∑ _i : Fin d, c ^ 2 :=
    Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have h2 : ∑ _i : Fin d, c ^ 2 = d * c ^ 2 := by simp
  have h3 : (d : ℝ) ≤ (d : ℝ) * d := by exact_mod_cast Nat.le_mul_self d
  calc ∑ i : Fin d, ‖v i‖ ^ 2 ≤ d * c ^ 2 := h1.trans_eq h2
    _ ≤ d * d * c ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg c)
    _ = (d * c) ^ 2 := by ring

/-- Solution lines 114-115: for large `r`, rounding the coordinates of `x` gives a point `x_r ∈ r⁻¹ℤ^d` with
`|x_r - x| < ε`. The point is `x_r = (r⁻¹ round(r x_i))_i`, each coordinate within `r⁻¹/2` of that of `x`. -/
theorem exists_latticeDelta_dist_lt {d : ℕ} (x : EucSpace d) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r → ∃ y ∈ latticeDelta d r⁻¹, dist y x < ε := by
  refine ⟨d / ε + 1, fun r hR hr => ?_⟩
  have hr0 : 0 < r := by linarith
  refine ⟨WithLp.toLp 2 fun i => r⁻¹ * (round (r * x i) : ℝ), fun i => ⟨round (r * x i), rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hc : ∀ i, |(WithLp.toLp 2 (fun i => r⁻¹ * (round (r * x i) : ℝ)) - x) i| ≤ r⁻¹ / 2 := by
    intro i
    have h1 : (WithLp.toLp 2 (fun i => r⁻¹ * (round (r * x i) : ℝ)) - x) i =
        r⁻¹ * ((round (r * x i) : ℝ) - r * x i) := by
      rw [PiLp.sub_apply, PiLp.toLp_apply, mul_sub, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
    rw [h1, abs_mul, abs_of_pos (inv_pos.2 hr0)]
    have h2 := abs_sub_round (r * x i)
    rw [abs_sub_comm] at h2
    calc r⁻¹ * |(round (r * x i) : ℝ) - r * x i| ≤ r⁻¹ * (1 / 2) :=
          mul_le_mul_of_nonneg_left h2 (inv_pos.2 hr0).le
      _ = r⁻¹ / 2 := by ring
  have hdr : (d : ℝ) < r * ε := by
    have h3 : (d : ℝ) / ε < r := by linarith
    exact (div_lt_iff₀ hε).1 h3
  calc ‖WithLp.toLp 2 (fun i => r⁻¹ * (round (r * x i) : ℝ)) - x‖ ≤ d * (r⁻¹ / 2) :=
        norm_le_card_mul _ (by positivity) hc
    _ = d / (2 * r) := by ring
    _ < ε := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hε hr0]

/-- Solution lines 113-121: if `Ω₁` is open, the sets `D r` satisfy the inner clause of `D_r → Ω₁` and the outer
clause of `D_r → Ω₂`, then `Ω₁ ⊂ closure Ω₂`. Let `x ∈ Ω₁` and `δ > 0`, choose `ε ∈ (0, δ/2)` with the closed ball
`B(x, 2ε) ⊂ Ω₁`; for large `r` the rounded point `x_r` has `|x_r - x| < ε`, so `B(x_r, ε) ⊂ Ω₁` and `x_r ∈ D r`; then
there is `y ∈ Ω₂` with `|y - x_r| < ε`, hence `|y - x| < 2ε < δ`. -/
theorem subset_closure_of_limits {d : ℕ} {D : ℝ → Set (EucSpace d)} {Ω₁ Ω₂ : Set (EucSpace d)} (h₁ : IsOpen Ω₁)
    (hin : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
      ∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ Ω₁ → x ∈ D r)
    (hout : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r → ∀ x ∈ D r, ∃ y ∈ Ω₂, dist x y < ε) :
    Ω₁ ⊆ closure Ω₂ := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 h₁ x hx
  obtain ⟨ε, hε, hερ, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε < ρ ∧ 2 * ε < δ :=
    ⟨min ρ δ / 3, by have := lt_min hρ hδ; linarith,
      by have := lt_min hρ hδ; have := min_le_left ρ δ; linarith,
      by have := lt_min hρ hδ; have := min_le_right ρ δ; linarith⟩
  have hcb : Metric.closedBall x (2 * ε) ⊆ Ω₁ := fun z hz =>
    hball (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hz) hερ))
  obtain ⟨R₀, hR₀⟩ := exists_latticeDelta_dist_lt x hε
  obtain ⟨R₁, hR₁⟩ := hin ε hε
  obtain ⟨R₂, hR₂⟩ := hout ε hε
  have h0 : R₀ ≤ max (max R₀ R₁) (max R₂ 1) := (le_max_left _ _).trans (le_max_left _ _)
  have h1 : R₁ ≤ max (max R₀ R₁) (max R₂ 1) := (le_max_right _ _).trans (le_max_left _ _)
  have h2 : R₂ ≤ max (max R₀ R₁) (max R₂ 1) := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : (1 : ℝ) ≤ max (max R₀ R₁) (max R₂ 1) := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨xr, hxr, hd⟩ := hR₀ _ h0 h3
  have hxD : xr ∈ D (max (max R₀ R₁) (max R₂ 1)) := by
    refine hR₁ _ h1 h3 xr hxr fun z hz => hcb ?_
    rw [Metric.mem_closedBall]
    have hz' : dist z xr ≤ ε := Metric.mem_closedBall.1 hz
    calc dist z x ≤ dist z xr + dist xr x := dist_triangle _ _ _
      _ ≤ 2 * ε := by linarith
  obtain ⟨y, hy, hyd⟩ := hR₂ _ h2 h3 xr hxD
  refine ⟨y, hy, ?_⟩
  calc dist x y ≤ dist x xr + dist xr y := dist_triangle _ _ _
    _ < δ := by rw [dist_comm x xr]; linarith

/-- FILL (the second claim of the exercise, `chapter-guided-tour.tex` lines 576-579, which the solution omits): every
point of the open unit disk of `ℝ²` lies at distance less than `ε` from the disk with the segment `[0,1) × {0}`
removed. A point `x` of the disk with `x_2 ≠ 0` is in the slit disk; otherwise move `x` by `t` in the second
coordinate, with `0 < t < ε` and `|x| + t < 1`. -/
theorem exists_mem_slitDisk_dist_lt {x : EucSpace 2} (hx : x ∈ Metric.ball (0 : EucSpace 2) 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ y ∈ Metric.ball (0 : EucSpace 2) 1 \ {z : EucSpace 2 | 0 ≤ z 0 ∧ z 0 < 1 ∧ z 1 = 0}, dist x y < ε := by
  by_cases hx1 : x 1 = 0
  · have hn : ‖x‖ < 1 := by
      rw [Metric.mem_ball, dist_zero_right] at hx
      exact hx
    obtain ⟨t, ht0, htε, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ ‖x‖ + t < 1 :=
      ⟨min ε (1 - ‖x‖) / 2, by have := lt_min hε (sub_pos.2 hn); linarith,
        by have := min_le_left ε (1 - ‖x‖); have := lt_min hε (sub_pos.2 hn); linarith,
        by have := min_le_right ε (1 - ‖x‖); have := lt_min hε (sub_pos.2 hn); linarith⟩
    have hen : ‖t • (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : EucSpace 2)‖ = t := by
      rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg ht0.le, norm_one, mul_one]
    refine ⟨x + t • (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : EucSpace 2), ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_zero_right]
      calc ‖x + t • (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : EucSpace 2)‖
          ≤ ‖x‖ + ‖t • (PiLp.single 2 (1 : Fin 2) (1 : ℝ) : EucSpace 2)‖ := norm_add_le _ _
        _ < 1 := by rw [hen]; exact ht1
    · rintro ⟨-, -, h⟩
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same, hx1, zero_add, smul_eq_mul, mul_one] at h
      exact ht0.ne' h
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hen]
      exact htε
  · exact ⟨x, ⟨hx, fun h => hx1 h.2.2⟩, by rw [dist_self]; exact hε⟩

/-- The open unit disk of `ℝ²` with the segment `[0,1) × {0}` removed is open (so it is an admissible limit in the
exercise): it is the disk minus the closed half-line `[0,∞) × {0}`. -/
theorem isOpen_slitDisk :
    IsOpen (Metric.ball (0 : EucSpace 2) 1 \ {z : EucSpace 2 | 0 ≤ z 0 ∧ z 0 < 1 ∧ z 1 = 0}) := by
  have h : Metric.ball (0 : EucSpace 2) 1 \ {z : EucSpace 2 | 0 ≤ z 0 ∧ z 0 < 1 ∧ z 1 = 0} =
      Metric.ball (0 : EucSpace 2) 1 \ ({z : EucSpace 2 | 0 ≤ z 0} ∩ {z : EucSpace 2 | z 1 = 0}) := by
    ext z
    simp only [Set.mem_sdiff, Set.mem_setOf_eq, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right]
    refine and_congr_right fun hz => not_congr ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    have h0 := PiLp.norm_apply_le z 0
    rw [Real.norm_eq_abs] at h0
    linarith [le_abs_self (z 0)]
  rw [h]
  have c0 : Continuous fun z : EucSpace 2 => z 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have c1 : Continuous fun z : EucSpace 2 => z 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  exact Metric.isOpen_ball.sdiff ((isClosed_le continuous_const c0).inter (isClosed_eq c1 continuous_const))

/-- The open unit disk of `ℝ²` with the segment `[0,1) × {0}` removed is not the disk: the origin is in the disk and
on the segment (so the two limits of the exercise are different sets). -/
theorem slitDisk_ne_disk :
    Metric.ball (0 : EucSpace 2) 1 \ {z : EucSpace 2 | 0 ≤ z 0 ∧ z 0 < 1 ∧ z 1 = 0} ≠
      Metric.ball (0 : EucSpace 2) 1 := by
  intro h
  have h0 : (0 : EucSpace 2) ∈ Metric.ball (0 : EucSpace 2) 1 := Metric.mem_ball_self one_pos
  rw [← h] at h0
  exact h0.2 ⟨by simp, by simp, by simp⟩

/-- Sanity (`Statement.LatticeSetsConverge`, written out): for every set `Ω`, the points of `r⁻¹ℤ^d` in `Ω` converge
to `Ω`. -/
theorem latticeSetsConverge_inter_self (d : ℕ) (Ω : Set (EucSpace d)) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
      (∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ Ω → x ∈ latticeDelta d r⁻¹ ∩ Ω) ∧
        ∀ x ∈ latticeDelta d r⁻¹ ∩ Ω, ∃ y ∈ Ω, dist x y < ε :=
  fun ε hε => ⟨1, fun _ _ _ => ⟨fun _ hx hb => ⟨hx, hb (Metric.mem_closedBall_self hε.le)⟩,
    fun x hx => ⟨x, hx.2, by rw [dist_self]; exact hε⟩⟩⟩

/-- Sanity (`Statement.LatticeSetsConverge`, written out): no point is at distance less than `ε` from the empty set,
so a family of nonempty sets does not converge to the empty set. -/
theorem not_latticeSetsConverge_empty (d : ℕ) (D : ℝ → Set (EucSpace d)) (hD : ∀ r : ℝ, 1 ≤ r → (D r).Nonempty) :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
      (∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ (∅ : Set (EucSpace d)) → x ∈ D r) ∧
        ∀ x ∈ D r, ∃ y ∈ (∅ : Set (EucSpace d)), dist x y < ε := by
  intro h
  obtain ⟨R, hR⟩ := h 1 one_pos
  obtain ⟨x, hx⟩ := hD (max R 1) (le_max_right _ _)
  obtain ⟨y, hy, -⟩ := (hR (max R 1) (le_max_left _ _) (le_max_right _ _)).2 x hx
  exact hy

/-- `x.limitdeterminesclosure` (65beea4, `chapter-guided-tour.tex` lines 568-580; solution `chapter-solutions.tex`
lines 112-123). (i) `Ω₁ ⊂ closure Ω₂` is `LatticeSetLimit.subset_closure_of_limits` (solution lines 113-121), hence
`closure Ω₁ ⊂ closure Ω₂`, and likewise with the roles exchanged (lines 121-122). (ii), which the solution omits
(FILL): the points of `r⁻¹ℤ²` in the disk converge to the disk (`latticeSetsConverge_inter_self`), and to the slit
disk because a closed ball inside the slit disk has its centre in the disk and every point of the disk is at distance
less than `ε` from the slit disk (`LatticeSetLimit.exists_mem_slitDisk_dist_lt`); the slit disk is open
(`LatticeSetLimit.isOpen_slitDisk`) and is not the disk (`LatticeSetLimit.slitDisk_ne_disk`). The statement is the
Book statement with each convergence `D_r → Ω` (`Statement.LatticeSetsConverge`) written out. -/
theorem x_limitdeterminesclosure :
    (∀ d : ℕ, 1 ≤ d → ∀ D : ℝ → Set (EucSpace d), (∀ r : ℝ, 1 ≤ r → D r ⊆ latticeDelta d r⁻¹) →
      ∀ Ω₁ Ω₂ : Set (EucSpace d), IsOpen Ω₁ → IsOpen Ω₂ →
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
          (∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ Ω₁ → x ∈ D r) ∧
            ∀ x ∈ D r, ∃ y ∈ Ω₁, dist x y < ε) →
        (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
          (∀ x ∈ latticeDelta d r⁻¹, Metric.closedBall x ε ⊆ Ω₂ → x ∈ D r) ∧
            ∀ x ∈ D r, ∃ y ∈ Ω₂, dist x y < ε) →
        closure Ω₁ = closure Ω₂) ∧
    ((∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
        (∀ x ∈ latticeDelta 2 r⁻¹, Metric.closedBall x ε ⊆ Metric.ball (0 : EucSpace 2) 1 →
          x ∈ latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1) ∧
          ∀ x ∈ latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1,
            ∃ y ∈ Metric.ball (0 : EucSpace 2) 1, dist x y < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r : ℝ, R ≤ r → 1 ≤ r →
        (∀ x ∈ latticeDelta 2 r⁻¹,
          Metric.closedBall x ε ⊆ Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0} →
          x ∈ latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1) ∧
          ∀ x ∈ latticeDelta 2 r⁻¹ ∩ Metric.ball (0 : EucSpace 2) 1,
            ∃ y ∈ Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0}, dist x y < ε) ∧
      IsOpen (Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0}) ∧
      Metric.ball (0 : EucSpace 2) 1 \ {x | 0 ≤ x 0 ∧ x 0 < 1 ∧ x 1 = 0} ≠ Metric.ball (0 : EucSpace 2) 1) := by
  refine ⟨fun d _ D _ Ω₁ Ω₂ h₁ h₂ c₁ c₂ => ?_, latticeSetsConverge_inter_self 2 _, ?_,
    LatticeSetLimit.isOpen_slitDisk, LatticeSetLimit.slitDisk_ne_disk⟩
  · exact Set.Subset.antisymm
      (closure_minimal (LatticeSetLimit.subset_closure_of_limits h₁
        (fun ε hε => (c₁ ε hε).imp fun _ h r hR hr => (h r hR hr).1)
        (fun ε hε => (c₂ ε hε).imp fun _ h r hR hr => (h r hR hr).2)) isClosed_closure)
      (closure_minimal (LatticeSetLimit.subset_closure_of_limits h₂
        (fun ε hε => (c₂ ε hε).imp fun _ h r hR hr => (h r hR hr).1)
        (fun ε hε => (c₁ ε hε).imp fun _ h r hR hr => (h r hR hr).2)) isClosed_closure)
  · intro ε hε
    exact ⟨1, fun _ _ _ => ⟨fun _ hx hb => ⟨hx, (hb (Metric.mem_closedBall_self hε.le)).1⟩,
      fun _ hx => LatticeSetLimit.exists_mem_slitDisk_dist_lt hx.2 hε⟩⟩

end LaplacianGrowth.LatticeSetLimit
