/-
The radial error of an aggregate: what it measures, that aggregates exist, that it is bounded for a bounded number of
particles, and that it is small compared with the radius. The last point uses the shape theorem for rotor aggregates on
the outer side and the positivity of the odometer on the inner side.
-/
import LaplacianGrowth.Rotor.Aligned.RootDefs
import LaplacianGrowth.Rotor.Aligned.Process
import LaplacianGrowth.Growth.IDLA.FnQuadratic
import LaplacianGrowth.Growth.RotorAggregate.InnerBound
import LaplacianGrowth.Growth.RotorAggregate.RotorShape
import LaplacianGrowth.Continuum.BallPotential

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack Filter Set

namespace Deviation

/-- A site that has made a legal move, or holds a particle, holds a particle at the end. -/
theorem one_le_moveList (ρ : Stacks (zd 2)) (l : List Z2) : ∀ s : StackState Z2, (∀ x, 0 ≤ s.σ x) → IsLegalSeq ρ s l →
    ∀ x, x ∈ l ∨ 1 ≤ s.σ x → 1 ≤ (moveList ρ s l).σ x := by
  induction l with
  | nil =>
    intro s _ _ x hx
    exact hx.resolve_left (by simp)
  | cons y l ih =>
    intro s hs hl x hx
    obtain ⟨hy, hl'⟩ := hl
    have h1 : 1 ≤ (move ρ s y).σ y := by
      simp only [move, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      have : (0 : ℤ) ≤ (Pi.single ((zd 2).head y (ρ y (s.used y))) 1 : Z2 → ℤ) y := by
        rw [Pi.single_apply]
        split <;> norm_num
      omega
    have h2 : ∀ w, w ≠ y → s.σ w ≤ (move ρ s y).σ w := by
      intro w hw
      simp only [move, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hw, sub_zero]
      have : (0 : ℤ) ≤ (Pi.single ((zd 2).head y (ρ y (s.used y))) 1 : Z2 → ℤ) w := by
        rw [Pi.single_apply]
        split <;> norm_num
      omega
    have h0 : ∀ w, 0 ≤ (move ρ s y).σ w := by
      intro w
      by_cases hw : w = y
      · rw [hw]
        omega
      · exact (hs w).trans (h2 w hw)
    refine ih (move ρ s y) h0 hl' x ?_
    by_cases hxy : x = y
    · exact Or.inr (hxy ▸ h1)
    rcases hx with hx | hx
    · exact Or.inl ((List.mem_cons.1 hx).resolve_left hxy)
    · exact Or.inr (hx.trans (h2 x hxy))

theorem finite_A (G : Agg) : G.A.Finite := by
  obtain ⟨l, -, -, hA, -⟩ := G.isAgg
  refine (support_moveList_finite alignedStack (support_init_single_finite G.n) l).subset fun x hx => ?_
  rw [hA] at hx
  rw [Function.mem_support, show (moveList alignedStack (StackState.init (Pi.single 0 (G.n : ℤ))) l).σ x = 1 from hx]
  exact one_ne_zero

theorem mem_of_pos (G : Agg) (x : Z2) (hx : 0 < G.v x) : x ∈ G.A := by
  obtain ⟨l, hl, hc, hA, hv⟩ := G.isAgg
  rw [hv] at hx
  have h := one_le_moveList alignedStack l _ (init_single_nonneg G.n) hl x (Or.inl (List.count_pos_iff.1 hx))
  rw [hA]
  exact le_antisymm (hc x) h

theorem exists_v_zero (G : Agg) : ∃ x, G.v x = 0 := by
  obtain ⟨l, -, -, -, hv⟩ := G.isAgg
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset l.toFinset
  refine ⟨x, ?_⟩
  rw [hv]
  exact List.count_eq_zero.2 fun h => hx (List.mem_toFinset.2 h)

/-- The smallest norm of a site without a departure is attained. -/
theorem exists_min_zero (G : Agg) : ∃ x, G.v x = 0 ∧ sInf (zdNorm '' {x | G.v x = 0}) = zdNorm x := by
  classical
  obtain ⟨x0, hx0⟩ := exists_v_zero G
  set F := (RotorAggregate.zdBallFinset 2 (zdNorm x0 + 1)).filter fun x => G.v x = 0 with hF
  have hmem : ∀ x, G.v x = 0 → zdNorm x ≤ zdNorm x0 → x ∈ F := fun x hx h =>
    Finset.mem_filter.2 ⟨RotorAggregate.mem_zdBallFinset.2 (show zdNorm x < zdNorm x0 + 1 by linarith), hx⟩
  obtain ⟨x1, hx1, hmin⟩ := F.exists_min_image zdNorm ⟨x0, hmem x0 hx0 le_rfl⟩
  have h1 : G.v x1 = 0 := (Finset.mem_filter.1 hx1).2
  refine ⟨x1, h1, IsLeast.csInf_eq ⟨⟨x1, h1, rfl⟩, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases h : zdNorm x ≤ zdNorm x0
  · exact hmin x (hmem x hx h)
  · exact (hmin x0 (hmem x0 hx0 le_rfl)).trans (le_of_not_ge h)

/-- The radial error depends on the number of particles only. -/
theorem D_eq_of_n_eq (G H : Agg) (h : G.n = H.n) : G.D = H.D := by
  obtain ⟨n, hn, A, v, l, hl, hc, hA, hv⟩ := G
  obtain ⟨m, hm, B, w, l', hl', hc', hB, hw⟩ := H
  change n = m at h
  subst h
  have e1 : A = B := by rw [hA, hB, moveList_eq_of_isCompleteSeq _ _ hl hc hl' hc']
  have e2 : v = w := by
    rw [hv, hw]
    exact funext (odometer_eq_of_isCompleteSeq _ _ hl hc hl' hc')
  subst e1
  subst e2
  rfl

end Deviation

open Deviation

theorem aggregateExists_holds : AggregateExists := by
  intro n _
  obtain ⟨l, hl, hm, h1⟩ := exists_isLegalSeq_released n
  exact ⟨_, _, l, hl, fun x => by rw [hm]; exact h1 x, rfl, rfl⟩

theorem deviationBasic_holds : DeviationBasic := by
  intro G
  obtain ⟨x1, hx1, hI⟩ := exists_min_zero G
  have hbdd : BddAbove ((fun x => zdNorm x - G.r) '' G.A) := ((finite_A G).image _).bddAbove
  have hbdd' : BddBelow (zdNorm '' {x | G.v x = 0}) := ⟨0, by
    rintro _ ⟨x, -, rfl⟩
    exact Real.sqrt_nonneg _⟩
  set S := sSup ((fun x => zdNorm x - G.r) '' G.A) with hS
  set I := sInf (zdNorm '' {x | G.v x = 0}) with hIdef
  have hD : G.D = 100 + max 0 (max S (G.r - I)) := rfl
  have hm1 : S ≤ max 0 (max S (G.r - I)) := (le_max_left _ _).trans (le_max_right _ _)
  have hm2 : G.r - I ≤ max 0 (max S (G.r - I)) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun x hx => ?_, fun x hx => ?_, mem_of_pos G, ?_⟩
  · have : zdNorm x - G.r ≤ S := le_csSup hbdd ⟨x, hx, rfl⟩
    linarith
  · have : I ≤ zdNorm x := csInf_le hbdd' ⟨x, hx, rfl⟩
    linarith
  · by_cases h0 : max S (G.r - I) ≤ 0
    · exact Or.inl (by rw [hD, max_eq_left h0, add_zero])
    have hpos : 0 < max S (G.r - I) := not_le.1 h0
    rw [max_eq_right hpos.le] at hD
    right
    rcases le_total (G.r - I) S with h | h
    · rw [max_eq_left h] at hD hpos
      have hne : ((fun x => zdNorm x - G.r) '' G.A).Nonempty := by
        by_contra hne
        rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hS, hne, Real.sSup_empty] at hpos
        exact lt_irrefl _ hpos
      obtain ⟨x, hx, hxS⟩ := hne.csSup_mem ((finite_A G).image _)
      refine Or.inl ⟨x, hx, ?_⟩
      change zdNorm x - G.r = S at hxS
      linarith
    · rw [max_eq_right h] at hD
      refine Or.inr ⟨x1, hx1, ?_⟩
      linarith

theorem smallNumber_holds : SmallNumber := by
  classical
  intro N
  set f : ℕ → ℝ := fun n => if h : ∃ G : Agg, G.n = n then h.choose.D else 0 with hf
  refine ⟨∑ n ∈ Finset.range (N + 1), |f n|, fun G hG => ?_⟩
  have h : ∃ H : Agg, H.n = G.n := ⟨G, rfl⟩
  have e : G.D = f G.n := by
    simp only [hf, dif_pos h]
    exact D_eq_of_n_eq _ _ h.choose_spec.symm
  rw [e]
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun n => |f n|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))

theorem deviationPoly_holds : DeviationPoly := by
  intro ε hε
  obtain ⟨C1, r₁, hout⟩ := RotorAggregate.rotor_shape (d := 2) le_rfl
    (RotorAggregate.boundeddiscrepancyinner le_rfl fun _ hη => IDLA.idla_fn_quadratic le_rfl hη)
  obtain ⟨C2, hin⟩ := RotorAggregate.freezing_odometer_positive (d := 2) le_rfl
    (fun _ hη => IDLA.idla_fn_quadratic le_rfl hη)
  set K : ℝ := 100 + |C1| + 5 * |C2| with hK
  have hK0 : 0 < K := by positivity
  have h12 := (Real.isLittleO_pow_log_id_atTop (n := 12)).bound (c := ε / K ^ 6) (by positivity)
  obtain ⟨r₂, h₂⟩ := eventually_atTop.1 h12
  refine ⟨max r₁ (max r₂ (Real.exp 1)), fun G hG => ?_⟩
  have hr1 : r₁ ≤ G.r := (le_max_left _ _).trans hG
  have hr2 : r₂ ≤ G.r := ((le_max_left _ _).trans (le_max_right _ _)).trans hG
  have hre : Real.exp 1 ≤ G.r := ((le_max_right _ _).trans (le_max_right _ _)).trans hG
  have he2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hr0 : 0 < G.r := by linarith
  have hlog : 1 ≤ Real.log G.r := by
    have := Real.log_le_log (Real.exp_pos 1) hre
    rwa [Real.log_exp] at this
  have hsqrt : G.r = pointSourceRadius 2 G.n := by
    unfold Agg.r pointSourceRadius
    rw [Continuum.BallPotential.unitBallVolume_two, Real.sqrt_eq_rpow]
    norm_num
  have hn : (G.n : ℝ) = Real.pi * G.r ^ 2 := by
    unfold Agg.r
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hn2 : 2 ≤ G.n := by
    have h1 : (2 : ℝ) ≤ G.n := by
      rw [hn]
      have : 2 ^ 2 ≤ G.r ^ 2 := pow_le_pow_left₀ (by norm_num) (he2.trans hre) 2
      nlinarith [Real.pi_gt_three]
    exact_mod_cast h1
  have hlogn : Real.log G.n ≤ 5 * Real.log G.r := by
    rw [hn, Real.log_mul Real.pi_ne_zero (pow_ne_zero _ hr0.ne'), Real.log_pow]
    have : Real.log Real.pi ≤ 3 := by
      have := Real.log_le_sub_one_of_pos Real.pi_pos
      linarith [Real.pi_le_four]
    push_cast
    linarith
  have hlogn0 : 0 ≤ Real.log G.n := Real.log_nonneg (by exact_mod_cast G.one_le)
  have hsq : Real.log G.r ≤ Real.log G.r ^ 2 := le_self_pow₀ hlog two_ne_zero
  -- the outer side
  have hA : G.A ⊆ zdBall 2 (G.r + C1 * Real.log G.r ^ 2) :=
    ((hout G.n G.one_le G.r hsqrt hr1 alignedStack alignedStack_isRotorStack_holds).2 G.A G.v G.isAgg).2
  have hS : sSup ((fun x => zdNorm x - G.r) '' G.A) ≤ |C1| * Real.log G.r ^ 2 := by
    refine Real.sSup_le ?_ (by positivity)
    rintro _ ⟨x, hx, rfl⟩
    have h1 : zdNorm x < G.r + C1 * Real.log G.r ^ 2 := hA hx
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self C1) (sq_nonneg (Real.log G.r))
    show zdNorm x - G.r ≤ _
    linarith
  -- the inner side
  have hI : G.r - sInf (zdNorm '' {x | G.v x = 0}) ≤ 5 * |C2| * Real.log G.r := by
    have : G.r - 5 * |C2| * Real.log G.r ≤ sInf (zdNorm '' {x | G.v x = 0}) := by
      obtain ⟨x0, hx0⟩ := exists_v_zero G
      refine le_csInf ⟨_, x0, hx0, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨l, -, hc, -, hv⟩ := G.isAgg
      have hdisc : ∀ x y : Z2, (zd 2).Adj x y → ∀ m : ℕ, |stackDisc alignedStack x y m| ≤ 1 := fun x y h m =>
        (IsRotorStack.abs_stackDisc_le alignedStack_isRotorStack_holds h m).trans (by
          have : (0 : ℝ) ≤ 1 / (2 * (2 : ℕ)) := by positivity
          linarith)
      have hball : z ∈ zdBall 2 (G.r - C2 * 1 * Real.log G.n) := by
        show zdNorm z < G.r - C2 * 1 * Real.log G.n
        have h1 : C2 * Real.log G.n ≤ |C2| * (5 * Real.log G.r) :=
          (mul_le_mul_of_nonneg_right (le_abs_self C2) hlogn0).trans
            (mul_le_mul_of_nonneg_left hlogn (abs_nonneg _))
        rw [mul_one]
        linarith
      have h := hin G.n hn2 alignedStack 1 le_rfl hdisc G.r hsqrt l (fun x _ => hc x) z hball
      have hz' : G.v z = 0 := hz
      rw [hv] at hz'
      omega
    linarith
  have hD : G.D ≤ K * Real.log G.r ^ 2 := by
    have h1 : max 0 (max (sSup ((fun x => zdNorm x - G.r) '' G.A)) (G.r - sInf (zdNorm '' {x | G.v x = 0}))) ≤
        (|C1| + 5 * |C2|) * Real.log G.r ^ 2 := by
      have h2 : 5 * |C2| * Real.log G.r ≤ 5 * |C2| * Real.log G.r ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
      have h3 : 0 ≤ |C1| * Real.log G.r ^ 2 := by positivity
      have h4 : 0 ≤ 5 * |C2| * Real.log G.r ^ 2 := by positivity
      rw [add_mul]
      exact max_le (by positivity) (max_le (by linarith) (by linarith))
    have h5 : (100 : ℝ) ≤ 100 * Real.log G.r ^ 2 := by linarith
    unfold Agg.D
    rw [hK]
    linarith
  have hD0 : 0 ≤ G.D := by
    unfold Agg.D
    linarith [le_max_left (0 : ℝ)
      (max (sSup ((fun x => zdNorm x - G.r) '' G.A)) (G.r - sInf (zdNorm '' {x | G.v x = 0})))]
  have h6 := h₂ G.r hr2
  rw [Real.norm_of_nonneg (by positivity), id, Real.norm_of_nonneg hr0.le] at h6
  calc G.D ^ 6 ≤ (K * Real.log G.r ^ 2) ^ 6 := pow_le_pow_left₀ hD0 hD 6
    _ = K ^ 6 * Real.log G.r ^ 12 := by ring
    _ ≤ K ^ 6 * (ε / K ^ 6 * G.r) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = ε * G.r := by field_simp

end AlignedRotor

