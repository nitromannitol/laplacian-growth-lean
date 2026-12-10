import LaplacianGrowth.Stack.Existence
import LaplacianGrowth.Stack.SummationByParts
import LaplacianGrowth.Growth.RotorAggregate.GreenGradBound
import LaplacianGrowth.Potential.DiscreteHarnackBalls

/-!
# Freezing the particles on spheres: Steps 1-3 of the proof of `t.rotor-shape`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the outer bound of `t.rotor-shape` (label line 511,
statement lines 512-525, proof lines 528-652) freezes the particles on the spheres `∂B_s`, `B_s = 𝔹^∙(0, s)`. This file
has the three steps of the proof for one radius `s`; the iteration over `s` and the theorem are in `RotorShape.lean`.

* Step 1 (RR 535-547). Legal moves at sites of a finite set `B` can leave at most one particle at each site of `B`, the
  particles being moved one at a time (`exists_isLegalSeq_le_one_on`, RR 538-542; the release of one particle is
  `exists_isLegalSeq_release_mem`). A legal move leaves at least one particle at its site
  (`one_le_moveList_σ_of_mem`, RR 544-545). If every move is made at a site of `B_s`, every particle outside
  `B_s` lies on `∂B_s` (`mem_outerBoundary_of_moveList_σ_ne_zero`, RR 543-544) and the `n` particles stay in
  `B_{s+1}` (`sum_zdBallFinset_succ`). `N_s` is `frozenParticles` and `P_s` is `frozenPiles` (RR 543, 626-627).
* Step 2 (RR 562-611). `sub_one_mul_killedGreen_le` is the argument with `G = 𝒢_U(y, ·)`, `U = {η_s ≥ 1}`, for a
  function `u ≥ 0` of finite support with `u(y) = 0` and `nδ₀ + Δu ≤ 1` (the divisible sandpile odometer, RR 563-566):
  `(η_s(y) - 1) G(y) ≤ ∑_{x∈U} ∑_{z∼x} |G(x) - G(z)|` (RR 584-609). With `G(y) ≥ 1/(2d)` (`inv_le_killedGreen_self`,
  RR 609-610) and `l.greengradbound` (RR 574-582) this gives `η_s(y) ≤ C₁ log r` (`frozen_pile_le`, RR 610-611), hence
  `N_s ≤ C₁ P_s log r` (`frozenParticles_le`, RR 626-627).
* Step 3 (RR 625-638). `N_{s+1} ≤ N_s - P_s` (`frozenParticles_succ_le`, RR 627-638).

Objects: `ℤ^d` is `Fin d → ℤ` with the digraph `zd d`, `B_s` is `zdBall d s`, `∂` is `(zd d).outerBoundary`, the stacks
are `ρ : Stacks (zd d)` used from the top, `nδ₀` is `Pi.single 0 (n : ℤ)`, `η_s` is the configuration
`(moveList ρ (StackState.init nδ₀) l).σ` of the moves `l` made so far, and `𝒢_U(y, x)` is
`(zdKilledGreen d U y x).toReal`. The rotor stacks enter only through `|Disc_ρ| ≤ 1` (RR 586).
-/

namespace LaplacianGrowth.RotorAggregate

open LaplacianGrowth.Stack Finset

variable {d : ℕ}

/-! ### Step 1 (RR 535-547): moves at the sites of a ball -/

section Step1

/-- RR 539-542, one particle: release one particle at `z` on top of `η`, with `0 ≤ η ≤ 1` on the finite set `B`. While
the particle is at a site of `B` occupied in `η`, it makes a legal move there; it stops at the first site that is
outside `B` or unoccupied, which it reaches after finitely many steps because a particle that follows the successive
arrows of the stacks leaves every finite set (`exists_stackWalk_notMem`, RR 541-542). The moves are legal, are made at
sites of `B`, and leave at most one particle at each site of `B`. -/
theorem exists_isLegalSeq_release_mem {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) {s : StackState (Fin d → ℤ)} {z : Fin d → ℤ}
    {η : (Fin d → ℤ) → ℤ} (hη : s.σ = η + Pi.single z 1) (B : Finset (Fin d → ℤ)) (h0 : ∀ x ∈ B, 0 ≤ η x)
    (h1 : ∀ x ∈ B, η x ≤ 1) :
    ∃ l, IsLegalSeq ρ s l ∧ (∀ x ∈ l, x ∈ B) ∧ ∀ x ∈ B, (moveList ρ s l).σ x ≤ 1 := by
  classical
  have hex : ∃ t, (stackWalk ρ s z t).2 ∉ B.filter fun x => η x = 1 := exists_stackWalk_notMem hb s z _
  have hmin : ∀ i < Nat.find hex, (stackWalk ρ s z i).2 ∈ B ∧ η (stackWalk ρ s z i).2 = 1 := fun i hi =>
    Finset.mem_filter.1 (not_not.1 (Nat.find_min hex hi))
  refine ⟨stackPath ρ s z (Nat.find hex), isLegalSeq_stackPath ρ hη fun i hi => (hmin i hi).2, fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only [stackPath, List.mem_map, List.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact (hmin i hi).1
  · have hne := Nat.find_spec hex
    rw [← stackWalk_fst, stackWalk_σ ρ hη, Pi.add_apply, Pi.single_apply]
    have hx0 := h0 x hx
    have hx1 := h1 x hx
    split_ifs with hxw
    · have : η x ≠ 1 := fun h => hne (Finset.mem_filter.2 ⟨by rw [← hxw]; exact hx, by rw [← hxw]; exact h⟩)
      omega
    · omega

/-- Step 1 (RR 538-542): from a state with `σ ≥ 0`, legal moves at sites of a finite set `B` can leave at most one
particle at each site of `B`, "because we may move the particles one at a time" (RR 539-540). Induction on the number
`∑_{x∈B} (σ(x) - 1)⁺` of extra particles in `B` (FILL: the induction over particles): all extra particles but one are
settled first (their moves stay legal with the last one added, `IsLegalSeq.add_σ`), then the last one is released
(`exists_isLegalSeq_release_mem`). -/
theorem exists_isLegalSeq_le_one_on {ρ : Stacks (zd d)} {b : ℝ}
    (hb : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ b) (B : Finset (Fin d → ℤ)) (N : ℕ) :
    ∀ s : StackState (Fin d → ℤ), (∀ x, 0 ≤ s.σ x) → ∑ x ∈ B, (s.σ x - 1).toNat = N →
      ∃ l, IsLegalSeq ρ s l ∧ (∀ x ∈ l, x ∈ B) ∧ ∀ x ∈ B, (moveList ρ s l).σ x ≤ 1 := by
  induction N with
  | zero =>
    intro s _ hN
    refine ⟨[], trivial, fun x hx => absurd hx List.not_mem_nil, fun x hx => ?_⟩
    have := (Finset.sum_eq_zero_iff.1 hN) x hx
    simp only [moveList_nil]
    omega
  | succ N ih =>
    intro s h0 hN
    have hne : ∑ x ∈ B, (s.σ x - 1).toNat ≠ 0 := by
      rw [hN]
      omega
    obtain ⟨x₀, hx₀B, hx₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h2 : 2 ≤ s.σ x₀ := by omega
    -- the state without the last extra particle at `x₀`
    set s' : StackState (Fin d → ℤ) := ⟨s.σ - Pi.single x₀ 1, s.used⟩ with hs'
    have hσ' : ∀ x, s'.σ x = s.σ x - if x = x₀ then 1 else 0 := fun x => by
      simp [hs', Pi.single_apply]
    have h0' : ∀ x, 0 ≤ s'.σ x := fun x => by
      rw [hσ']
      split_ifs with hx
      · rw [hx]
        omega
      · simpa using h0 x
    have hN' : ∑ x ∈ B, (s'.σ x - 1).toNat = N := by
      have hrest : ∑ x ∈ B.erase x₀, (s'.σ x - 1).toNat = ∑ x ∈ B.erase x₀, (s.σ x - 1).toNat :=
        Finset.sum_congr rfl fun x hx => by rw [hσ', if_neg (Finset.ne_of_mem_erase hx), sub_zero]
      rw [← Finset.add_sum_erase B _ hx₀B] at hN
      rw [← Finset.add_sum_erase B _ hx₀B, hrest, hσ', if_pos rfl]
      omega
    obtain ⟨l', hl', hl'B, hc'⟩ := ih s' h0' hN'
    -- the moves of `l'`, with the last extra particle waiting at `x₀`
    have hc₀ : ∀ x, 0 ≤ (Pi.single x₀ 1 : (Fin d → ℤ) → ℤ) x := fun x => by
      rw [Pi.single_apply]
      split_ifs <;> omega
    have e : (⟨s'.σ + Pi.single x₀ 1, s'.used⟩ : StackState (Fin d → ℤ)) = s :=
      StackState.ext (by simp [hs']) rfl
    have hl₁ : IsLegalSeq ρ s l' := e ▸ hl'.add_σ hc₀
    have hm₁ : (moveList ρ s l').σ = (moveList ρ s' l').σ + Pi.single x₀ 1 := by
      rw [← e, moveList_add_σ]
    -- release the last extra particle
    obtain ⟨l'', hl'', hl''B, hc''⟩ := exists_isLegalSeq_release_mem hb hm₁ B
      (fun x _ => moveList_σ_nonneg ρ h0' hl' x) hc'
    refine ⟨l' ++ l'', (isLegalSeq_append ρ s l' l'').2 ⟨hl₁, hl''⟩, fun x hx => ?_, fun x hx => ?_⟩
    · rcases List.mem_append.1 hx with h | h
      · exact hl'B x h
      · exact hl''B x h
    · rw [moveList_append]
      exact hc'' x hx

/-- FILL (the count of particles, RR 543 and 632): moves at sites of a finite set `T` whose neighbours lie in `T` do
not change the number of particles in `T` (each move takes one particle from its site to a neighbour). -/
theorem sum_moveList_σ (ρ : Stacks (zd d)) (T : Finset (Fin d → ℤ)) :
    ∀ (s : StackState (Fin d → ℤ)) (l : List (Fin d → ℤ)), (∀ x ∈ l, x ∈ T ∧ ∀ y ∈ zdNbrs d x, y ∈ T) →
      ∑ x ∈ T, (moveList ρ s l).σ x = ∑ x ∈ T, s.σ x := by
  intro s l
  induction l generalizing s with
  | nil => intro _; rfl
  | cons y l ih =>
    intro hl
    rw [moveList_cons, ih _ fun x hx => hl x (List.mem_cons_of_mem _ hx)]
    obtain ⟨hyT, hnT⟩ := hl y List.mem_cons_self
    have hh : (zd d).head y (ρ y (s.used y)) ∈ T := hnT _ (mem_zdNbrs.2 ⟨_, rfl⟩)
    simp only [move, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_pi_single', if_pos hyT, if_pos hh]
    ring

/-- RR 543-544: a sequence of moves changes the configuration only at its sites and at their neighbours. -/
theorem moveList_σ_eq_of_not_mem (ρ : Stacks (zd d)) (σ₀ : (Fin d → ℤ) → ℤ) {l : List (Fin d → ℤ)}
    {x : Fin d → ℤ} (hx : x ∉ l) (hadj : ∀ y ∈ l, ¬ (zd d).Adj y x) :
    (moveList ρ (StackState.init σ₀) l).σ x = σ₀ x := by
  rw [moveList_σ_eq_sum ρ σ₀ l l.toFinset (fun y hy => List.mem_toFinset.2 hy) x,
    show odometer l x = 0 from List.count_eq_zero.2 hx,
    Finset.sum_eq_zero fun y hy => by
      rw [arrowCount_eq_zero_of_not_adj ρ (hadj y (List.mem_toFinset.1 hy))]
      rfl]
  simp

/-- The finite set of the sites of the ball `B_s = 𝔹^∙(0, s)`. -/
noncomputable def zdBallFinset (d : ℕ) (s : ℝ) : Finset (Fin d → ℤ) := (PolynomialGrowth.finite_zdBall s).toFinset

theorem mem_zdBallFinset {s : ℝ} {x : Fin d → ℤ} : x ∈ zdBallFinset d s ↔ x ∈ zdBall d s :=
  Set.Finite.mem_toFinset _

theorem zdBallFinset_mono {s t : ℝ} (h : s ≤ t) : zdBallFinset d s ⊆ zdBallFinset d t := fun x hx => by
  rw [mem_zdBallFinset] at hx ⊢
  exact lt_of_lt_of_le hx h

/-- `B_s ⊂ B_{s+1}`, and the neighbours of the sites of `B_s` lie in `B_{s+1}`. -/
theorem mem_zdBall_succ_of_adj {s : ℝ} {x y : Fin d → ℤ} (hx : x ∈ zdBall d s) (hxy : (zd d).Adj x y) :
    y ∈ zdBall d (s + 1) := by
  have h := DiscreteHarnack.zdNorm_le_of_adj hxy
  have hx' : zdNorm x < s := hx
  show zdNorm y < s + 1
  linarith

/-- `∂B_s ⊂ B_{s+1}` (RR 629). -/
theorem outerBoundary_zdBall_subset {s : ℝ} : (zd d).outerBoundary (zdBall d s) ⊆ zdBall d (s + 1) := by
  rintro x ⟨-, y, hy, hyx⟩
  exact mem_zdBall_succ_of_adj hy hyx

/-- RR 543-544: if all moves from `nδ₀` are made at sites of `B_s` (`s > 0`), every particle outside `B_s` lies on
`∂B_s`, "because every move so far has been made at a site of `B_s`". -/
theorem mem_outerBoundary_of_moveList_σ_ne_zero (ρ : Stacks (zd d)) (n : ℤ) {s : ℝ} (hs : 0 < s)
    {l : List (Fin d → ℤ)} (hlB : ∀ x ∈ l, x ∈ zdBall d s) {x : Fin d → ℤ} (hx : x ∉ zdBall d s)
    (hη : (moveList ρ (StackState.init (Pi.single 0 n)) l).σ x ≠ 0) :
    x ∈ (zd d).outerBoundary (zdBall d s) := by
  refine ⟨hx, ?_⟩
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  apply hη
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact BallGreens.zero_mem_zdBall hs)
  rw [moveList_σ_eq_of_not_mem ρ _ (fun h => hx (hlB x h)) (fun y hy => hcon y (hlB y hy)), Pi.single_apply,
    if_neg hx0]

/-- RR 542-544 and 632: if all moves from `nδ₀` are made at sites of `B_s` (`s > 0`), the `n` particles lie in
`B_{s+1}` (FILL: the count `sum_moveList_σ`). -/
theorem sum_zdBallFinset_succ (ρ : Stacks (zd d)) (n : ℤ) {s : ℝ} (hs : 0 < s) {l : List (Fin d → ℤ)}
    (hlB : ∀ x ∈ l, x ∈ zdBall d s) :
    ∑ x ∈ zdBallFinset d (s + 1), (moveList ρ (StackState.init (Pi.single 0 n)) l).σ x = n := by
  have hl : ∀ x ∈ l, x ∈ zdBallFinset d (s + 1) ∧ ∀ y ∈ zdNbrs d x, y ∈ zdBallFinset d (s + 1) := fun x hx => by
    refine ⟨mem_zdBallFinset.2 ?_, fun y hy => mem_zdBallFinset.2 (mem_zdBall_succ_of_adj (hlB x hx)
      (mem_zdNbrs.1 hy))⟩
    have h : zdNorm x < s := hlB x hx
    show zdNorm x < s + 1
    linarith
  rw [sum_moveList_σ ρ _ _ l hl]
  simp only [StackState.init]
  rw [Finset.sum_pi_single', if_pos (mem_zdBallFinset.2 (BallGreens.zero_mem_zdBall (by linarith)))]

/-- `N_s` (RR 543): the number of particles of `η` outside `B_s`. They lie on `∂B_s ⊂ B_{s+1}`
(`mem_outerBoundary_of_moveList_σ_ne_zero`), so they are counted on `B_{s+1} ∖ B_s`. -/
noncomputable def frozenParticles (d : ℕ) (s : ℝ) (η : (Fin d → ℤ) → ℤ) : ℤ :=
  ∑ x ∈ zdBallFinset d (s + 1) \ zdBallFinset d s, η x

/-- `P_s` (RR 626-627): the number of sites of `∂B_s` at which `η` is positive, counted on `B_{s+1} ∖ B_s`. -/
noncomputable def frozenPiles (d : ℕ) (s : ℝ) (η : (Fin d → ℤ) → ℤ) : ℕ :=
  #{x ∈ zdBallFinset d (s + 1) \ zdBallFinset d s | 1 ≤ η x}

/-- RR 543: `N_s` is `n` minus the number of particles in `B_s`. -/
theorem frozenParticles_eq (ρ : Stacks (zd d)) (n : ℤ) {s : ℝ} (hs : 0 < s) {l : List (Fin d → ℤ)}
    (hlB : ∀ x ∈ l, x ∈ zdBall d s) :
    frozenParticles d s (moveList ρ (StackState.init (Pi.single 0 n)) l).σ
      = n - ∑ x ∈ zdBallFinset d s, (moveList ρ (StackState.init (Pi.single 0 n)) l).σ x := by
  have h := sum_zdBallFinset_succ ρ n hs hlB
  rw [← Finset.sum_sdiff (zdBallFinset_mono (show s ≤ s + 1 by linarith))] at h
  unfold frozenParticles
  linarith

end Step1

/-! ### Step 2 (RR 562-611): the piles on `∂B_s` -/

section Step2

/-- RR 609-610: "counting only the visit at time zero in `eq:thegreenkernel`, we have `G(y) ≥ 1/(2d)`", for `y ∈ U`,
`U` finite. -/
theorem inv_le_killedGreen_self (hd : 1 ≤ d) {U : Set (Fin d → ℤ)} (hU : U.Finite) {y : Fin d → ℤ} (hy : y ∈ U) :
    (2 * d : ℝ)⁻¹ ≤ (zdKilledGreen d U y y).toReal := by
  haveI : MeasureTheory.IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hset : {ω : ℕ → ℝ | (zd d).walkPath y ω 0 = y ∧ ((0 : ℕ) : ℕ∞) < Digraph.hitTime Uᶜ ((zd d).walkPath y ω)}
      = Set.univ := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true]
    refine ⟨rfl, (lt_hitTime_iff Uᶜ _ 0).2 fun j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    exact fun h => h hy
  have h1 : (2 * d : ENNReal)⁻¹ ≤ zdKilledGreen d U y y := by
    unfold zdKilledGreen
    calc (2 * d : ENNReal)⁻¹ = (2 * d : ENNReal)⁻¹ * 1 := (mul_one _).symm
      _ ≤ _ := by
        refine mul_le_mul_right ?_ _
        refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
        rw [hset, MeasureTheory.measure_univ]
  have h2 := ENNReal.toReal_mono (KilledGreen.killedGreen_lt_top hd U hU y y).ne h1
  rw [ENNReal.toReal_inv] at h2
  simpa using h2

/-- Step 2, the discrepancy term (RR 586): if `|Disc_ρ| ≤ 1` and every site at which a move of `l` is made lies in the
finite set `U`, then `∑_x ∑_{z∼x} Disc_ρ(x, z, u_l(x)) (G(z) - G(x)) ≤ ∑_{x∈U} ∑_{z∼x} |G(x) - G(z)|`. -/
theorem finsum_stackDisc_mul_le {ρ : Stacks (zd d)} (hρ : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ 1)
    {l : List (Fin d → ℤ)} {U : Set (Fin d → ℤ)} (hUfin : U.Finite) (hlU : ∀ x ∈ l, x ∈ U)
    (G : (Fin d → ℤ) → ℝ) :
    ∑ᶠ x, ∑ z ∈ zdNbrs d x, stackDisc ρ x z (odometer l x) * (G z - G x) ≤
      ∑ᶠ x ∈ U, ∑ z ∈ zdNbrs d x, |G x - G z| := by
  classical
  rw [finsum_mem_def]
  refine finsum_le_finsum' ?_ ?_ fun x => ?_
  · refine (l.toFinset.finite_toSet).subset fun x hx => ?_
    rw [Function.mem_support] at hx
    rw [Finset.mem_coe, List.mem_toFinset]
    by_contra hxl
    apply hx
    rw [show odometer l x = 0 from List.count_eq_zero.2 hxl]
    simp
  · exact hUfin.subset fun x hx => by
      by_contra hxU
      exact hx (Set.indicator_of_notMem hxU _)
  · by_cases hx : x ∈ l
    · show _ ≤ U.indicator _ x
      rw [Set.indicator_of_mem (hlU x hx)]
      refine Finset.sum_le_sum fun z hz => ?_
      calc stackDisc ρ x z (odometer l x) * (G z - G x)
          ≤ |stackDisc ρ x z (odometer l x) * (G z - G x)| := le_abs_self _
        _ = |stackDisc ρ x z (odometer l x)| * |G z - G x| := abs_mul _ _
        _ ≤ 1 * |G z - G x| := mul_le_mul_of_nonneg_right (hρ x z (mem_zdNbrs.1 hz) _) (abs_nonneg _)
        _ = |G x - G z| := by rw [one_mul, abs_sub_comm]
    · show _ ≤ U.indicator _ x
      rw [show odometer l x = 0 from List.count_eq_zero.2 hx]
      simp only [stackDisc_zero, zero_mul, Finset.sum_const_zero]
      exact Set.indicator_nonneg (fun x _ => Finset.sum_nonneg fun z _ => abs_nonneg _) x

/-- Step 2, RR 591-601: for `u ≥ 0` of finite support with `u(y) = 0`, and `G` of finite support with `ΔG = -δ_y` in `U`
and `ΔG ≥ 0` off `U`, summation by parts gives `∑ G (nδ₀ + Δu) = n G(0) + ∑ u ΔG ≥ n G(0)`. -/
theorem le_finsum_mul_single_add_laplacian {U : Set (Fin d → ℤ)} {y : Fin d → ℤ} (n : ℕ) {G : (Fin d → ℤ) → ℝ}
    (hGfin : (Function.support G).Finite)
    (hΔG : ∀ x ∈ U, (zd d).laplacian G x = -(if x = y then 1 else 0))
    (hΔGout : ∀ x, x ∉ U → 0 ≤ (zd d).laplacian G x) {u : (Fin d → ℤ) → ℝ} (hu0 : ∀ x, 0 ≤ u x)
    (hufin : (Function.support u).Finite) (huy : u y = 0) :
    n * G 0 ≤ ∑ᶠ x, G x * ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x) := by
  classical
  have hsingle : ∑ᶠ x, G x * (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x = n * G 0 := by
    rw [finsum_eq_single _ 0 fun x hx => by rw [Pi.single_apply, if_neg hx, mul_zero], Pi.single_eq_same]
    ring
  have hfinG : ∀ g : (Fin d → ℤ) → ℝ, (Function.support fun x => G x * g x).Finite := fun g =>
    hGfin.subset (Function.support_mul_subset_left _ _)
  have e2 : ∑ᶠ x, G x * ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x)
      = n * G 0 + ∑ᶠ x, u x * (zd d).laplacian G x := by
    rw [← hsingle, ← Digraph.finsum_laplacian_mul_eq (zd d) (zd_isSimple d) (zd_isSymmetric d) u G hufin,
      ← finsum_add_distrib (hfinG _) ((hfinG ((zd d).laplacian u)).subset fun x hx => by
        rw [Function.mem_support] at hx ⊢
        rwa [mul_comm])]
    refine finsum_congr fun x => ?_
    ring
  have hnn : 0 ≤ ∑ᶠ x, u x * (zd d).laplacian G x := by
    refine finsum_nonneg fun x => ?_
    by_cases hx : x ∈ U
    · rw [hΔG x hx]
      by_cases hxy : x = y
      · rw [hxy, huy, zero_mul]
      · rw [if_neg hxy]
        simp
    · exact mul_nonneg (hu0 x) (hΔGout x hx)
  linarith

/-- Step 2, RR 568-609: the argument for one pile. Let `l` be legal moves from `nδ₀`, `η` the configuration they reach,
`U = {η ≥ 1}` and `G = 𝒢_U(y, ·)` for a site `y ∉ l` with `η(y) ≥ 1` (RR 568-570). Let `u ≥ 0` have finite support,
`u(y) = 0` and `nδ₀ + Δu ≤ 1` (the odometer of the divisible sandpile from `nδ₀`, RR 563-566). If `|Disc_ρ| ≤ 1`
(RR 586), then `(η(y) - 1) G(y) ≤ ∑_{x∈U} ∑_{z∼x} |G(x) - G(z)|`.

Proof (RR 571-609): every site `x` of `l` lies in `U` and differs from `y`, so `ΔG(x) = 0` (RR 571-574,
`eq:discrete-killed-green-laplacian`); `p.HPgeneral` (`summationByParts_zd_finsum`) has no odometer term and gives
`∑ G η ≤ n G(0) + E` (RR 584-590, the discrepancy term in `finsum_stackDisc_mul_le`); summation by parts against `u`
gives `∑ G σ = n G(0) + ∑ u ΔG ≥ n G(0)`, since `u(y) = 0`, `u ≥ 0` and `ΔG ≥ 0` off `U` (RR 591-601,
`le_finsum_mul_single_add_laplacian`); subtracting, `∑ G (η - σ) ≤ E` (RR 601-606), and every term
is nonnegative because `G = 0` off `U` and `η ≥ 1 ≥ σ` on `U` (RR 607-608), so the term at `y` is at most `E`, and
`σ(y) ≤ 1` (RR 608-609). -/
theorem sub_one_mul_killedGreen_le (hd : 1 ≤ d) {ρ : Stacks (zd d)}
    (hρ : ∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ 1) {n : ℕ} {l : List (Fin d → ℤ)}
    (hl : IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l) {η : (Fin d → ℤ) → ℤ}
    (hη : (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ = η) {U : Set (Fin d → ℤ)}
    (hU : U = {x | 1 ≤ η x}) {u : (Fin d → ℤ) → ℝ} (hu0 : ∀ x, 0 ≤ u x) (hufin : (Function.support u).Finite)
    (hσ : ∀ x, (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x ≤ 1) {y : Fin d → ℤ} (hyl : y ∉ l)
    (hy : 1 ≤ η y) (huy : u y = 0) :
    ((η y : ℝ) - 1) * (zdKilledGreen d U y y).toReal ≤
      ∑ᶠ x ∈ U, ∑ z ∈ zdNbrs d x, |(zdKilledGreen d U y x).toReal - (zdKilledGreen d U y z).toReal| := by
  classical
  -- `U` is finite: `η` has finite support
  have hUfin : U.Finite := by
    have hfin := support_moveList_finite ρ (s := StackState.init (Pi.single 0 (n : ℤ)))
      ((Set.finite_singleton (0 : Fin d → ℤ)).subset Pi.support_single_subset) l
    rw [hη] at hfin
    refine hfin.subset fun x hx => ?_
    rw [hU] at hx
    rw [Function.mem_support]
    have : 1 ≤ η x := hx
    omega
  have hyU : y ∈ U := by rw [hU]; exact hy
  set G : (Fin d → ℤ) → ℝ := fun x => (zdKilledGreen d U y x).toReal with hG
  have hG0 : ∀ x, 0 ≤ G x := fun x => ENNReal.toReal_nonneg
  have hGU : ∀ x, x ∉ U → G x = 0 := fun x hx => killedGreen_toReal_eq_zero_of_not_mem U y hx
  have hGfin : (Function.support G).Finite := killedGreen_support_finite U y hUfin
  -- `ΔG = -δ_y` in `U` (RR 571) and `ΔG ≥ 0` off `U` (RR 600-601)
  have hΔG : ∀ x ∈ U, (zd d).laplacian G x = -(if x = y then 1 else 0) := fun x hx =>
    KilledGreen.killedGreen_poisson hd U hUfin y x hx
  have hΔGout : ∀ x, x ∉ U → 0 ≤ (zd d).laplacian G x := fun x hx =>
    laplacian_killedGreen_nonneg_of_not_mem U y hx
  -- every site at which a move has been made lies in `U` (RR 572-573)
  have hlU : ∀ x ∈ l, x ∈ U := fun x hx => by
    rw [hU]
    show 1 ≤ η x
    rw [← hη]
    exact one_le_moveList_σ_of_mem ρ _ _ _ hl (Or.inl hx)
  have hcast : ∀ x, (((Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ) : ℝ) = (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x :=
    fun x => by
      rw [Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
  have hsingle : ∑ᶠ x, G x * (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x = n * G 0 := by
    rw [finsum_eq_single _ 0 fun x hx => by rw [Pi.single_apply, if_neg hx, mul_zero], Pi.single_eq_same]
    ring
  have hfinG : ∀ g : (Fin d → ℤ) → ℝ, (Function.support fun x => G x * g x).Finite := fun g =>
    hGfin.subset (Function.support_mul_subset_left _ _)
  -- `p.HPgeneral` applied to `nδ₀`, `η` and `G` (RR 584-586)
  have hHP := summationByParts_zd_finsum ρ (Pi.single 0 (n : ℤ)) η l hη G
  -- no odometer term: `ΔG` vanishes at the sites of `l` (RR 572-574, 584-585)
  have h1 : ∑ᶠ x, (odometer l x : ℝ) * (zd d).laplacian G x = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
    by_cases hx : x ∈ l
    · have hxy : x ≠ y := fun h => hyl (by rw [← h]; exact hx)
      rw [hΔG x (hlU x hx), if_neg hxy]
      ring
    · rw [show odometer l x = 0 from List.count_eq_zero.2 hx]
      simp
  -- the discrepancy term, with `|Disc_ρ| ≤ 1` (RR 586)
  set E := ∑ᶠ x ∈ U, ∑ z ∈ zdNbrs d x, |G x - G z| with hE
  have h2 : ∑ᶠ x, ∑ z ∈ zdNbrs d x, stackDisc ρ x z (odometer l x) * (G z - G x) ≤ E :=
    finsum_stackDisc_mul_le hρ hUfin hlU G
  -- RR 587-590: `∑ G η ≤ n G(0) + E`
  have hA : ∑ᶠ x, G x * (η x : ℝ) ≤ n * G 0 + E := by
    have e1 : ∑ᶠ x, G x * (((η x - (Pi.single 0 (n : ℤ) : (Fin d → ℤ) → ℤ) x : ℤ)) : ℝ)
        = ∑ᶠ x, G x * (η x : ℝ) - ∑ᶠ x, G x * (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x := by
      rw [← finsum_sub_distrib (hfinG _) (hfinG _)]
      refine finsum_congr fun x => ?_
      push_cast
      rw [hcast x]
      ring
    rw [e1, hsingle, h1, mul_zero, zero_add] at hHP
    linarith
  -- RR 591-601: `∑ G σ = n G(0) + ∑ u ΔG ≥ n G(0)`
  have hB : n * G 0 ≤ ∑ᶠ x, G x * ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x) :=
    le_finsum_mul_single_add_laplacian n hGfin hΔG hΔGout hu0 hufin huy
  -- RR 601-606: subtracting, `∑ G (η - σ) ≤ E`
  have hC : ∑ᶠ x, G x * ((η x : ℝ) - ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x)) ≤ E := by
    have e3 : ∑ᶠ x, G x * ((η x : ℝ) - ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x))
        = ∑ᶠ x, G x * (η x : ℝ) - ∑ᶠ x, G x * ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x) := by
      rw [← finsum_sub_distrib (hfinG _) (hfinG _)]
      exact finsum_congr fun x => by ring
    linarith
  -- RR 607-609: every term is nonnegative, so the term at `y` is at most `E`
  have hterm : ∀ x, 0 ≤ G x * ((η x : ℝ) - ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x)) := by
    intro x
    by_cases hx : x ∈ U
    · have hx1 : (1 : ℝ) ≤ η x := by
        rw [hU] at hx
        exact_mod_cast (show 1 ≤ η x from hx)
      exact mul_nonneg (hG0 x) (by linarith [hσ x])
    · rw [hGU x hx, zero_mul]
  have hy' := single_le_finsum y (hfinG _) hterm
  have hσy := hσ y
  have hGy := hG0 y
  calc ((η y : ℝ) - 1) * G y
      ≤ G y * ((η y : ℝ) - ((Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) y + (zd d).laplacian u y)) := by
        nlinarith
    _ ≤ E := le_trans hy' hC

/-- Step 2 (RR 562-611): there is `C₁ = C₁(d) ≥ 1` with the following property. Let `|Disc_ρ| ≤ 1` (RR 586), let `u ≥ 0`
have finite support with `nδ₀ + Δu ≤ 1` (the divisible sandpile, RR 563-566), let `r` satisfy `log r ≥ 1` and
`2r + 2 ≤ r²` ("`r` is large", RR 533), and let `0 < s ≤ 2r`. If legal moves `l` from `nδ₀` are made at sites of
`B_s`, then `η_s(y) ≤ C₁ log r` for every `y ∉ B_s` with `u(y) = 0`.

Proof (RR 568-611): if `η_s(y) ≥ 1`, then `y ∈ ∂B_s` (RR 543-544, `mem_outerBoundary_of_moveList_σ_ne_zero`), so
`s ≤ |y| < s + 1`, and `U = {η_s ≥ 1} ⊂ B_{s+1}` (RR 574). `l.greengradbound` (`greengradbound`) with `A = U`,
`R = s + 1` and `y` in place of `x` bounds the sum of `sub_one_mul_killedGreen_le` by
`C (2 + s - |y|)(1 + log((s + 2)/(2 + s - |y|))) ≤ 2|C| (1 + log(s + 2)) ≤ 6|C| log r` (RR 577-582; FILL: the
arithmetic, with `1 < 2 + s - |y| ≤ 2` and `s + 2 ≤ r²`), and `G(y) ≥ 1/(2d)` (`inv_le_killedGreen_self`) gives
`η_s(y) ≤ 1 + 12d|C| log r ≤ C₁ log r` with `C₁ = 1 + 12d|C|` (RR 609-611). -/
theorem frozen_pile_le (hd : 2 ≤ d) : ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ ρ : Stacks (zd d),
    (∀ x y, (zd d).Adj x y → ∀ m, |stackDisc ρ x y m| ≤ 1) → ∀ (n : ℕ) (u : (Fin d → ℤ) → ℝ), (∀ x, 0 ≤ u x) →
    (Function.support u).Finite →
    (∀ x, (Pi.single 0 (n : ℝ) : (Fin d → ℤ) → ℝ) x + (zd d).laplacian u x ≤ 1) →
    ∀ r s : ℝ, 1 ≤ Real.log r → 2 * r + 2 ≤ r ^ 2 → 0 < s → s ≤ 2 * r →
    ∀ l : List (Fin d → ℤ), IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l →
    (∀ x ∈ l, x ∈ zdBall d s) → ∀ y, y ∉ zdBall d s → u y = 0 →
      ((moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ y : ℝ) ≤ C₁ * Real.log r := by
  obtain ⟨Cg, hCg⟩ := greengradbound hd
  have hd1 : 1 ≤ d := by omega
  have hC0 : 0 ≤ 12 * (d : ℝ) * |Cg| := by positivity
  refine ⟨1 + 12 * d * |Cg|, le_add_of_nonneg_right hC0,
    fun ρ hρ n u hu0 hufin hσ r s hlogr hr2 hs hsr l hl hlB y hy huy => ?_⟩
  obtain ⟨η, hη⟩ : ∃ η, (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ = η := ⟨_, rfl⟩
  rw [hη]
  have hlog0 : 0 ≤ Real.log r := by linarith
  by_cases hy1 : 1 ≤ η y
  swap
  · have : (η y : ℝ) ≤ 0 := by exact_mod_cast (show η y ≤ 0 by omega)
    nlinarith
  -- `y ∈ ∂B_s`, so `s ≤ |y| < s + 1` (RR 568, 574)
  have hyb : y ∈ (zd d).outerBoundary (zdBall d s) :=
    mem_outerBoundary_of_moveList_σ_ne_zero ρ n hs hlB hy (by rw [hη]; omega)
  have hys1 : zdNorm y < s + 1 := outerBoundary_zdBall_subset hyb
  have hys0 : s ≤ zdNorm y := not_lt.1 hy
  -- `U ⊂ B_{s+1}` (RR 574)
  have hUB : {x | 1 ≤ η x} ⊆ zdBall d (s + 1) := fun x hx => by
    by_cases hxs : x ∈ zdBall d s
    · have h : zdNorm x < s := hxs
      show zdNorm x < s + 1
      linarith
    · have hx1 : 1 ≤ η x := hx
      exact outerBoundary_zdBall_subset
        (mem_outerBoundary_of_moveList_σ_ne_zero ρ n hs hlB hxs (by rw [hη]; omega))
  have hUfin : {x | 1 ≤ η x}.Finite := (PolynomialGrowth.finite_zdBall (s + 1)).subset hUB
  -- `l.greengradbound` with `A = U`, `R = s + 1` and `y` in place of `x` (RR 574-582)
  have hgrad := hCg (s + 1) (by linarith) {x | 1 ≤ η x} hUB y hy1 (1 + (s + 1) - zdNorm y) rfl
  -- RR 584-609
  have hcore := sub_one_mul_killedGreen_le hd1 hρ hl hη rfl hu0 hufin hσ (fun h => hy (hlB y h)) hy1 huy
  -- `G(y) ≥ 1/(2d)` (RR 609-610)
  have hGy := inv_le_killedGreen_self hd1 hUfin (show y ∈ {x | 1 ≤ η x} from hy1)
  -- `C(1 + log(s + 2)) ≤ C log r` (RR 579-580)
  obtain ⟨q, hq⟩ : ∃ q, q = 1 + (s + 1) - zdNorm y := ⟨_, rfl⟩
  rw [← hq] at hgrad
  have hq1 : 1 < q := by linarith
  have hq2 : q ≤ 2 := by linarith
  have hlogq0 : 0 ≤ Real.log ((s + 1 + 1) / q) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hlogq : Real.log ((s + 1 + 1) / q) ≤ Real.log (s + 2) :=
    Real.log_le_log (by positivity) (by rw [div_le_iff₀ (by linarith)]; nlinarith)
  have hlogs : Real.log (s + 2) ≤ 2 * Real.log r := by
    calc Real.log (s + 2) ≤ Real.log (r ^ 2) := Real.log_le_log (by linarith) (by linarith)
      _ = 2 * Real.log r := by rw [Real.log_pow]; push_cast; ring
  have hX0 : 0 ≤ q * (1 + Real.log ((s + 1 + 1) / q)) := by positivity
  have hX : q * (1 + Real.log ((s + 1 + 1) / q)) ≤ 6 * Real.log r := by nlinarith
  have hE : ∑ᶠ x ∈ {x | 1 ≤ η x}, ∑ z ∈ zdNbrs d x,
      |(zdKilledGreen d {x | 1 ≤ η x} y x).toReal - (zdKilledGreen d {x | 1 ≤ η x} y z).toReal|
      ≤ 6 * |Cg| * Real.log r :=
    calc _ ≤ Cg * q * (1 + Real.log ((s + 1 + 1) / q)) := hgrad
      _ ≤ |Cg| * (q * (1 + Real.log ((s + 1 + 1) / q))) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hX0
      _ ≤ |Cg| * (6 * Real.log r) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
      _ = 6 * |Cg| * Real.log r := by ring
  -- `η_s(y) ≤ C₁ log r` (RR 610-611)
  have hd2 : (0 : ℝ) < 2 * d := by positivity
  have hG1 : 1 ≤ 2 * d * (zdKilledGreen d {x | 1 ≤ η x} y y).toReal := by
    have := mul_le_mul_of_nonneg_left hGy hd2.le
    rwa [mul_inv_cancel₀ hd2.ne'] at this
  have hy1' : (1 : ℝ) ≤ η y := by exact_mod_cast hy1
  have key : (η y : ℝ) - 1 ≤ 2 * d * (((η y : ℝ) - 1) * (zdKilledGreen d {x | 1 ≤ η x} y y).toReal) := by
    nlinarith
  have hfin : (η y : ℝ) - 1 ≤ 12 * d * |Cg| * Real.log r := by
    have := mul_le_mul_of_nonneg_left (le_trans hcore hE) hd2.le
    nlinarith
  nlinarith

/-- RR 626-627: "`N_s ≤ C₁ P_s log r` by Step 2". If all moves are legal and made at sites of `B_s` and `η_s(y) ≤ K` for
every `y ∉ B_s`, then `N_s ≤ P_s K`: the sites of `B_{s+1} ∖ B_s` with `η_s ≥ 1` contribute at most `K` each, the
others nothing. -/
theorem frozenParticles_le (ρ : Stacks (zd d)) (n : ℕ) {s : ℝ} {l : List (Fin d → ℤ)}
    (hl : IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l) {η : (Fin d → ℤ) → ℤ}
    (hη : (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ = η) {K : ℝ}
    (hpile : ∀ y, y ∉ zdBall d s → (η y : ℝ) ≤ K) :
    (frozenParticles d s η : ℝ) ≤ frozenPiles d s η * K := by
  classical
  have hη0 : ∀ x, 0 ≤ η x := fun x => by
    rw [← hη]
    refine moveList_σ_nonneg ρ (fun x => ?_) hl x
    simp only [StackState.init, Pi.single_apply]
    split_ifs <;> omega
  unfold frozenParticles frozenPiles
  push_cast
  calc ∑ x ∈ zdBallFinset d (s + 1) \ zdBallFinset d s, (η x : ℝ)
      ≤ ∑ x ∈ zdBallFinset d (s + 1) \ zdBallFinset d s, if 1 ≤ η x then K else 0 :=
        Finset.sum_le_sum fun x hx => by
          split_ifs with h
          · exact hpile x fun h' => (Finset.mem_sdiff.1 hx).2 (mem_zdBallFinset.2 h')
          · have : η x = 0 := by have := hη0 x; omega
            simp [this]
    _ = _ := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end Step2

/-! ### Step 3 (RR 625-638): the number of frozen particles decreases -/

section Step3

/-- Step 3 (RR 627-638): `N_{s+1} ≤ N_s - P_s`. Let `η_s` be reached by legal moves `l` from `nδ₀` at sites of `B_s`
(`s > 0`), with `η_s ≤ 1` on `B_s`, and `η_{s+1}` from `η_s` by legal moves `l'` at sites of `B_{s+1}` (RR 627-629). A
legal move leaves at least one particle at its site (`one_le_moveList_σ_of_mem`), and `η_s ≤ 1` on `B_s`, so
`η_{s+1}` is positive at the `n - N_s` sites of `B_s` and the `P_s` sites of `∂B_s` where `η_s` is (RR 629-631);
hence at least `n - N_s + P_s` particles lie in `B_{s+1}` (RR 631-632), and `N_{s+1} ≤ N_s - P_s` (RR 633-635;
FILL: the counts of `frozenParticles_eq`). -/
theorem frozenParticles_succ_le (ρ : Stacks (zd d)) (n : ℕ) {s : ℝ} (hs : 0 < s) {l l' : List (Fin d → ℤ)}
    {η η' : (Fin d → ℤ) → ℤ} (hl : IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) l)
    (hlB : ∀ x ∈ l, x ∈ zdBall d s) (hη : (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l).σ = η)
    (hη1 : ∀ x ∈ zdBall d s, η x ≤ 1) (hl' : IsLegalSeq ρ (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) l) l')
    (hl'B : ∀ x ∈ l', x ∈ zdBall d (s + 1))
    (hη' : (moveList ρ (StackState.init (Pi.single 0 (n : ℤ))) (l ++ l')).σ = η') :
    frozenParticles d (s + 1) η' ≤ frozenParticles d s η - frozenPiles d s η := by
  classical
  have hσ₀ : ∀ x, 0 ≤ (StackState.init (Pi.single 0 (n : ℤ)) : StackState (Fin d → ℤ)).σ x := fun x => by
    simp only [StackState.init, Pi.single_apply]
    split_ifs <;> omega
  have hll' : IsLegalSeq ρ (StackState.init (Pi.single 0 (n : ℤ))) (l ++ l') :=
    (isLegalSeq_append ρ _ l l').2 ⟨hl, hl'⟩
  have hη0 : ∀ x, 0 ≤ η x := fun x => hη ▸ moveList_σ_nonneg ρ hσ₀ hl x
  have hη'0 : ∀ x, 0 ≤ η' x := fun x => hη' ▸ moveList_σ_nonneg ρ hσ₀ hll' x
  have hB' : ∀ x ∈ l ++ l', x ∈ zdBall d (s + 1) := fun x hx => by
    rcases List.mem_append.1 hx with h | h
    · have h' : zdNorm x < s := hlB x h
      show zdNorm x < s + 1
      linarith
    · exact hl'B x h
  -- `N_s = n - ∑_{B_s} η_s` and `N_{s+1} = n - ∑_{B_{s+1}} η_{s+1}`
  have e0 := frozenParticles_eq ρ n hs hlB
  rw [hη] at e0
  have e1 := frozenParticles_eq ρ n (by linarith) hB'
  rw [hη'] at e1
  -- a site occupied in `η_s` is occupied in `η_{s+1}` (RR 629-630)
  have hpers : ∀ x, 1 ≤ η x → 1 ≤ η' x := fun x hx => by
    rw [← hη', moveList_append]
    exact one_le_moveList_σ_of_mem ρ _ _ _ hl' (Or.inr (by rw [hη]; exact hx))
  -- `η_s ∈ {0, 1}` on `B_s`, so `∑_{B_s} η_s` counts the occupied sites of `B_s` (RR 630-631)
  have hK : ∑ x ∈ zdBallFinset d s, η x = ∑ x ∈ zdBallFinset d s, if 1 ≤ η x then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun x hx => by
      have h1 := hη1 x (mem_zdBallFinset.1 hx)
      have h0 := hη0 x
      split_ifs <;> omega
  -- at least `n - N_s + P_s` particles lie in `B_{s+1}` (RR 631-632)
  have hF : ∑ x ∈ zdBallFinset d (s + 1), (if 1 ≤ η x then (1 : ℤ) else 0)
      ≤ ∑ x ∈ zdBallFinset d (s + 1), η' x :=
    Finset.sum_le_sum fun x _ => by
      have h0 := hη'0 x
      have h1 := hpers x
      split_ifs with h
      · exact h1 h
      · exact h0
  have hsplit := Finset.sum_sdiff (f := fun x => if 1 ≤ η x then (1 : ℤ) else 0)
    (zdBallFinset_mono (show s ≤ s + 1 by linarith))
  have hP : (frozenPiles d s η : ℤ)
      = ∑ x ∈ zdBallFinset d (s + 1) \ zdBallFinset d s, if 1 ≤ η x then (1 : ℤ) else 0 := by
    unfold frozenPiles
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [e0, e1]
  linarith

end Step3

end LaplacianGrowth.RotorAggregate
