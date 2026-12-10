import LaplacianGrowth.Divisible.ExercisesExplodesRound

/-!
# The walk on `ℤ` killed at the origin (`x.explodesbutlimitexists` (d))

`chapter-solutions.tex` (pin `65beea4`), lines 4583-4598. The excess off the origin evolves by one round of the walk
killed on reaching the origin: `kup g (a) = (g(a-1) + g(a+1))/2` off `0`, and `0` at the origin (lines 4585-4587).
The mass that reaches the origin in a round is `(g(-1) + g(1))/2` (`mass_kup`, mass conservation), so after `r` rounds
the origin has received `hr g r = mass g - mass (kup^[r] g)` (`hr_add_mass`). "By recurrence" (line 4588) this tends
to `mass g`: the mass left after `r` rounds is `∑_b g(b) P_b{X_t ≠ 0 for 1 ≤ t ≤ r}` (`mass_iter`, FILL: the killed
rounds are the killed walk, by a first step `sv_succ`), and these survival probabilities tend to `0` since the walk on
`ℤ` visits the origin infinitely often (`sv_tendsto`, library `Polya.ae_infinite_visits_zd`).
-/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.Explodes

open Digraph Polya

/-! ### One killed round -/

/-- One round of the walk killed at the origin, acting on the excess off the origin. -/
noncomputable def kup (g : ℤ → ℝ) (a : ℤ) : ℝ := if a = 0 then 0 else (g (a - 1) + g (a + 1)) / 2

/-- The total mass `∑_a g(a)`. -/
noncomputable def mass (g : ℤ → ℝ) : ℝ := ∑' a, g a

/-- An excess off the origin: vanishing at `0`, nonnegative, supported in `[-M, M]` on the sites `a` with `a + p`
even. -/
def Good (g : ℤ → ℝ) (M : ℕ) (p : ℤ) : Prop :=
  g 0 = 0 ∧ (∀ a, 0 ≤ g a) ∧ ∀ a, g a ≠ 0 → -(M : ℤ) ≤ a ∧ a ≤ M ∧ (a + p) % 2 = 0

theorem summable_bsupp (f : ℤ → ℝ) (M : ℕ) (h : ∀ a, f a ≠ 0 → -(M : ℤ) ≤ a ∧ a ≤ M) : Summable f :=
  summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) M) fun a ha => by
    by_contra hne
    exact ha (Finset.mem_Icc.2 (h a hne))

theorem Good.summable_mul {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (φ : ℤ → ℝ) (s : ℤ) :
    Summable fun a => g (a + s) * φ a :=
  summable_bsupp _ (M + s.natAbs) fun a ha => by
    have := (hg.2.2 (a + s) (left_ne_zero_of_mul ha))
    have hs := Int.natAbs_eq s
    simp only [Nat.cast_add]
    omega

theorem Good.step {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) : Good (kup g) (M + 1) (p + 1) := by
  obtain ⟨h0, hnn, hs⟩ := hg
  refine ⟨by simp [Explodes.kup], fun a => ?_, fun a ha => ?_⟩
  · unfold Explodes.kup
    split_ifs
    · exact le_refl 0
    · have := hnn (a - 1)
      have := hnn (a + 1)
      positivity
  · unfold Explodes.kup at ha
    split_ifs at ha with ha0
    · exact absurd rfl ha
    · have hor : g (a - 1) ≠ 0 ∨ g (a + 1) ≠ 0 := by
        by_contra hc
        push Not at hc
        apply ha
        rw [hc.1, hc.2]
        norm_num
      rcases hor with h | h
      · have := hs _ h
        push_cast
        omega
      · have := hs _ h
        push_cast
        omega

theorem Good.iter {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (r : ℕ) :
    Good (kup^[r] g) (M + r) (p + r) := by
  induction r with
  | zero => simpa using hg
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have := ih.step
    convert this using 1 <;> omega

/-- Mass conservation for one round: the mass `(g(-1) + g(1))/2` reaches the origin (solution lines 4586-4587). -/
theorem mass_kup {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) :
    mass (kup g) = mass g - (g (-1) + g 1) / 2 := by
  have e : kup g = fun a => (g (a + -1) * (1 / 2) + g (a + 1) * (1 / 2)) -
      if a = 0 then (g (-1) + g 1) / 2 else 0 := by
    funext a
    unfold Explodes.kup
    split_ifs with ha
    · subst ha
      simp only [zero_add]
      ring
    · rw [sub_zero, ← sub_eq_add_neg]
      ring
  have s1 : Summable fun a => g (a + -1) * (1 / 2 : ℝ) := hg.summable_mul (fun _ => 1 / 2) (-1)
  have s2 : Summable fun a => g (a + 1) * (1 / 2 : ℝ) := hg.summable_mul (fun _ => 1 / 2) 1
  have s3 : Summable fun a : ℤ => if a = 0 then (g (-1) + g 1) / 2 else 0 := (hasSum_ite_eq 0 _).summable
  have t1 : ∑' a, g (a + -1) * (1 / 2) = mass g * (1 / 2) := by
    rw [tsum_mul_right]
    congr 1
    exact (Equiv.addRight (-1 : ℤ)).tsum_eq g
  have t2 : ∑' a, g (a + 1) * (1 / 2) = mass g * (1 / 2) := by
    rw [tsum_mul_right]
    congr 1
    exact (Equiv.addRight (1 : ℤ)).tsum_eq g
  unfold mass
  simp only [e]
  rw [(s1.add s2).tsum_sub s3, s1.tsum_add s2]
  unfold mass at t1 t2
  rw [t1, t2, tsum_ite_eq (0 : ℤ) (fun _ => (g (-1) + g 1) / 2)]
  ring

/-- The mass received by the origin during the first `r` rounds. -/
noncomputable def hr (g : ℤ → ℝ) : ℕ → ℝ
  | 0 => 0
  | r + 1 => hr g r + ((kup^[r] g) (-1) + (kup^[r] g) 1) / 2

theorem hr_add_mass {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (r : ℕ) :
    hr g r + mass (kup^[r] g) = mass g := by
  induction r with
  | zero => simp [hr]
  | succ r ih =>
    rw [hr, Function.iterate_succ_apply', mass_kup (hg.iter r)]
    linarith

theorem hr_nonneg {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (r : ℕ) : 0 ≤ hr g r := by
  induction r with
  | zero => simp [hr]
  | succ r ih =>
    rw [hr]
    have := (hg.iter r).2.1 (-1)
    have := (hg.iter r).2.1 1
    positivity

/-! ### The killed rounds are the killed walk -/

/-- The walk from `b` avoids the origin at the times `1, …, r`. -/
def survSet (r : ℕ) (b : ℤ) : Set (ℕ → ℝ) := {ω | ∀ t, 1 ≤ t → t ≤ r → (zd 1).walkPath (ExercisesLine.site b) ω t ≠ 0}

/-- `P_b{X_t ≠ 0 for 1 ≤ t ≤ r}`. -/
noncomputable def sv (r : ℕ) (b : ℤ) : ℝ := (driverLaw (survSet r b)).toReal

/-- The survival probability from a site off the origin, `0` at the origin. -/
noncomputable def svz (r : ℕ) (b : ℤ) : ℝ := if b = 0 then 0 else sv r b

theorem sv_zero (b : ℤ) : sv 0 b = 1 := by
  haveI : IsProbabilityMeasure (driverLaw : Measure (ℕ → ℝ)) := by unfold driverLaw; infer_instance
  have : survSet 0 b = Set.univ := by
    ext ω
    simp only [survSet, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro t h1 h2
    omega
  rw [sv, this, measure_univ, ENNReal.toReal_one]

theorem measurableSet_avoid (r : ℕ) :
    MeasurableSet {p : ℕ → (Fin 1 → ℤ) | ∀ t, 1 ≤ t → t ≤ r → p t ≠ 0} := by
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    (measurableSet_singleton (0 : Fin 1 → ℤ)).compl.preimage (measurable_pi_apply t)

/-- First step (FILL): `P_b{X_t ≠ 0, 1 ≤ t ≤ r + 1} = (1/2) ∑_{c = b ± 1, c ≠ 0} P_c{X_t ≠ 0, 1 ≤ t ≤ r}`. -/
theorem sv_succ (r : ℕ) (b : ℤ) : sv (r + 1) b = (svz r (b + 1) + svz r (b - 1)) / 2 := by
  have hdeg : 0 < (zd 1).deg (ExercisesLine.site b) := by show 0 < 2 * 1; norm_num
  have hP : ∀ y, MeasurableSet {ω | (fun p : ℕ → (Fin 1 → ℤ) => ∀ t, 1 ≤ t → t ≤ r + 1 → p t ≠ 0)
      (seqCons (ExercisesLine.site b) ((zd 1).walkPath y ω))} := fun y =>
    ((measurable_seqCons_path (ExercisesLine.site b)).comp (measurable_walkPath (zd 1) y)) (measurableSet_avoid (r + 1))
  have h := (zd 1).driverLaw_walkPath_firstStep (ExercisesLine.site b) hdeg
    (fun p : ℕ → (Fin 1 → ℤ) => ∀ t, 1 ≤ t → t ≤ r + 1 → p t ≠ 0) hP
  -- the event after the first step, from `c`
  have hstep : ∀ c : ℤ, driverLaw {ω | ∀ t, 1 ≤ t → t ≤ r + 1 →
      seqCons (ExercisesLine.site b) ((zd 1).walkPath (ExercisesLine.site c) ω) t ≠ 0} = if c = 0 then 0 else driverLaw (survSet r c) := by
    intro c
    split_ifs with hc
    · subst hc
      convert measure_empty (μ := (driverLaw : Measure (ℕ → ℝ)))
      ext ω
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hω
      exact hω 1 (le_refl 1) (by omega) (by
        show (zd 1).walkPath (ExercisesLine.site 0) ω 0 = 0
        funext i
        rfl)
    · congr 1
      ext ω
      simp only [survSet, Set.mem_setOf_eq]
      constructor
      · intro hω t h1 h2
        exact hω (t + 1) (by omega) (by omega)
      · intro hω t h1 h2
        obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
        rcases Nat.eq_zero_or_pos s with hs | hs
        · subst hs
          show (zd 1).walkPath (ExercisesLine.site c) ω 0 ≠ 0
          intro h0
          apply hc
          have := congrFun h0 0
          exact this
        · exact hω s hs (by omega)
  have h1lt : 1 < (zd 1).deg (ExercisesLine.site b) := by show 1 < 2 * 1; norm_num
  have hh0 : (zd 1).head (ExercisesLine.site b) ⟨0, hdeg⟩ = ExercisesLine.site (b + 1) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [zd, ExercisesLine.site]
  have hh1 : (zd 1).head (ExercisesLine.site b) ⟨1, h1lt⟩ = ExercisesLine.site (b - 1) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp [zd, ExercisesLine.site]
  have hsum : ∀ F : Fin ((zd 1).deg (ExercisesLine.site b)) → ℝ≥0∞, ∑ i, F i = F ⟨0, hdeg⟩ + F ⟨1, h1lt⟩ :=
    fun F => Fin.sum_univ_two F
  unfold sv
  rw [show survSet (r + 1) b = {ω | (fun p : ℕ → (Fin 1 → ℤ) => ∀ t, 1 ≤ t → t ≤ r + 1 → p t ≠ 0)
    ((zd 1).walkPath (ExercisesLine.site b) ω)} from rfl, h, hsum]
  rw [hh0, hh1, hstep, hstep]
  have hd2 : ((zd 1).deg (ExercisesLine.site b) : ℝ≥0∞) = 2 := by show ((2 * 1 : ℕ) : ℝ≥0∞) = 2; norm_num
  rw [hd2]
  unfold svz
  have hfin : ∀ c, (if c = (0 : ℤ) then (0 : ℝ≥0∞) else driverLaw (survSet r c)) ≠ ⊤ := fun c => by
    split_ifs
    · exact ENNReal.zero_ne_top
    · exact measure_ne_top _ _
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (hfin _)) (ENNReal.mul_ne_top (by simp) (hfin _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
  have hc : ∀ c, (if c = (0 : ℤ) then (0 : ℝ≥0∞) else driverLaw (survSet r c)).toReal =
      if c = 0 then 0 else sv r c := fun c => by
    split_ifs
    · rfl
    · rfl
  rw [hc, hc, ENNReal.toReal_ofNat]
  ring

/-- Recurrence (solution line 4588): the survival probabilities tend to `0`, since the walk on `ℤ` visits the origin
infinitely often (library `Polya.ae_infinite_visits_zd`). -/
theorem sv_tendsto (b : ℤ) : Tendsto (fun r => sv r b) atTop (𝓝 0) := by
  have hanti : Antitone fun r => survSet r b := fun r r' hrr ω hω t h1 h2 => hω t h1 (h2.trans hrr)
  have hmeas : ∀ r, MeasurableSet (survSet r b) := fun r =>
    (measurable_walkPath (zd 1) (ExercisesLine.site b)) (measurableSet_avoid r)
  have hlim := tendsto_measure_iInter_atTop (μ := (driverLaw : Measure (ℕ → ℝ)))
    (fun r => (hmeas r).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  have hnull : driverLaw (⋂ r, survSet r b) = 0 := by
    have hae := ae_infinite_visits_zd (le_refl 1) (by norm_num) (ExercisesLine.site b) 0
    rw [ae_iff] at hae
    refine measure_mono_null (fun ω hω => ?_) hae
    simp only [Set.mem_iInter] at hω
    simp only [Set.mem_setOf_eq, Set.not_infinite]
    refine (Set.finite_singleton 0).subset fun k hk => ?_
    rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · exact Set.mem_singleton_iff.2 hk0
    · have := hω k
      simp only [survSet, Set.mem_setOf_eq] at this
      exact absurd hk (this k hk0 le_rfl)
  rw [hnull] at hlim
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  rw [ENNReal.toReal_zero] at this
  exact this

/-- The mass left after `r` rounds is `∑_b g(b) P_b{X_t ≠ 0, 1 ≤ t ≤ r}` (FILL: the killed rounds are the killed
walk). -/
theorem mass_iter {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) (r : ℕ) :
    mass (kup^[r] g) = ∑' b, g b * sv r b := by
  induction r generalizing g M p with
  | zero =>
    simp only [Function.iterate_zero_apply, sv_zero, mul_one]
    rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih hg.step]
    have hpt : ∀ b, kup g b * sv r b = (g (b + -1) * svz r b + g (b + 1) * svz r b) / 2 := fun b => by
      unfold Explodes.kup svz
      by_cases hb : b = 0
      · rw [if_pos hb, if_pos hb]
        ring
      · rw [if_neg hb, if_neg hb, sub_eq_add_neg]
        ring
    simp only [hpt]
    have s1 := hg.summable_mul (svz r) (-1)
    have s2 := hg.summable_mul (svz r) 1
    rw [tsum_div_const, s1.tsum_add s2]
    have e1 : ∑' b, g (b + -1) * svz r b = ∑' c, g c * svz r (c + 1) := by
      have := (Equiv.addRight (1 : ℤ)).tsum_eq (fun b => g (b + -1) * svz r b)
      simp only [Equiv.coe_addRight, add_neg_cancel_right] at this
      exact this.symm
    have e2 : ∑' b, g (b + 1) * svz r b = ∑' c, g c * svz r (c + -1) := by
      have := (Equiv.addRight (-1 : ℤ)).tsum_eq (fun b => g (b + 1) * svz r b)
      simp only [Equiv.coe_addRight, neg_add_cancel_right] at this
      exact this.symm
    have s3 : Summable fun c => g c * svz r (c + 1) := by
      simpa using hg.summable_mul (fun c => svz r (c + 1)) 0
    have s4 : Summable fun c => g c * svz r (c + -1) := by
      simpa using hg.summable_mul (fun c => svz r (c + -1)) 0
    rw [e1, e2, ← s3.tsum_add s4, ← tsum_div_const]
    refine tsum_congr fun c => ?_
    rw [sv_succ, sub_eq_add_neg]
    ring

/-- The mass left after `r` rounds tends to `0` (solution line 4588). -/
theorem mass_iter_tendsto {g : ℤ → ℝ} {M : ℕ} {p : ℤ} (hg : Good g M p) :
    Tendsto (fun r => mass (kup^[r] g)) atTop (𝓝 0) := by
  have hfin : ∀ r, ∀ b ∉ Finset.Icc (-(M : ℤ)) M, g b * sv r b = 0 := fun r b hb => by
    by_contra hne
    exact hb (Finset.mem_Icc.2 ⟨(hg.2.2 b (left_ne_zero_of_mul hne)).1, (hg.2.2 b (left_ne_zero_of_mul hne)).2.1⟩)
  have hsum : ∀ r, ∑' b, g b * sv r b = ∑ b ∈ Finset.Icc (-(M : ℤ)) M, g b * sv r b :=
    fun r => tsum_eq_sum (hfin r)
  simp only [mass_iter hg, hsum]
  have := tendsto_finsetSum (Finset.Icc (-(M : ℤ)) M) fun b _ => (sv_tendsto b).const_mul (g b)
  simpa using this

end LaplacianGrowth.Explodes
