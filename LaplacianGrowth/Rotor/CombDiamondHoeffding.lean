import LaplacianGrowth.Rotor.CombDiamondBall

/-!
# Hoeffding for the labels of the comb

Moved unchanged from `LaplacianGrowth.Rotor.CombDiamond`, which imports this file. Sections: Definitions for the
probabilistic estimates; Squeeze; Hoeffding for the labels, and the good event; Auxiliary: iterates of `combPar` are
nonzero below the distance; Degree is positive; Degree is even; The label as a sum; Few non-straight steps.
-/

open MeasureTheory

namespace LaplacianGrowth

/-! ### Definitions for the probabilistic estimates -/

section Defs

variable {d : ℕ}

/-- `y` continues straight from its parent: `y = 2 par y - par (par y)`. -/
def CombStraight (y : Fin d → ℤ) : Prop := y = combPar y + combPar y - combPar (combPar y)

open Classical in
/-- The summand of the label contributed by the vertex `par y` (`eq:comb-first-circuit`): `1` if the edge `(par y, par (par y))`
precedes the edge `(par y, y)`. -/
noncomputable def combInd (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (y : Fin d → ℤ) : ℕ :=
  if G.EdgePrecedes ρ (combPar y) (combPar (combPar y)) y then 1 else 0

/-- The Hoeffding bound for the labels (`chapter-rotor-basic.tex` lines 2317-2332): for `x ≠ 0` and `u ≥ 0`,
`ℙ{|h(x) - ‖x‖₁/2| > u + d/2} ≤ 2 exp(-2u²/‖x‖₁)`. -/
def LabelConc (G : Digraph (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, x ≠ 0 → ∀ u : ℝ, 0 ≤ u →
    G.uniformRotorLaw {ρ | u + (d : ℝ) / 2 < |(G.combLabel ρ x : ℝ) - (combDist x : ℝ) / 2|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * u ^ 2 / (combDist x : ℝ)))

end Defs

/-! ### Squeeze -/

section Squeeze
open Filter Topology

theorem comb_exists_index (T : ℕ → ℕ) (N0 : ℕ) (hT : ∀ n, N0 ≤ n → T n < T (n + 1)) :
    ∀ t, T N0 ≤ t → ∃ n, N0 ≤ n ∧ T n ≤ t ∧ t < T (n + 1) := by
  classical
  have hmono : StrictMono (fun k => T (N0 + k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := hT (N0 + k) (Nat.le_add_right _ _)
    simpa [← add_assoc] using this
  intro t ht
  have h : ∃ m, N0 ≤ m ∧ t < T m := by
    refine ⟨N0 + (t + 1), by omega, ?_⟩
    have := hmono.id_le (t + 1)
    simp only [id] at this
    omega
  have hm := Nat.find_spec h
  have hne : Nat.find h ≠ N0 := by
    intro heq
    have := hm.2
    rw [heq] at this
    omega
  have hm1 : N0 ≤ Nat.find h - 1 := by
    have := hm.1
    omega
  refine ⟨Nat.find h - 1, hm1, ?_, ?_⟩
  · have := Nat.find_min h (m := Nat.find h - 1) (by omega)
    push Not at this
    exact this hm1
  · have : Nat.find h - 1 + 1 = Nat.find h := by
      have := hm.1
      omega
    rw [this]
    exact hm.2

theorem comb_core (d : ℕ) (hd : 1 ≤ d) (A T R n : ℕ → ℕ) (N0 : ℕ) (c0 c1 : ℝ) (hc1 : 0 < c1)
    (hn : Tendsto n atTop atTop)
    (hb : ∀ t, T N0 ≤ t → T (n t) ≤ t ∧ t < T (n t + 1) ∧ A (n t) ≤ R t ∧ R t ≤ A (n t + 1))
    (hA : Tendsto (fun k : ℕ => (A k : ℝ) / (k : ℝ) ^ d) atTop (𝓝 c0))
    (hTl : Tendsto (fun k : ℕ => (T k : ℝ) / (k : ℝ) ^ (d + 1)) atTop (𝓝 c1)) :
    Tendsto (fun t : ℕ => (R t : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) atTop
      (𝓝 (c0 * (c1⁻¹) ^ ((d : ℝ) / (d + 1)))) := by
  set p : ℝ := (d : ℝ) / (d + 1) with hp
  have hn1 : Tendsto (fun t => n t + 1) atTop atTop := tendsto_atTop_mono (fun t => Nat.le_add_right _ 1) hn
  have hr : Tendsto (fun k : ℕ => ((k : ℝ) + 1) / k) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
  have hrn : Tendsto (fun t => ((n t : ℝ) + 1) / (n t : ℝ)) atTop (𝓝 1) := hr.comp hn
  have hu : Tendsto (fun t => (T (n t) : ℝ) / (n t : ℝ) ^ (d + 1)) atTop (𝓝 c1) := hTl.comp hn
  have hv : Tendsto (fun t => (T (n t + 1) : ℝ) / ((n t + 1 : ℕ) : ℝ) ^ (d + 1)) atTop (𝓝 c1) :=
    hTl.comp hn1
  have hev : ∀ᶠ t in atTop, T N0 ≤ t ∧ 0 < n t ∧ 0 < t := by
    filter_upwards [eventually_ge_atTop (T N0), hn.eventually_gt_atTop 0,
      eventually_gt_atTop 0] with t h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- t / n^(d+1) -> c1
  have hw : Tendsto (fun t => (T (n t + 1) : ℝ) / ((n t + 1 : ℕ) : ℝ) ^ (d + 1) *
      (((n t : ℝ) + 1) / (n t : ℝ)) ^ (d + 1)) atTop (𝓝 (c1 * 1 ^ (d + 1))) :=
    hv.mul (hrn.pow (d + 1))
  rw [one_pow, mul_one] at hw
  have hq0 : Tendsto (fun t : ℕ => (t : ℝ) / (n t : ℝ) ^ (d + 1)) atTop (𝓝 c1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hw ?_ ?_
    · filter_upwards [hev] with t ⟨h1, h2, h3⟩
      obtain ⟨b1, b2, b3, b4⟩ := hb t h1
      have : (0 : ℝ) < (n t : ℝ) ^ (d + 1) := by positivity
      exact div_le_div_of_nonneg_right (by exact_mod_cast b1) this.le
    · filter_upwards [hev] with t ⟨h1, h2, h3⟩
      obtain ⟨b1, b2, b3, b4⟩ := hb t h1
      have hnn : (n t : ℝ) ≠ 0 := by positivity
      have : (0 : ℝ) < (n t : ℝ) ^ (d + 1) := by positivity
      have heq : (T (n t + 1) : ℝ) / ((n t + 1 : ℕ) : ℝ) ^ (d + 1) *
          (((n t : ℝ) + 1) / (n t : ℝ)) ^ (d + 1) = (T (n t + 1) : ℝ) / (n t : ℝ) ^ (d + 1) := by
        push_cast
        have : ((n t : ℝ) + 1) ≠ 0 := by positivity
        rw [div_pow]
        field_simp
      rw [heq]
      exact div_le_div_of_nonneg_right (by exact_mod_cast b2.le) this.le
  have hq : Tendsto (fun t : ℕ => (n t : ℝ) ^ (d + 1) / (t : ℝ)) atTop (𝓝 c1⁻¹) := by
    have := hq0.inv₀ hc1.ne'
    simpa [inv_div] using this
  have hg : Tendsto (fun t : ℕ => (n t : ℝ) ^ d / (t : ℝ) ^ p) atTop (𝓝 (c1⁻¹ ^ p)) := by
    have := hq.rpow_const (p := p) (Or.inl (inv_pos.mpr hc1).ne')
    refine this.congr' ?_
    filter_upwards [hev] with t ⟨h1, h2, h3⟩
    rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n t : ℝ) (d + 1),
      ← Real.rpow_mul (by positivity)]
    have e : ((d + 1 : ℕ) : ℝ) * p = (d : ℝ) := by
      rw [hp]
      push_cast
      field_simp
    rw [e, Real.rpow_natCast]
  have hlow : Tendsto (fun t : ℕ => (A (n t) : ℝ) / (t : ℝ) ^ p) atTop
      (𝓝 (c0 * c1⁻¹ ^ p)) := by
    have := (hA.comp hn).mul hg
    refine this.congr' ?_
    filter_upwards [hev] with t ⟨h1, h2, h3⟩
    have : (n t : ℝ) ^ d ≠ 0 := by positivity
    simp only [Function.comp]
    field_simp
  have hup : Tendsto (fun t : ℕ => (A (n t + 1) : ℝ) / (t : ℝ) ^ p) atTop
      (𝓝 (c0 * c1⁻¹ ^ p)) := by
    have := (((hA.comp hn1).mul (hrn.pow d)).mul hg)
    rw [one_pow, mul_one] at this
    refine this.congr' ?_
    filter_upwards [hev] with t ⟨h1, h2, h3⟩
    have h4 : (n t : ℝ) ^ d ≠ 0 := by positivity
    have h5 : ((n t : ℝ) + 1) ^ d ≠ 0 := by positivity
    have h6 : (n t : ℝ) ≠ 0 := by positivity
    simp only [Function.comp]
    push_cast
    rw [div_pow]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [hev] with t ⟨h1, h2, h3⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb t h1
    have : (0 : ℝ) < (t : ℝ) ^ p := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast b3) this.le
  · filter_upwards [hev] with t ⟨h1, h2, h3⟩
    obtain ⟨b1, b2, b3, b4⟩ := hb t h1
    have : (0 : ℝ) < (t : ℝ) ^ p := by positivity
    exact div_le_div_of_nonneg_right (by exact_mod_cast b4) this.le

/-- The limit `(2(d+1)!)^{d/(d+1)}/d!` of `#R_t / t^{d/(d+1)}` in `c.comb-range-growth` (book `65beea4`
`chapter-rotor-basic.tex` line 2396). -/
noncomputable def combRangeConst (d : ℕ) : ℝ := (2 * ((d + 1).factorial : ℝ)) ^ ((d : ℝ) / (d + 1)) / (d.factorial : ℝ)

theorem comb_const_identity (d : ℕ) (hd : 1 ≤ d) :
    (2 : ℝ) ^ (2 * d) / (d.factorial : ℝ) *
        (((2 : ℝ) ^ (2 * d + 1) / ((d + 1).factorial : ℝ))⁻¹) ^ ((d : ℝ) / (d + 1)) =
      combRangeConst d := by
  unfold combRangeConst
  set p : ℝ := (d : ℝ) / (d + 1) with hp
  have hdpos : (0 : ℝ) < d + 1 := by positivity
  have h2 : (2 : ℝ) ^ (2 * d) = 2 ^ p * ((2 : ℝ) ^ (2 * d + 1)) ^ p := by
    rw [← Real.rpow_natCast (2 : ℝ) (2 * d + 1), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) (2 * d)]
    congr 1
    rw [hp]
    push_cast
    field_simp
    ring
  have hf : (0 : ℝ) < ((d + 1).factorial : ℝ) := by positivity
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * d + 1) := by positivity
  rw [inv_div, Real.div_rpow hf.le h2pos.le, Real.mul_rpow (by norm_num) hf.le, h2]
  have : ((2 : ℝ) ^ (2 * d + 1)) ^ p ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
  field_simp

theorem comb_squeeze (d : ℕ) (hd : 1 ≤ d) (A T R : ℕ → ℕ) (N0 : ℕ)
    (hT : ∀ n, N0 ≤ n → T n < T (n + 1))
    (hsq : ∀ n t, N0 ≤ n → T n ≤ t → t < T (n + 1) → A n ≤ R t ∧ R t ≤ A (n + 1))
    (hA : Filter.Tendsto (fun n : ℕ => (A n : ℝ) / (n : ℝ) ^ d) Filter.atTop (nhds (2 ^ (2 * d) / (d.factorial : ℝ))))
    (hTl : Filter.Tendsto (fun n : ℕ => (T n : ℝ) / (n : ℝ) ^ (d + 1)) Filter.atTop
      (nhds (2 ^ (2 * d + 1) / ((d + 1).factorial : ℝ)))) :
    Filter.Tendsto (fun t : ℕ => (R t : ℝ) / (t : ℝ) ^ ((d : ℝ) / (d + 1))) Filter.atTop
      (nhds (combRangeConst d)) := by
  classical
  have hex := comb_exists_index T N0 hT
  have hex' : ∀ t, ∃ n, T N0 ≤ t → N0 ≤ n ∧ T n ≤ t ∧ t < T (n + 1) := by
    intro t
    by_cases ht : T N0 ≤ t
    · obtain ⟨n, hn⟩ := hex t ht
      exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose n hn using hex'
  have hmono : StrictMono (fun k => T (N0 + k)) := by
    apply strictMono_nat_of_lt_succ
    intro k
    have := hT (N0 + k) (Nat.le_add_right _ _)
    simpa [← add_assoc] using this
  have hn_tend : Tendsto n atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨T (N0 + K), fun t ht => ?_⟩
    have h0 : T N0 ≤ T (N0 + K) := by
      have := hmono.monotone (Nat.zero_le K)
      simpa using this
    obtain ⟨h1, h2, h3⟩ := hn t (le_trans h0 ht)
    by_contra hlt
    push Not at hlt
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le h1
    have h4 : T (N0 + (j + 1)) ≤ T (N0 + K) := hmono.monotone (by omega)
    have h5 : n t + 1 = N0 + (j + 1) := by omega
    rw [h5] at h3
    omega
  have key := comb_core d hd A T R n N0 _ _ (by positivity) hn_tend
    (fun t ht => by
      obtain ⟨h1, h2, h3⟩ := hn t ht
      exact ⟨h2, h3, hsq (n t) t h1 h2 h3⟩) hA hTl
  rw [← comb_const_identity d hd]
  exact key

end Squeeze

/-! ### Hoeffding for the labels, and the good event -/

section T1
variable {d : ℕ}
variable {d : ℕ}

/-! ### Auxiliary: iterates of `combPar` are nonzero below the distance -/

theorem iter_ne_zero {x : Fin d → ℤ} {k : ℕ} (hk : k < combDist x) : combPar^[k] x ≠ 0 := by
  intro h
  have := combDist_iterate_par x k
  rw [h, combDist_zero] at this
  omega

/-! ### Degree is positive -/

theorem comb_deg_pos (hd : 1 ≤ d) (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (v : Fin d → ℤ) : 1 ≤ G.deg v := by
  have key : ∀ w, G.Adj v w → 1 ≤ G.deg v := by
    rintro w ⟨i, -⟩
    have := i.pos
    omega
  by_cases hv : v = 0
  · subst hv
    set i0 : Fin d := ⟨0, hd⟩ with hi0
    set w : Fin d → ℤ := Pi.single i0 1 with hw
    have hwne : w ≠ 0 := by
      intro h
      have := congrFun h i0
      simp [hw] at this
    have hpar : combPar w = 0 := by
      obtain ⟨j, hj, hp⟩ := combPar_top hwne
      have hji : j = i0 := by
        by_contra hne
        exact hj.1 (by simp [hw, hne])
      rw [hji] at hp
      rw [hp]
      funext l
      by_cases hl : l = i0
      · subst hl; simp [hw]
      · simp [hw, hl]
    exact key w ((hG.2 0 w).2 (Or.inr ⟨hwne, hpar.symm⟩))
  · exact key (combPar v) ((hG.2 v _).2 (Or.inl ⟨hv, rfl⟩))

/-! ### Degree is even -/

theorem comb_par_add_single {v : Fin d → ℤ} {j k : Fin d} (hj : IsTop v j) (hjk : j < k) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    combPar (v + Pi.single k s) = v ∧ v + Pi.single k s ≠ 0 := by
  have hvk : v k = 0 := hj.2 k hjk
  have hsne : s ≠ 0 := by rcases hs with h | h <;> simp [h]
  have hsg : Int.sign s = s := by rcases hs with h | h <;> simp [h]
  have hck : (v + Pi.single k s : Fin d → ℤ) k = s := by simp [hvk]
  have htop : IsTop (v + Pi.single k s) k := by
    refine ⟨by rw [hck]; exact hsne, fun l hl => ?_⟩
    have : l ≠ k := ne_of_gt hl
    have h2 := hj.2 l (lt_trans hjk hl)
    simp [*]
  refine ⟨?_, fun h => htop.1 (by rw [h]; simp)⟩
  rw [par_of_top htop, hck, hsg]
  funext l
  by_cases hl : l = k
  · subst hl; simp [hvk]
  · simp [hl]

theorem comb_par_straight {v : Fin d → ℤ} {j : Fin d} (hj : IsTop v j) :
    combPar (v + v - combPar v) = v ∧ v + v - combPar v ≠ 0 := by
  have hpv := par_of_top hj
  have hsa : (v j + Int.sign (v j)) ≠ 0 := by
    rcases lt_or_gt_of_ne hj.1 with h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; omega
    · rw [Int.sign_eq_one_of_pos h]; omega
  have hy : v + v - combPar v = Function.update v j (v j + Int.sign (v j)) := by
    funext l
    by_cases hl : l = j
    · subst hl; rw [hpv]; simp
    · rw [hpv]; simp [hl]
  have htop : IsTop (v + v - combPar v) j := by
    rw [hy]
    refine ⟨by simpa using hsa, fun l hl => ?_⟩
    simp [Function.update, Ne.symm (ne_of_lt hl), hj.2 l hl]
  refine ⟨?_, fun h => htop.1 (by rw [h]; simp)⟩
  rw [par_of_top htop, hy]
  funext l
  by_cases hl : l = j
  · subst hl; simp [int_sign_add_sign hj.1]
  · simp [hl]

theorem comb_adj_reflect {v y : Fin d → ℤ} (hv : v ≠ 0) (h : CombAdj v y) : CombAdj v (v + v - y) := by
  obtain ⟨j, hj⟩ := exists_top hv
  rcases h with ⟨-, rfl⟩ | ⟨hy, hp⟩
  · exact Or.inr ⟨(comb_par_straight hj).2, (comb_par_straight hj).1.symm⟩
  · obtain ⟨k, hk⟩ := exists_top hy
    rcases step_top hy hv hp.symm hj hk with ⟨hs, -⟩ | ⟨hjk, -, hc | hc⟩
    · left
      refine ⟨hv, ?_⟩
      rw [hs]; abel
    · right
      have : v + v - y = v + Pi.single k (-1 : ℤ) := by
        rw [hc, Pi.single_neg]; abel
      rw [this]
      obtain ⟨h1, h2⟩ := comb_par_add_single hj hjk (s := -1) (Or.inr rfl)
      exact ⟨h2, h1.symm⟩
    · right
      have : v + v - y = v + Pi.single k (1 : ℤ) := by
        rw [hc]; abel
      rw [this]
      obtain ⟨h1, h2⟩ := comb_par_add_single hj hjk (s := 1) (Or.inl rfl)
      exact ⟨h2, h1.symm⟩

theorem comb_deg_even (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) {v : Fin d → ℤ} (hv : v ≠ 0) : Even (G.deg v) := by
  classical
  set s : Finset (Fin d → ℤ) := Finset.univ.image (G.head v) with hs
  have hmem : ∀ a, a ∈ s ↔ CombAdj v a := by
    intro a
    rw [← hG.2 v a, hs, Finset.mem_image]
    constructor
    · rintro ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, hi⟩; exact ⟨i, Finset.mem_univ _, hi⟩
  have hcard : s.card = G.deg v := by
    rw [hs, Finset.card_image_of_injective _ (hG.1.2 v)]
    simp
  have hsum : ∑ x ∈ s, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun a _ => v + v - a) (fun a _ => ?_) (fun a ha _ => ?_) (fun a ha => ?_) (fun a _ => ?_)
    · have : (1 : ZMod 2) + 1 = 0 := by decide
      exact this
    · intro heq
      have hav : a = v := by
        funext l
        have := congrFun heq l
        simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
        omega
      obtain ⟨i, hi⟩ := (hG.2 v a).2 ((hmem a).1 ha)
      exact hG.1.1 v i (hi.trans hav)
    · exact (hmem _).2 (comb_adj_reflect hv ((hmem a).1 ha))
    · funext l; simp
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).1 hsum

/-! ### The label as a sum -/

theorem comb_label_eq_sum (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (m : ℕ) {x : Fin d → ℤ}
    (hx : combDist x = m + 1) :
    G.combLabel ρ x = 1 + ∑ k ∈ Finset.range m, combInd G ρ (combPar^[k] x) := by
  induction m generalizing x with
  | zero =>
    have hx0 : x ≠ 0 := fun h => by rw [h, combDist_zero] at hx; omega
    have hp : combPar x = 0 := by
      rw [← combDist_eq_zero_iff, combDist_par, hx]
    rw [combLabel_of_par_eq_zero G ρ hx0 hp]
    simp
  | succ m ih =>
    have hx0 : x ≠ 0 := fun h => by rw [h, combDist_zero] at hx; omega
    have hd1 : combDist (combPar x) = m + 1 := by rw [combDist_par, hx]; rfl
    have hp0 : combPar x ≠ 0 := fun h => by rw [h, combDist_zero] at hd1; omega
    rw [combLabel_succ G ρ hx0 hp0, ih hd1, Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq, combInd, add_assoc]
    congr

/-! ### Few non-straight steps -/

open Classical in
theorem comb_nonstraight_aux (m : ℕ) : ∀ (y : Fin d → ℤ) (j : Fin d), IsTop y j → m < combDist y →
    ∃ j', IsTop (combPar^[m] y) j' ∧
      ((Finset.range m).filter (fun k => ¬ CombStraight (combPar^[k] y))).card + j'.val ≤ j.val := by
  induction m with
  | zero => intro y j hj _; exact ⟨j, hj, by simp⟩
  | succ m ih =>
    intro y j hj hm
    have hy0 : y ≠ 0 := fun h => by rw [h, combDist_zero] at hm; omega
    have hd1 : combDist (combPar y) = combDist y - 1 := combDist_par y
    have hv0 : combPar y ≠ 0 := fun h => by rw [h, combDist_zero] at hd1; omega
    obtain ⟨j', hj'⟩ := exists_top hv0
    obtain ⟨j'', hj'', hc⟩ := ih (combPar y) j' hj' (by omega)
    refine ⟨j'', by rw [Function.iterate_succ_apply]; exact hj'', ?_⟩
    have hstep : (if CombStraight y then 0 else 1) + j'.val ≤ j.val := by
      rcases step_top hy0 hv0 rfl hj' hj with ⟨hs, hkj⟩ | ⟨hlt, hns, -⟩
      · have hs' : CombStraight y := hs
        rw [if_pos hs', hkj]; omega
      · have hns' : ¬ CombStraight y := hns
        rw [if_neg hns']
        have := Fin.lt_def.1 hlt
        omega
    have hcard : ((Finset.range (m + 1)).filter (fun k => ¬ CombStraight (combPar^[k] y))).card =
        ((Finset.range m).filter (fun k => ¬ CombStraight (combPar^[k] (combPar y)))).card +
          (if CombStraight y then 0 else 1) := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      by_cases h : CombStraight y <;> simp [h] <;> (congr 1; funext x; congr)
    rw [hcard]
    omega

open Classical in
theorem comb_nonstraight_count (hd : 1 ≤ d) {x : Fin d → ℤ} (hx : x ≠ 0) :
    ((Finset.range (combDist x - 1)).filter (fun k => ¬ CombStraight (combPar^[k] x))).card ≤ d - 1 := by
  obtain ⟨j, hj⟩ := exists_top hx
  have hpos := combDist_pos hx
  obtain ⟨j', -, hc⟩ := comb_nonstraight_aux (combDist x - 1) x j hj (by omega)
  have := j.isLt
  omega
end T1

theorem posR_half_iff (δ : ℕ) (hδ : Even δ) (r i j : Fin δ) (h : (j.val + δ - i.val) % δ = δ / 2) :
    posR r i < posR r j ↔ posR r i ≤ δ / 2 := by
  obtain ⟨k, hk⟩ := hδ
  have hpos : 0 < δ := Fin.pos r
  have hb := posR_bounds r i
  have hi : i.val = (r.val + posR r i) % δ := congrArg Fin.val (eq_advR_posR r i)
  have hj : j.val = (r.val + (posR r i + δ / 2)) % δ := by
    have h1 : Nat.ModEq δ (j.val + δ - i.val) (δ / 2) := by
      unfold Nat.ModEq; rw [h, Nat.mod_eq_of_lt (by omega)]
    have h2 : Nat.ModEq δ (j.val + δ - i.val + i.val) (δ / 2 + i.val) := h1.add_right _
    have h3 : j.val + δ - i.val + i.val = j.val + δ := by have := i.2; omega
    rw [h3] at h2
    have h4 : Nat.ModEq δ j.val (δ / 2 + i.val) := (Nat.add_modEq_right (n := δ)).symm.trans h2
    have h5 : Nat.ModEq δ i.val (r.val + posR r i) := by
      unfold Nat.ModEq; rw [Nat.mod_eq_of_lt i.2]; exact hi
    have h6 : Nat.ModEq δ j.val (r.val + (posR r i + δ / 2)) := by
      refine h4.trans ?_
      have := h5.add_left (δ / 2)
      refine this.trans ?_
      rw [show δ / 2 + (r.val + posR r i) = r.val + (posR r i + δ / 2) by ring]
    unfold Nat.ModEq at h6
    rw [← h6, Nat.mod_eq_of_lt j.2]
  have hjr : j = advR r (posR r i + δ / 2) := Fin.ext hj
  by_cases hc : posR r i ≤ δ / 2
  · have : posR r j = posR r i + δ / 2 := by
      rw [hjr]; exact posR_advR r _ (by omega) (by omega)
    constructor
    · intro _; exact hc
    · intro _; omega
  · have e : advR r (posR r i + δ / 2) = advR r (posR r i + δ / 2 - δ) := by
      have := advR_add r (posR r i + δ / 2 - δ)
      rw [show posR r i + δ / 2 - δ + δ = posR r i + δ / 2 by omega] at this
      exact this
    have : posR r j = posR r i + δ / 2 - δ := by
      rw [hjr, e]; exact posR_advR r _ (by omega) (by omega)
    constructor
    · intro _; omega
    · intro hh; omega

theorem posR_left_inj {δ : ℕ} (i : Fin δ) {r r' : Fin δ} (h : posR r i = posR r' i) : r = r' := by
  have hpos : 0 < δ := Fin.pos r
  have h1 : i.val = (r.val + posR r i) % δ := congrArg Fin.val (eq_advR_posR r i)
  have h2 : i.val = (r'.val + posR r' i) % δ := congrArg Fin.val (eq_advR_posR r' i)
  rw [← h] at h2
  have h3 : Nat.ModEq δ (r.val + posR r i) (r'.val + posR r i) := by
    unfold Nat.ModEq; rw [← h1, ← h2]
  have h4 := Nat.ModEq.add_right_cancel' _ h3
  unfold Nat.ModEq at h4
  rw [Nat.mod_eq_of_lt r.2, Nat.mod_eq_of_lt r'.2] at h4
  exact Fin.ext h4

theorem posR_left_surj {δ : ℕ} (i : Fin δ) {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ δ) :
    ∃ r : Fin δ, posR r i = p := by
  have hpos : 0 < δ := Fin.pos i
  refine ⟨⟨(i.val + δ - p) % δ, Nat.mod_lt _ hpos⟩, ?_⟩
  have e : advR (⟨(i.val + δ - p) % δ, Nat.mod_lt _ hpos⟩ : Fin δ) p = i := by
    apply Fin.ext
    simp only [advR]
    rw [Nat.mod_add_mod, show i.val + δ - p + p = i.val + δ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.2]
  have := posR_advR (⟨(i.val + δ - p) % δ, Nat.mod_lt _ hpos⟩ : Fin δ) p h1 h2
  rwa [e] at this

theorem half_turn_count (δ : ℕ) (hδ : Even δ) (i j : Fin δ) (h : (j.val + δ - i.val) % δ = δ / 2) :
    ((Finset.univ.filter fun r : Fin δ => posR r i < posR r j).card) * 2 = δ := by
  obtain ⟨k, hk⟩ := hδ
  have hc : (Finset.univ.filter fun r : Fin δ => posR r i < posR r j).card = δ / 2 := by
    have : (Finset.Icc 1 (δ / 2)).card = δ / 2 := by simp
    rw [← this]
    refine Finset.card_bij (fun r _ => posR r i) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [posR_half_iff δ ⟨k, hk⟩ r i j h] at hr
      simp only [Finset.mem_Icc]
      exact ⟨(posR_bounds r i).1, hr⟩
    · intro r _ r' _ hh; exact posR_left_inj i hh
    · intro p hp
      simp only [Finset.mem_Icc] at hp
      obtain ⟨r, hr⟩ := posR_left_surj i hp.1 (by omega)
      refine ⟨r, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [posR_half_iff δ ⟨k, hk⟩ r i j h, hr]; exact hp.2
  rw [hc]; omega

theorem uniformLaw_integral (δ : ℕ) (hδ : 1 ≤ δ) (f : Fin δ → ℝ) :
    ∫ r, f r ∂(uniformLaw δ) = (∑ r, f r) / δ := by
  unfold uniformLaw
  rw [integral_smul_measure, integral_fintype (Integrable.of_finite)]
  have hδ0 : (δ : ENNReal) ≠ 0 := by exact_mod_cast (by omega : δ ≠ 0)
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, smul_eq_mul]
  simp [ENNReal.toReal_inv, div_eq_inv_mul]

section EdgeInd

variable {d : ℕ}

open Classical in
noncomputable def edgeInd (G : Digraph (Fin d → ℤ)) (v a b : Fin d → ℤ) (r : Fin (G.deg v)) : ℝ :=
  if ∃ i j : Fin (G.deg v), G.head v i = a ∧ G.head v j = b ∧ posR r i < posR r j then 1 else 0

theorem combInd_eq_edgeInd (G : Digraph (Fin d → ℤ)) (ρ : G.RotorConfig (∅ : Set (Fin d → ℤ))) (y : Fin d → ℤ) :
    (combInd G ρ y : ℝ) = edgeInd G (combPar y) (combPar (combPar y)) y (ρ ⟨combPar y, Set.notMem_empty _⟩) := by
  classical
  have e : G.EdgePrecedes ρ (combPar y) (combPar (combPar y)) y ↔
      ∃ i j : Fin (G.deg (combPar y)), G.head (combPar y) i = combPar (combPar y) ∧ G.head (combPar y) j = y ∧
        posR (ρ ⟨combPar y, Set.notMem_empty _⟩) i < posR (ρ ⟨combPar y, Set.notMem_empty _⟩) j := Iff.rfl
  unfold combInd edgeInd
  by_cases h : ∃ i j : Fin (G.deg (combPar y)), G.head (combPar y) i = combPar (combPar y) ∧ G.head (combPar y) j = y ∧
        posR (ρ ⟨combPar y, Set.notMem_empty _⟩) i < posR (ρ ⟨combPar y, Set.notMem_empty _⟩) j
  · rw [if_pos (e.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (e.1 h')), if_neg h]; simp

theorem edgeInd_mem (G : Digraph (Fin d → ℤ)) (v a b : Fin d → ℤ) (r : Fin (G.deg v)) :
    edgeInd G v a b r ∈ Set.Icc (0:ℝ) 1 := by
  unfold edgeInd
  split_ifs <;> simp

theorem edgeInd_mean (G : Digraph (Fin d → ℤ)) (hG : IsCombMechanism G) (hH : IsCombHalfTurn G)
    (heven : ∀ v : Fin d → ℤ, v ≠ 0 → Even (G.deg v))
    {y : Fin d → ℤ} (hy : y ≠ 0) (hpy : combPar y ≠ 0) (hs : CombStraight y) :
    ∫ r, edgeInd G (combPar y) (combPar (combPar y)) y r ∂(uniformLaw (G.deg (combPar y))) = 1 / 2 := by
  classical
  set v := combPar y with hv
  obtain ⟨i, hi⟩ : G.Adj v (combPar v) := (hG.2 _ _).2 (Or.inl ⟨hpy, rfl⟩)
  obtain ⟨j, hj⟩ : G.Adj v y := (hG.2 _ _).2 (Or.inr ⟨hy, rfl⟩)
  have hyv : y = v + v - combPar v := hs
  have hturn := hH v hpy i j hi (by rw [← hyv]; exact hj)
  have hev := heven v hpy
  have hδ : 1 ≤ G.deg v := by have := i.2; omega
  have hinj := hG.1.2 v
  have key : ∀ r : Fin (G.deg v), edgeInd G v (combPar v) y r = if posR r i < posR r j then 1 else 0 := by
    intro r
    unfold edgeInd
    by_cases hlt : posR r i < posR r j
    · rw [if_pos hlt, if_pos ⟨i, j, hi, hj, hlt⟩]
    · rw [if_neg hlt, if_neg]
      rintro ⟨i', j', hi', hj', hl⟩
      have e1 : i' = i := hinj (hi'.trans hi.symm)
      have e2 : j' = j := hinj (hj'.trans hj.symm)
      subst e1 e2
      exact hlt hl
  rw [uniformLaw_integral _ hδ]
  simp only [key]
  rw [Finset.sum_boole]
  have hc := half_turn_count _ hev i j hturn
  have hδ' : (G.deg v : ℝ) ≠ 0 := by exact_mod_cast (by omega : G.deg v ≠ 0)
  field_simp
  exact_mod_cast hc

end EdgeInd

/-- Extend a family indexed by `Fin N` along an injective `vs` to a family over all vertices. -/
noncomputable def coordExt {V : Type} [DecidableEq V] (deg : V → ℕ) {N : ℕ} (vs : Fin N → V)
    (f : ∀ k : Fin N, Fin (deg (vs k)) → ℝ) (w : V) (r : Fin (deg w)) : ℝ :=
  ∑ k : Fin N, if h : vs k = w then f k (Fin.cast (by rw [h]) r) else 0

lemma coordExt_apply {V : Type} [DecidableEq V] (deg : V → ℕ) {N : ℕ} (vs : Fin N → V)
    (hvs : Function.Injective vs) (f : ∀ k : Fin N, Fin (deg (vs k)) → ℝ) (k : Fin N)
    (r : Fin (deg (vs k))) : coordExt deg vs f (vs k) r = f k r := by
  unfold coordExt
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    have : vs b ≠ vs k := fun h => hb (hvs h)
    simp [this]
  · simp

theorem hoeffding_coords {V : Type} [DecidableEq V] (G : Digraph V) (hpos : ∀ v, 1 ≤ G.deg v) {N : ℕ} (hN : 1 ≤ N)
    (vs : Fin N → V) (hvs : Function.Injective vs) (f : ∀ k : Fin N, Fin (G.deg (vs k)) → ℝ)
    (hf : ∀ k r, f k r ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (hu : 0 ≤ u) :
    G.uniformRotorLaw {ρ : G.RotorConfig (∅ : Set V) |
        u < |∑ k, f k (ρ ⟨vs k, Set.notMem_empty _⟩) - ∑ k, ∫ r, f k r ∂(uniformLaw (G.deg (vs k)))|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * u ^ 2 / N)) := by
  haveI : ∀ v : {v : V // v ∉ (∅ : Set V)}, IsProbabilityMeasure (uniformLaw (G.deg v.1)) :=
    fun v => uniformLaw_isProb _ (by have := hpos v.1; omega)
  haveI : IsProbabilityMeasure G.uniformRotorLaw := by
    unfold Digraph.uniformRotorLaw; infer_instance
  set g : ∀ w : {v : V // v ∉ (∅ : Set V)}, Fin (G.deg w.1) → ℝ :=
    fun w => coordExt G.deg vs f w.1 with hg
  have hgm : ∀ w, Measurable (g w) := fun w => measurable_of_finite _
  have hind := ProbabilityTheory.iIndepFun_infinitePi
    (P := fun v : {v : V // v ∉ (∅ : Set V)} => uniformLaw (G.deg v.1)) (X := g) hgm
  let e : Fin N → {v : V // v ∉ (∅ : Set V)} := fun k => ⟨vs k, Set.notMem_empty _⟩
  have he : Function.Injective e := fun a b h => hvs (congrArg Subtype.val h)
  have hind2 := hind.precomp he
  have hX : ∀ (k : Fin N) (ρ : G.RotorConfig (∅ : Set V)), g (e k) (ρ (e k)) = f k (ρ ⟨vs k, Set.notMem_empty _⟩) := fun k ρ =>
    coordExt_apply G.deg vs hvs f k _
  have hmeas : ∀ k : Fin N, Measurable fun ρ : G.RotorConfig (∅ : Set V) => g (e k) (ρ (e k)) :=
    fun k => (hgm _).comp (measurable_pi_apply (e k))
  have hmean : ∀ k, ∫ ρ, g (e k) (ρ (e k)) ∂G.uniformRotorLaw
      = ∫ r, f k r ∂(uniformLaw (G.deg (vs k))) := by
    intro k
    have h1 : ∫ ρ, g (e k) (ρ (e k)) ∂G.uniformRotorLaw
        = ∫ r, g (e k) r ∂(G.uniformRotorLaw.map (fun ρ => ρ (e k))) := by
      rw [integral_map (measurable_pi_apply (e k)).aemeasurable (hgm _).aestronglyMeasurable]
    rw [h1]
    unfold Digraph.uniformRotorLaw
    rw [Measure.infinitePi_map_eval]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    exact coordExt_apply G.deg vs hvs f k r
  have key := hoeffdingWith_two.{0} G.uniformRotorLaw N hN (fun k ρ => g (e k) (ρ (e k)))
    hmeas hind2
    (fun k ρ => by rw [hX]; exact hf _ _) u hu
  have hsum : ∫ ρ, ∑ k, g (e k) (ρ (e k)) ∂G.uniformRotorLaw
      = ∑ k, ∫ r, f k r ∂(uniformLaw (G.deg (vs k))) := by
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun k _ => hmean k
    · intro k _
      exact Integrable.of_bound (hmeas k).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ρ => by
          rw [hX]; have := hf k (ρ ⟨vs k, Set.notMem_empty _⟩)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2])
  rw [hsum] at key
  simpa [hX] using key

end LaplacianGrowth
