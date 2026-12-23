import LaplacianGrowth.Rotor.Aligned.RootDefs

/-!
# Summation over the levels

The slope `A(h) = w(0,h)/h` at one base point changes little when the height is halved: the common affine approximation
gives a change of order `m(h)^(-α)`. On the range `[D⁶, c r]` the gain first increases and then decreases, so each dyadic
level of the gain is taken on at most two intervals. Long intervals are crossed by the comparison over a long interval of
scales, and the series of the changes over all levels converges. Below `D⁶` the slopes are followed down without a gain.
-/

namespace AlignedRotor.Summation

open AlignedRotor LaplacianGrowth Set

/-! ### The gain -/

theorem zdNorm_toC (v : Z2) : zdNorm v = ‖toC v‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  simp [zdNorm, toC, Fin.sum_univ_two]

theorem one_le_zdNorm {v : Z2} (hv : v ≠ 0) : 1 ≤ zdNorm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by
    exact_mod_cast Int.one_le_abs hi
  rw [zdNorm_toC]
  refine h1.trans ?_
  fin_cases i
  · exact Complex.abs_re_le_norm (toC v)
  · exact Complex.abs_im_le_norm (toC v)

theorem distZ_nonneg (z : ℂ) : 0 ≤ distZ z := Real.iInf_nonneg fun _ => norm_nonneg _

theorem distZ_le (z : ℂ) : distZ z ≤ 2 := by
  have bdd : BddBelow (range fun k : Z2 => ‖z - toC k‖) := ⟨0, by
    rintro _ ⟨k, rfl⟩
    exact norm_nonneg _⟩
  refine (ciInf_le bdd ![⌊z.re⌋, ⌊z.im⌋]).trans ?_
  have re : |(z - toC ![⌊z.re⌋, ⌊z.im⌋]).re| ≤ 1 := by
    have e : (z - toC ![⌊z.re⌋, ⌊z.im⌋]).re = Int.fract z.re := by simp [toC]
    rw [e, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  have im : |(z - toC ![⌊z.re⌋, ⌊z.im⌋]).im| ≤ 1 := by
    have e : (z - toC ![⌊z.re⌋, ⌊z.im⌋]).im = Int.fract z.im := by simp [toC]
    rw [e, abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

instance : Nonempty {v : Z2 // v ≠ 0} := ⟨⟨unitStep 0, fun h => by simpa [unitStep] using congrFun h 0⟩⟩

/-- The minimum in the cost. -/
noncomputable def low (ν : ℂ) (s : ℝ) : ℝ := ⨅ v : {v : Z2 // v ≠ 0}, (zdNorm v.1 + s * distZ (proj ν (toC v.1)))

theorem cost_eq (r : ℝ) (ν : ℂ) (s : ℝ) : cost r ν s = s ^ 2 / r + low ν s := rfl

theorem le_term {s : ℝ} (hs : 0 ≤ s) (ν : ℂ) (v : {v : Z2 // v ≠ 0}) :
    1 ≤ zdNorm v.1 + s * distZ (proj ν (toC v.1)) := by
  have h1 := one_le_zdNorm v.2
  have h2 := mul_nonneg hs (distZ_nonneg (proj ν (toC v.1)))
  linarith

theorem bdd_low {s : ℝ} (hs : 0 ≤ s) (ν : ℂ) :
    BddBelow (range fun v : {v : Z2 // v ≠ 0} => zdNorm v.1 + s * distZ (proj ν (toC v.1))) := ⟨1, by
  rintro _ ⟨v, rfl⟩
  exact le_term hs ν v⟩

theorem one_le_low {s : ℝ} (hs : 0 ≤ s) (ν : ℂ) : 1 ≤ low ν s := le_ciInf (le_term hs ν)

theorem low_le_add {s t : ℝ} (hs : 0 ≤ s) (_ : 0 ≤ t) (ν : ℂ) : low ν s ≤ low ν t + 2 * |s - t| := by
  have : low ν s - 2 * |s - t| ≤ low ν t := by
    refine le_ciInf fun v => ?_
    have h1 : low ν s ≤ zdNorm v.1 + s * distZ (proj ν (toC v.1)) := ciInf_le (bdd_low hs ν) v
    have h2 := mul_le_mul_of_nonneg_right (le_abs_self (s - t)) (distZ_nonneg (proj ν (toC v.1)))
    have h3 := mul_le_mul_of_nonneg_left (distZ_le (proj ν (toC v.1))) (abs_nonneg (s - t))
    nlinarith only [h1, h2, h3]
  linarith

theorem low_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ν : ℂ) : low ν s ≤ low ν t :=
  le_ciInf fun v => (ciInf_le (bdd_low hs ν) v).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (distZ_nonneg _)))

theorem continuousOn_low (ν : ℂ) : ContinuousOn (low ν) (Ici 0) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := 2) fun s hs t ht => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq, abs_sub_le_iff]
  have h1 := low_le_add (mem_Ici.1 hs) (mem_Ici.1 ht) ν
  have h2 := low_le_add (mem_Ici.1 ht) (mem_Ici.1 hs) ν
  rw [abs_sub_comm t s] at h2
  constructor <;> push_cast <;> linarith

section

variable {r D : ℝ} {ν : ℂ}

theorem gain_le_gain (hD : 1 ≤ D) {s : ℝ} (hs : 0 ≤ s) : gain 6 r D ν s ≤ gain 2 r D ν s := by
  have : s / D ^ 6 ≤ s / D ^ 2 :=
    div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_right₀ hD (by norm_num))
  exact min_le_min le_rfl (min_le_min this le_rfl)

theorem one_le_gain (hr : 0 ≤ r) (hD : 0 < D) {s : ℝ} {k : ℕ} (hs : 0 < s) (hk : D ^ k ≤ s) (hsr : s ≤ r) :
    1 ≤ gain k r D ν s := by
  refine le_min ?_ (le_min ((one_le_div (pow_pos hD k)).2 hk) ((one_le_div hs).2 hsr))
  have q : 0 ≤ s ^ 2 / r := div_nonneg (sq_nonneg _) hr
  have := one_le_low hs.le ν
  rw [cost_eq]
  linarith

/-- The part of the gain that increases. -/
noncomputable def up (r D : ℝ) (ν : ℂ) (s : ℝ) : ℝ := min (cost r ν s) (s / D ^ 6)

theorem gain_eq (s : ℝ) : gain 6 r D ν s = min (up r D ν s) (r / s) := by
  rw [gain, up, min_assoc]

theorem up_mono (hr : 0 ≤ r) (hD : 0 < D) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : up r D ν s ≤ up r D ν t := by
  refine min_le_min ?_ (div_le_div_of_nonneg_right hst (by positivity))
  rw [cost_eq, cost_eq]
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs hst 2) hr) (low_mono hs hst ν)

theorem continuousOn_gain : ContinuousOn (gain 6 r D ν) (Ioi 0) := by
  have c : ContinuousOn (fun s => cost r ν s) (Ioi 0) :=
    ((continuous_pow 2).div_const r).continuousOn.add ((continuousOn_low ν).mono Ioi_subset_Ici_self)
  have d : ContinuousOn (fun s : ℝ => r / s) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun s hs => (mem_Ioi.1 hs).ne'
  have i : ContinuousOn (fun s : ℝ => s / D ^ 6) (Ioi 0) := (continuous_id.div_const _).continuousOn
  exact fun s hs => Filter.Tendsto.min (c s hs) (Filter.Tendsto.min (i s hs) (d s hs))

/-- The gain is at least `m` on the whole of an interval at whose ends it is. -/
theorem le_gain_between (hr : 0 ≤ r) (hD : 0 < D) {p q t m : ℝ} (hp : 0 < p) (hpt : p ≤ t) (htq : t ≤ q)
    (h1 : m ≤ gain 6 r D ν p) (h2 : m ≤ gain 6 r D ν q) : m ≤ gain 6 r D ν t := by
  rw [gain_eq] at h1 h2 ⊢
  refine le_min ?_ ?_
  · exact (le_trans h1 (min_le_left _ _)).trans (up_mono hr hD hp.le hpt)
  · exact (le_trans h2 (min_le_right _ _)).trans (div_le_div_of_nonneg_left hr (hp.trans_le hpt) htq)

end

/-! ### The series over the levels -/

/-- Changes of the slope `A` on intervals of one level add up to at most twice the series over the levels. -/
theorem levels {r D lo R E : ℝ} {ν : ℂ} (hr : 0 ≤ r) (hD : 0 < D) (hlo : 0 < lo) (A : ℝ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j : ℕ, 0 ≤ B j)
    (one : ∀ (j : ℕ) (a b : ℝ), lo ≤ a → a ≤ b → b ≤ R →
      (∀ t ∈ Icc a b, (2 : ℝ) ^ j ≤ gain 6 r D ν t ∧ gain 6 r D ν t ≤ 2 * 2 ^ j) → |A b| ≤ E →
        |A a - A b| ≤ B j)
    (J : ℕ) (top : ∀ t ∈ Icc lo R, gain 6 r D ν t < 2 ^ J) (n j : ℕ) (hn : J ≤ j + n) (a b : ℝ) (ha : lo ≤ a)
    (hab : a ≤ b) (hb : b ≤ R) (hg : ∀ t ∈ Icc a b, (2 : ℝ) ^ j ≤ gain 6 r D ν t)
    (hE : |A b| + 2 * ∑ i ∈ Finset.Ico j J, B i ≤ E) : |A a - A b| ≤ 2 * ∑ i ∈ Finset.Ico j J, B i := by
  induction n generalizing j a b with
  | zero =>
    have h1 := hg a (left_mem_Icc.2 hab)
    have h2 := top a ⟨ha, hab.trans hb⟩
    have h3 : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ one_le_two (by omega)
    linarith
  | succ n ih =>
    have hjJ : j < J := by
      have h1 := (hg a (left_mem_Icc.2 hab)).trans_lt (top a ⟨ha, hab.trans hb⟩)
      exact (pow_lt_pow_iff_right₀ one_lt_two).1 h1
    have sum : ∑ i ∈ Finset.Ico j J, B i = B j + ∑ i ∈ Finset.Ico (j + 1) J, B i :=
      Finset.sum_eq_sum_Ico_succ_bot hjJ _
    have S0 : 0 ≤ ∑ i ∈ Finset.Ico (j + 1) J, B i := Finset.sum_nonneg fun i _ => hB i
    have Bj := hB j
    have Ab : |A b| ≤ E := by linarith
    have a0 : 0 < a := hlo.trans_le ha
    have two : (2 : ℝ) * 2 ^ j = 2 ^ (j + 1) := (pow_succ' 2 j).symm
    have cont : ContinuousOn (gain 6 r D ν) (Icc a b) :=
      continuousOn_gain.mono fun t ht => a0.trans_le ht.1
    set U : Set ℝ := Icc a b ∩ gain 6 r D ν ⁻¹' Ici (2 ^ (j + 1)) with hU
    have Uc : IsClosed U := cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have Ub : BddBelow U := ⟨a, fun t ht => ht.1.1⟩
    have Ua : BddAbove U := ⟨b, fun t ht => ht.1.2⟩
    rcases U.eq_empty_or_nonempty with he | hne
    · have h1 : |A a - A b| ≤ B j := by
        refine one j a b ha hab hb (fun t ht => ⟨hg t ht, ?_⟩) Ab
        by_contra h
        have : t ∈ U := ⟨ht, show (2 : ℝ) ^ (j + 1) ≤ gain 6 r D ν t by linarith [not_le.1 h]⟩
        rw [he] at this
        exact this
      linarith
    have pU : sInf U ∈ U := Uc.csInf_mem hne Ub
    have qU : sSup U ∈ U := Uc.csSup_mem hne Ua
    set p := sInf U with hp
    set q := sSup U with hq
    have pq : p ≤ q := csInf_le_csSup hne Ub Ua
    have p0 : 0 < p := a0.trans_le pU.1.1
    -- outside `[p, q]` the gain stays below the next level, also at the ends
    have outside : ∀ x y, a ≤ x → x < y → y ≤ b → (∀ t ∈ Ioo x y, t ∉ U) →
        ∀ t ∈ Icc x y, gain 6 r D ν t ≤ 2 ^ (j + 1) := by
      intro x y hx hxy hy hout t ht
      have sub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
      have cl : closure (Ioo x y) = Icc x y := closure_Ioo hxy.ne
      refine le_on_closure (s := Ioo x y) (f := gain 6 r D ν) (g := fun _ => (2 : ℝ) ^ (j + 1)) (fun u hu => ?_)
        (by rw [cl]; exact cont.mono sub) continuousOn_const (by rwa [cl])
      by_contra h
      exact hout u hu ⟨sub (Ioo_subset_Icc_self hu), (not_le.1 h).le⟩
    have right : |A q - A b| ≤ B j := by
      rcases eq_or_lt_of_le qU.1.2 with h | h
      · rw [h, sub_self, abs_zero]
        exact Bj
      refine one j q b (ha.trans qU.1.1) h.le hb (fun t ht => ⟨hg t ⟨qU.1.1.trans ht.1, ht.2⟩, ?_⟩) Ab
      rw [two]
      refine outside q b qU.1.1 h le_rfl (fun u hu hU' => ?_) t ht
      exact absurd (le_csSup Ua hU') (not_le.2 hu.1)
    have Aq : |A q| ≤ |A b| + B j := by
      have := abs_sub_abs_le_abs_sub (A q) (A b)
      linarith
    have mid : |A p - A q| ≤ 2 * ∑ i ∈ Finset.Ico (j + 1) J, B i := by
      refine ih (j + 1) (by omega) p q (ha.trans pU.1.1) pq (qU.1.2.trans hb) (fun t ht => ?_) (by linarith)
      exact le_gain_between hr hD p0 ht.1 ht.2 pU.2 qU.2
    have Ap : |A p| ≤ E := by
      have := abs_sub_abs_le_abs_sub (A p) (A q)
      linarith
    have left : |A a - A p| ≤ B j := by
      rcases eq_or_lt_of_le pU.1.1 with h | h
      · rw [← h, sub_self, abs_zero]
        exact Bj
      refine one j a p ha h.le (pU.1.2.trans hb) (fun t ht => ⟨hg t ⟨ht.1, ht.2.trans pU.1.2⟩, ?_⟩) Ap
      rw [two]
      refine outside a p le_rfl h pU.1.2 (fun u hu hU' => ?_) t ht
      exact absurd (csInf_le Ub hU') (not_le.2 hu.2)
    have t1 := abs_sub_le (A a) (A p) (A b)
    have t2 := abs_sub_le (A p) (A q) (A b)
    linarith

/-! ### Halving -/

/-- A change of at most `δ` under each halving gives at most `n δ` over a ratio `2ⁿ`. -/
theorem halve {A : ℝ → ℝ} {a R δ : ℝ} (a0 : 0 < a) (hδ : 0 ≤ δ) (n : ℕ) (b : ℝ) (hab : a ≤ b) (hbR : b ≤ R)
    (step : ∀ s s', a ≤ s' → s' ≤ s → s ≤ 2 * s' → s ≤ b → |A s' - A s| ≤ δ) (hn : b ≤ 2 ^ n * a) :
    |A a - A b| ≤ n * δ := by
  induction n generalizing b with
  | zero =>
    have : b = a := le_antisymm (by simpa using hn) hab
    rw [this, sub_self, abs_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    push_cast
    rw [add_one_mul]
    have n0 : 0 ≤ (n : ℝ) * δ := mul_nonneg n.cast_nonneg hδ
    by_cases h : b ≤ 2 * a
    · have := step b a le_rfl hab h le_rfl
      linarith
    have h' : a ≤ b / 2 := by linarith [not_le.1 h]
    have b0 : 0 ≤ b := a0.le.trans hab
    have h1 := ih (b / 2) h' (by linarith) (fun s s' h1 h2 h3 h4 => step s s' h1 h2 h3 (by linarith))
      (by rw [pow_succ] at hn; linarith)
    have h2 := step b (b / 2) h' (by linarith) (by linarith) le_rfl
    have h3 := abs_sub_le (A a) (A (b / 2)) (A b)
    linarith

/-- The number of halvings for a ratio `(100 M)^100` or less. -/
theorem halvings {M X : ℝ} (hM : 1 ≤ M) (hX : 1 ≤ X) (h : X ≤ (100 * M) ^ 100) :
    ∃ n : ℕ, X ≤ 2 ^ n ∧ (n : ℝ) ≤ 751 * (1 + Real.log M) := by
  have X0 : 0 < X := by linarith
  have l2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have l20 : 0 < Real.log 2 := by linarith
  have l0 : 0 ≤ Real.log X := Real.log_nonneg hX
  have lM : 0 ≤ Real.log M := Real.log_nonneg hM
  refine ⟨⌈Real.log X / Real.log 2⌉₊, ?_, ?_⟩
  · have h1 := Nat.le_ceil (Real.log X / Real.log 2)
    rw [div_le_iff₀ l20] at h1
    have h2 := Real.exp_le_exp.2 h1
    rwa [Real.exp_log X0, Real.exp_nat_mul, Real.exp_log two_pos] at h2
  · have c := (Nat.ceil_lt_add_one (div_nonneg l0 l20.le)).le
    have l100 : Real.log 100 ≤ 5 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have h1 := Real.exp_one_gt_d9
      have h2 : (100 : ℝ) ≤ Real.exp 1 ^ 5 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1.le 5)
      rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at h2
    have lX : Real.log X ≤ 100 * (5 + Real.log M) := by
      have h1 := Real.log_le_log X0 h
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Nat.cast_ofNat] at h1
      linarith
    have d : Real.log X / Real.log 2 ≤ 150 * (5 + Real.log M) := by
      rw [div_le_iff₀ l20]
      nlinarith only [lX, l2, lM]
    linarith

/-- On an interval of one level the slope changes by at most the term of that level. -/
lemma abs_sub_le_of_level {r D R E Ca Cl K : ℝ} {ν : ℂ} {A : ℝ → ℝ} (D0 : 0 < D) (hCa : 0 < Ca) (hCl : 0 < Cl)
    (K0 : 0 < K) (hK : K = 3004 * Ca + Cl) (nν : ‖ν‖ = 1)
    (hlong : ∀ M a b : ℝ, Scales r D ν M a b → b ≤ R → |A (topHeight M b)| ≤ D → ∀ s : ℝ, (100 * M) ^ 50 * a ≤ s →
      s ≤ topHeight M b → |A s - A (topHeight M b)| ≤ Cl * M ^ (-(1 / 20000) : ℝ))
    (part : ∀ M a b : ℝ, 1 ≤ M → D ^ 6 ≤ a → a ≤ b → b ≤ R → (∀ t ∈ Icc a b, M ≤ gain 6 r D ν t) →
      b ≤ (100 * M) ^ 100 * a → |A a - A b| ≤ 1502 * Ca * ((1 + Real.log M) * M ^ (-(1 / 20000) : ℝ)))
    (j : ℕ) (a b : ℝ) (ha6 : D ^ 6 ≤ a) (hab : a ≤ b) (hbR : b ≤ R)
    (hg : ∀ t ∈ Icc a b, (2 : ℝ) ^ j ≤ gain 6 r D ν t ∧ gain 6 r D ν t ≤ 2 * 2 ^ j) (hAb : |A b| ≤ E)
    (BD : E + K * ((1 + j) * ((2 : ℝ) ^ (-(1 / 20000) : ℝ)) ^ j) ≤ D) :
    |A a - A b| ≤ K * ((1 + j) * ((2 : ℝ) ^ (-(1 / 20000) : ℝ)) ^ j) := by
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 20000) : ℝ) with hρ
  have ρ0 : 0 ≤ ρ := Real.rpow_nonneg two_pos.le _
  set B : ℕ → ℝ := fun j => K * ((1 + j) * ρ ^ j) with hB
  change |A a - A b| ≤ B j
  change E + B j ≤ D at BD
  have D60 : 0 < D ^ 6 := pow_pos D0 6
  set M : ℝ := 2 ^ j with hM
  have M1 : 1 ≤ M := one_le_pow₀ one_le_two
  have M0 : 0 < M := by linarith
  have a0' : 0 < a := D60.trans_le ha6
  set W : ℝ := (1 + Real.log M) * M ^ (-(1 / 20000) : ℝ) with hW
  have lM : 0 ≤ Real.log M := Real.log_nonneg M1
  have sm : 0 ≤ M ^ (-(1 / 20000) : ℝ) := Real.rpow_nonneg M0.le _
  have W0 : 0 ≤ W := mul_nonneg (by linarith) sm
  have KW : K * W ≤ B j := by
    have e : M ^ (-(1 / 20000) : ℝ) = ρ ^ j := by
      rw [hM, hρ]
      exact (Real.rpow_pow_comm two_pos.le _ _).symm
    have l : Real.log M ≤ j := by
      rw [hM, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (two_pos (α := ℝ))
      exact mul_le_of_le_one_right j.cast_nonneg (by linarith)
    rw [hB, hW, e]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ρ0 _)) K0.le
  refine le_trans ?_ KW
  have CaW : 0 ≤ Ca * W := mul_nonneg hCa.le W0
  have ClW : 0 ≤ Cl * W := mul_nonneg hCl.le W0
  have e : K * W = 3004 * (Ca * W) + Cl * W := by rw [hK]; ring
  have gM : ∀ t ∈ Icc a b, M ≤ gain 6 r D ν t := fun t ht => (hg t ht).1
  have q1 : (1 : ℝ) ≤ 100 * M := by linarith
  by_cases hshort : b ≤ (100 * M) ^ 100 * a
  · have := part M a b M1 ha6 hab hbR gM hshort
    linarith
  have long : (100 * M) ^ 100 * a ≤ b := (not_le.1 hshort).le
  set L : ℝ := topHeight M b with hLdef
  set a' : ℝ := (100 * M) ^ 50 * a with ha'
  have b0 : 0 < b := a0'.trans_le hab
  have L0 : L = b / (8 * (100 * M) ^ 10) := by rw [hLdef, topHeight, div_div]
  have q10 : (0 : ℝ) < 8 * (100 * M) ^ 10 := by positivity
  have eight : 8 * (100 * M) ^ 10 ≤ (100 * M) ^ 100 := by
    have h8 : (8 : ℝ) ≤ (100 * M) ^ 90 :=
      le_trans (by linarith) (le_self_pow₀ q1 (by norm_num))
    calc 8 * (100 * M) ^ 10 ≤ (100 * M) ^ 90 * (100 * M) ^ 10 :=
          mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (100 * M) ^ 100 := by rw [← pow_add]
  have Lb : L ≤ b := by
    rw [L0]
    refine div_le_self b0.le ?_
    have : (1 : ℝ) ≤ (100 * M) ^ 10 := one_le_pow₀ q1
    linarith
  have a'L : a' ≤ L := by
    rw [L0, le_div_iff₀ q10]
    have h8 : (8 : ℝ) ≤ (100 * M) ^ 40 := le_trans (by linarith) (le_self_pow₀ q1 (by norm_num))
    calc a' * (8 * (100 * M) ^ 10) = 8 * ((100 * M) ^ 60 * a) := by
          rw [ha', show (100 * M) ^ 60 = (100 * M) ^ 50 * (100 * M) ^ 10 by rw [← pow_add]]
          ring
      _ ≤ (100 * M) ^ 40 * ((100 * M) ^ 60 * a) :=
          mul_le_mul_of_nonneg_right h8 (mul_nonneg (by positivity) a0'.le)
      _ = (100 * M) ^ 100 * a := by rw [← mul_assoc, ← pow_add]
      _ ≤ b := long
  have aa' : a ≤ a' := le_mul_of_one_le_left a0'.le (one_le_pow₀ q1)
  have D6L : D ^ 6 ≤ L := ha6.trans (aa'.trans a'L)
  have top := part M L b M1 D6L Lb hbR (fun t ht => gM t ⟨(aa'.trans a'L).trans ht.1, ht.2⟩) (by
    have h2 : b = (8 * (100 * M) ^ 10) * L := by
      rw [L0]
      field_simp
    calc b = (8 * (100 * M) ^ 10) * L := h2
      _ ≤ (100 * M) ^ 100 * L := mul_le_mul_of_nonneg_right eight (D60.le.trans D6L))
  have bottom := part M a a' M1 ha6 aa' ((a'L.trans Lb).trans hbR)
    (fun t ht => gM t ⟨ht.1, ht.2.trans (a'L.trans Lb)⟩)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q1 (by norm_num)) a0'.le)
  have AL : |A L| ≤ D := by
    have h2 := abs_sub_abs_le_abs_sub (A L) (A b)
    have h3 : 1502 * Ca * W ≤ K * W :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) W0
    have h4 : 1502 * Ca * ((1 + Real.log M) * M ^ (-(1 / 20000) : ℝ)) = 1502 * Ca * W := rfl
    linarith
  have middle : |A a' - A L| ≤ Cl * M ^ (-(1 / 20000) : ℝ) := by
    have sc : Scales r D ν M a b :=
      ⟨nν, M1, ha6, long, fun s hs => hg s hs⟩
    exact hlong M a b sc hbR AL a' le_rfl a'L
  have mW : Cl * M ^ (-(1 / 20000) : ℝ) ≤ Cl * W :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left sm (by linarith)) hCl.le
  have t1 := abs_sub_le (A a) (A a') (A b)
  have t2 := abs_sub_le (A a') (A L) (A b)
  have h5 : 1502 * Ca * ((1 + Real.log M) * M ^ (-(1 / 20000) : ℝ)) = 1502 * (Ca * W) := by rw [hW]; ring
  linarith

/-- Below `D⁶` the slope changes by a bounded amount at each halving, without a gain. -/
lemma abs_sub_le_below_sixth {r D R Ca : ℝ} {ν : ℂ} {A : ℝ → ℝ} (r0 : 0 ≤ r) (D0 : 0 < D) (D1 : 1 ≤ D)
    (hCa : 0 < Ca) (Rr : R ≤ r) (hD6 : D ^ 6 ≤ R)
    (step : ∀ s s' : ℝ, 1 ≤ s' → s' ≤ s → s ≤ 2 * s' → s ≤ R →
      |A s' - A s| ≤ if D ^ 2 ≤ s then 2 * Ca * gain 2 r D ν s ^ (-(1 / 20000) : ℝ)
        else 2 * Ca * (1 + D ^ 2 / s)) :
    ∀ (n : ℕ) (s : ℝ), 1 ≤ s → s ≤ D ^ 6 → D ^ 6 ≤ 2 ^ n * s →
      |A s - A (D ^ 6)| ≤ 2 * Ca * n + 4 * Ca * D ^ 2 / s := by
  have D26 : D ^ 2 ≤ D ^ 6 := pow_le_pow_right₀ D1 (by norm_num)
  intro n
  induction n with
  | zero =>
    intro s hs1 hs6 hn
    have : s = D ^ 6 := le_antisymm hs6 (by simpa using hn)
    rw [this, sub_self, abs_zero]
    positivity
  | succ n ih =>
    intro s hs1 hs6 hn
    have s0 : 0 < s := by linarith
    have q0 : 0 ≤ Ca * D ^ 2 / s := by positivity
    have n0 : 0 ≤ Ca * n := by positivity
    have e4 : 4 * Ca * D ^ 2 / s = 4 * (Ca * D ^ 2 / s) := by ring
    push_cast
    rw [e4]
    have gn : ∀ u : ℝ, D ^ 2 ≤ u → u ≤ R → 2 * Ca * gain 2 r D ν u ^ (-(1 / 20000) : ℝ) ≤ 2 * Ca := by
      intro u hu huR
      refine mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos ?_ (by norm_num))
      exact one_le_gain r0 D0 (lt_of_lt_of_le (by positivity) hu) hu (huR.trans Rr)
    by_cases h2 : D ^ 6 ≤ 2 * s
    · have h3 := step (D ^ 6) s hs1 hs6 h2 hD6
      rw [if_pos D26] at h3
      have h4 := gn _ D26 hD6
      linarith
    have h2' : 2 * s ≤ D ^ 6 := (not_le.1 h2).le
    have h3 := ih (2 * s) (by linarith) h2' (by rw [pow_succ (2 : ℝ)] at hn; linarith)
    have e2 : 4 * Ca * D ^ 2 / (2 * s) = 2 * (Ca * D ^ 2 / s) := by
      field_simp
      ring
    rw [e2] at h3
    have h4 := step (2 * s) s hs1 (by linarith) le_rfl (h2'.trans hD6)
    have h5 : |A s - A (2 * s)| ≤ 2 * Ca + Ca * D ^ 2 / s := by
      split_ifs at h4 with h6'
      · have := gn _ h6' (h2'.trans hD6)
        linarith
      · have e3 : 2 * Ca * (1 + D ^ 2 / (2 * s)) = 2 * Ca + Ca * D ^ 2 / s := by
          field_simp
        linarith
    have h6' := abs_sub_le (A s) (A (2 * s)) (A (D ^ 6))
    linarith

end AlignedRotor.Summation

namespace AlignedRotor

open AlignedRotor.Summation LaplacianGrowth Set

set_option maxHeartbeats 400000 in
/-- **Summation over the levels.** -/
theorem Summation_holds : Summation := by
  intro hS hA hL
  obtain ⟨Cs, cs, Ds, hCs, hcs, hs⟩ := hS
  obtain ⟨Ca, ca, Da, hCa, hca, ha⟩ := hA
  obtain ⟨Cl, cl, Dl, hCl, hcl, hl⟩ := hL
  set c : ℝ := min (min cs ca) (min cl 1) with hc
  have c0 : 0 < c := lt_min (lt_min hcs hca) (lt_min hcl one_pos)
  have ccs : c ≤ cs := (min_le_left _ _).trans (min_le_left _ _)
  have cca : c ≤ ca := (min_le_left _ _).trans (min_le_right _ _)
  have ccl : c ≤ cl := (min_le_right _ _).trans (min_le_left _ _)
  have c1 : c ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set K : ℝ := 3004 * Ca + Cl with hK
  have K0 : 0 < K := by positivity
  set ρ : ℝ := (2 : ℝ) ^ (-(1 / 20000) : ℝ) with hρ
  have ρ0 : 0 ≤ ρ := Real.rpow_nonneg two_pos.le _
  have ρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)
  set B : ℕ → ℝ := fun j => K * ((1 + j) * ρ ^ j) with hB
  have B0 : ∀ j, 0 ≤ B j := fun j => mul_nonneg K0.le (mul_nonneg (by positivity) (pow_nonneg ρ0 _))
  have summ : Summable B := by
    have nρ : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg ρ0]
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 nρ
    have h2 := (summable_geometric_of_norm_lt_one nρ).add h1
    refine (h2.mul_left K).congr fun j => ?_
    simp only [hB, pow_one]
    ring
  set Bt : ℝ := ∑' j, B j with hBt
  have Bt0 : 0 ≤ Bt := tsum_nonneg B0
  set K1 : ℝ := Cs * (2 + Real.log (1 / c)) with hK1
  have lc : 0 ≤ Real.log (1 / c) := Real.log_nonneg ((one_le_div c0).2 c1)
  have K10 : 0 ≤ K1 := mul_nonneg hCs.le (by linarith)
  set E : ℝ := K1 + 2 * Bt with hE
  have E0 : 0 ≤ E := by linarith
  refine ⟨E + 22 * Ca, c, max (max Ds Da) (max (max Dl (E + Bt)) 100), by positivity, c0, ?_⟩
  intro G hD hD6 y hy h h1 h6
  have hDs : Ds ≤ G.D := ((le_max_left _ _).trans (le_max_left _ _)).trans hD
  have hDa : Da ≤ G.D := ((le_max_right _ _).trans (le_max_left _ _)).trans hD
  have hDl : Dl ≤ G.D := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hD
  have hDE : E + Bt ≤ G.D := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hD
  have D100 : 100 ≤ G.D := ((le_max_right _ _).trans (le_max_right _ _)).trans hD
  have D0 : 0 < G.D := by linarith
  have D1 : 1 ≤ G.D := by linarith
  have r0 : 0 ≤ G.r := Real.sqrt_nonneg _
  set R : ℝ := c * G.r with hR
  have Rr : R ≤ G.r := mul_le_of_le_one_left r0 c1
  have D60 : 0 < G.D ^ 6 := pow_pos D0 6
  have R0 : 0 < R := D60.trans_le hD6
  have rpos : 0 < G.r := R0.trans_le Rr
  have D26 : G.D ^ 2 ≤ G.D ^ 6 := pow_le_pow_right₀ D1 (by norm_num)
  have D21 : 1 ≤ G.D ^ 2 := one_le_pow₀ D1
  have Rcs : R ≤ cs * G.r := mul_le_mul_of_nonneg_right ccs r0
  have Rca : R ≤ ca * G.r := mul_le_mul_of_nonneg_right cca r0
  have Rcl : R ≤ cl * G.r := mul_le_mul_of_nonneg_right ccl r0
  set A : ℝ → ℝ := fun s => G.slope y 0 s with hAdef
  set ν : ℂ := y / G.a with hν
  have a0 : 0 < G.a := by
    have h4 : G.D * 100 ≤ G.D ^ 6 := by
      have : G.D * 100 ≤ G.D * G.D := mul_le_mul_of_nonneg_left D100 D0.le
      rw [← sq] at this
      exact this.trans D26
    have e : G.a = G.r - 2 * G.D := rfl
    linarith
  have nν : ‖ν‖ = 1 := by
    rw [hν, norm_div, hy, Complex.norm_real, Real.norm_of_nonneg a0.le, div_self a0.ne']
  have chart0 : chart G.a y 0 0 / (G.a : ℂ) = ν := by
    simp [chart, hν]
  -- one halving
  have step : ∀ s s' : ℝ, 1 ≤ s' → s' ≤ s → s ≤ 2 * s' → s ≤ R →
      |A s' - A s| ≤ if G.D ^ 2 ≤ s then 2 * Ca * gain 2 G.r G.D ν s ^ (-(1 / 20000) : ℝ)
        else 2 * Ca * (1 + G.D ^ 2 / s) := by
    intro s s' h1' h2 h3 h4
    have s0 : 0 < s := by linarith
    have s'0 : 0 < s' := by linarith
    have aff : |G.w y 0 s' - A s * s'| ≤ affineError Ca G ν s := by
      obtain ⟨g, hg⟩ := ha G hDa (hD6.trans (mul_le_mul_of_nonneg_right cca r0)) y hy
      have := (hg 0 s (by rw [abs_zero]; positivity) (h1'.trans h2) (h4.trans Rca) 0 s' 0 s'
        (by rw [abs_zero]; positivity) (by linarith) (by linarith)
        (by rw [abs_zero]; positivity) (by linarith) (by linarith)).1
      rwa [add_zero, chart0] at this
    have e : A s' - A s = (G.w y 0 s' - A s * s') / s' := by
      have : A s' = G.w y 0 s' / s' := rfl
      rw [this]
      field_simp
    rw [e, abs_div, abs_of_pos s'0, div_le_iff₀ s'0]
    refine aff.trans ?_
    unfold affineError
    split_ifs with hs2
    · have g0 : 0 ≤ Ca * gain 2 G.r G.D ν s ^ (-(1 / 20000) : ℝ) := by
        refine mul_nonneg hCa.le (Real.rpow_nonneg ?_ _)
        exact le_trans zero_le_one (one_le_gain r0 D0 s0 hs2 (h4.trans Rr))
      have := mul_le_mul_of_nonneg_left h3 g0
      linarith
    · have g0 : 0 ≤ Ca * (1 + G.D ^ 2 / s) := by positivity
      have e2 : Ca * (s + G.D ^ 2) = Ca * (1 + G.D ^ 2 / s) * s := by
        field_simp
      rw [e2]
      have := mul_le_mul_of_nonneg_left h3 g0
      linarith
  -- halvings over one level
  have part : ∀ M a b : ℝ, 1 ≤ M → G.D ^ 6 ≤ a → a ≤ b → b ≤ R → (∀ t ∈ Icc a b, M ≤ gain 6 G.r G.D ν t) →
      b ≤ (100 * M) ^ 100 * a → |A a - A b| ≤ 1502 * Ca * ((1 + Real.log M) * M ^ (-(1 / 20000) : ℝ)) := by
    intro M a b hM ha6 hab hbR hg hratio
    have a0' : 0 < a := D60.trans_le ha6
    obtain ⟨n, hn, hn'⟩ := halvings (X := b / a) hM ((one_le_div a0').2 hab) ((div_le_iff₀ a0').2 hratio)
    have M0 : 0 < M := by linarith
    have δ0 : 0 ≤ 2 * Ca * M ^ (-(1 / 20000) : ℝ) := mul_nonneg (by positivity) (Real.rpow_nonneg M0.le _)
    have h2 := halve (A := A) (R := R) a0' δ0 n b hab hbR (fun s s' h1' h2 h3 h4 => by
      have sa : a ≤ s := h1'.trans h2
      have hs2 : G.D ^ 2 ≤ s := D26.trans (ha6.trans sa)
      refine (step s s' (le_trans (le_trans D21 (D26.trans ha6)) h1') h2 h3 (h4.trans hbR)).trans ?_
      rw [if_pos hs2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Real.rpow_le_rpow_of_nonpos M0 ?_ (by norm_num)
      exact (hg s ⟨sa, h4⟩).trans (gain_le_gain D1 (a0'.le.trans sa))) ((div_le_iff₀ a0').1 hn)
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_right hn' δ0
    exact h3.trans (le_of_eq (by ring))
  -- one level
  have one : ∀ (j : ℕ) (a b : ℝ), G.D ^ 6 ≤ a → a ≤ b → b ≤ R →
      (∀ t ∈ Icc a b, (2 : ℝ) ^ j ≤ gain 6 G.r G.D ν t ∧ gain 6 G.r G.D ν t ≤ 2 * 2 ^ j) → |A b| ≤ E →
        |A a - A b| ≤ B j := by
    intro j a b ha6 hab hbR hg hAb
    have BBt : B j ≤ Bt := summ.le_tsum j fun i _ => B0 i
    exact abs_sub_le_of_level D0 hCa hCl K0 hK nν
      (fun M a b sc hbR AL s h1 h2 => hl G hDl (hD6.trans (mul_le_mul_of_nonneg_right ccl r0)) y hy M a b sc
        (hbR.trans Rcl) AL s h1 h2)
      part j a b ha6 hab hbR hg hAb ((add_le_add_right BBt E).trans hDE)
  -- the largest scale
  have AR : |A R| ≤ K1 := by
    have h2 := hs G hDs (hD6.trans (mul_le_mul_of_nonneg_right ccs r0)) y hy R R0 Rcs
    have e : G.r / R = 1 / c := by
      rw [hR]
      field_simp
    rw [e] at h2
    have : A R = G.w y 0 R / R := rfl
    rw [this, abs_div, abs_of_pos R0, div_le_iff₀ R0]
    refine h2.trans ?_
    have h3 := mul_le_mul_of_nonneg_left (D26.trans hD6) hCs.le
    rw [hK1]
    linarith
  -- all scales from `D⁶` on
  have big : |A (G.D ^ 6)| ≤ E := by
    have gtop : ∃ J : ℕ, ∀ t ∈ Icc (G.D ^ 6) R, gain 6 G.r G.D ν t < 2 ^ J := by
      obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (G.r / G.D ^ 6) (one_lt_two (α := ℝ))
      refine ⟨J, fun t ht => lt_of_le_of_lt ?_ hJ⟩
      rw [gain_eq]
      exact (min_le_right _ _).trans (div_le_div_of_nonneg_left r0 D60 ht.1)
    obtain ⟨J, hJ⟩ := gtop
    have part_le : ∑ i ∈ Finset.Ico 0 J, B i ≤ Bt := summ.sum_le_tsum _ fun i _ => B0 i
    have := levels (A := A) (B := B) (E := E) r0 D0 D60 B0 one J hJ J 0 (by omega) (G.D ^ 6) R le_rfl hD6 le_rfl
      (fun t ht => by
        rw [pow_zero]
        exact one_le_gain r0 D0 (D60.trans_le ht.1) ht.1 (ht.2.trans Rr)) (by rw [hE]; linarith)
    have h2 := abs_sub_abs_le_abs_sub (A (G.D ^ 6)) (A R)
    rw [hE]
    linarith
  -- below `D⁶`, without a gain
  have down := abs_sub_le_below_sixth (A := A) (ν := ν) r0 D0 D1 hCa Rr hD6 step
  have h0 : 0 < h := by linarith
  have l2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have l20 : 0 < Real.log 2 := by linarith
  have lD : 0 ≤ Real.log G.D := Real.log_nonneg D1
  have l6 : Real.log (G.D ^ 6) = 6 * Real.log G.D := by rw [Real.log_pow, Nat.cast_ofNat]
  set n : ℕ := ⌈Real.log (G.D ^ 6) / Real.log 2⌉₊ with hn
  have pow_n : G.D ^ 6 ≤ 2 ^ n := by
    have h2 := Nat.le_ceil (Real.log (G.D ^ 6) / Real.log 2)
    rw [div_le_iff₀ l20] at h2
    have h3 := Real.exp_le_exp.2 h2
    rwa [Real.exp_log D60, Real.exp_nat_mul, Real.exp_log two_pos] at h3
  have nle : (n : ℝ) ≤ 9 * Real.log G.D + 1 := by
    have h2 := (Nat.ceil_lt_add_one (div_nonneg (by rw [l6]; linarith) l20.le :
      0 ≤ Real.log (G.D ^ 6) / Real.log 2)).le
    have h3 : Real.log (G.D ^ 6) / Real.log 2 ≤ 9 * Real.log G.D := by
      rw [div_le_iff₀ l20, l6]
      nlinarith only [l2, lD]
    rw [← hn] at h2
    linarith
  have h2 := down n h h1 h6 (pow_n.trans (le_mul_of_one_le_right (by positivity) h1))
  have h3 := abs_sub_abs_le_abs_sub (A h) (A (G.D ^ 6))
  have e : G.w y 0 h = A h * h := by
    have : A h = G.w y 0 h / h := rfl
    rw [this, div_mul_cancel₀ _ h0.ne']
  rw [e, abs_mul, abs_of_pos h0]
  have h4 : |A h| ≤ E + 2 * Ca * n + 4 * Ca * G.D ^ 2 / h := by linarith
  refine (mul_le_mul_of_nonneg_right h4 h0.le).trans ?_
  have e5 : (E + 2 * Ca * n + 4 * Ca * G.D ^ 2 / h) * h = (E + 2 * Ca * n) * h + 4 * Ca * G.D ^ 2 := by
    field_simp
  rw [e5]
  have h5 : E + 2 * Ca * n ≤ (E + 22 * Ca) * (1 + Real.log G.D) := by
    have h6' := mul_le_mul_of_nonneg_left nle (show 0 ≤ 2 * Ca by positivity)
    have h7 := mul_nonneg E0 lD
    have h8 := mul_nonneg hCa.le lD
    nlinarith only [h6', h7, h8, hCa]
  have h6' := mul_le_mul_of_nonneg_right h5 h0.le
  have h7 : 4 * Ca * G.D ^ 2 ≤ (E + 22 * Ca) * G.D ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6 : (E + 22 * Ca) * (1 + Real.log G.D) * h = (E + 22 * Ca) * h * (1 + Real.log G.D) := by ring
  linarith

end AlignedRotor
