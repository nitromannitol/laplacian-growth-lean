/-
The turning of a simple lattice path, by the directions of its secants.
-/
import LaplacianGrowth.Rotor.Aligned.LocalDefs

namespace AlignedRotor.Circuit

open Complex

/-- The change of direction from `a` to `b`. -/
noncomputable def ang (a b : ℂ) : ℝ := arg (b / a)

theorem ang_coe {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : (ang a b : Real.Angle) = arg b - arg a :=
  arg_div_coe_angle hb ha

theorem abs_ang_lt {a b : ℂ} (ha : a ≠ 0) (h : 0 < b.re * a.re + b.im * a.im) : |ang a b| < Real.pi / 2 := by
  refine abs_arg_lt_pi_div_two_iff.2 (Or.inl ?_)
  rw [div_re, ← add_div]
  exact div_pos h (normSq_pos.2 ha)

/-- A real number that is `0` as an angle and smaller than a full turn is `0`. -/
theorem eq_zero_of_coe_angle {x : ℝ} (h : (x : Real.Angle) = 0) (hx : |x| < 2 * Real.pi) : x = 0 := by
  obtain ⟨n, hn⟩ := Real.Angle.coe_eq_zero_iff.1 h
  rw [zsmul_eq_mul] at hn
  have hp := Real.pi_pos
  rw [← hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hx
  have h1 : |(n : ℝ)| < 1 := by
    by_contra h2
    exact absurd hx (not_lt.2 (le_mul_of_one_le_left (by positivity) (not_lt.1 h2)))
  have h3 : n = 0 := by
    have : |n| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.1 this
  rw [← hn, h3, Int.cast_zero, zero_mul]

theorem ang_add {a b c : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (h : |ang a b| + |ang b c| + |ang a c| < 2 * Real.pi) : ang a c = ang a b + ang b c := by
  refine sub_eq_zero.1 (eq_zero_of_coe_angle ?_ ?_)
  · rw [Real.Angle.coe_sub, Real.Angle.coe_add, ang_coe ha hc, ang_coe ha hb, ang_coe hb hc]
    abel
  · have h1 := abs_sub (ang a c) (ang a b + ang b c)
    have h2 := abs_add_le (ang a b) (ang b c)
    linarith

/-- Four changes of direction around a cell. -/
theorem ang_cell {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h1 : |ang a b| < Real.pi / 2) (h2 : |ang b c| < Real.pi / 2) (h3 : |ang c d| < Real.pi / 2)
    (h4 : |ang a d| < Real.pi / 2) : ang a d = ang a b + ang b c + ang c d := by
  refine sub_eq_zero.1 (eq_zero_of_coe_angle ?_ ?_)
  · rw [Real.Angle.coe_sub, Real.Angle.coe_add, Real.Angle.coe_add, ang_coe ha hd, ang_coe ha hb, ang_coe hb hc,
      ang_coe hc hd]
    abel
  · have h5 := abs_sub (ang a d) (ang a b + ang b c + ang c d)
    have h6 := abs_add_le (ang a b + ang b c) (ang c d)
    have h7 := abs_add_le (ang a b) (ang b c)
    linarith

/-- In the closed upper half plane the change of direction is the difference of the arguments. -/
theorem ang_eq_sub_of_im_nonneg {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (h : |ang a b| < Real.pi / 2) (hai : 0 ≤ a.im)
    (hbi : 0 ≤ b.im) : ang a b = arg b - arg a := by
  refine sub_eq_zero.1 (eq_zero_of_coe_angle ?_ ?_)
  · rw [Real.Angle.coe_sub, Real.Angle.coe_sub, ang_coe ha hb, sub_self]
  · have h1 := abs_sub (ang a b) (arg b - arg a)
    have h2 : |arg b - arg a| ≤ Real.pi :=
      abs_sub_le_iff.2 ⟨by linarith [arg_le_pi b, arg_nonneg_iff.2 hai],
        by linarith [arg_le_pi a, arg_nonneg_iff.2 hbi]⟩
    linarith [Real.pi_pos]

/-! ### Lattice vectors -/

theorem toC_sub (x y : Z2) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem toC_add (x y : Z2) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]

theorem toC_injective : Function.Injective toC := by
  intro x y h
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp [toC] at h0 h1
  funext i
  fin_cases i <;> assumption

/-- A nonzero lattice vector turns by less than a quarter turn when it moves by a unit step and stays nonzero. -/
theorem abs_ang_toC_lt (a : Z2) (d : Fin 4) (ha : a ≠ 0) (hb : a + step d ≠ 0) :
    |ang (toC a) (toC (a + step d))| < Real.pi / 2 := by
  refine abs_ang_lt (fun h => ha (toC_injective (h.trans (by apply Complex.ext <;> simp [toC])))) ?_
  have key : 0 < (a + step d) 0 * a 0 + (a + step d) 1 * a 1 := by
    have sq : ∀ n : ℤ, 0 ≤ n * (n + 1) ∧ 0 ≤ n * (n - 1) := by
      intro n
      constructor
      · rcases le_or_gt 0 n with h | h
        · exact mul_nonneg h (by omega)
        · exact mul_nonneg_of_nonpos_of_nonpos h.le (by omega)
      · rcases le_or_gt n 0 with h | h
        · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
        · exact mul_nonneg h.le (by omega)
    have pos : ∀ n : ℤ, n ≠ 0 → 0 < n * n := fun n hn => mul_self_pos.2 hn
    have ha' : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact ha (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    have hb' : (a + step d) 0 ≠ 0 ∨ (a + step d) 1 ≠ 0 := by
      by_contra h
      rw [not_or, not_not, not_not] at h
      exact hb (funext fun i => by fin_cases i <;> [exact h.1; exact h.2])
    have s0 := sq (a 0)
    have s1 := sq (a 1)
    fin_cases d <;> simp [step] at hb' ⊢
    · rcases eq_or_ne (a 1) 0 with h | h
      · have : 0 < a 0 * (a 0 + 1) := lt_of_le_of_ne s0.1 (Ne.symm (mul_ne_zero (by tauto) (by tauto)))
        nlinarith
      · nlinarith [pos _ h, s0.1]
    · rcases eq_or_ne (a 0) 0 with h | h
      · have : 0 < a 1 * (a 1 + 1) := lt_of_le_of_ne s1.1 (Ne.symm (mul_ne_zero (by tauto) (by tauto)))
        nlinarith
      · nlinarith [pos _ h, s1.1]
    · rcases eq_or_ne (a 1) 0 with h | h
      · have h' : a 0 - 1 ≠ 0 := by omega
        have : 0 < a 0 * (a 0 - 1) := lt_of_le_of_ne s0.2 (Ne.symm (mul_ne_zero (by tauto) h'))
        nlinarith
      · nlinarith [pos _ h, s0.2]
    · rcases eq_or_ne (a 0) 0 with h | h
      · have h' : a 1 - 1 ≠ 0 := by omega
        have : 0 < a 1 * (a 1 - 1) := lt_of_le_of_ne s1.2 (Ne.symm (mul_ne_zero (by tauto) h'))
        nlinarith
      · nlinarith [pos _ h, s1.2]
  show 0 < ((a + step d) 0 : ℝ) * (a 0 : ℝ) + ((a + step d) 1 : ℝ) * (a 1 : ℝ)
  exact_mod_cast key

theorem step_add_two' (d : Fin 4) : step (d + 2) = -step d := by
  revert d
  decide

/-! ### Quarter turns -/

/-- The signed number of quarter turns from direction `d` to direction `e` (left positive, never a reversal). -/
def turn (d e : Fin 4) : ℤ := (![0, 1, 2, -1] : Fin 4 → ℤ) (e - d)

theorem ang_step {d e : Fin 4} (h : e ≠ d + 2) : ang (toC (step d)) (toC (step e)) = turn d e * (Real.pi / 2) := by
  have hs : ∀ d : Fin 4, toC (step d) = I ^ (d : ℕ) := by
    intro d
    fin_cases d <;> apply Complex.ext <;> simp [toC, step, pow_succ]
  have hI : ∀ n : ℕ, I ^ n = I ^ (n % 4) := fun n => by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, I_pow_four, one_pow, one_mul]
  have hq : toC (step e) / toC (step d) = I ^ ((e - d : Fin 4) : ℕ) := by
    rw [div_eq_iff (by rw [hs]; exact pow_ne_zero _ I_ne_zero), hs, hs, ← pow_add, hI (_ + _)]
    congr 1
    rw [← Fin.val_add, sub_add_cancel]
  have h2 : e - d ≠ 2 := fun h' => h (by rw [← h', add_sub_cancel])
  unfold ang turn
  rw [hq]
  generalize e - d = f at h2 ⊢
  fin_cases f
  · simp
  · simp [arg_I]
  · exact absurd rfl h2
  · simp [pow_succ, arg_neg_I]

/-! ### Secants of a simple path -/

variable (z : ℕ → Z2)

/-- The secant from the `i`-th to the `j`-th vertex. -/
def sec (i j : ℕ) : ℂ := toC (z j) - toC (z i)

variable {z} {n : ℕ} {d : ℕ → Fin 4}

theorem sec_ne_zero (hz : Set.InjOn z (Set.Iic n)) {i j : ℕ} (hij : i < j) (hj : j ≤ n) : sec z i j ≠ 0 := by
  intro h
  have := hz (show j ∈ Set.Iic n from hj) (show i ∈ Set.Iic n from hij.le.trans hj)
    (toC_injective (sub_eq_zero.1 h))
  omega

/-- Moving the far end of a secant by one step. -/
theorem abs_ang_sec_right (hz : Set.InjOn z (Set.Iic n)) (hd : ∀ k < n, z (k + 1) = z k + step (d k)) {i j : ℕ}
    (hij : i < j) (hj : j < n) : |ang (sec z i j) (sec z i (j + 1))| < Real.pi / 2 := by
  have e : z (j + 1) - z i = z j - z i + step (d j) := by rw [hd j hj]; abel
  have h1 := sec_ne_zero hz hij hj.le
  have h2 := sec_ne_zero hz (Nat.lt_succ_of_lt hij) hj
  unfold sec at h1 h2 ⊢
  rw [← toC_sub] at h1 h2
  rw [← toC_sub, ← toC_sub, e]
  refine abs_ang_toC_lt _ _ (fun h => h1 (by rw [h]; apply Complex.ext <;> simp [toC])) (fun h => h2 ?_)
  rw [e, h]
  apply Complex.ext <;> simp [toC]

/-- Moving the near end of a secant by one step. -/
theorem abs_ang_sec_left (hz : Set.InjOn z (Set.Iic n)) (hd : ∀ k < n, z (k + 1) = z k + step (d k)) {i j : ℕ}
    (hij : i + 1 < j) (hj : j ≤ n) : |ang (sec z i j) (sec z (i + 1) j)| < Real.pi / 2 := by
  have e : z j - z (i + 1) = z j - z i + step (d i + 2) := by
    rw [hd i (by omega), step_add_two']
    abel
  have h1 := sec_ne_zero hz (show i < j by omega) hj
  have h2 := sec_ne_zero hz hij hj
  unfold sec at h1 h2 ⊢
  rw [← toC_sub] at h1 h2
  rw [← toC_sub, ← toC_sub, e]
  refine abs_ang_toC_lt _ _ (fun h => h1 (by rw [h]; apply Complex.ext <;> simp [toC])) (fun h => h2 ?_)
  rw [e, h]
  apply Complex.ext <;> simp [toC]

theorem ang_symm {a b : ℂ} (h : |ang a b| < Real.pi / 2) : ang b a = -ang a b := by
  unfold ang at h ⊢
  have h1 : arg (b / a) ≠ Real.pi := by
    intro h2
    rw [h2, abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos]
  rw [← inv_div, arg_inv, if_neg h1]

theorem ang_neg (a b : ℂ) : ang (-a) (-b) = ang a b := by
  unfold ang
  rw [neg_div_neg_eq]

/-- **Secants.** The turning of a simple path is the change of direction of the secants from its first vertex and then
of the secants to its last vertex. -/
theorem sum_turning (hz : Set.InjOn z (Set.Iic n)) (hd : ∀ k < n, z (k + 1) = z k + step (d k))
    (hrev : ∀ k, k + 1 < n → d (k + 1) ≠ d k + 2) :
    ∀ m ≤ n, ∑ k ∈ Finset.range (m - 1), ang (sec z k (k + 1)) (sec z (k + 1) (k + 2))
      = ∑ j ∈ Finset.range (m - 1), ang (sec z 0 (j + 1)) (sec z 0 (j + 2))
        + ∑ i ∈ Finset.range (m - 1), ang (sec z i m) (sec z (i + 1) m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_one.2 hpos
    specialize ih (by omega)
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hpi := Real.pi_pos
    have hR : ∀ i < p + 1, |ang (sec z i (p + 1)) (sec z i (p + 2))| < Real.pi / 2 := fun i hi =>
      abs_ang_sec_right hz hd hi (by omega)
    have hS : ∀ i < p, |ang (sec z i (p + 1)) (sec z (i + 1) (p + 1))| < Real.pi / 2 := fun i hi =>
      abs_ang_sec_left hz hd (by omega) (by omega)
    have hL : ∀ i < p + 1, |ang (sec z i (p + 2)) (sec z (i + 1) (p + 2))| < Real.pi / 2 := fun i hi =>
      abs_ang_sec_left hz hd (by omega) (by omega)
    have h0 : ∀ i j, i < j → j ≤ p + 2 → sec z i j ≠ 0 := fun i j hij hj => sec_ne_zero hz hij (by omega)
    -- the cells
    have hcell : ∀ i ∈ Finset.range p, ang (sec z i (p + 2)) (sec z (i + 1) (p + 2))
        = ang (sec z i (p + 1)) (sec z (i + 1) (p + 1))
          + (ang (sec z (i + 1) (p + 1)) (sec z (i + 1) (p + 2)) - ang (sec z i (p + 1)) (sec z i (p + 2))) := by
      intro i hi
      rw [Finset.mem_range] at hi
      have e := ang_symm (hR i (by omega))
      rw [ang_cell (h0 i (p + 2) (by omega) le_rfl) (h0 i (p + 1) (by omega) (by omega))
        (h0 (i + 1) (p + 1) (by omega) (by omega)) (h0 (i + 1) (p + 2) (by omega) le_rfl)
        (by rw [e, abs_neg]; exact hR i (by omega)) (hS i hi) (hR (i + 1) (by omega)) (hL i (by omega)), e]
      ring
    -- the last triangle
    have htri : ang (sec z p (p + 1)) (sec z (p + 1) (p + 2))
        = ang (sec z p (p + 1)) (sec z p (p + 2)) + ang (sec z p (p + 2)) (sec z (p + 1) (p + 2)) := by
      refine ang_add (h0 p (p + 1) (by omega) (by omega)) (h0 p (p + 2) (by omega) le_rfl)
        (h0 (p + 1) (p + 2) (by omega) le_rfl) ?_
      have h1 := hR p (by omega)
      have h2 := hL p (by omega)
      have h3 : |ang (sec z p (p + 1)) (sec z (p + 1) (p + 2))| ≤ Real.pi / 2 := by
        have es : ∀ k < n, sec z k (k + 1) = toC (step (d k)) := by
          intro k hk
          rw [sec, ← toC_sub, hd k hk, add_sub_cancel_left]
        rw [es p (by omega), es (p + 1) (by omega), ang_step (hrev p (by omega))]
        have : |(turn (d p) (d (p + 1)) : ℝ)| ≤ 1 := by
          have key : ∀ a b : Fin 4, b ≠ a + 2 → |turn a b| ≤ 1 := by decide
          exact_mod_cast key _ _ (hrev p (by omega))
        rw [abs_mul, abs_of_pos (by positivity : 0 < Real.pi / 2)]
        exact mul_le_of_le_one_left (by positivity) this
      linarith
    cases p with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add, Finset.sum_range_one] at ih htri ⊢
      exact htri
    | succ q =>
      rw [Finset.sum_range_succ _ (q + 1), Finset.sum_range_succ (fun j => ang (sec z 0 (j + 1)) (sec z 0 (j + 2))),
        Finset.sum_range_succ (fun i => ang (sec z i (q + 1 + 1 + 1)) (sec z (i + 1) (q + 1 + 1 + 1))),
        Finset.sum_congr rfl hcell, Finset.sum_add_distrib,
        Finset.sum_range_sub (fun i => ang (sec z i (q + 1 + 1)) (sec z i (q + 1 + 1 + 1)))]
      rw [Finset.sum_range_succ (fun i => ang (sec z i (q + 1 + 1)) (sec z (i + 1) (q + 1 + 1)))] at ih ⊢
      rw [ih, htri]
      ring

/-! ### Telescoping in a half plane -/

/-- Secant directions that stay in the upper half plane add up to the difference of the arguments. -/
theorem sum_ang_of_im_nonneg (f : ℕ → ℂ) (m : ℕ) (h0 : ∀ i ≤ m, f i ≠ 0) (hi : ∀ i ≤ m, 0 ≤ (f i).im)
    (h : ∀ i < m, |ang (f i) (f (i + 1))| < Real.pi / 2) :
    ∑ i ∈ Finset.range m, ang (f i) (f (i + 1)) = arg (f m) - arg (f 0) := by
  rw [← Finset.sum_range_sub (fun i => arg (f i))]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [Finset.mem_range] at hi'
  exact ang_eq_sub_of_im_nonneg (h0 i hi'.le) (h0 (i + 1) hi') (h i hi') (hi i hi'.le) (hi (i + 1) hi')

end AlignedRotor.Circuit
