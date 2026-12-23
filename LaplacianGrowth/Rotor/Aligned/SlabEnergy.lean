/-
Energy per period of the periodic solution in a slab. A primitive tangent `τ` identifies one period with `ℤ`, by the cross
product with `τ`, so the summation by parts is one over finite sets of integers.
-/
import LaplacianGrowth.Rotor.Aligned.SlabDefs
import LaplacianGrowth.Rotor.Aligned.Field

namespace AlignedRotor

open LaplacianGrowth

namespace SlabEnergy

/-! ### Summation by parts on the integers -/

/-- Summation by parts for one shift: `g` vanishes outside `I`. -/
theorem sum_by_parts (I : Finset ℤ) (s : ℤ) (g G : ℤ → ℝ) (hg : ∀ k ∉ I, g k = 0) :
    ∑ k ∈ I ∪ I.image (· - s), (g (k + s) - g k) * G k = -∑ k ∈ I, g k * (G k - G (k - s)) := by
  have h1 : ∑ k ∈ I ∪ I.image (· - s), g k * G k = ∑ k ∈ I, g k * G k :=
    (Finset.sum_subset Finset.subset_union_left fun k _ hk => by rw [hg k hk, zero_mul]).symm
  have h2 : ∑ k ∈ I ∪ I.image (· - s), g (k + s) * G k = ∑ k ∈ I, g k * G (k - s) := by
    rw [← Finset.sum_subset (s₁ := I.image (· - s)) Finset.subset_union_right, Finset.sum_image]
    · exact Finset.sum_congr rfl fun k _ => by rw [sub_add_cancel]
    · exact fun a _ b _ h => sub_left_injective h
    · intro k _ hk
      have : k + s ∉ I := fun h => hk (Finset.mem_image.2 ⟨k + s, h, by ring⟩)
      rw [hg _ this, zero_mul]
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, h1, h2]
  ring

/-- The energy estimate: `F` solves the equation with the field `B` in `I` and is at most 1 outside. -/
theorem energy (I : Finset ℤ) (s : Fin 2 → ℤ) (F : ℤ → ℝ) (B : Fin 2 → ℤ → ℝ)
    (heq : ∀ k ∈ I, ∑ i, (F (k + s i) - F k - (F k - F (k - s i))) = ∑ i, (B i k - B i (k - s i)))
    (hF : ∀ k ∉ I, |F k| ≤ 1) (hB : ∀ i k, |B i k| ≤ 1) (T : Finset ℤ) :
    ∑ k ∈ T, ∑ i, (F (k + s i) - F k) ^ 2 ≤ 24 * I.card + 8 * T.card := by
  classical
  set g : ℤ → ℝ := fun k => if k ∈ I then F k else 0 with hg
  set E : Fin 2 → Finset ℤ := fun i => I ∪ I.image (· - s i) with hE
  set dF : Fin 2 → ℤ → ℝ := fun i k => F (k + s i) - F k with hdF
  -- the equation tested with `g`
  have h0 : ∑ i, ∑ k ∈ E i, (g (k + s i) - g k) * (dF i k - B i k) = 0 := by
    have hparts : ∀ i, ∑ k ∈ E i, (g (k + s i) - g k) * (dF i k - B i k) =
        -∑ k ∈ I, g k * ((dF i k - B i k) - (dF i (k - s i) - B i (k - s i))) := fun i =>
      sum_by_parts I (s i) g (fun k => dF i k - B i k) fun k hk => by simp [hg, hk]
    simp only [hparts, Finset.sum_neg_distrib, neg_eq_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [← Finset.mul_sum]
    have h := heq k hk
    have : ∑ i, ((dF i k - B i k) - (dF i (k - s i) - B i (k - s i))) = 0 := by
      have e : ∀ i, (dF i k - B i k) - (dF i (k - s i) - B i (k - s i)) =
          (F (k + s i) - F k - (F k - F (k - s i))) - (B i k - B i (k - s i)) := fun i => by
        simp only [hdF, sub_add_cancel]; ring
      simp only [e, Finset.sum_sub_distrib (s := Finset.univ)
        (f := fun i => F (k + s i) - F k - (F k - F (k - s i))), h, sub_self]
    rw [this, mul_zero]
  -- on every edge that meets `I`
  have hedge : ∀ i k, k ∈ E i → dF i k ^ 2 ≤ 2 * ((g (k + s i) - g k) * (dF i k - B i k)) + 6 := by
    intro i k hk
    have hr : |dF i k - (g (k + s i) - g k)| ≤ 1 := by
      by_cases h1 : k ∈ I <;> by_cases h2 : k + s i ∈ I
      · simp [hg, hdF, h1, h2]
      · have := hF _ h2
        simpa [hg, hdF, h1, h2] using this
      · have := hF _ h1
        simpa [hg, hdF, h1, h2] using this
      · rcases Finset.mem_union.1 hk with h | h
        · exact absurd h h1
        · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
          exact absurd (by rwa [sub_add_cancel]) h2
    set r := dF i k - (g (k + s i) - g k) with hr'
    have hgd : g (k + s i) - g k = dF i k - r := by rw [hr']; ring
    rw [hgd]
    have hr1 := abs_le.1 hr
    have hb1 := abs_le.1 (hB i k)
    have hsq : (B i k + r) ^ 2 ≤ 4 := by nlinarith
    have hrb : -1 ≤ r * B i k := by
      have : |r * B i k| ≤ 1 := by
        rw [abs_mul]; exact mul_le_one₀ hr (abs_nonneg _) (hB i k)
      exact (abs_le.1 this).1
    nlinarith [sq_nonneg (dF i k - (B i k + r))]
  have hin : ∀ i, ∑ k ∈ E i, dF i k ^ 2 ≤
      2 * ∑ k ∈ E i, (g (k + s i) - g k) * (dF i k - B i k) + 6 * (E i).card := fun i => by
    refine (Finset.sum_le_sum fun k hk => hedge i k hk).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_comm (6 : ℝ)]
  -- the other edges
  have hout : ∀ i, ∑ k ∈ T \ E i, dF i k ^ 2 ≤ 4 * T.card := fun i => by
    have h4 : ∀ k ∈ T \ E i, dF i k ^ 2 ≤ 4 := fun k hk => by
      have hk' := (Finset.mem_sdiff.1 hk).2
      have h1 : k ∉ I := fun h => hk' (Finset.mem_union_left _ h)
      have h2 : k + s i ∉ I := fun h =>
        hk' (Finset.mem_union_right _ (Finset.mem_image.2 ⟨k + s i, h, by ring⟩))
      have a := abs_le.1 (hF _ h1)
      have b := abs_le.1 (hF _ h2)
      simp only [hdF]
      nlinarith
    refine (Finset.sum_le_sum h4).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card Finset.sdiff_subset) (by norm_num)
  have hsplit : ∀ i, ∑ k ∈ T, dF i k ^ 2 ≤ ∑ k ∈ E i, dF i k ^ 2 + ∑ k ∈ T \ E i, dF i k ^ 2 := fun i => by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right fun _ _ _ => sq_nonneg _
  have hcard : ∀ i, ((E i).card : ℝ) ≤ 2 * I.card := fun i => by
    have : (E i).card ≤ 2 * I.card := by
      refine (Finset.card_union_le _ _).trans ?_
      have := Finset.card_image_le (s := I) (f := (· - s i))
      omega
    exact_mod_cast this
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun i _ => (hsplit i).trans (add_le_add (hin i) (hout i))).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h0]
  have := hcard 0
  have := hcard 1
  simp only [Fin.sum_univ_two]
  linarith

/-! ### One period as the integers -/

/-- The cross product with the tangent. -/
def cross (τ x : Z2) : ℤ := τ 0 * x 1 - τ 1 * x 0

theorem cross_add (τ x y : Z2) : cross τ (x + y) = cross τ x + cross τ y := by
  simp only [cross, Pi.add_apply]; ring

/-- Two sites with the same cross product differ by a multiple of a primitive tangent. -/
theorem eq_add_zsmul {τ : Z2} (hτ : Int.gcd (τ 0) (τ 1) = 1) {x y : Z2} (h : cross τ x = cross τ y) :
    ∃ m : ℤ, x = y + m • τ := by
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 hτ
  unfold cross at h
  refine ⟨a * (x 0 - y 0) + b * (x 1 - y 1), ?_⟩
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (y 0 - x 0) * hab - b * h
  · linear_combination (y 1 - x 1) * hab + a * h

theorem exists_cross {τ : Z2} (hτ : Int.gcd (τ 0) (τ 1) = 1) (k : ℤ) : ∃ x : Z2, cross τ x = k := by
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 hτ
  refine ⟨![-(k * b), k * a], ?_⟩
  simp only [cross, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination k * hab

/-- The height in terms of the cross product. -/
theorem height_eq_cross (τ x : Z2) (x₀ : ℂ) :
    height (normal τ) x₀ (toC x) = ((cross τ x : ℝ) - ((τ 0 : ℝ) * x₀.im - (τ 1 : ℝ) * x₀.re)) / ‖toC τ‖ := by
  simp only [cross, height, normal, toC, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re,
    Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Int.cast_sub, Int.cast_mul]
  ring

/-- The Laplacian of `Q` of the height is 1, since the normal is a unit vector. -/
theorem lap_quad (τ : Z2) (hτ : ‖toC τ‖ ≠ 0) (x₀ : ℂ) (σ : ℝ) (x : Z2) :
    lap (fun y => quad σ (height (normal τ) x₀ (toC y))) x = 1 := by
  have hn2 : ‖toC τ‖ ^ 2 = (τ 0 : ℝ) ^ 2 + (τ 1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
  have h1 : ((τ 0 : ℝ) / ‖toC τ‖) ^ 2 + ((τ 1 : ℝ) / ‖toC τ‖) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hn2, div_self (pow_ne_zero 2 hτ)]
  have e : ∀ d : Fin 4, height (normal τ) x₀ (toC (x + step d)) = height (normal τ) x₀ (toC x) +
      (![-((τ 1 : ℝ) / ‖toC τ‖), (τ 0 : ℝ) / ‖toC τ‖, (τ 1 : ℝ) / ‖toC τ‖, -((τ 0 : ℝ) / ‖toC τ‖)] : Fin 4 → ℝ) d := by
    intro d
    have hc : cross τ (step d) = ![-τ 1, τ 0, τ 1, -τ 0] d := by
      fin_cases d <;> simp [cross, step]
    rw [height_eq_cross, height_eq_cross, cross_add, hc]
    fin_cases d <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Int.cast_add, Int.cast_neg] <;>
      ring
  simp only [lap, Fin.sum_univ_four, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, quad]
  linear_combination h1

theorem card_le_of_abs_le (S : Finset ℤ) (c M : ℝ) (hM : 0 ≤ M) (h : ∀ k ∈ S, |(k : ℝ) - c| ≤ M) :
    (S.card : ℝ) ≤ 2 * M + 1 := by
  have hsub : S ⊆ Finset.Icc ⌈c - M⌉ ⌊c + M⌋ := fun k hk => by
    have := abs_le.1 (h k hk)
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hc := Finset.card_le_card hsub
  rw [Int.card_Icc] at hc
  have h2 : ((⌊c + M⌋ + 1 - ⌈c - M⌉ : ℤ) : ℝ) ≤ 2 * M + 1 := by
    push_cast
    linarith [Int.floor_le (c + M), Int.le_ceil (c - M)]
  have h3 : ((⌊c + M⌋ + 1 - ⌈c - M⌉).toNat : ℝ) ≤ 2 * M + 1 := by
    rcases le_or_gt 0 (⌊c + M⌋ + 1 - ⌈c - M⌉) with h0 | h0
    · have : (((⌊c + M⌋ + 1 - ⌈c - M⌉).toNat : ℤ) : ℝ) = ((⌊c + M⌋ + 1 - ⌈c - M⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h0]
      rw [Int.cast_natCast] at this
      rw [this]; exact h2
    · rw [Int.toNat_of_nonpos h0.le, Nat.cast_zero]; linarith
  exact le_trans (by exact_mod_cast hc) h3

end SlabEnergy

open SlabEnergy

theorem SlabEnergy_holds : SlabEnergy := by
  refine ⟨200, by norm_num, fun τ hτ x₀ σ H v hH hv S hS => ?_⟩
  obtain ⟨hper, hin, hout, -⟩ := hv
  have hτ0 : toC τ ≠ 0 := by
    intro h
    have h0 : τ 0 = 0 := by simpa [toC] using congrArg Complex.re h
    have h1 : τ 1 = 0 := by simpa [toC] using congrArg Complex.im h
    simp [h0, h1] at hτ
  have hp0 : 0 < ‖toC τ‖ := norm_pos_iff.2 hτ0
  have hn2 : ‖toC τ‖ ^ 2 = (τ 0 : ℝ) ^ 2 + (τ 1 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [toC, sq]
  have hzd : zdNorm τ = ‖toC τ‖ := by
    rw [zdNorm, Fin.sum_univ_two, ← hn2, Real.sqrt_sq hp0.le]
  have hp1 : 1 ≤ ‖toC τ‖ := by
    have h1 : (1 : ℤ) ≤ τ 0 ^ 2 + τ 1 ^ 2 := by
      have : τ 0 ≠ 0 ∨ τ 1 ≠ 0 := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        simp [h.1, h.2] at hτ
      rcases this with h | h
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 1)]
      · have := sq_pos_of_ne_zero h; nlinarith [sq_nonneg (τ 0)]
    have h2 : (1 : ℝ) ≤ ‖toC τ‖ ^ 2 := by rw [hn2]; exact_mod_cast h1
    nlinarith
  set p := ‖toC τ‖ with hp
  set c : ℝ := (τ 0 : ℝ) * x₀.im - (τ 1 : ℝ) * x₀.re with hc
  have hh : ∀ x, height (normal τ) x₀ (toC x) = ((cross τ x : ℝ) - c) / p := fun x => height_eq_cross τ x x₀
  -- functions with the period `τ` depend on the cross product only
  choose sec hsec using exists_cross hτ
  have hdesc : ∀ {β : Type} (f : Z2 → β), Function.Periodic f τ → ∀ x, f x = f (sec (cross τ x)) := by
    intro β f hf x
    obtain ⟨m, hm⟩ := eq_add_zsmul hτ (show cross τ x = cross τ (sec (cross τ x)) from (hsec _).symm)
    conv_lhs => rw [hm]
    exact hf.zsmul m _
  have hcτ : cross τ τ = 0 := by simp only [cross]; ring
  set f : Z2 → ℝ := slabError τ x₀ σ v with hf
  have hfper : Function.Periodic f τ := fun x => by
    simp only [hf, slabError, hh, cross_add, hcτ, add_zero, hper]
  have hbper : ∀ i, Function.Periodic (errField v i) τ := fun i x => by
    have h1 : v (x + τ) = v x := hper x
    have h2 : v (x + τ + unitStep i) = v (x + unitStep i) := by rw [add_right_comm]; exact hper _
    simp only [errField, cur, h1, h2]
  set F : ℤ → ℝ := fun k => f (sec k) with hF
  set B : Fin 2 → ℤ → ℝ := fun i k => errField v i (sec k) with hB
  set s : Fin 2 → ℤ := fun i => cross τ (unitStep i) with hs
  have hfF : ∀ x, f x = F (cross τ x) := hdesc f hfper
  have hbB : ∀ i x, errField v i x = B i (cross τ x) := fun i => hdesc _ (hbper i)
  have hplus : ∀ i x, cross τ (x + unitStep i) = cross τ x + s i := fun i x => cross_add _ _ _
  have hminus : ∀ i x, cross τ (x - unitStep i) = cross τ x - s i := fun i x => by
    have := cross_add τ (x - unitStep i) (unitStep i)
    rw [sub_add_cancel] at this
    simp only [hs]; omega
  -- the interior
  set I : Finset ℤ := (Finset.Icc ⌈c - H * p⌉ ⌊c + H * p⌋).filter fun k => |(k : ℝ) - c| < H * p with hI
  have hmemI : ∀ k : ℤ, k ∈ I ↔ |(k : ℝ) - c| < H * p := fun k => by
    refine ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨?_, h⟩⟩
    have := abs_lt.1 h
    exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have hlt : ∀ k, k ∈ I ↔ |height (normal τ) x₀ (toC (sec k))| < H := fun k => by
    rw [hmemI, hh, hsec, abs_div, abs_of_pos hp0, div_lt_iff₀ hp0]
  have heq : ∀ k ∈ I, ∑ i, (F (k + s i) - F k - (F k - F (k - s i))) = ∑ i, (B i k - B i (k - s i)) := by
    intro k hk
    set x := sec k with hx
    have hk' : cross τ x = k := hsec k
    have h1 : lap f x = divg (errField v) x := by
      have h2 := (StackField_holds v).2.2 x
      rw [hin x ((hlt k).1 hk)] at h2
      have h3 := lap_quad τ hp0.ne' x₀ σ x
      have h4 : lap f x = lap (fun y => (v y : ℝ) / 4) x -
          lap (fun y => quad σ (height (normal τ) x₀ (toC y))) x := by
        simp only [lap, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        simp only [hf, slabError]; ring
      rw [h4, h2, h3, Int.cast_one]; ring
    rw [lap_eq_sum_unitStep] at h1
    unfold divg at h1
    simp only [hfF, hbB, hplus, hminus, hk'] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hFout : ∀ k ∉ I, |F k| ≤ 1 := by
    intro k hk
    have h := hout (sec k) (not_lt.1 (mt (hlt k).2 hk))
    have h1 := Int.floor_le (quad σ (height (normal τ) x₀ (toC (sec k))))
    have h2 := Int.sub_one_lt_floor (quad σ (height (normal τ) x₀ (toC (sec k))))
    simp only [hF, hf, slabError, h]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have hBb : ∀ i k, |B i k| ≤ 1 := fun i k => (StackField_holds v).2.1 i _
  -- the given sites are different integers
  have hinj : Set.InjOn (cross τ) S := by
    intro x hx y hy h
    obtain ⟨m, hm⟩ := eq_add_zsmul hτ h
    have hx' := (hS x hx).2
    have hy' := (hS y hy).2
    set N := τ 0 ^ 2 + τ 1 ^ 2 with hN
    have hdot : τ 0 * x 0 + τ 1 * x 1 = (τ 0 * y 0 + τ 1 * y 1) + m * N := by
      rw [hm]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hN]; ring
    have hNpos : 0 < N := by omega
    have hm0 : m = 0 := by
      have h1 : m * N < 1 * N := by omega
      have h2 : (-1) * N < m * N := by omega
      have := lt_of_mul_lt_mul_right h1 hNpos.le
      have := lt_of_mul_lt_mul_right h2 hNpos.le
      omega
    rw [hm, hm0, zero_smul, add_zero]
  have hsum : ∑ x ∈ S, ∑ i, diff f i x ^ 2 = ∑ k ∈ S.image (cross τ), ∑ i, (F (k + s i) - F k) ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    rw [diff, hfF, hfF x, hplus]
  rw [hsum, hzd]
  refine (SlabEnergy.energy I s F B heq hFout hBb _).trans ?_
  have hIc : (I.card : ℝ) ≤ 2 * (H * p) + 1 :=
    card_le_of_abs_le I c (H * p) (by positivity) fun k hk => ((hmemI k).1 hk).le
  have hTc : ((S.image (cross τ)).card : ℝ) ≤ 2 * ((H + 5) * p) + 1 := by
    refine card_le_of_abs_le _ c ((H + 5) * p) (by positivity) fun k hk => ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hk
    have h := (hS x hx).1
    rwa [hh, abs_div, abs_of_pos hp0, div_le_iff₀ hp0] at h
  have hHp : 1 ≤ H * p := one_le_mul_of_one_le_of_one_le hH hp1
  have hpH : p ≤ H * p := le_mul_of_one_le_left hp0.le hH
  nlinarith

end AlignedRotor
