import LaplacianGrowth.Rotor.Aligned.LongDefs

/-!
# One rational direction

`RationalDirection`: on a long interval of scales with gain between `M` and `2 M`, the normal at the base point is close to a
rational one with primitive tangent of length between `M / 2` and `2 M`, and at the lower scales the gain stays at least
`M / 2` for all nearby normals.

The Hessian of the radial solution at `r ν` is `z ↦ (z + ν² z̄) / 2`. The symmetric trace-one matrices are the maps
`z ↦ (z + β z̄) / 2`, of determinant `(1 - |β|²) / 4`; the rank-one ones are those with `|β| = 1`.
-/

namespace AlignedRotor

open LaplacianGrowth Set
open scoped ComplexConjugate

namespace Direction

/-! ### Sites as points of the plane -/

lemma norm_toC (v : Z2) : ‖toC v‖ = zdNorm v := by
  rw [Complex.norm_def]
  unfold zdNorm toC
  simp [Complex.normSq_apply, Fin.sum_univ_two, sq]

lemma zdNorm_sq (v : Z2) : zdNorm v ^ 2 = (v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2 := by
  unfold zdNorm
  rw [Real.sq_sqrt (by positivity), Fin.sum_univ_two]

lemma one_le_zdNorm (v : Z2) (hv : v ≠ 0) : 1 ≤ zdNorm v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hi
  exact h1.trans (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm v i)

lemma distZ_le (z : ℂ) (k : Z2) : distZ z ≤ ‖z - toC k‖ :=
  ciInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩ k

lemma distZ_nonneg (z : ℂ) : 0 ≤ distZ z := le_ciInf fun _ => norm_nonneg _

lemma distZ_attained (z : ℂ) : ∃ k : Z2, distZ z = ‖z - toC k‖ := by
  refine ⟨![round z.re, round z.im], le_antisymm (distZ_le _ _) (le_ciInf fun k => ?_)⟩
  rw [Complex.norm_def, Complex.norm_def]
  apply Real.sqrt_le_sqrt
  have h1 := sq_le_sq.2 (round_le z.re (k 0))
  have h2 := sq_le_sq.2 (round_le z.im (k 1))
  simp only [Complex.normSq_apply, toC, Complex.sub_re, Complex.sub_im, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  nlinarith [h1, h2]

/-! ### The minimum in the cost -/

lemma unitStep_zero_ne : (unitStep 0 : Z2) ≠ 0 := fun h => by
  simpa [unitStep] using congrFun h 0

lemma cost_attained (r : ℝ) (ν : ℂ) (s : ℝ) (hs : 0 ≤ s) :
    ∃ v : Z2, v ≠ 0 ∧ cost r ν s = s ^ 2 / r + (zdNorm v + s * distZ (proj ν (toC v))) := by
  set f : Z2 → ℝ := fun v => zdNorm v + s * distZ (proj ν (toC v)) with hf
  have hnorm : ∀ v, zdNorm v ≤ f v := fun v =>
    le_add_of_nonneg_right (mul_nonneg hs (distZ_nonneg _))
  set B : ℝ := f (unitStep 0) with hB
  set S : Set Z2 := {v | v ≠ 0 ∧ zdNorm v ≤ B} with hS
  have hfin : S.Finite := by
    refine (Set.finite_Icc (fun _ : Fin 2 => -⌈B⌉) (fun _ => ⌈B⌉)).subset fun v hv => ?_
    have h1 : ∀ i, |v i| ≤ ⌈B⌉ := fun i => by
      have h2 : (|v i| : ℝ) ≤ (⌈B⌉ : ℝ) :=
        ((ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm v i).trans hv.2).trans (Int.le_ceil _)
      exact_mod_cast h2
    exact ⟨fun i => (abs_le.1 (h1 i)).1, fun i => (abs_le.1 (h1 i)).2⟩
  have hne : S.Nonempty := ⟨unitStep 0, unitStep_zero_ne, hnorm _⟩
  obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S f hfin hne
  refine ⟨a, ha.1, ?_⟩
  unfold cost
  congr 1
  haveI : Nonempty {v : Z2 // v ≠ 0} := ⟨⟨_, unitStep_zero_ne⟩⟩
  refine le_antisymm (ciInf_le ⟨0, ?_⟩ (⟨a, ha.1⟩ : {v : Z2 // v ≠ 0})) (le_ciInf fun b => ?_)
  · rintro _ ⟨v, rfl⟩
    exact (Real.sqrt_nonneg _).trans (hnorm v.1)
  · by_cases hb : zdNorm b.1 ≤ B
    · exact hmin b.1 ⟨b.2, hb⟩
    · exact ((hmin _ ⟨unitStep_zero_ne, hnorm _⟩).trans (le_of_not_ge hb)).trans (hnorm _)

lemma le_cost (r : ℝ) (ν : ℂ) (s c : ℝ)
    (h : ∀ v : Z2, v ≠ 0 → c ≤ s ^ 2 / r + (zdNorm v + s * distZ (proj ν (toC v)))) : c ≤ cost r ν s := by
  haveI : Nonempty {v : Z2 // v ≠ 0} := ⟨⟨_, unitStep_zero_ne⟩⟩
  have h1 : c - s ^ 2 / r ≤ ⨅ v : {v : Z2 // v ≠ 0}, (zdNorm v.1 + s * distZ (proj ν (toC v.1))) :=
    le_ciInf fun v => by linarith [h v.1 v.2]
  unfold cost
  linarith

lemma cost_le (r : ℝ) (ν : ℂ) (s : ℝ) (hs : 0 ≤ s) (v : Z2) (hv : v ≠ 0) :
    cost r ν s ≤ s ^ 2 / r + (zdNorm v + s * distZ (proj ν (toC v))) := by
  unfold cost
  gcongr
  refine ciInf_le ⟨0, ?_⟩ (⟨v, hv⟩ : {v : Z2 // v ≠ 0})
  rintro _ ⟨w, rfl⟩
  exact add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hs (distZ_nonneg _))

/-! ### What a long interval of scales gives -/

/-- The top of the interval is large, the radius is much larger, and at the scale `hi / 8` the minimum is the cost. -/
lemma scales_basic {r D : ℝ} {ν : ℂ} {M lo hi : ℝ} (h : Scales r D ν M lo hi) (hD : 1 ≤ D) :
    1 ≤ lo ∧ (100 * M) ^ 100 ≤ hi ∧ M * hi ≤ r ∧ cost r ν (hi / 8) ≤ 2 * M ∧ (hi / 8) ^ 2 / r ≤ 2 * M := by
  have hM := h.one_le
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hD6 : 1 ≤ D ^ 6 := one_le_pow₀ hD
  have hlo : 1 ≤ lo := hD6.trans h.lo_ge
  have hQ : 100 * M ≤ (100 * M) ^ 100 := le_self_pow₀ hq (by norm_num)
  have hlong := h.long
  have hlev := h.level
  have hlog := h.lo_ge
  generalize (100 * M) ^ 100 = Q at hQ hlong ⊢
  have hQ0 : 0 ≤ Q := by linarith
  have h1 : Q ≤ Q * lo := le_mul_of_one_le_right hQ0 hlo
  have h2 : 100 * lo ≤ Q * lo := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h3 : Q * D ^ 6 ≤ Q * lo := mul_le_mul_of_nonneg_left hlog hQ0
  have hhiQ : Q ≤ hi := h1.trans hlong
  have hhi0 : 0 < hi := by linarith
  have hr : M * hi ≤ r := by
    have h4 := (hlev hi ⟨by linarith, le_rfl⟩).1
    have h5 : M ≤ r / hi := h4.trans ((min_le_right _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hhi0] at h5
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos (by linarith) hhi0) hr
  have hT0 : 0 < hi / 8 := by linarith
  have hcost : cost r ν (hi / 8) ≤ 2 * M := by
    have h4 := (hlev (hi / 8) ⟨by linarith, by linarith⟩).2
    unfold gain at h4
    rcases min_le_iff.1 h4 with h5 | h5
    · exact h5
    exfalso
    rcases min_le_iff.1 h5 with h6 | h6
    · rw [div_le_iff₀ (by positivity)] at h6
      have h7 : 100 * M * D ^ 6 ≤ Q * D ^ 6 := mul_le_mul_of_nonneg_right hQ (by positivity)
      have h8 : 0 < M * D ^ 6 := mul_pos (by linarith) (by positivity)
      nlinarith
    · rw [div_le_iff₀ hT0] at h6
      nlinarith [mul_pos (show (0 : ℝ) < M by linarith) hhi0]
  refine ⟨hlo, hhiQ, hr, hcost, le_trans ?_ hcost⟩
  unfold cost
  exact le_add_of_nonneg_right (Real.iInf_nonneg fun v =>
    add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hT0.le (distZ_nonneg _)))

/-! ### Arithmetic of a primitive vector -/

/-- A nonzero `v` with `|w|² ∣ w · v`, `w = (a, b)` primitive, is at least as long as `w`. -/
lemma sq_le_of_dvd {a b v0 v1 : ℤ} (hab : IsCoprime a b) (hv : v0 ≠ 0 ∨ v1 ≠ 0)
    (h : a ^ 2 + b ^ 2 ∣ a * v0 + b * v1) : a ^ 2 + b ^ 2 ≤ v0 ^ 2 + v1 ^ 2 := by
  obtain ⟨x, y, hxy⟩ := hab
  have hP : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with ha | ha
    · rcases eq_or_ne b 0 with hb | hb
      · simp [ha, hb] at hxy
      · positivity
    · positivity
  have hlag : (a * v0 + b * v1) ^ 2 + (a * v1 - b * v0) ^ 2 = (a ^ 2 + b ^ 2) * (v0 ^ 2 + v1 ^ 2) := by ring
  have key : ∀ m : ℤ, m ≠ 0 → a ^ 2 + b ^ 2 ∣ m → m ^ 2 ≤ (a ^ 2 + b ^ 2) * (v0 ^ 2 + v1 ^ 2) →
      a ^ 2 + b ^ 2 ≤ v0 ^ 2 + v1 ^ 2 := by
    intro m hm hd hle
    have h1 : a ^ 2 + b ^ 2 ≤ |m| := Int.le_of_dvd (abs_pos.2 hm) ((dvd_abs _ _).2 hd)
    have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs m]; exact pow_le_pow_left₀ hP.le h1 2
    have h3 := h2.trans hle
    rw [sq (a ^ 2 + b ^ 2)] at h3
    exact le_of_mul_le_mul_left h3 hP
  by_cases hm : a * v0 + b * v1 = 0
  · set c := a * v1 - b * v0 with hc
    have h0 : (a ^ 2 + b ^ 2) * v0 = -(b * c) := by rw [hc]; linear_combination a * hm
    have h1 : (a ^ 2 + b ^ 2) * v1 = a * c := by rw [hc]; linear_combination b * hm
    have hbc : a ^ 2 + b ^ 2 ∣ b * c := (dvd_neg).1 (h0 ▸ dvd_mul_right _ _)
    have hac : a ^ 2 + b ^ 2 ∣ a * c := h1 ▸ dvd_mul_right _ _
    have hdc : a ^ 2 + b ^ 2 ∣ c := by
      have h2 : c = x * (a * c) + y * (b * c) := by linear_combination (-c) * hxy
      rw [h2]
      exact dvd_add (dvd_mul_of_dvd_right hac _) (dvd_mul_of_dvd_right hbc _)
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, mul_zero, neg_zero] at h0
      rw [hc0, mul_zero] at h1
      rcases hv with hv | hv
      · exact hv ((mul_eq_zero.1 h0).resolve_left hP.ne')
      · exact hv ((mul_eq_zero.1 h1).resolve_left hP.ne')
    exact key c hc0 hdc (by nlinarith [sq_nonneg (a * v0 + b * v1)])
  · exact key _ hm h (by nlinarith [sq_nonneg (a * v1 - b * v0)])

/-- A point `(g₁ + i g₂) / N` of the unit circle is `w² / |w|²` with `w = a + i b` primitive. -/
lemma exists_primitive_sqrt (g1 g2 N : ℤ) (_hN : 0 < N) (h : g1 ^ 2 + g2 ^ 2 = N ^ 2) :
    ∃ a b : ℤ, IsCoprime a b ∧ N * (a ^ 2 - b ^ 2) = g1 * (a ^ 2 + b ^ 2) ∧
      N * (2 * a * b) = g2 * (a ^ 2 + b ^ 2) := by
  have h0 : ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ N * (x ^ 2 - y ^ 2) = g1 * (x ^ 2 + y ^ 2) ∧
      N * (2 * x * y) = g2 * (x ^ 2 + y ^ 2) := by
    by_cases hg : g2 = 0 ∧ g1 = -N
    · refine ⟨0, 1, Or.inr one_ne_zero, ?_, ?_⟩
      · rw [hg.2]; ring
      · rw [hg.1]; ring
    · refine ⟨g1 + N, g2, ?_, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        exact hg ⟨hc.2, by omega⟩
      · linear_combination (-(N + g1)) * h
      · linear_combination (-g2) * h
  obtain ⟨x, y, hxy, h1, h2⟩ := h0
  have hg : 0 < Int.gcd x y := by
    rcases hxy with hx | hy
    · exact Int.gcd_pos_of_ne_zero_left _ hx
    · exact Int.gcd_pos_of_ne_zero_right _ hy
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one hg
  have hd : ((Int.gcd x y : ℤ)) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hg.ne')
  generalize (Int.gcd x y : ℤ) = d at ha hb hd
  subst ha hb
  refine ⟨a, b, Int.isCoprime_iff_gcd_eq_one.2 hab, mul_right_cancel₀ hd ?_, mul_right_cancel₀ hd ?_⟩
  · linear_combination h1
  · linear_combination h2

/-! ### The Hessian -/

lemma proj_eq (ν : ℂ) (hν : ‖ν‖ = 1) (z : ℂ) : proj ν z = (z + ν ^ 2 * conj z) / 2 := by
  have h1 : conj ν * ν = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hν]; norm_num
  unfold proj
  rw [Complex.re_eq_add_conj, map_mul, Complex.conj_conj]
  linear_combination (z / 2) * h1

lemma norm_proj_sub (ν : ℂ) (hν : ‖ν‖ = 1) (β z : ℂ) :
    ‖proj ν z - (z + β * conj z) / 2‖ = ‖ν ^ 2 - β‖ * ‖z‖ / 2 := by
  have h1 : proj ν z - (z + β * conj z) / 2 = (ν ^ 2 - β) * conj z / 2 := by
    rw [proj_eq ν hν]; ring
  rw [h1, norm_div, norm_mul, Complex.norm_conj]
  norm_num

/-! ### Parts of the proof of the theorem -/

/-- The two vectors in `β * conj v = u` have the same length when `β` is close enough to the unit circle. -/
lemma sq_add_sq_eq_of_close {ν β : ℂ} {M T : ℝ} {u v : Z2} (hν : ‖ν‖ = 1) (hM : 1 ≤ M) (hT0 : 0 < T)
    (hTbig : 512 * M ^ 4 ≤ T) (hv2 : zdNorm v ≤ 2 * M) (hβv : β * conj (toC v) = toC u)
    (hβν : ‖β - ν ^ 2‖ ≤ 4 * M / T) : u 0 ^ 2 + u 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  have hvn : ‖toC v‖ = zdNorm v := norm_toC v
  have hv0' : 0 ≤ zdNorm v := Real.sqrt_nonneg _
  have hδ1 : 4 * M / T ≤ 1 := by
    rw [div_le_one hT0]
    have h1 : M ≤ M ^ 4 := le_self_pow₀ hM (by norm_num)
    linarith
  have hNr : ((v 0 ^ 2 + v 1 ^ 2 : ℤ) : ℝ) = zdNorm v ^ 2 := by rw [zdNorm_sq]; push_cast; ring
  have hUr : ((u 0 ^ 2 + u 1 ^ 2 : ℤ) : ℝ) = zdNorm u ^ 2 := by rw [zdNorm_sq]; push_cast; ring
  generalize v 0 ^ 2 + v 1 ^ 2 = N at hNr ⊢
  generalize u 0 ^ 2 + u 1 ^ 2 = U at hUr ⊢
  have hβn : ‖β‖ * zdNorm v = zdNorm u := by
    have h1 := congrArg norm hβv
    rwa [norm_mul, Complex.norm_conj, hvn, norm_toC] at h1
  have h1 : |‖β‖ - 1| ≤ 4 * M / T := by
    have h2 := abs_norm_sub_norm_le β (ν ^ 2)
    rw [norm_pow, hν, one_pow] at h2
    exact h2.trans hβν
  have h2 : |‖β‖ ^ 2 - 1| ≤ 12 * M / T := by
    have h3 : ‖β‖ ^ 2 - 1 = (‖β‖ - 1) * (‖β‖ + 1) := by ring
    have h4 : |‖β‖ + 1| ≤ 3 := by
      rw [abs_of_nonneg (by positivity)]
      linarith [(abs_le.1 h1).2]
    rw [h3, abs_mul]
    calc |‖β‖ - 1| * |‖β‖ + 1| ≤ 4 * M / T * 3 := mul_le_mul h1 h4 (abs_nonneg _) (by positivity)
      _ = 12 * M / T := by ring
  have h3 : |(U : ℝ) - N| < 1 := by
    have h4 : (U : ℝ) - N = (‖β‖ ^ 2 - 1) * zdNorm v ^ 2 := by
      rw [hUr, hNr, ← hβn]; ring
    have h5 : zdNorm v ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (by linarith) hv2 2
    rw [h4, abs_mul, abs_of_nonneg (sq_nonneg (zdNorm v))]
    calc |‖β‖ ^ 2 - 1| * zdNorm v ^ 2 ≤ 12 * M / T * (2 * M) ^ 2 :=
          mul_le_mul h2 h5 (sq_nonneg _) (by positivity)
      _ = 48 * M ^ 3 / T := by ring
      _ < 1 := by
        rw [div_lt_one hT0]
        have h6 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
        have h7 : 0 < M ^ 4 := by positivity
        linarith
  have h4 : |U - N| < 1 := by exact_mod_cast h3
  have := Int.abs_lt_one_iff.1 h4
  omega

/-- A tangent of the matrix `z ↦ (z + β z̄) / 2` with `β` close to `ν²` has length at least `M / 2`. -/
lemma half_le_zdNorm_of_tangent {r D : ℝ} {ν β : ℂ} {M lo hi T : ℝ} {τ : Z2} (hS : Scales r D ν M lo hi)
    (hT : T = hi / 8) (hlo : 1 ≤ lo) (hr0 : 0 < r) (hT2 : T ^ 2 / r ≤ 2 * M) (hT0 : 0 < T) (hτ0 : τ ≠ 0)
    (hτH : (toC τ + β * conj (toC τ)) / 2 = 0) (hβν : ‖β - ν ^ 2‖ ≤ 4 * M / T) : M / 2 ≤ zdNorm τ := by
  have hM := hS.one_le
  have hν := hS.unit
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  obtain ⟨p, hτz⟩ : ∃ p : ℝ, zdNorm τ = p := ⟨_, rfl⟩
  have hτn : ‖toC τ‖ = p := by rw [norm_toC, hτz]
  have hp0 : 0 ≤ p := hτz ▸ Real.sqrt_nonneg _
  rw [hτz]
  have h1 : M ≤ cost r ν lo :=
    (hS.level lo ⟨le_rfl, by
      have h2 : lo ≤ (100 * M) ^ 100 * lo := le_mul_of_one_le_left (by linarith) (one_le_pow₀ hq)
      exact h2.trans hS.long⟩).1.trans (min_le_left _ _)
  have h2 := cost_le r ν lo (by linarith) τ hτ0
  have h3 : distZ (proj ν (toC τ)) ≤ 2 * M * p / T := by
    have h4 := distZ_le (proj ν (toC τ)) 0
    have h5 : toC 0 = 0 := by apply Complex.ext <;> simp [toC]
    have h6 := norm_proj_sub ν hν β (toC τ)
    rw [hτH, sub_zero, hτn, norm_sub_rev] at h6
    rw [h5, sub_zero, h6] at h4
    calc distZ (proj ν (toC τ)) ≤ ‖β - ν ^ 2‖ * p / 2 := h4
      _ ≤ 4 * M / T * p / 2 := by gcongr
      _ = 2 * M * p / T := by ring
  have hlo16 : 16 * M * lo ≤ T := by
    have h4 := hpow 2 100 (by norm_num)
    have h5 : M ≤ M ^ 2 := le_self_pow₀ hM (by norm_num)
    have h6 : 128 * M * lo ≤ (100 * M) ^ 100 * lo :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h7 := h6.trans hS.long
    rw [hT]; linarith
  have hlo' : lo ≤ T / (16 * M) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have h4 : lo ^ 2 / r ≤ M / 4 := by
    have h5 : lo ^ 2 / r ≤ (T / (16 * M)) ^ 2 / r := by
      gcongr
    have h6 : (T / (16 * M)) ^ 2 / r = T ^ 2 / r / (256 * M ^ 2) := by
      field_simp; ring
    have h7 : T ^ 2 / r / (256 * M ^ 2) ≤ M / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h8 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
      have h9 : M / 4 * (256 * M ^ 2) = 64 * M ^ 3 := by ring
      linarith
    linarith
  have h5 : lo * distZ (proj ν (toC τ)) ≤ p / 8 := by
    calc lo * distZ (proj ν (toC τ)) ≤ T / (16 * M) * (2 * M * p / T) :=
          mul_le_mul hlo' h3 (distZ_nonneg _) (by positivity)
      _ = p / 8 := by field_simp; ring
  rw [hτz] at h2
  linarith

/-- The matrix of a nearby normal differs from `β` by at most the cube of the inverse length. -/
lemma norm_sq_sub_mul_cube_le {r : ℝ} {ν ν' β : ℂ} {M hi T p : ℝ} (hM : 1 ≤ M) (hr0 : 0 < r)
    (hr : M * hi ≤ r) (hT : T = hi / 8) (hT0 : 0 < T) (hTbig : 512 * M ^ 4 ≤ T) (hν : ‖ν‖ = 1) (hν' : ‖ν'‖ = 1)
    (hνν' : ‖ν' - ν‖ ≤ 4 * topHeight M hi / r) (hβν : ‖β - ν ^ 2‖ ≤ 4 * M / T) (hp0 : 0 ≤ p)
    (hp2 : p ≤ 2 * M) : ‖ν' ^ 2 - β‖ * p ^ 3 ≤ 1 := by
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hL : topHeight M hi = T / (100 * M) ^ 10 := by rw [hT]; rfl
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  have h3 : ‖ν' ^ 2 - β‖ ≤ 8 * topHeight M hi / r + 4 * M / T := by
    have h4 : ‖ν' ^ 2 - ν ^ 2‖ ≤ 2 * ‖ν' - ν‖ := by
      rw [show ν' ^ 2 - ν ^ 2 = (ν' - ν) * (ν' + ν) by ring, norm_mul, mul_comm (2 : ℝ)]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_add_le _ _).trans ?_
      rw [hν, hν']; norm_num
    have h5 := norm_sub_le_norm_sub_add_norm_sub (ν' ^ 2) (ν ^ 2) β
    rw [norm_sub_rev (ν ^ 2) β] at h5
    have h6 : 2 * (4 * topHeight M hi / r) = 8 * topHeight M hi / r := by ring
    linarith
  have h4 : 8 * topHeight M hi / r ≤ 1 / (M * (100 * M) ^ 10) := by
    rw [hL, div_le_div_iff₀ hr0 (by positivity), one_mul]
    have h5 : 8 * (T / (100 * M) ^ 10) * (M * (100 * M) ^ 10) = M * hi := by
      have h6 : (100 * M) ^ 10 ≠ 0 := by positivity
      rw [hT]; field_simp
    rw [h5]; exact hr
  have h5 : p ^ 3 ≤ (2 * M) ^ 3 := pow_le_pow_left₀ (by linarith) hp2 3
  have h6 : 1 / (M * (100 * M) ^ 10) * (2 * M) ^ 3 ≤ 1 / 2 := by
    have h7 := hpow 2 10 (by norm_num)
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have h8 : 16 * M ^ 2 ≤ (100 * M) ^ 10 := by
      have h9 : 0 ≤ M ^ 2 := sq_nonneg M
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ M by linarith)
    have h10' : (2 * M) ^ 3 = 1 / 2 * (M * (16 * M ^ 2)) := by ring
    rw [h10']; linarith
  have h7 : 4 * M / T * (2 * M) ^ 3 ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hT0]
    have h8 : 4 * M * (2 * M) ^ 3 = 32 * M ^ 4 := by ring
    have h9 : 0 ≤ M ^ 4 := by positivity
    rw [h8]; linarith
  have h9 : ‖ν' ^ 2 - β‖ ≤ 1 / (M * (100 * M) ^ 10) + 4 * M / T := by linarith
  calc ‖ν' ^ 2 - β‖ * p ^ 3 ≤ (1 / (M * (100 * M) ^ 10) + 4 * M / T) * (2 * M) ^ 3 :=
        mul_le_mul h9 h5 (by positivity) (by positivity)
    _ ≤ 1 := by rw [add_mul]; linarith

/-- A short vector off the sublattice has a projection far from the lattice. -/
lemma inv_le_distZ_of_not_dvd {a b : ℤ} {ν' β : ℂ} {p : ℝ} {v' : Z2} (hab : IsCoprime a b)
    (hp : p = zdNorm ![a, b]) (hp1 : 1 ≤ p) (hν' : ‖ν'‖ = 1) (hc : zdNorm v' < p)
    (hndvd : ¬ a ^ 2 + b ^ 2 ∣ a * v' 0 + b * v' 1)
    (hH : ∀ z : Z2, (toC z + β * conj (toC z)) / 2 =
      ((a * z 0 + b * z 1 : ℤ) : ℂ) * toC ![a, b] / ((a ^ 2 + b ^ 2 : ℤ) : ℂ))
    (h8 : ‖ν' ^ 2 - β‖ * p ^ 3 ≤ 1) : 1 / (2 * p ^ 2) ≤ distZ (proj ν' (toC v')) := by
  have hPr : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = p ^ 2 := by
    rw [hp, zdNorm_sq]; push_cast; simp
  obtain ⟨P, hPd⟩ : ∃ P : ℤ, a ^ 2 + b ^ 2 = P := ⟨_, rfl⟩
  rw [hPd] at hndvd hPr
  simp only [hPd] at hH
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = toC ![a, b] := ⟨_, rfl⟩
  simp only [← hw] at hH
  have hP0 : (0 : ℝ) < P := by rw [hPr]; positivity
  have hPc : (P : ℂ) ≠ 0 := by
    have : (P : ℝ) ≠ 0 := hP0.ne'
    exact_mod_cast this
  obtain ⟨k', hk'⟩ := distZ_attained (proj ν' (toC v'))
  rw [hk']
  set m : ℤ := a * v' 0 + b * v' 1 with hmd
  -- distance from `H₀ v'` to the lattice
  have h1 : 1 / p ^ 2 ≤ ‖(toC v' + β * conj (toC v')) / 2 - toC k'‖ := by
    set z : Z2 := ![m * a - P * k' 0, m * b - P * k' 1] with hz
    have hz0 : z ≠ 0 := by
      intro h0
      have e0 : m * a - P * k' 0 = 0 := by simpa [hz] using congrFun h0 0
      have e1 : m * b - P * k' 1 = 0 := by simpa [hz] using congrFun h0 1
      apply hndvd
      obtain ⟨x, y, hxy⟩ := hab
      have h2 : m = P * (x * k' 0 + y * k' 1) := by
        linear_combination (-m) * hxy + x * e0 + y * e1
      rw [h2]; exact dvd_mul_right _ _
    have h2 : (toC v' + β * conj (toC v')) / 2 - toC k' = toC z / (P : ℂ) := by
      have h3 : toC z = (m : ℂ) * w - (P : ℂ) * toC k' := by
        apply Complex.ext <;> simp [toC, hz, hw, Complex.mul_re, Complex.mul_im]
      rw [hH v', h3, ← hmd]
      field_simp
    have h3 : ‖(P : ℂ)‖ = p ^ 2 := by
      rw [Complex.norm_intCast, abs_of_pos hP0, hPr]
    rw [h2, norm_div, h3, norm_toC]
    gcongr
    exact one_le_zdNorm z hz0
  -- the change of the matrix
  have h2 : ‖proj ν' (toC v') - (toC v' + β * conj (toC v')) / 2‖ ≤ 1 / (2 * p ^ 2) := by
    rw [norm_proj_sub ν' hν', norm_toC]
    calc ‖ν' ^ 2 - β‖ * zdNorm v' / 2 ≤ ‖ν' ^ 2 - β‖ * p / 2 := by gcongr
      _ = ‖ν' ^ 2 - β‖ * p ^ 3 / (2 * p ^ 2) := by field_simp
      _ ≤ 1 / (2 * p ^ 2) := by gcongr
  have h3 := norm_sub_le_norm_sub_add_norm_sub ((toC v' + β * conj (toC v')) / 2) (proj ν' (toC v')) (toC k')
  rw [norm_sub_rev ((toC v' + β * conj (toC v')) / 2) (proj ν' (toC v'))] at h3
  have h4 : 1 / p ^ 2 = 1 / (2 * p ^ 2) + 1 / (2 * p ^ 2) := by field_simp; ring
  linarith

/-- At the lower scales the gain is at least `M / 2` for all normals near `ν`. -/
lemma half_le_gain_of_primitive {r D : ℝ} {ν ν' β : ℂ} {M hi T p h : ℝ} {a b : ℤ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hr0 : 0 < r) (hr : M * hi ≤ r) (hT : T = hi / 8) (hT0 : 0 < T) (hTbig : 512 * M ^ 4 ≤ T)
    (hν : ‖ν‖ = 1) (hβν : ‖β - ν ^ 2‖ ≤ 4 * M / T) (hab : IsCoprime a b) (hp : p = zdNorm ![a, b])
    (hp1 : 1 ≤ p) (hp2 : p ≤ 2 * M) (hpM : M / 2 ≤ p)
    (hH : ∀ z : Z2, (toC z + β * conj (toC z)) / 2 =
      ((a * z 0 + b * z 1 : ℤ) : ℂ) * toC ![a, b] / ((a ^ 2 + b ^ 2 : ℤ) : ℂ))
    (hν' : ‖ν'‖ = 1) (hνν' : ‖ν' - ν‖ ≤ 4 * topHeight M hi / r) (hh1 : lowHeight M D / 4 ≤ h)
    (hh2 : h ≤ topHeight M hi) : 1 / 2 * M ≤ gain 2 r D ν' h := by
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have : 0 < hi := by linarith
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  have hPr : ((a ^ 2 + b ^ 2 : ℤ) : ℝ) = p ^ 2 := by
    rw [hp, zdNorm_sq]; push_cast; simp
  have hD2 : 1 ≤ D ^ 2 := one_le_pow₀ hD
  have h20 := hpow 3 20 (by norm_num)
  have hM3 : M ≤ M ^ 3 := le_self_pow₀ hM (by norm_num)
  have hb : lowHeight M D = (100 * M) ^ 20 * D ^ 2 := rfl
  have hL : topHeight M hi = T / (100 * M) ^ 10 := by rw [hT]; rfl
  have h10 : (1 : ℝ) ≤ (100 * M) ^ 10 := one_le_pow₀ hq
  have hhT : h ≤ T := by
    refine hh2.trans ?_
    rw [hL]
    exact div_le_self hT0.le h10
  have hh0 : 0 < h := by
    refine lt_of_lt_of_le ?_ hh1
    rw [hb]; positivity
  rw [hb] at hh1
  have hbig : (100 * M) ^ 20 ≤ (100 * M) ^ 20 * D ^ 2 := le_mul_of_one_le_right (by positivity) hD2
  unfold gain
  refine le_min ?_ (le_min ?_ ?_)
  rotate_left
  · rw [le_div_iff₀ (by positivity)]
    have h1 : 4 * (1 / 2 * M) ≤ (100 * M) ^ 20 := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
    linarith
  · rw [le_div_iff₀ hh0]
    have h1 : h ≤ hi := by linarith
    have h2 : M * h ≤ M * hi := mul_le_mul_of_nonneg_left h1 (by linarith)
    have h3 : 0 ≤ M * h := mul_nonneg (by linarith) hh0.le
    linarith
  refine le_cost _ _ _ _ fun v' hv' => ?_
  have hh2r : 0 ≤ h ^ 2 / r := by positivity
  have hd0 : 0 ≤ h * distZ (proj ν' (toC v')) := mul_nonneg hh0.le (distZ_nonneg _)
  rcases le_or_gt p (zdNorm v') with hc | hc
  · linarith
  have hndvd : ¬ a ^ 2 + b ^ 2 ∣ a * v' 0 + b * v' 1 := by
    intro hd
    have h1 : a ^ 2 + b ^ 2 ≤ v' 0 ^ 2 + v' 1 ^ 2 := by
      refine sq_le_of_dvd hab ?_ hd
      by_contra hcc
      push Not at hcc
      apply hv'
      funext i
      fin_cases i
      · exact hcc.1
      · exact hcc.2
    have h2 : p ^ 2 ≤ zdNorm v' ^ 2 := by
      rw [← hPr, zdNorm_sq]; exact_mod_cast h1
    have h3 := pow_lt_pow_left₀ hc (Real.sqrt_nonneg _ : 0 ≤ zdNorm v') two_ne_zero
    linarith
  have hdlow : 1 / (2 * p ^ 2) ≤ distZ (proj ν' (toC v')) :=
    inv_le_distZ_of_not_dvd hab hp hp1 hν' hc hndvd hH
      (norm_sq_sub_mul_cube_le hM hr0 hr hT hT0 hTbig hν hν' hνν' hβν (by linarith) hp2)
  have hfin : 1 / 2 * M ≤ h * distZ (proj ν' (toC v')) := by
    have h1 : 1 / 2 * M ≤ h * (1 / (2 * p ^ 2)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have h2 : p ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (by linarith) hp2 2
      have h3 : 1 / 2 * M * (2 * p ^ 2) ≤ 4 * M ^ 3 := by
        have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ M by linarith)
        linarith
      have h4 : 0 ≤ M ^ 3 := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hdlow hh0.le)
  have hz : 0 ≤ zdNorm v' := Real.sqrt_nonneg _
  linarith

/-- A unit vector whose square is close to `ν²` is close to `ν` or to `-ν`. -/
lemma exists_sign_norm_sub_le {e ν : ℂ} {δ : ℝ} (hen : ‖e‖ = 1) (h : ‖e ^ 2 - ν ^ 2‖ ≤ δ) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ‖ν - s * e‖ ≤ δ := by
  have h1 : ‖e - ν‖ * ‖e + ν‖ ≤ δ := by
    rw [← norm_mul, show (e - ν) * (e + ν) = e ^ 2 - ν ^ 2 by ring]
    exact h
  have h2 : 2 ≤ ‖e - ν‖ + ‖e + ν‖ := by
    have h3 := norm_add_le (e - ν) (e + ν)
    rw [show e - ν + (e + ν) = 2 * e by ring, norm_mul, hen, Complex.norm_ofNat] at h3
    linarith
  rcases le_total 1 ‖e + ν‖ with h3 | h3
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [Int.cast_one, one_mul, norm_sub_rev]
    exact (le_mul_of_one_le_right (norm_nonneg _) h3).trans h1
  · refine ⟨-1, Or.inr rfl, ?_⟩
    have h4 : 1 ≤ ‖e - ν‖ := by linarith
    rw [show ν - ((-1 : ℤ) : ℂ) * e = e + ν by push_cast; ring]
    exact (le_mul_of_one_le_left (norm_nonneg _) h4).trans h1

end Direction

open Direction

/-! ### The theorem -/

set_option maxHeartbeats 400000 in
-- one long chain of estimates with shared notation
theorem RationalDirection_holds : RationalDirection := by
  refine ⟨4, 1 / 2, 1, by norm_num, by norm_num, fun r D ν M lo hi hD hS => ?_⟩
  obtain ⟨hlo, hhiQ, hr, hcost, hT2⟩ := scales_basic hS hD
  have hM := hS.one_le
  have hν := hS.unit
  have hq : (1 : ℝ) ≤ 100 * M := by linarith
  have hhi0 : 0 < hi := lt_of_lt_of_le (by positivity) hhiQ
  have hr0 : 0 < r := lt_of_lt_of_le (mul_pos (by linarith) hhi0) hr
  set T : ℝ := hi / 8 with hT
  have hT0 : 0 < T := by positivity
  -- powers of `q = 100 M` against powers of `M`
  have hpow : ∀ k n : ℕ, k ≤ n → (100 : ℝ) ^ k * M ^ k ≤ (100 * M) ^ n := fun k n hkn => by
    rw [← mul_pow]; exact pow_le_pow_right₀ hq hkn
  have hTbig : 512 * M ^ 4 ≤ T := by
    have h1 := hpow 4 100 (by norm_num)
    have h2 : 0 < M ^ 4 := by positivity
    rw [hT]; nlinarith
  -- a short translation which nearly cancels at the scale `T`
  obtain ⟨v, hv, hcv⟩ := cost_attained r ν T hT0.le
  rw [hcv] at hcost
  have hsq0 : 0 ≤ T ^ 2 / r := by positivity
  have hdist0 : 0 ≤ T * distZ (proj ν (toC v)) := mul_nonneg hT0.le (distZ_nonneg _)
  have hv1 : 1 ≤ zdNorm v := one_le_zdNorm v hv
  have hv2 : zdNorm v ≤ 2 * M := by linarith
  have hdist : distZ (proj ν (toC v)) ≤ 2 * M / T := by
    rw [le_div_iff₀ hT0]; linarith
  obtain ⟨k, hk⟩ := distZ_attained (proj ν (toC v))
  rw [hk] at hdist
  have hvn : ‖toC v‖ = zdNorm v := norm_toC v
  have hv0 : toC v ≠ 0 := by
    rw [← norm_pos_iff, hvn]; linarith
  have hcv0 : conj (toC v) ≠ 0 := by simpa using hv0
  -- the trace-one symmetric matrix with `H₀ v = k`
  set u : Z2 := fun i => 2 * k i - v i with hu
  have huc : toC u = 2 * toC k - toC v := by
    apply Complex.ext <;> simp [toC, hu]
  set β : ℂ := toC u / conj (toC v) with hβ
  have hβv : β * conj (toC v) = toC u := by rw [hβ]; field_simp
  have hβν : ‖β - ν ^ 2‖ ≤ 4 * M / T := by
    have h1 : β - ν ^ 2 = 2 * (toC k - proj ν (toC v)) / conj (toC v) := by
      rw [eq_div_iff hcv0, proj_eq ν hν, sub_mul, hβv, huc]; ring
    rw [h1, norm_div, norm_mul, Complex.norm_conj, hvn, norm_sub_rev, Complex.norm_ofNat,
      div_le_iff₀ (by linarith)]
    calc 2 * ‖proj ν (toC v) - toC k‖ ≤ 2 * (2 * M / T) := by linarith
      _ = 4 * M / T * 1 := by ring
      _ ≤ 4 * M / T * zdNorm v := by
          exact mul_le_mul_of_nonneg_left hv1 (by positivity)
  -- integrality: `β` is on the unit circle
  set N : ℤ := v 0 ^ 2 + v 1 ^ 2 with hNd
  set U : ℤ := u 0 ^ 2 + u 1 ^ 2 with hUd
  have hNr : (N : ℝ) = zdNorm v ^ 2 := by rw [zdNorm_sq, hNd]; push_cast; ring
  have hUN : U = N := by
    rw [hUd, hNd]
    exact sq_add_sq_eq_of_close hν hM hT0 hTbig hv2 hβv hβν
  have hN0 : 0 < N := by
    have : (0 : ℝ) < N := by rw [hNr]; positivity
    exact_mod_cast this
  -- the primitive vector `(a, b)` with `β = w² / |w|²`
  obtain ⟨a, b, hab, hre, him⟩ := exists_primitive_sqrt (u 0 * v 0 - u 1 * v 1) (u 0 * v 1 + u 1 * v 0) N hN0
    (by
      have h1 : (u 0 * v 0 - u 1 * v 1) ^ 2 + (u 0 * v 1 + u 1 * v 0) ^ 2 = U * N := by rw [hUd, hNd]; ring
      rw [h1, hUN, sq])
  set P : ℤ := a ^ 2 + b ^ 2 with hPd
  set w : ℂ := toC ![a, b] with hw
  set p : ℝ := zdNorm ![a, b] with hp
  have hwn : ‖w‖ = p := norm_toC _
  have hPr : (P : ℝ) = p ^ 2 := by
    rw [hp, zdNorm_sq, hPd]; push_cast; simp
  have hp0 : (![a, b] : Z2) ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa using congrFun h 0
    have hb : b = 0 := by simpa using congrFun h 1
    rw [ha, hb] at hab
    exact not_isCoprime_zero_zero hab
  have hp1 : 1 ≤ p := one_le_zdNorm _ hp0
  have hP0 : (0 : ℝ) < P := by rw [hPr]; positivity
  have hPc : (P : ℂ) ≠ 0 := by
    have : (P : ℝ) ≠ 0 := hP0.ne'
    exact_mod_cast this
  have hww : w * conj w = (P : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hwn, ← hPr]; norm_cast
  have hβP : β * (P : ℂ) = w ^ 2 := by
    have h1 : (N : ℂ) * w ^ 2 = toC u * toC v * (P : ℂ) := by
      have hre' := congrArg (fun z : ℤ => (z : ℝ)) hre
      have him' := congrArg (fun z : ℤ => (z : ℝ)) him
      push_cast at hre' him'
      apply Complex.ext
      · simp [sq, toC, hw, Complex.mul_re, Complex.mul_im]
        linear_combination hre'
      · simp [sq, toC, hw, Complex.mul_re, Complex.mul_im]
        linear_combination him'
    have h2 : toC v * conj (toC v) = (N : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hvn, ← hNr]; norm_cast
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
    apply mul_left_cancel₀ hNc
    rw [h1, ← h2]
    linear_combination (toC v * (P : ℂ)) * hβv
  have hm : ∀ z : Z2, (2 : ℂ) * ((a * z 0 + b * z 1 : ℤ) : ℂ) = conj w * toC z + w * conj (toC z) := by
    intro z
    apply Complex.ext
    · simp [toC, hw, Complex.mul_re]; ring
    · simp [toC, hw, Complex.mul_im]; ring
  -- `H₀ z = (w · z) w / |w|²`
  have hH : ∀ z : Z2, (toC z + β * conj (toC z)) / 2 = ((a * z 0 + b * z 1 : ℤ) : ℂ) * w / (P : ℂ) := by
    intro z
    rw [div_eq_div_iff two_ne_zero hPc]
    linear_combination (conj (toC z)) * hβP + (toC z) * (-1) * hww - w * hm z
  -- the length of `(a, b)` is at most that of `v`
  have hdvd : P ∣ a * v 0 + b * v 1 := by
    set m : ℤ := a * v 0 + b * v 1 with hmd
    have hc : (P : ℂ) * toC k = (m : ℂ) * w := by
      have h1 := hH v
      rw [hβv, huc, div_eq_div_iff two_ne_zero hPc] at h1
      linear_combination (1 / 2 : ℂ) * h1
    have h0 : P * k 0 = m * a := by
      have h1 := congrArg Complex.re hc
      simp [toC, hw, Complex.mul_re] at h1
      exact_mod_cast h1
    have h1 : P * k 1 = m * b := by
      have h2 := congrArg Complex.im hc
      simp [toC, hw, Complex.mul_im] at h2
      exact_mod_cast h2
    obtain ⟨x, y, hxy⟩ := hab
    have h2 : m = P * (x * k 0 + y * k 1) := by
      linear_combination (-m) * hxy - x * h0 - y * h1
    rw [h2]; exact dvd_mul_right _ _
  have hpv : p ≤ zdNorm v := by
    have h1 : P ≤ N := by
      refine sq_le_of_dvd hab ?_ hdvd
      by_contra hc
      push Not at hc
      apply hv
      funext i
      fin_cases i
      · exact hc.1
      · exact hc.2
    have h2 : p ^ 2 ≤ zdNorm v ^ 2 := by
      rw [← hPr, ← hNr]; exact_mod_cast h1
    exact (sq_le_sq₀ (by linarith) (by linarith)).1 h2
  have hp2 : p ≤ 2 * M := hpv.trans hv2
  -- the tangent
  set e : ℂ := w / (p : ℂ) with he
  have hpc : (p : ℂ) ≠ 0 := by
    have : p ≠ 0 := by linarith
    exact_mod_cast this
  have hen : ‖e‖ = 1 := by
    rw [he, norm_div, hwn, Complex.norm_real, Real.norm_of_nonneg (by linarith), div_self (by linarith)]
  have he2 : e ^ 2 = β := by
    have h1 : ((p : ℂ)) ^ 2 = (P : ℂ) := by
      have h2 := congrArg (fun t : ℝ => (t : ℂ)) hPr
      push_cast at h2
      exact h2.symm
    rw [he, div_pow, h1, ← hβP, mul_div_cancel_right₀ _ hPc]
  obtain ⟨s, hs, hse⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ‖ν - s * e‖ ≤ 4 * M / T :=
    exists_sign_norm_sub_le hen (by rw [he2]; exact hβν)
  set τ : Z2 := ![-(s * b), s * a] with hτ
  have hτc : toC τ = Complex.I * s * w := by
    apply Complex.ext <;> simp [toC, hτ, hw, Complex.mul_re, Complex.mul_im]
  have hsn : ‖(s : ℂ)‖ = 1 := by rcases hs with h | h <;> simp [h]
  have hτn : ‖toC τ‖ = p := by
    rw [hτc, norm_mul, norm_mul, Complex.norm_I, hsn, hwn, one_mul, one_mul]
  have hτz : zdNorm τ = p := by rw [← norm_toC, hτn]
  have hτ0 : τ ≠ 0 := by
    intro h
    have : zdNorm τ = 0 := by rw [h]; simp [zdNorm]
    linarith
  have hτH : (toC τ + β * conj (toC τ)) / 2 = 0 := by
    have h1 : a * τ 0 + b * τ 1 = 0 := by simp [hτ]; ring
    rw [hH τ, h1]; simp
  -- the lower bound for the length
  have hpM : M / 2 ≤ p := by
    rw [← hτz]; exact half_le_zdNorm_of_tangent hS hT hlo hr0 hT2 hT0 hτ0 hτH hβν
  refine ⟨τ, ?_, by rw [hτz]; exact hpM, by rw [hτz]; exact hp2, ?_, ?_⟩
  · refine Int.isCoprime_iff_gcd_eq_one.1 ?_
    have h0 : τ 0 = -(s * b) := rfl
    have h1 : τ 1 = s * a := rfl
    rw [h0, h1]
    rcases hs with rfl | rfl
    · simpa using hab.symm.neg_left
    · simpa using hab.symm.neg_right
  · have h1 : normal τ + ν = ν - s * e := by
      unfold normal
      rw [hτn, hτc, he]
      linear_combination ((s : ℂ) * w / (p : ℂ)) * Complex.I_mul_I
    rw [h1]
    exact hse
  -- the gain at the lower scales, for nearby normals
  intro ν' hν' hνν' h hh1 hh2
  exact half_le_gain_of_primitive hD hM hr0 hr hT hT0 hTbig hν hβν hab hp hp1 hp2 hpM hH hν' hνν' hh1 hh2

end AlignedRotor
