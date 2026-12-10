import LaplacianGrowth.Potential.ExercisesPlanarHalfplaneAsymp
import LaplacianGrowth.Potential.ExercisesPlanarRiemann
import Mathlib.Analysis.Complex.Norm
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The half-plane exit kernel (`x.harmonic.halfplane`, part (d))

The solution of `x.harmonic.halfplane`, part (d) (book pin `65beea4`, `chapter-solutions.tex` lines 2423-2441), with
`w_n = (u_n, v_n) = (k_n/n, m_n/n)`:

1. the probability of landing in `[t₁, t₂]` is the sum over the lattice points `t = j/n ∈ [t₁, t₂]` of
   `P_{w_n}{X_τ = (t, 0)}` (`exitInterval_eq_sum`; FILL: additivity over the finitely many landing points);
2. by translation invariance and part (c), uniformly for these `t`,
   `P_{w_n}{X_τ = (t, 0)} = v_n/(π n ((t - u_n)² + v_n²)) + O(n^{-2})` (`hitProb_poisson`);
3. summing gives a Riemann sum converging to `(1/π) ∫_{t₁}^{t₂} Im w/((t - Re w)² + (Im w)²) dt`, the integral of the
   kernel `P_w` of the limit point `w` (FILL: the Riemann sum of `P_{w_n}` is within `O(1/n)` of `∫ P_{w_n}`,
   `ExercisesPlanarRiemann.riemann_sum_bound`, and `∫ P_{w_n} → ∫ P_w` because `P_{w_n} → P_w` uniformly on
   `[t₁, t₂]`, `tendsto_integral_poissonKernel`);
4. the integral `∫_{t₁}^{t₂} P_w` is `∠ t₁ w t₂ / π`, by the derivative of arctan, at `w` only
   (`ExercisesPlanarRiemann.integral_poissonKernel`, `angle_eq_arctan_sub`; FILL: the angle at `w` between the directions
   to `t₁` and `t₂` is the difference of the two arctangents).
-/

open MeasureTheory Filter Topology

namespace LaplacianGrowth.ExercisesPlanarHalfplane

open ExercisesPlanarRiemann

local notation "pk" => potentialKernel 2

/-- Step 1 (FILL): the probability of `{τ < ∞, t₁ ≤ (X_τ)₀/n ≤ t₂}` is the sum over the lattice points `j/n ∈ [t₁, t₂]`
of `P{X_τ = (j, 0)}`. -/
theorem exitInterval_eq_sum (s : Fin 2 → ℤ) (t₁ t₂ : ℝ) (n : ℕ) (hn : 0 < n) :
    (driverLaw {ω | Digraph.hitTime axis ((zd 2).walkPath s ω) ≠ ⊤ ∧
        t₁ ≤ ((zd 2).walkPath s ω (Digraph.hitTime axis ((zd 2).walkPath s ω)).toNat 0 : ℝ) / n ∧
        ((zd 2).walkPath s ω (Digraph.hitTime axis ((zd 2).walkPath s ω)).toNat 0 : ℝ) / n ≤ t₂}).toReal =
      ∑ j ∈ latticePts t₁ t₂ n, zdHitProb 2 axis s ![j, 0] := by
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  have hset : {ω | Digraph.hitTime axis ((zd 2).walkPath s ω) ≠ ⊤ ∧
        t₁ ≤ ((zd 2).walkPath s ω (Digraph.hitTime axis ((zd 2).walkPath s ω)).toNat 0 : ℝ) / n ∧
        ((zd 2).walkPath s ω (Digraph.hitTime axis ((zd 2).walkPath s ω)).toNat 0 : ℝ) / n ≤ t₂} =
      ⋃ j ∈ latticePts t₁ t₂ n, ExternalHarmonicMeasure.hitEvent axis s ![j, 0] := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, ExternalHarmonicMeasure.hitEvent, exists_prop, mem_latticePts hn]
    constructor
    · rintro ⟨h, h1, h2⟩
      refine ⟨_, ⟨h1, h2⟩, h, ?_⟩
      have hmem := ExternalHarmonicMeasure.walk_hit_mem (K := axis) s ω h
      simp only [axis, Set.mem_setOf_eq] at hmem
      ext l
      fin_cases l
      · rfl
      · exact hmem
    · rintro ⟨j, ⟨h1, h2⟩, h, hX⟩
      rw [hX]
      exact ⟨h, by simpa using h1, by simpa using h2⟩
  rw [hset, measure_biUnion_finset, ENNReal.toReal_sum]
  · rfl
  · intro j _
    exact measure_ne_top _ _
  · intro j _ j' _ hjj'
    refine Set.disjoint_left.2 fun ω h h' => hjj' ?_
    have := congrFun (h.2.symm.trans h'.2) 0
    simpa using this
  · intro j _
    exact ExternalHarmonicMeasure.measurableSet_hitEvent _ _ _

/-- Step 2 (solution lines 2425-2430): by translation invariance and part (c), uniformly for `t = j/n ∈ [t₁, t₂]`,
`P_{w_n}{X_τ = (t, 0)} = v_n/(π n ((t - u_n)² + v_n²)) + O(n^{-2})`, for `w_n = (k_n, m_n)/n` in a compact subset `K` of the
upper half-plane (here: `(t - u_n, v_n) ∈ K`). -/
theorem hitProb_poisson {K : Set (ℝ × ℝ)} {C N : ℝ} (hc : ∀ n : ℕ, N ≤ n → ∀ k m : ℤ, ((k : ℝ) / n, (m : ℝ) / n) ∈ K →
      |zdHitProb 2 axis ![0, m] ![k, 0] - ((m : ℝ) / n) / (Real.pi * n * (((k : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2))| ≤
        C * (n : ℝ) ^ (-(2 : ℝ)))
    (n : ℕ) (hn : N ≤ n) (hn0 : 0 < n) (a m j : ℤ) (hm : 0 < m)
    (hK : (((j - a : ℤ) : ℝ) / n, (m : ℝ) / n) ∈ K) :
    |zdHitProb 2 axis ![a, m] ![j, 0] - ExercisesPlanarRiemann.poissonKernel ((a : ℝ) / n) ((m : ℝ) / n) ((j : ℝ) / n) / n| ≤
      C * (n : ℝ) ^ (-(2 : ℝ)) := by
  have htr : zdHitProb 2 axis ![a, m] ![j, 0] = zdHitProb 2 axis ![0, m] ![j - a, 0] := by
    rw [hitProb_eq_gen a j m hm, hitProb_eq_gen 0 (j - a) m hm]
    congr 3 <;> ring
  have hpk : ExercisesPlanarRiemann.poissonKernel ((a : ℝ) / n) ((m : ℝ) / n) ((j : ℝ) / n) / n =
      ((m : ℝ) / n) / (Real.pi * n * ((((j - a : ℤ) : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2)) := by
    unfold ExercisesPlanarRiemann.poissonKernel
    push_cast
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [sub_div]
    field_simp
  rw [htr, hpk]
  exact hc n hn (j - a) m hK

/-- Step 4 (FILL, solution line 2440): for `w = a + ib` with `b > 0` and `t₁ ≤ t₂`, the angle `∠ t₁ w t₂` is
`arctan((t₂ - a)/b) - arctan((t₁ - a)/b)`: its cosine is `(X₁X₂ + b²)/(|t₁ - w| |t₂ - w|)`, `X_i = t_i - a`. -/
theorem angle_eq_arctan_sub (w : ℂ) (hw : 0 < w.im) (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) :
    EuclideanGeometry.angle (t₁ : ℂ) w (t₂ : ℂ) =
      Real.arctan ((t₂ - w.re) / w.im) - Real.arctan ((t₁ - w.re) / w.im) := by
  set b := w.im with hb
  set X₁ := t₁ - w.re with hX₁
  set X₂ := t₂ - w.re with hX₂
  set s₁ := X₁ / b with hs₁
  set s₂ := X₂ / b with hs₂
  have hsq : ∀ X : ℝ, Real.sqrt (1 + (X / b) ^ 2) = Real.sqrt (X ^ 2 + b ^ 2) / b := by
    intro X
    rw [show 1 + (X / b) ^ 2 = (X ^ 2 + b ^ 2) / b ^ 2 by field_simp; ring, Real.sqrt_div' _ (sq_nonneg b),
      Real.sqrt_sq hw.le]
  have hθ0 : 0 ≤ Real.arctan s₂ - Real.arctan s₁ := by
    have : s₁ ≤ s₂ := by rw [hs₁, hs₂]; exact div_le_div_of_nonneg_right (by linarith) hw.le
    linarith [Real.arctan_strictMono.monotone this]
  have hθπ : Real.arctan s₂ - Real.arctan s₁ ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two s₂, Real.neg_pi_div_two_lt_arctan s₁]
  have hcos : Real.cos (Real.arctan s₂ - Real.arctan s₁) =
      (X₁ * X₂ + b ^ 2) / (Real.sqrt (X₁ ^ 2 + b ^ 2) * Real.sqrt (X₂ ^ 2 + b ^ 2)) := by
    rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan, hs₁, hs₂, hsq, hsq]
    have h1 : 0 < Real.sqrt (X₁ ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
    have h2 : 0 < Real.sqrt (X₂ ^ 2 + b ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
    ring
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  rw [← Real.arccos_cos hθ0 hθπ, hcos]
  congr 1
  rw [vsub_eq_sub, vsub_eq_sub, Complex.inner, Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq]
  simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  rw [← hb, ← hX₁, ← hX₂]
  congr 1
  · ring
  · congr 2 <;> ring

/-- Step 3, the limit of the Riemann sums (solution lines 2432-2436), FILL: for `u_n → a` and `v_n → b > 0` the kernels
`P_{w_n}` converge to `P_w` uniformly on `[t₁, t₂]` (the kernel is continuous on `{v > 0} × [t₁, t₂]`, and
`ContinuousOn.tendstoUniformly` applies on the compact interval), so `∫_{t₁}^{t₂} P_{w_n} → ∫_{t₁}^{t₂} P_w`. -/
theorem tendsto_integral_poissonKernel {u v : ℕ → ℝ} {a b : ℝ} (hb : 0 < b) (hu : Tendsto u atTop (𝓝 a))
    (hv : Tendsto v atTop (𝓝 b)) (t₁ t₂ : ℝ) :
    Tendsto (fun n => ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel (u n) (v n) t) atTop
      (𝓝 (∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel a b t)) := by
  have hπ := Real.pi_pos
  haveI : CompactSpace (Set.uIcc t₁ t₂) := isCompact_iff_compactSpace.1 isCompact_uIcc
  let F : ℝ × ℝ → Set.uIcc t₁ t₂ → ℝ := fun p t => ExercisesPlanarRiemann.poissonKernel p.1 p.2 t
  have hcont : ContinuousOn ↿F ({p : ℝ × ℝ | 0 < p.2} ×ˢ Set.univ) := by
    rintro ⟨p, t⟩ ⟨hp, -⟩
    simp only [Set.mem_setOf_eq] at hp
    have h1 : Continuous fun q : (ℝ × ℝ) × Set.uIcc t₁ t₂ => q.1.2 := continuous_snd.comp continuous_fst
    have h2 : Continuous fun q : (ℝ × ℝ) × Set.uIcc t₁ t₂ =>
        Real.pi * (((q.2 : ℝ) - q.1.1) ^ 2 + q.1.2 ^ 2) :=
      continuous_const.mul ((((continuous_subtype_val.comp continuous_snd).sub
        (continuous_fst.comp continuous_fst)).pow 2).add ((continuous_snd.comp continuous_fst).pow 2))
    have hne : Real.pi * (((t : ℝ) - p.1) ^ 2 + p.2 ^ 2) ≠ 0 := by
      have : 0 < ((t : ℝ) - p.1) ^ 2 + p.2 ^ 2 := by positivity
      positivity
    exact (h1.continuousAt.div h2.continuousAt hne).continuousWithinAt
  have hU : {p : ℝ × ℝ | 0 < p.2} ∈ 𝓝 (a, b) := (isOpen_lt continuous_const continuous_snd).mem_nhds hb
  have hunif := ContinuousOn.tendstoUniformly (f := F) hU hcont
  have huv : Tendsto (fun n => (u n, v n)) atTop (𝓝 (a, b)) := hu.prodMk_nhds hv
  have hci : ∀ p q : ℝ, 0 < q → IntervalIntegrable (ExercisesPlanarRiemann.poissonKernel p q) volume t₁ t₂ := by
    intro p q hq
    refine Continuous.intervalIntegrable ?_ _ _
    unfold ExercisesPlanarRiemann.poissonKernel
    refine continuous_const.div (by fun_prop) fun t => ?_
    have : 0 < (t - p) ^ 2 + q ^ 2 := by positivity
    positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (|t₂ - t₁| + 1) := by positivity
  filter_upwards [huv.eventually (Metric.tendstoUniformly_iff.1 hunif _ hε'), hv.eventually (lt_mem_nhds hb)]
    with n hn hvn
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hci _ _ hvn) (hci _ _ hb)]
  have hle : ‖∫ t in t₁..t₂, (ExercisesPlanarRiemann.poissonKernel (u n) (v n) t -
      ExercisesPlanarRiemann.poissonKernel a b t)‖ ≤ ε / (|t₂ - t₁| + 1) * |t₂ - t₁| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have := hn ⟨t, Set.uIoc_subset_uIcc ht⟩
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact this.le
  rw [← Real.norm_eq_abs]
  refine hle.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [abs_nonneg (t₂ - t₁)]

/-- Step 2 (solution lines 2424-2431), summed over the landing points: if part (c) holds with the constant `C` on `K`
(`hitProb_poisson`) and `((j - a)/n, m/n) ∈ K` for every lattice point `j/n ∈ [t₁, t₂]`, then the probability sum
differs from the sum of `P_{w_n}(j/n)/n` by at most `|C| (t₂ - t₁ + 1)/n`, as there are at most `(t₂ - t₁) n + 1` such
points. -/
theorem abs_sum_hitProb_sub_le {K : Set (ℝ × ℝ)} {C N : ℝ} (hc : ∀ n : ℕ, N ≤ n → ∀ k m : ℤ,
      ((k : ℝ) / n, (m : ℝ) / n) ∈ K →
      |zdHitProb 2 axis ![0, m] ![k, 0] - ((m : ℝ) / n) / (Real.pi * n * (((k : ℝ) / n) ^ 2 + ((m : ℝ) / n) ^ 2))| ≤
        C * (n : ℝ) ^ (-(2 : ℝ)))
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (n : ℕ) (hnN : N ≤ n) (hn1 : 1 ≤ n) (a m : ℤ) (hm : 0 < m)
    (hK : ∀ j ∈ latticePts t₁ t₂ n, (((j - a : ℤ) : ℝ) / n, (m : ℝ) / n) ∈ K) :
    |∑ j ∈ latticePts t₁ t₂ n, zdHitProb 2 axis ![a, m] ![j, 0] -
        ∑ j ∈ latticePts t₁ t₂ n, ExercisesPlanarRiemann.poissonKernel ((a : ℝ) / n) ((m : ℝ) / n) ((j : ℝ) / n) / n| ≤
      |C| * (t₂ - t₁ + 1) / n := by
  have hn0 : 0 < n := hn1
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun j hj => (hitProb_poisson hc n hnN hn0 a m j hm (hK j hj)).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
  have hcard := card_latticePts_le ht n
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  calc ((latticePts t₁ t₂ n).card : ℝ) * (|C| * ((n : ℝ) ^ 2)⁻¹) ≤ ((t₂ - t₁) * n + 1) * (|C| * ((n : ℝ) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ ((t₂ - t₁ + 1) * n) * (|C| * ((n : ℝ) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith
    _ = |C| * (t₂ - t₁ + 1) / n := by field_simp

/-- Step 3 (solution lines 2431-2435), the Riemann sum (FILL: `riemann_sum_bound`): for `v ≥ b/2 > 0` the kernel
`P_{(u,v)}` is bounded by `M = 1/(π b/2)` and Lipschitz with constant `L = 1/(π (b/2)²)`, so its Riemann sum over the
lattice points of `[t₁, t₂]` is within `(L (t₂ - t₁ + 1) + 2M)/n` of its integral. -/
theorem abs_riemann_poissonKernel_le {u v b : ℝ} (hb : 0 < b) (hvb : b / 2 ≤ v) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) (n : ℕ)
    (hn1 : 1 ≤ n) :
    |∑ j ∈ latticePts t₁ t₂ n, ExercisesPlanarRiemann.poissonKernel u v ((j : ℝ) / n) / n -
        ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel u v t| ≤
      (1 / (Real.pi * (b / 2) ^ 2) * (t₂ - t₁ + 1) + 2 * (1 / (Real.pi * (b / 2)))) / n := by
  have hπ := Real.pi_pos
  have hvpos : 0 < v := lt_of_lt_of_le (by positivity) hvb
  exact riemann_sum_bound (g := ExercisesPlanarRiemann.poissonKernel u v) ht (by positivity) (by positivity)
    ((by unfold ExercisesPlanarRiemann.poissonKernel
         refine ContinuousOn.div continuousOn_const (by fun_prop) fun t _ => ?_
         have : 0 < (t - u) ^ 2 + v ^ 2 := by positivity
         positivity))
    (fun s _ t _ => abs_poissonKernel_sub_le (by positivity) hvb s t)
    (fun t _ => abs_poissonKernel_le (by positivity) hvb t) n hn1

/-- (d) (solution lines 2423-2441): for `w` in the upper half-plane, `w_n = (k_n + i m_n)/n → w` and `t₁ ≤ t₂`, the
probability that the walk from `(k_n, m_n)`, stopped on hitting the axis, lands at `X_τ` with `t₁ ≤ (X_τ)₀/n ≤ t₂` tends to
`∠ t₁ w t₂ / π`. -/
theorem exitInterval_tendsto (w : ℂ) (hw : 0 < w.im) (k m : ℕ → ℤ)
    (hkm : Tendsto (fun n : ℕ => (((k n : ℝ) / n : ℝ) : ℂ) + (((m n : ℝ) / n : ℝ) : ℂ) * Complex.I) atTop (𝓝 w))
    (t₁ t₂ : ℝ) (ht : t₁ ≤ t₂) :
    Tendsto (fun n : ℕ => (driverLaw {ω |
          Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω) ≠ ⊤ ∧
          t₁ ≤ ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ∧
          ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ≤ t₂}).toReal)
      atTop (𝓝 (EuclideanGeometry.angle (t₁ : ℂ) w (t₂ : ℂ) / Real.pi)) := by
  have hπ := Real.pi_pos
  set a := w.re with ha
  set b := w.im with hb
  set u : ℕ → ℝ := fun n => (k n : ℝ) / n with hu
  set v : ℕ → ℝ := fun n => (m n : ℝ) / n with hv
  have hut : Tendsto u atTop (𝓝 a) := by
    have := (Complex.continuous_re.tendsto w).comp hkm
    simpa [Function.comp_def] using this
  have hvt : Tendsto v atTop (𝓝 b) := by
    have := (Complex.continuous_im.tendsto w).comp hkm
    simpa [Function.comp_def] using this
  -- the compact set of part (c)
  set K : Set (ℝ × ℝ) := Set.Icc (t₁ - a - 1) (t₂ - a + 1) ×ˢ Set.Icc (b / 2) (2 * b) with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK0 : ∀ p ∈ K, 0 < p.2 := fun p hp => lt_of_lt_of_le (by positivity) hp.2.1
  obtain ⟨C, N, hc⟩ := hitProb_asymp K hKc hK0
  -- eventually: `n ≥ max N 1`, `|u_n - a| ≤ 1`, `|v_n - b| ≤ b/2`
  have hev : ∀ᶠ n : ℕ in atTop, N ≤ n ∧ 1 ≤ n ∧ |u n - a| ≤ 1 ∧ |v n - b| ≤ b / 2 := by
    have h1 : ∀ᶠ n : ℕ in atTop, N ≤ (n : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop N
    have h2 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
    have h3 : ∀ᶠ n : ℕ in atTop, |u n - a| ≤ 1 := by
      have := (Metric.tendsto_nhds.1 hut) 1 one_pos
      exact this.mono fun n hn => (Real.dist_eq _ _ ▸ hn).le
    have h4 : ∀ᶠ n : ℕ in atTop, |v n - b| ≤ b / 2 := by
      have := (Metric.tendsto_nhds.1 hvt) (b / 2) (by positivity)
      exact this.mono fun n hn => (Real.dist_eq _ _ ▸ hn).le
    filter_upwards [h1, h2, h3, h4] with n h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  set L := 1 / (Real.pi * (b / 2) ^ 2) with hL
  set M := 1 / (Real.pi * (b / 2)) with hM
  set D := |C| * (t₂ - t₁ + 1) + (L * (t₂ - t₁ + 1) + 2 * M) with hD
  -- the integrals of the kernels of `w_n` converge to the integral of the kernel of `w` (step 3)
  set I : ℕ → ℝ := fun n => ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel (u n) (v n) t with hI
  have hIw : Tendsto I atTop (𝓝 (∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel a b t)) :=
    tendsto_integral_poissonKernel hw hut hvt t₁ t₂
  -- step 4, at `w` only: `∫_{t₁}^{t₂} P_w = ∠ t₁ w t₂ / π`
  have hval : ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel a b t =
      EuclideanGeometry.angle (t₁ : ℂ) w (t₂ : ℂ) / Real.pi := by
    rw [integral_poissonKernel a b t₁ t₂ hw, angle_eq_arctan_sub w hw t₁ t₂ ht]
  -- the error `P_n - I_n = O(1/n)`
  have hbound : ∀ᶠ n : ℕ in atTop, ‖(driverLaw {ω |
          Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω) ≠ ⊤ ∧
          t₁ ≤ ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ∧
          ((zd 2).walkPath ![k n, m n] ω
            (Digraph.hitTime axis ((zd 2).walkPath ![k n, m n] ω)).toNat 0 : ℝ) / n ≤ t₂}).toReal - I n‖ ≤
        D / n := by
    filter_upwards [hev] with n ⟨hnN, hn1, hun, hvn⟩
    have hn0 : 0 < n := hn1
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [abs_le] at hun hvn
    have hvb : b / 2 ≤ v n := by linarith
    have hvpos : 0 < v n := lt_of_lt_of_le (by positivity) hvb
    have hmpos : 0 < m n := by
      have : (0 : ℝ) < m n := by
        have := hvpos
        simp only [hv] at this
        exact (div_pos_iff_of_pos_right hnr).1 this
      exact_mod_cast this
    rw [exitInterval_eq_sum _ t₁ t₂ n hn0, Real.norm_eq_abs]
    -- step 2: part (c) at every lattice point, summed (`abs_sum_hitProb_sub_le`)
    have hsum := abs_sum_hitProb_sub_le hc ht n hnN hn1 (k n) (m n) hmpos fun j hj => by
      rw [mem_latticePts hn0] at hj
      refine ⟨⟨?_, ?_⟩, ⟨hvb, by simp only [hv] at hvn; linarith⟩⟩
      · push_cast
        rw [sub_div]
        simp only [hu] at hun
        linarith [hj.1]
      · push_cast
        rw [sub_div]
        simp only [hu] at hun
        linarith [hj.2]
    -- step 3: the Riemann sum of `P_{w_n}` (`abs_riemann_poissonKernel_le`)
    have hriem := abs_riemann_poissonKernel_le (u := u n) hw hvb ht n hn1
    have hI' : I n = ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel (u n) (v n) t := rfl
    rw [hI']
    calc |∑ j ∈ latticePts t₁ t₂ n, zdHitProb 2 axis ![k n, m n] ![j, 0] - ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel (u n) (v n) t|
        ≤ |∑ j ∈ latticePts t₁ t₂ n, zdHitProb 2 axis ![k n, m n] ![j, 0] -
            ∑ j ∈ latticePts t₁ t₂ n, ExercisesPlanarRiemann.poissonKernel (u n) (v n) ((j : ℝ) / n) / n| +
          |∑ j ∈ latticePts t₁ t₂ n, ExercisesPlanarRiemann.poissonKernel (u n) (v n) ((j : ℝ) / n) / n -
            ∫ t in t₁..t₂, ExercisesPlanarRiemann.poissonKernel (u n) (v n) t| := abs_sub_le _ _ _
      _ ≤ |C| * (t₂ - t₁ + 1) / n + (L * (t₂ - t₁ + 1) + 2 * M) / n := add_le_add hsum hriem
      _ = D / n := by rw [hD]; ring
  have hdiff := squeeze_zero_norm' hbound (tendsto_const_div_atTop_nhds_zero_nat D)
  have := hdiff.add hIw
  rw [← hval]
  simpa using this

end LaplacianGrowth.ExercisesPlanarHalfplane
