import LaplacianGrowth.Growth.RotorAggregate.GreenGradBoundFlux

/-!
# The global gradient bound of the killed Green function: `l.greengradbound`

Book `chapter-rotor-router-single-source.tex` ("RR", pin `65beea4`): the lemma `l.greengradbound` (label line 292,
statement lines 293-301) and its proof (lines 317-360), on `ℤ^d = Fin d → ℤ` with the lattice digraph `zd d`. For
`R > 0`, `A ⊂ 𝔹^∙(0, R)`, `x ∈ A` and `s = 1 + R - |x|`,
`∑_{y ∈ A} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s (1 + log((R + 1)/s))`.

The direction `e ∈ {±𝐞_1, …, ±𝐞_d}` of RR 322 is `e = σ 𝐞_i` (`Pi.single i σ`) with `σ = ±1`, and the plane
`L = {v : e·(v - x) = m}` of RR 323 is `dirPlane x i σ m`. `𝒢_A` is `zdKilledGreen d A` (`eq:thegreenkernel`), and
`τ_{∂A}`, the first exit time from `A` of the walk started in `A`, is the hitting time `τ_{A^c}` of the complement of
`A`, the time in `eq:thegreenkernel`.

* RR 322-336, the flux through `L` is at most the probability that the walk from `x` reaches `L` before leaving `A`
  (`killedGreen_dirPlane_le_prob`). The coordinate `e·(X_j - x)` starts at `0` and changes by at most one at each step
  (`walk_coord_step`), so all visits to a site `w` with `e·(w - x) ≥ m` occur at or after `τ_L` (`hitTime_dirPlane_le`).
  The strong Markov property at `τ_L` (`Digraph.lintegral_strongMarkov`, in the `ℝ≥0∞` form) gives
  `𝒢_A(x, w) = E_x[𝒢_A(X_{τ_L}, w); τ_L < τ_{∂A}]` for `w ∈ {v, v + e}`, `v ∈ L` (`killedGreen_eq_setLIntegral`).
  On this event `X_{τ_L} ∈ A` (`walk_stop_mem`), and `eq:green-plane-flux` (`killedGreen_dirPlane_flux`, from the
  library `killedGreen_plane_flux` and `killedGreen_plane_flux_sub`) bounds the flux from `X_{τ_L}` by `1`.
* RR 338-345, for `m ≥ 1` this probability is at most `2ds/m` (`prob_dirPlane_before_exit_le`), by `l.slicedball`
  (library `PolynomialGrowth.slicedball`) for the walk translated to start at the origin.
* RR 347-360, the sum over the planes: every edge occurs in exactly one of the sums over `e` and `m ≥ 0`
  (`finsum_edges_eq_sum_dirPlane`), the terms with `m ≥ 2R` vanish, each edge occurs at most twice in the sum of
  the lemma (`finsum_mem_sum_zdNbrs_le`), the terms with `m ≤ ⌈s⌉` are bounded by `1` and the others by
  `2ds ∫_{m-1}^m dt/t` (`sum_range_le_log`, `one_div_le_integral_inv`), giving the bound
  `4d(1 + ⌈s⌉ + 2ds log(2(R + 1)/s))` (`killedGreen_gradient_le_four_mul`). The final inequality with
  `C = 4d(2d + 3)` is `killedGreen_gradient_le` (FILL: the book does not name the constant), and the book form
  (`∃ C` after `d ≥ 2`) is `greengradbound`.
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.RotorAggregate
variable {d : ℕ}

/-! ### Summing over the planes (RR 347-360) -/

/-- The terms `|f(y) - f(y - 𝐞_i)|` are the terms `|f(u) - f(u + 𝐞_i)|`, `u = y - 𝐞_i`. -/
theorem finsum_abs_sub_single_eq (f : (Fin d → ℤ) → ℝ) (i : Fin d) :
    ∑ᶠ y, |f y - f (y - Pi.single i 1)| = ∑ᶠ y, |f y - f (y + Pi.single i 1)| := by
  rw [← finsum_comp_equiv (Equiv.addRight (Pi.single i 1 : Fin d → ℤ))]
  refine finsum_congr fun u => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  exact abs_sub_comm _ _

/-- A sum over a set of a nonnegative finitely supported function is at most its sum over all sites. -/
theorem finsum_mem_le_finsum {α : Type*} (h : α → ℝ) (hnn : ∀ y, 0 ≤ h y) (hfin : (Function.support h).Finite)
    (A : Set α) : ∑ᶠ y ∈ A, h y ≤ ∑ᶠ y, h y := by
  classical
  have h1 : Function.support (A.indicator h) ⊆ ↑hfin.toFinset := fun y hy => by
    rw [Set.Finite.coe_toFinset, Function.mem_support]
    intro h0
    exact hy (by simp [Set.indicator_apply, h0])
  have h2 : Function.support h ⊆ ↑hfin.toFinset := by rw [Set.Finite.coe_toFinset]
  rw [finsum_mem_def, finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  exact Finset.sum_le_sum fun y _ => Set.indicator_le_self' (fun _ _ => hnn _) y

/-- The differences across the edges `{v, v + e}` of a finitely supported `f` have finite support. -/
theorem support_abs_sub_add_finite (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (e : Fin d → ℤ) :
    (Function.support fun v => |f v - f (v + e)|).Finite := by
  refine (hf.union (hf.image fun v => v - e)).subset fun v hv => ?_
  by_cases h0 : f v = 0
  · refine Or.inr ⟨v + e, fun h1 => hv ?_, add_sub_cancel_right v e⟩
    simp [h0, h1]
  · exact Or.inl h0

/-- Each edge occurs at most twice in the sum of the lemma (RR 350): for `f` finitely supported and `A` finite,
`∑_{y ∈ A} ∑_{z∼y} |f(y) - f(z)| ≤ ∑_i 2 ∑_y |f(y) - f(y + 𝐞_i)|`, where the right side counts each edge
`{y, y + 𝐞_i}` twice. -/
theorem finsum_mem_sum_zdNbrs_le (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (A : Set (Fin d → ℤ))
    (hA : A.Finite) :
    ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |f y - f z| ≤ ∑ i : Fin d, 2 * ∑ᶠ y, |f y - f (y + Pi.single i 1)| := by
  have hsuppP : ∀ i : Fin d, (Function.support fun y => |f y - f (y + Pi.single i 1)|).Finite := fun i =>
    support_abs_sub_add_finite f hf _
  have hsuppM : ∀ i : Fin d, (Function.support fun y => |f y - f (y - Pi.single i 1)|).Finite := fun i => by
    simpa only [sub_eq_add_neg] using support_abs_sub_add_finite f hf (-Pi.single i 1)
  have e1 : ∀ y, ∑ z ∈ zdNbrs d y, |f y - f z| =
      ∑ i : Fin d, (|f y - f (y + Pi.single i 1)| + |f y - f (y - Pi.single i 1)|) := fun y =>
    (zd_sum_head_nbrs (fun z => |f y - f z|) y).symm.trans (zd_sum_head (fun z => |f y - f z|) y)
  calc ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |f y - f z|
      = ∑ i : Fin d, ((∑ᶠ y ∈ A, |f y - f (y + Pi.single i 1)|) +
          ∑ᶠ y ∈ A, |f y - f (y - Pi.single i 1)|) := by
        rw [finsum_mem_eq_finite_toFinset_sum _ hA, Finset.sum_congr rfl fun y _ => e1 y, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_add_distrib, finsum_mem_eq_finite_toFinset_sum _ hA,
          finsum_mem_eq_finite_toFinset_sum _ hA]
    _ ≤ ∑ i : Fin d, ((∑ᶠ y, |f y - f (y + Pi.single i 1)|) + ∑ᶠ y, |f y - f (y - Pi.single i 1)|) :=
        Finset.sum_le_sum fun i _ =>
          add_le_add (finsum_mem_le_finsum _ (fun _ => abs_nonneg _) (hsuppP i) A)
            (finsum_mem_le_finsum _ (fun _ => abs_nonneg _) (hsuppM i) A)
    _ = ∑ i : Fin d, 2 * ∑ᶠ y, |f y - f (y + Pi.single i 1)| := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [finsum_abs_sub_single_eq f i]
        ring

/-- Summing over the planes `{y_i = k}`: if `h` is finitely supported and `h(y) ≠ 0` implies `y_i ∈ K`, then
`∑_y h(y) = ∑_{k ∈ K} ∑_{y_i = k} h(y)`. -/
theorem finsum_eq_sum_planes (h : (Fin d → ℤ) → ℝ) (hfin : (Function.support h).Finite) (i : Fin d)
    (K : Finset ℤ) (hK : ∀ y, h y ≠ 0 → y i ∈ K) :
    ∑ᶠ y, h y = ∑ k ∈ K, ∑ᶠ y ∈ {y : Fin d → ℤ | y i = k}, h y := by
  classical
  have h2 : Function.support h ⊆ ↑hfin.toFinset := by rw [Set.Finite.coe_toFinset]
  rw [finsum_eq_sum_of_support_subset _ h2,
    ← Finset.sum_fiberwise_of_maps_to (g := fun y : Fin d → ℤ => y i) (t := K)
      fun y hy => hK y (by simpa using hy)]
  refine Finset.sum_congr rfl fun k _ => (finsum_mem_eq_sum_of_inter_support_eq _ ?_).symm
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Function.mem_support, Finset.coe_filter,
    Set.Finite.mem_toFinset]
  tauto

/-- Every edge occurs in exactly one of the sums over `e` and `m ≥ 0` (RR 347-350): the two orientations `(v, v + e)`
of an edge `{y, y + 𝐞_i}` have values `y_i - x_i` (for `e = 𝐞_i`, `v = y`) and `x_i - y_i - 1` (for `e = -𝐞_i`,
`v = y + 𝐞_i`) of `e·(v - x)`, with sum `-1`, so exactly one is nonnegative. Hence `∑_y |f(y) - f(y + 𝐞_i)|` is
`∑_{0 ≤ m < N} ∑_{v ∈ L(𝐞_i, m)} |f(v) - f(v + 𝐞_i)| + ∑_{0 ≤ m < N} ∑_{v ∈ L(-𝐞_i, m)} |f(v) - f(v - 𝐞_i)|`,
the terms with `m ≥ N` vanishing when `f` vanishes off `{y : |y_i - x_i| < N}`. -/
theorem finsum_edges_eq_sum_dirPlane (f : (Fin d → ℤ) → ℝ) (hf : (Function.support f).Finite) (x : Fin d → ℤ)
    (i : Fin d) (N : ℕ) (hN : ∀ y, f y ≠ 0 → |y i - x i| < N) :
    ∑ᶠ y, |f y - f (y + Pi.single i 1)| =
      ∑ m ∈ Finset.range N, ∑ᶠ v ∈ dirPlane x i 1 m, |f v - f (v + Pi.single i 1)| +
        ∑ m ∈ Finset.range N, ∑ᶠ v ∈ dirPlane x i (-1) m, |f v - f (v + Pi.single i (-1))| := by
  classical
  set h := fun y => |f y - f (y + Pi.single i 1)| with hh
  set K₁ := (Finset.range N).image (fun m : ℕ => x i + m) with hK₁
  set K₂ := (Finset.range N).image (fun m : ℕ => x i - 1 - m) with hK₂
  have hK : ∀ y, h y ≠ 0 → y i ∈ K₁ ∪ K₂ := by
    intro y hy
    have hy' : f y ≠ 0 ∨ f (y + Pi.single i 1) ≠ 0 := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      apply hy
      simp [hh, hc.1, hc.2]
    have hb : |y i - x i| < N ∨ |y i + 1 - x i| < N := by
      rcases hy' with h1 | h1
      · exact Or.inl (hN y h1)
      · right
        have h2 := hN _ h1
        simpa using h2
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    by_cases hxy : x i ≤ y i
    · left
      refine ⟨(y i - x i).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        rcases hb with hb | hb <;> rw [abs_lt] at hb <;> omega
      · omega
    · right
      refine ⟨(x i - 1 - y i).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]
        rcases hb with hb | hb <;> rw [abs_lt] at hb <;> omega
      · omega
  have hdisj : Disjoint K₁ K₂ := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [hK₁, Finset.mem_image] at hk1
    rw [hK₂, Finset.mem_image] at hk2
    obtain ⟨a, -, rfl⟩ := hk1
    obtain ⟨b, -, hb⟩ := hk2
    omega
  rw [finsum_eq_sum_planes h (support_abs_sub_add_finite f hf _) i _ hK, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ hab => by omega),
    Finset.sum_image (fun a _ b _ hab => by omega)]
  congr 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hset : {y : Fin d → ℤ | y i = x i + (m : ℤ)} = dirPlane x i 1 m := by
      ext v
      simp only [dirPlane, Set.mem_setOf_eq]
      omega
    rw [hset]
  · refine Finset.sum_congr rfl fun m _ => ?_
    -- `v = y + 𝐞_i`: the edge `{y, y + 𝐞_i}` oriented from `y + 𝐞_i` in the direction `-𝐞_i`
    refine finsum_mem_eq_of_bijOn (fun y => y + Pi.single i 1) ⟨?_, ?_, ?_⟩ ?_
    · intro y hy
      have hy' : y i = x i - 1 - m := hy
      show -1 * ((y + Pi.single i 1 : Fin d → ℤ) i - x i) = m
      simp only [Pi.add_apply, Pi.single_eq_same, hy']
      ring
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro v hv
      have hv' : -1 * (v i - x i) = m := hv
      refine ⟨v - Pi.single i 1, ?_, sub_add_cancel v _⟩
      show (v - Pi.single i 1 : Fin d → ℤ) i = x i - 1 - m
      simp only [Pi.sub_apply, Pi.single_eq_same]
      omega
    · intro y _
      simp only [hh, Pi.single_neg, add_neg_cancel_right]
      exact abs_sub_comm _ _

/-- `1/t ≤ ∫_{t-1}^t du/u` for `t > 1` (the bound of RR 352). -/
theorem one_div_le_integral_inv {t : ℝ} (ht : 1 < t) : 1 / t ≤ ∫ u in (t - 1)..t, u⁻¹ := by
  have hpos : ∀ u ∈ Set.uIcc (t - 1) t, 0 < u := by
    intro u hu
    rw [Set.uIcc_of_le (by linarith)] at hu
    linarith [hu.1]
  have hint : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (t - 1) t :=
    intervalIntegral.intervalIntegrable_inv (f := fun u : ℝ => u) (fun u hu => (hpos u hu).ne')
      (continuousOn_id' _)
  calc 1 / t = ∫ _u in (t - 1)..t, (1 / t) := by simp
    _ ≤ ∫ u in (t - 1)..t, u⁻¹ :=
      intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint fun u hu => by
        rw [one_div]
        exact inv_anti₀ (by linarith [hu.1]) hu.2

/-- The sum over `m` in one direction (RR 351-355): if `a_m ≤ 1` for all `m` and `a_m ≤ D/m` for `m ≥ 1`, then bounding
the terms with `m ≤ c` by `1` and the others by `D ∫_{m-1}^m dt/t = D (log m - log(m - 1))` gives
`∑_{m < N} a_m ≤ c + 1 + D (log(N - 1) - log c)` for `1 ≤ c < N`. -/
theorem sum_range_le_log (a : ℕ → ℝ) (D : ℝ) (hD : 0 ≤ D) (h1 : ∀ m, a m ≤ 1) (h2 : ∀ m, 1 ≤ m → a m ≤ D / m)
    (c N : ℕ) (hc : 1 ≤ c) (hcN : c + 1 ≤ N) :
    ∑ m ∈ Finset.range N, a m ≤ (c + 1) + D * (Real.log (N - 1) - Real.log c) := by
  rw [← Finset.sum_range_add_sum_Ico a hcN]
  have hfirst : ∑ m ∈ Finset.range (c + 1), a m ≤ c + 1 := by
    calc _ ≤ ∑ _m ∈ Finset.range (c + 1), (1 : ℝ) := Finset.sum_le_sum fun m _ => h1 m
      _ = c + 1 := by simp
  have hterm : ∀ m ∈ Finset.Ico (c + 1) N, a m ≤ D * (Real.log m - Real.log (m - 1)) := by
    intro m hm
    have hm2 : 1 < m := by have := (Finset.mem_Ico.1 hm).1; omega
    have hm1 : (1 : ℝ) < m := by exact_mod_cast hm2
    have hint := one_div_le_integral_inv hm1
    rw [integral_inv_of_pos (by linarith) (by linarith), Real.log_div (by linarith) (by linarith)] at hint
    calc a m ≤ D / m := h2 m (by omega)
      _ = D * (1 / m) := by ring
      _ ≤ D * (Real.log m - Real.log (m - 1)) := mul_le_mul_of_nonneg_left hint hD
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (Real.log ((c : ℝ) + (k + 1)) - Real.log ((c : ℝ) + k)) =
      Real.log ((c : ℝ) + n) - Real.log c := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hsecond : ∑ m ∈ Finset.Ico (c + 1) N, a m ≤ D * (Real.log (N - 1) - Real.log c) := by
    calc _ ≤ ∑ m ∈ Finset.Ico (c + 1) N, D * (Real.log m - Real.log (m - 1)) := Finset.sum_le_sum hterm
      _ = D * (Real.log (N - 1) - Real.log c) := by
        rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        congr 1
        rw [show (N : ℝ) - 1 = (c : ℝ) + ((N - (c + 1) : ℕ) : ℝ) by rw [Nat.cast_sub hcN]; push_cast; ring,
          ← htel]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show ((c + 1 + k : ℕ) : ℝ) - 1 = (c : ℝ) + k by push_cast; ring,
          show ((c + 1 + k : ℕ) : ℝ) = (c : ℝ) + (k + 1) by push_cast; ring]
  linarith

/-- `l.greengradbound` up to the last inequality (RR 317-355): for `R > 0`, `A ⊂ 𝔹^∙(0, R)`, `x ∈ A` and
`s = 1 + R - |x|`, `∑_{y ∈ A} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ 4d(1 + ⌈s⌉ + 2ds log(2(R + 1)/s))`. Each edge occurs at
most twice in the sum (`finsum_mem_sum_zdNbrs_le`) and exactly once in the sums over the `2d` directions `e` and the
planes `m ≥ 0` (`finsum_edges_eq_sum_dirPlane`); the terms with `m ≥ 2R` vanish, since both endpoints of an edge in
the sum for `m` are at distance at least `m` from `x` and `|y - x| < 2R` for `y ∈ A`; since `1 < s ≤ R + 1`, the
terms with `m ≤ ⌈s⌉` are at most `1` (`killedGreen_dirPlane_le_prob`) and the others at most
`2ds/m ≤ 2ds ∫_{m-1}^m dt/t` (`prob_dirPlane_before_exit_le`, `sum_range_le_log`). -/
theorem killedGreen_gradient_le_four_mul (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (A : Set (Fin d → ℤ))
    (hAR : A ⊆ zdBall d R) (x : Fin d → ℤ) (hx : x ∈ A) :
    ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal| ≤
      4 * d * (1 + ⌈1 + R - zdNorm x⌉₊ +
        2 * d * (1 + R - zdNorm x) * Real.log (2 * (R + 1) / (1 + R - zdNorm x))) := by
  classical
  haveI : IsProbabilityMeasure driverLaw := by unfold driverLaw; infer_instance
  set s := 1 + R - zdNorm x with hs
  set f : (Fin d → ℤ) → ℝ := fun v => (zdKilledGreen d A x v).toReal with hf
  have hA : A.Finite := (PolynomialGrowth.finite_zdBall R).subset hAR
  have hfin : (Function.support f).Finite := killedGreen_support_finite A x hA
  have hxR : zdNorm x < R := hAR hx
  have hs1 : 1 < s := by linarith
  have hsR : s ≤ R + 1 := by linarith [BallExit.zdNorm_nonneg x]
  set c := ⌈s⌉₊ with hc
  set N := max ⌈2 * R⌉₊ (c + 1) with hN
  have hcs : s ≤ c := Nat.le_ceil s
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ c := by linarith
    exact_mod_cast this
  have hcN : c + 1 ≤ N := le_max_right _ _
  set B : ℝ := c + 1 + 2 * d * s * Real.log (2 * (R + 1) / s) with hB
  have hds : (0 : ℝ) ≤ 2 * d * s := mul_nonneg (by positivity) (by linarith)
  -- the terms with `m ≥ 2R` vanish: `f(y) ≠ 0` gives `y ∈ A`, so `|y_i - x_i| ≤ |y - x| < 2R`
  have hNsupp : ∀ i : Fin d, ∀ y, f y ≠ 0 → |y i - x i| < N := by
    intro i y hy
    have hyA : y ∈ A := by
      by_contra h
      exact hy (killedGreen_toReal_eq_zero_of_not_mem A x h)
    have hyR : zdNorm y < R := hAR hyA
    have h1 : |((y i - x i : ℤ) : ℝ)| ≤ zdNorm (y - x) := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (y - x) i
    have h2 := PolynomialGrowth.zdNorm_sub_le' y x
    have h3 : 2 * R ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
    have h4 : ((|y i - x i| : ℤ) : ℝ) < ((N : ℤ) : ℝ) := by
      rw [Int.cast_abs, Int.cast_natCast]
      linarith
    exact_mod_cast h4
  -- `log(N - 1) - log c ≤ log(2(R + 1)/s)`
  have hlog : Real.log (N - 1) - Real.log c ≤ Real.log (2 * (R + 1) / s) := by
    have hN1 : (c : ℝ) ≤ N - 1 := by
      have : ((c + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hcN
      push_cast at this
      linarith
    have hN2 : (N : ℝ) - 1 ≤ 2 * (R + 1) := by
      rw [hN, Nat.cast_max]
      have e1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * R by linarith)
      have e2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ s by linarith)
      have e3 : ((c + 1 : ℕ) : ℝ) = c + 1 := by push_cast; ring
      rw [e3]
      rcases le_total (⌈2 * R⌉₊ : ℝ) (c + 1) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    rw [Real.log_div (by positivity) (by positivity)]
    have l1 := Real.log_le_log (by linarith) hN2
    have l2 := Real.log_le_log (by linarith) hcs
    linarith
  -- the sum over `m` in each direction `e = σ 𝐞_i`
  have hdir : ∀ (i : Fin d) (σ : ℤ), (σ = 1 ∨ σ = -1) →
      ∑ m ∈ Finset.range N, ∑ᶠ v ∈ dirPlane x i σ m, |f v - f (v + Pi.single i σ)| ≤ B := by
    intro i σ hσ
    have hle1 : ∀ m : ℕ, ∑ᶠ v ∈ dirPlane x i σ m, |f v - f (v + Pi.single i σ)| ≤ 1 := fun m =>
      (killedGreen_dirPlane_le_prob hd A hA x i hσ m).trans (by
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one)
    have hle2 : ∀ m : ℕ, 1 ≤ m → ∑ᶠ v ∈ dirPlane x i σ m, |f v - f (v + Pi.single i σ)| ≤ 2 * d * s / m :=
      fun m hm => (killedGreen_dirPlane_le_prob hd A hA x i hσ m).trans
        (prob_dirPlane_before_exit_le hd A hAR x hx i hσ hm)
    have hsum : ∑ m ∈ Finset.range N, ∑ᶠ v ∈ dirPlane x i σ m, |f v - f (v + Pi.single i σ)| ≤
        (c + 1) + 2 * d * s * (Real.log (N - 1) - Real.log c) :=
      sum_range_le_log _ (2 * d * s) hds hle1 hle2 c N hc1 hcN
    have hmul := mul_le_mul_of_nonneg_left hlog hds
    rw [hB]
    linarith
  calc ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |f y - f z|
      ≤ ∑ i : Fin d, 2 * ∑ᶠ y, |f y - f (y + Pi.single i 1)| := finsum_mem_sum_zdNbrs_le f hfin A hA
    _ ≤ ∑ _i : Fin d, 2 * (B + B) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [finsum_edges_eq_sum_dirPlane f hfin x i N (hNsupp i)]
        have h1 := hdir i 1 (Or.inl rfl)
        have h2 := hdir i (-1) (Or.inr rfl)
        linarith
    _ = 4 * d * (1 + c + 2 * d * s * Real.log (2 * (R + 1) / s)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB]
        ring

/-- `l.greengradbound` with `C = 4d(2d + 3)` (RR 292-301, proof 317-360): for `R > 0`, `A ⊂ 𝔹^∙(0, R)`, `x ∈ A` and
`s = 1 + R - |x|`, `∑_{y ∈ A} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s (1 + log((R + 1)/s))`. The last inequality of
RR 355-357, `4d(1 + ⌈s⌉ + 2ds log(2(R + 1)/s)) ≤ C s (1 + log((R + 1)/s))`, is FILL (the book does not compute `C`):
`⌈s⌉ < s + 1 ≤ 2s`, `log 2 < 1` and `log((R + 1)/s) ≥ 0`. -/
theorem killedGreen_gradient_le (hd : 1 ≤ d) {R : ℝ} (hR : 0 < R) (A : Set (Fin d → ℤ)) (hAR : A ⊆ zdBall d R)
    (x : Fin d → ℤ) (hx : x ∈ A) (s : ℝ) (hs : s = 1 + R - zdNorm x) :
    ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal| ≤
      4 * d * (2 * d + 3) * s * (1 + Real.log ((R + 1) / s)) := by
  have h4 := killedGreen_gradient_le_four_mul hd hR A hAR x hx
  rw [← hs] at h4
  have hxR : zdNorm x < R := hAR hx
  have hs1 : 1 < s := by rw [hs]; linarith
  have hsR : s ≤ R + 1 := by rw [hs]; linarith [BallExit.zdNorm_nonneg x]
  set ℓ := Real.log ((R + 1) / s) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hceil : (⌈s⌉₊ : ℝ) < s + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlogeq : Real.log (2 * (R + 1) / s) = Real.log 2 + ℓ := by
    rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have key : 1 + (⌈s⌉₊ : ℝ) + 2 * d * s * Real.log (2 * (R + 1) / s) ≤ (2 * d + 3) * s * (1 + ℓ) := by
    rw [hlogeq]
    have hds : 0 ≤ 2 * d * s := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hds, mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * s) hℓ0]
  calc _ ≤ 4 * d * (1 + ⌈s⌉₊ + 2 * d * s * Real.log (2 * (R + 1) / s)) := h4
    _ ≤ 4 * d * ((2 * d + 3) * s * (1 + ℓ)) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = 4 * d * (2 * d + 3) * s * (1 + ℓ) := by ring

/-- `l.greengradbound` (RR 292, statement 293-301) in the book's form: for each `d ≥ 2` there is a constant
`C = C(d)` (here `C = 4d(2d + 3)`) such that for every real `R > 0`, `A ⊂ 𝔹^∙(0, R)`, `x ∈ A` and `s = 1 + R - |x|`,
`∑_{y ∈ A} ∑_{z∼y} |𝒢_A(x, y) - 𝒢_A(x, z)| ≤ C s (1 + log((R + 1)/s))`. -/
theorem greengradbound (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ R : ℝ, 0 < R → ∀ A : Set (Fin d → ℤ), A ⊆ zdBall d R → ∀ x ∈ A,
      ∀ s : ℝ, s = 1 + R - zdNorm x →
        ∑ᶠ y ∈ A, ∑ z ∈ zdNbrs d y, |(zdKilledGreen d A x y).toReal - (zdKilledGreen d A x z).toReal|
          ≤ C * s * (1 + Real.log ((R + 1) / s)) :=
  ⟨4 * d * (2 * d + 3), fun _ hR A hAR x hx s hs => killedGreen_gradient_le (by omega) hR A hAR x hx s hs⟩

end LaplacianGrowth.RotorAggregate
