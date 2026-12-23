/-
Aligned rotor aggregation: the two initial estimates on an aggregate.

* `occupiedDensity_holds`: the occupied sites have positive density away from the source. This is the library's
  `RotorDensity.ms_rotor_density` with `s = ρ/2`; for `ρ < 2` the site itself is enough.
* `quadraticGrowth_holds`: `v/4` grows at most quadratically from a site that made no departure. At large distances:
  the harmonic extension in a disk (as in the library's proof of `ms_rotor_density`) and the discrete Harnack
  inequality. At bounded distances: `f(w) ≤ 4 f(z) + 4` for neighbours `w` of a site `z ≠ 0`, along a lattice path.
  No lower bound on `n` is needed, so `n₀ = 0`.

Both take `alignedStack_isRotorStack` as a hypothesis.
-/
import LaplacianGrowth.Rotor.Aligned.Statements
import LaplacianGrowth.MultipleSources.RotorDensity

namespace AlignedRotor

open LaplacianGrowth LaplacianGrowth.Stack
open LaplacianGrowth.MultipleSources

/-- The source configuration with `n` particles, as the integer cast of a natural-valued one. -/
theorem cast_single_source (n : ℕ) :
    (fun y : Fin 2 → ℤ => (((Pi.single 0 n : (Fin 2 → ℤ) → ℕ) y : ℕ) : ℤ)) = Pi.single 0 (n : ℤ) := by
  funext y
  by_cases hy : y = 0
  · subst hy; simp
  · simp [Pi.single_eq_of_ne hy]

/-- The occupied sites have positive density away from the source. -/
theorem occupiedDensity_holds (hstack : alignedStack_isRotorStack) : occupiedDensity := by
  obtain ⟨c, hc, h⟩ := RotorDensity.ms_rotor_density
  refine ⟨min (c / 4) (1 / 4), lt_min (by linarith) (by norm_num), ?_⟩
  intro n A v hagg x hx ρ hρ hρx
  have hfin : (A ∩ zdBallAt 2 x ρ).Finite := (PolynomialGrowth.finite_zdBallAt x ρ).inter_of_right A
  by_cases h2 : ρ < 2
  · have hxmem : x ∈ A ∩ zdBallAt 2 x ρ :=
      ⟨hx, GrowthLemma.mem_zdBallAt_self x (by linarith)⟩
    have h1 : (1 : ℝ) ≤ ((A ∩ zdBallAt 2 x ρ).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos hfin).2 ⟨x, hxmem⟩
    have h4 : ρ ^ 2 ≤ 4 := by nlinarith
    have hmin : min (c / 4) (1 / 4) * ρ ^ 2 ≤ 1 / 4 * 4 :=
      mul_le_mul (min_le_right _ _) h4 (sq_nonneg _) (by norm_num)
    linarith
  · rw [not_lt] at h2
    have hsupp : (Function.support (Pi.single 0 n : (Fin 2 → ℤ) → ℕ)).Finite :=
      (Set.finite_singleton 0).subset Pi.support_single_subset
    have hagg' : IsStackAggregate alignedStack
        (fun y => (((Pi.single 0 n : (Fin 2 → ℤ) → ℕ) y : ℕ) : ℤ)) A v := by
      rw [cast_single_source]; exact hagg
    have hzero : ∀ y ∈ zdBallAt 2 x (2 * (ρ / 2)), (Pi.single 0 n : (Fin 2 → ℤ) → ℕ) y = 0 := by
      intro y hy
      have hy' : zdNorm (y - x) < 2 * (ρ / 2) := hy
      refine Pi.single_eq_of_ne ?_ _
      rintro rfl
      rw [RotorDensity.zdNorm_sub_comm, sub_zero] at hy'
      linarith
    have hmain := (h _ hsupp alignedStack hstack).2 A v hagg' x hx (ρ / 2) (by linarith) hzero
    have hsub : A ∩ zdBallAt 2 x (ρ / 2) ⊆ A ∩ zdBallAt 2 x ρ := by
      refine Set.inter_subset_inter_right A fun y hy => ?_
      have hy' : zdNorm (y - x) < ρ / 2 := hy
      show zdNorm (y - x) < ρ
      linarith
    have hcard : ((A ∩ zdBallAt 2 x (ρ / 2)).ncard : ℝ) ≤ ((A ∩ zdBallAt 2 x ρ).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard hsub hfin
    have hmin : min (c / 4) (1 / 4) * ρ ^ 2 ≤ c / 4 * ρ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have heq : c * (ρ / 2) ^ 2 = c / 4 * ρ ^ 2 := by ring
    linarith

/-- Where no particle was placed, `v/4` at a neighbour is at most four times its value at the site, plus four. -/
theorem odometer_neighbor_le {n : ℕ} {A : Set (Fin 2 → ℤ)} {v : (Fin 2 → ℤ) → ℕ}
    (hstack : alignedStack_isRotorStack) (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v)
    {z w : Fin 2 → ℤ} (hz : z ≠ 0) (hzw : (zd 2).Adj z w) : (v w : ℝ) / 4 ≤ 4 * ((v z : ℝ) / 4) + 4 := by
  have h₀ : ∀ x : Fin 2 → ℤ, 0 ≤ (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) x := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [Pi.single_eq_of_ne hx]
  have hΔ := (abs_le.1 (RotorDensity.abs_laplacian_odometer_le hstack hagg h₀ (Pi.single_eq_of_ne hz _))).2
  set f : (Fin 2 → ℤ) → ℝ := fun y => (v y : ℝ) / 4 with hf
  have hsum : (zd 2).laplacian f z = (∑ i : Fin ((zd 2).deg z), f ((zd 2).head z i)) - 4 * f z := by
    unfold Digraph.laplacian
    have h4 : (((zd 2).deg z : ℕ) : ℝ) = 4 := by simp [zd_deg]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h4]
  obtain ⟨i, hi⟩ := hzw
  have hle : f ((zd 2).head z i) ≤ ∑ j : Fin ((zd 2).deg z), f ((zd 2).head z j) :=
    Finset.single_le_sum (f := fun j => f ((zd 2).head z j)) (fun j _ => by positivity) (Finset.mem_univ i)
  rw [hi] at hle
  change f w ≤ 4 * f z + 4
  linarith

/-- The Euclidean norm on `ℤ²` is at most the sum of the two absolute coordinates. -/
theorem zdNorm_le_natAbs (u : Fin 2 → ℤ) : zdNorm u ≤ ((u 0).natAbs : ℝ) + ((u 1).natAbs : ℝ) := by
  have h := PotentialKernel.zdNorm_sq u
  have h0 := PotentialKernel.zdNorm_nonneg' u
  have e : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := fun a => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e, e]
  have hsq : zdNorm u ^ 2 ≤ (|((u 0 : ℤ) : ℝ)| + |((u 1 : ℤ) : ℝ)|) ^ 2 := by
    rw [h, add_sq, sq_abs, sq_abs]
    have : 0 ≤ 2 * |((u 0 : ℤ) : ℝ)| * |((u 1 : ℤ) : ℝ)| := by positivity
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- One step of a lattice path from `y` to `u ≠ y`: a neighbour `z` of `u` closer to `y` by one. -/
theorem exists_adj_step (y u : Fin 2 → ℤ) (k : ℕ) (h : (u 0 - y 0).natAbs + (u 1 - y 1).natAbs = k + 1) :
    ∃ z : Fin 2 → ℤ, (zd 2).Adj z u ∧ (z 0 - y 0).natAbs + (z 1 - y 1).natAbs = k := by
  have key : ∀ i : Fin 2, u i ≠ y i → ∃ z : Fin 2 → ℤ, (zd 2).Adj z u ∧
      (z i - y i).natAbs + 1 = (u i - y i).natAbs ∧ ∀ j, j ≠ i → z j = u j := by
    intro i hi
    set e : ℤ := if y i < u i then 1 else -1 with he
    refine ⟨u - Pi.single i e, ?_, ?_, ?_⟩
    · rw [zd_adj_iff, Finset.sum_eq_single i]
      · simp only [Pi.sub_apply, Pi.single_eq_same, sub_sub_cancel_left, abs_neg, he]
        split_ifs <;> simp
      · intro j _ hj
        simp [Pi.single_eq_of_ne hj]
      · simp
    · simp only [Pi.sub_apply, Pi.single_eq_same, he]
      split_ifs <;> omega
    · intro j hj
      simp [Pi.single_eq_of_ne hj]
  by_cases h0 : u 0 = y 0
  · have h1 : u 1 ≠ y 1 := fun h1 => by rw [h0, h1] at h; simp at h
    obtain ⟨z, hz, hzi, hzj⟩ := key 1 h1
    refine ⟨z, hz, ?_⟩
    rw [hzj 0 (by decide)]
    omega
  · obtain ⟨z, hz, hzi, hzj⟩ := key 0 h0
    refine ⟨z, hz, ?_⟩
    rw [hzj 1 (by decide)]
    omega

/-- Bounded distances: along a lattice path of length `k < |y|` from a site `y` without departures. -/
theorem odometer_path_le {n : ℕ} {A : Set (Fin 2 → ℤ)} {v : (Fin 2 → ℤ) → ℕ}
    (hstack : alignedStack_isRotorStack) (hagg : IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v)
    {y : Fin 2 → ℤ} (hy : v y = 0) (k : ℕ) (hk : (k : ℝ) < zdNorm y) :
    ∀ u : Fin 2 → ℤ, (u 0 - y 0).natAbs + (u 1 - y 1).natAbs = k → (v u : ℝ) / 4 + 2 ≤ 2 * 4 ^ k := by
  induction k with
  | zero =>
    intro u hu
    have huy : u = y := by
      funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega
    rw [huy, hy]
    norm_num
  | succ k ih =>
    intro u hu
    have hk' : (k : ℝ) < zdNorm y := by
      push_cast at hk
      linarith
    obtain ⟨z, hzu, hz⟩ := exists_adj_step y u k hu
    have hz0 : z ≠ 0 := by
      rintro rfl
      have h1 := zdNorm_le_natAbs y
      have h2 : (y 0).natAbs + (y 1).natAbs = k := by simpa using hz
      have h3 : ((y 0).natAbs : ℝ) + ((y 1).natAbs : ℝ) = (k : ℝ) := by exact_mod_cast h2
      linarith
    have h1 := odometer_neighbor_le hstack hagg hz0 hzu
    have h2 := ih hk' z hz
    rw [pow_succ]
    linarith

/-- Large distances: in a disk of radius `R` about a site `y` without departures which does not contain the source,
`v/4` is at most `17 (R + 1)²` on the half disk, once `R` is large enough for the discrete Harnack inequality. -/
theorem odometer_harnack_le (hstack : alignedStack_isRotorStack) :
    ∃ R₀ : ℝ, ∀ (n : ℕ) (A : Set (Fin 2 → ℤ)) (v : (Fin 2 → ℤ) → ℕ),
      IsStackAggregate alignedStack (Pi.single 0 (n : ℤ)) A v →
        ∀ (x y : Fin 2 → ℤ) (R : ℝ), R₀ ≤ R → 0 < R → R ≤ zdNorm y → v y = 0 → zdNorm (x - y) < R / 2 →
          (v x : ℝ) / 4 ≤ 17 * (R + 1) ^ 2 := by
  obtain ⟨R₀, hR₀⟩ := DiscreteHarnack.discrete_harnack 2 le_rfl
  refine ⟨R₀, fun n A v hagg x y R hR hR0 hRy hvy hxy => ?_⟩
  have h₀ : ∀ u : Fin 2 → ℤ, 0 ≤ (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) u := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · rw [Pi.single_eq_of_ne hu]
  set B := zdBallAt 2 y R with hBdef
  have hB : B.Finite := PolynomialGrowth.finite_zdBallAt y R
  have hyB : y ∈ B := GrowthLemma.mem_zdBallAt_self y hR0
  have hxB : x ∈ B := by
    show zdNorm (x - y) < R
    linarith
  have hBσ : ∀ u ∈ B, (Pi.single 0 (n : ℤ) : (Fin 2 → ℤ) → ℤ) u = 0 := by
    intro u hu
    refine Pi.single_eq_of_ne ?_ _
    rintro rfl
    have hu' : zdNorm (0 - y) < R := hu
    rw [RotorDensity.zdNorm_sub_comm, sub_zero] at hu'
    linarith
  set f : (Fin 2 → ℤ) → ℝ := fun u => (v u : ℝ) / 4 with hf
  have hΔ : ∀ u ∈ B, |(zd 2).laplacian f u| ≤ 4 := fun u hu =>
    RotorDensity.abs_laplacian_odometer_le hstack hagg h₀ (hBσ u hu)
  -- the function `g = f + ∑_{v ∈ B} G_B(·, v) Δf(v)` is harmonic in `B` and equals `f` off `B`
  set g : (Fin 2 → ℤ) → ℝ :=
    fun u => f u + ∑ v' ∈ hB.toFinset, (zdKilledGreen 2 B u v').toReal * (zd 2).laplacian f v' with hg
  have hgoff : ∀ u ∉ B, g u = f u := by
    intro u hu
    simp only [hg, add_eq_left]
    exact Finset.sum_eq_zero fun v' _ => by rw [KilledGreen.killedGreen_of_not_mem B u v' hu]; simp
  have hgharm : ∀ u ∈ B, (zd 2).laplacian g u = 0 := fun u hu =>
    RotorDensity.laplacian_add_sum_green_mul hB f hu
  have hgf : ∀ u ∈ B, |g u - f u| ≤ (R + 1) ^ 2 := by
    intro u hu
    have hsum : |g u - f u| ≤ 4 * ∑ v' ∈ hB.toFinset, (zdKilledGreen 2 B u v').toReal := by
      simp only [hg, add_sub_cancel_left]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v' hv' => ?_
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hΔ v' (hB.mem_toFinset.1 hv')) ENNReal.toReal_nonneg
    exact hsum.trans (RotorDensity.four_mul_sum_green_le y u hR0 hu)
  have hf0 : ∀ u, 0 ≤ f u := fun u => by positivity
  have hg0 : ∀ u, 0 ≤ g u := by
    intro u
    by_cases hu : u ∈ B
    · obtain ⟨-, hmin⟩ := zd_discreteMP 2 (by norm_num) B hB ⟨y, hyB⟩ g fun u hu => (hgharm u hu).le
      obtain ⟨y', hy', hy'u⟩ := hmin u (Or.inl hu)
      have := hgoff y' hy'.1
      linarith [hf0 y']
    · rw [hgoff u hu]; exact hf0 u
  have hgy : g y ≤ (R + 1) ^ 2 := by
    have := (abs_le.1 (hgf y hyB)).2
    have hfy : f y = 0 := by simp [hf, hvy]
    linarith
  have hharn := hR₀ y R hR g (fun u _ => hg0 u) (fun u hu _ => hgharm u hu) x
    (show zdNorm (x - y) < R / 2 from hxy) y
    (show zdNorm (y - y) < R / 2 by rw [GrowthLemma.zdNorm_sub_self]; positivity)
  have hgx := (abs_le.1 (hgf x hxB)).1
  change f x ≤ 17 * (R + 1) ^ 2
  norm_num at hharn
  linarith

/-- `v/4` grows at most quadratically from a site that made no departure. -/
theorem quadraticGrowth_holds (hstack : alignedStack_isRotorStack) : quadraticGrowth := by
  obtain ⟨R₀, hfar⟩ := odometer_harnack_le hstack
  refine ⟨max 425 (2 * 4 ^ ⌈R₀⌉₊), 0, ?_⟩
  intro n _ A v hagg x y hvy hxy
  set C : ℝ := max 425 (2 * 4 ^ ⌈R₀⌉₊) with hC
  have hC0 : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  by_cases hxy0 : x = y
  · subst hxy0
    simp only [hvy, Nat.cast_zero, zero_div]
    positivity
  set d := zdNorm (x - y) with hd
  -- distinct lattice points are at distance at least one
  have hd1 : 1 ≤ d := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy0
    have h1 : (1 : ℤ) ≤ |(x - y) i| := Int.one_le_abs (by simpa [sub_eq_zero] using hi)
    have h2 : (1 : ℝ) ≤ |(((x - y) i : ℤ) : ℝ)| := by exact_mod_cast h1
    exact h2.trans (ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (x - y) i)
  have hd2 : 1 ≤ d ^ 2 := one_le_pow₀ hd1
  by_cases hR : R₀ ≤ 2 * d + 2
  · have h := hfar n A v hagg x y (2 * d + 2) hR (by linarith) (by linarith) hvy (by rw [← hd]; linarith)
    have h5 : (2 * d + 2 + 1) ^ 2 ≤ (5 * d) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h425 : 425 * d ^ 2 ≤ C * d ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    nlinarith
  · rw [not_le] at hR
    set k := (x 0 - y 0).natAbs + (x 1 - y 1).natAbs with hk
    have e : ∀ a : ℤ, ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := fun a => by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have hkd : (k : ℝ) ≤ 2 * d := by
      have h0 := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (x - y) 0
      have h1 := ExternalDLA.HighDimCapacity.abs_coord_le_zdNorm (x - y) 1
      rw [← e, Pi.sub_apply] at h0 h1
      rw [hk, Nat.cast_add]
      linarith
    have hpath := odometer_path_le hstack hagg hvy k (by linarith) x hk.symm
    have hkN : k ≤ ⌈R₀⌉₊ := by
      have : (k : ℝ) ≤ (⌈R₀⌉₊ : ℝ) := hkd.trans (le_trans (by linarith) (Nat.le_ceil R₀))
      exact_mod_cast this
    have hpow : (4 : ℝ) ^ k ≤ 4 ^ ⌈R₀⌉₊ := pow_le_pow_right₀ (by norm_num) hkN
    have hle : 2 * (4 : ℝ) ^ ⌈R₀⌉₊ ≤ C := le_max_right _ _
    have hCd : C * 1 ≤ C * d ^ 2 := mul_le_mul_of_nonneg_left hd2 hC0
    linarith

end AlignedRotor
