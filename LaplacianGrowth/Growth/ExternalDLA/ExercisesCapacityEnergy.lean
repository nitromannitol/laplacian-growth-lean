import LaplacianGrowth.Growth.ExternalDLA.ExercisesCapacity

/-!
# Capacity as a minimal energy (`chapter-external-dla.tex`, exercise `x.minimum-energy-capacity`, pin `65beea4`)

The solution of `x.minimum-energy-capacity` (`chapter-solutions.tex` lines 3838-3855), for `d ≥ 3`, with
`𝓘(μ) = 2d ∑_{x, y} μ(x) 𝒢(x - y) μ(y)` (`energy`):

* `(f, g) = ∑_x f(x) g(x)` (`pair`, a `finsum`) and `Pf(x) = (1/2d) ∑_{y ∼ x} f(y)` (`stepOp`), with the neighbours
  `x ± 𝐞_i` of `x` (solution line 3840). `P^n μ(x) = ∑_y μ(y) F_n(x - y)` (`walkPow`), `F_n` the law of the walk at
  time `n` (`Polya.Fker`): `P^{n+1} μ = P(P^n μ)` (`walkPow_succ`, from `Polya.Fker_succ`), and `P^n μ` has finite
  support (`walkPow_finite`).
* The series (solution lines 3841-3842): `𝓘(μ) = ∑_{n ≥ 0} (μ, P^n μ)` (`two_d_green_sum_eq_tsum`,
  `pair_walkPow_zero`), from `2d 𝒢 = ∑_n F_n` (`KilledGreen.zdGreen_eq`); the series converges because each of its
  finitely many pieces `∑_n μ(x) F_n(x - y) μ(y)` does (`KilledGreen.summable_Fker`).
* `(f, Pg) = (Pf, g)` (solution line 3842; `pair_stepOp_comm`), by the translations `x ↦ x ± 𝐞_i` of `ℤ^d`
  (`finsum_mul_add_shift`, `finsum_mul_sub_shift`); hence `(μ, P^{j+m} μ) = (P^j μ, P^m μ)` (`pair_walkPow_shift`).
* Grouping the times `2j` and `2j + 1` (solution lines 3842-3846): `𝓘(μ) = ∑_j (P^j μ, P^j μ + P^{j+1} μ)`, and
  `2d (f, f + Pf)` is the sum of `(f(x) + f(y))^2` over the edges `{x, y}` of `ℤ^d` (solution lines 3848-3849;
  `sq_sum_eq`, `pair_add_stepOp_nonneg`), so `𝓘(μ) ≥ 0` (`energy_sum_nonneg`, `energy_nonneg`).
* With `ν = esc_K/cap(K)` (solution lines 3849-3854): by `eq:hd-last-exit` the potential `2d ∑_y 𝒢(· - y) ν(y)` equals
  `1/cap(K)` on `K` (`potential_nu`, from `ExercisesCapacity.potential_zdEsc_eq_one`), so `𝓘(ν) = 1/cap(K)`, and for
  a probability measure `μ` on `K` the cross term vanishes in `𝓘(μ) = 𝓘(ν) + 𝓘(μ - ν) ≥ 𝓘(ν)` (`cross_eq`,
  `minimum_energy`).
-/

open Filter Topology

namespace LaplacianGrowth.ExternalDLA.ExercisesCapacityEnergy

open LaplacianGrowth

variable {d : ℕ}

/-- The energy `𝓘(μ) = 2d ∑_{x, y ∈ ℤ^d} μ(x) 𝒢(x - y) μ(y)` of `x.minimum-energy-capacity` (line 1378), the double
sum a `finsum` (finite for finitely supported `μ`). -/
noncomputable def energy (d : ℕ) (μ : (Fin d → ℤ) → ℝ) : ℝ :=
  2 * d * ∑ᶠ (x : Fin d → ℤ) (y : Fin d → ℤ), μ x * zdGreen d (x - y) * μ y

/-- A probability measure on `K`: `μ ≥ 0`, `μ = 0` off `K`, `∑_{x ∈ K} μ(x) = 1`. -/
def IsProbOn (K : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∀ x ∉ K, μ x = 0) ∧ ∑ x ∈ K, μ x = 1

/-- `(f, g) = ∑_x f(x) g(x)` (solution line 3839), a `finsum` over `ℤ^d`. -/
noncomputable def pair (f g : (Fin d → ℤ) → ℝ) : ℝ := ∑ᶠ x, f x * g x

/-- `Pf(x) = (1/2d) ∑_{y ∼ x} f(y)` (solution line 3840), the neighbours of `x` being `x ± 𝐞_i`. -/
noncomputable def stepOp (f : (Fin d → ℤ) → ℝ) (x : Fin d → ℤ) : ℝ :=
  1 / (2 * (d : ℝ)) * ∑ i : Fin d, (f (x + Pi.single i 1) + f (x - Pi.single i 1))

/-- FILL (used silently at solution line 3841): `P^n μ(x) = ∑_{y ∈ S} μ(y) F_n(x - y)` for `μ` supported in `S`,
`F_n(v) = P_0{X_n = v}` (`Polya.Fker`), the convolution with the `n`-step law; it is the iterate of `P` by
`walkPow_zero` and `walkPow_succ`. -/
noncomputable def walkPow (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) (n : ℕ) (x : Fin d → ℤ) : ℝ :=
  ∑ y ∈ S, μ y * Polya.Fker d n (x - y)

/-! ### Sums over `ℤ^d` -/

/-- A `finsum` of a function vanishing off a finite set `T` is the sum over `T`. -/
theorem finsum_eq_sum_of_zero {F : (Fin d → ℤ) → ℝ} (T : Finset (Fin d → ℤ)) (h : ∀ x ∉ T, F x = 0) :
    ∑ᶠ x, F x = ∑ x ∈ T, F x :=
  finsum_eq_sum_of_support_subset F
    (Function.support_subset_iff'.2 fun x hx => h x fun h' => hx (Finset.mem_coe.2 h'))

/-- Translation invariance: `∑_x F(x + v) = ∑_x F(x)`. -/
theorem finsum_shift (F : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) : ∑ᶠ x, F (x + v) = ∑ᶠ x, F x :=
  finsum_comp_equiv (Equiv.addRight v) (f := F)

/-- `∑_x g(x) h(x + v) = ∑_x h(x) g(x - v)`. -/
theorem finsum_mul_add_shift (g h : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    ∑ᶠ x, g x * h (x + v) = ∑ᶠ x, h x * g (x - v) := by
  refine (finsum_congr fun x => ?_).trans (finsum_shift (fun x => h x * g (x - v)) v)
  simp only [add_sub_cancel_right]
  ring

/-- `∑_x g(x) h(x - v) = ∑_x h(x) g(x + v)`. -/
theorem finsum_mul_sub_shift (g h : (Fin d → ℤ) → ℝ) (v : Fin d → ℤ) :
    ∑ᶠ x, g x * h (x - v) = ∑ᶠ x, h x * g (x + v) := by
  have h' := finsum_mul_add_shift g h (-v)
  simp only [← sub_eq_add_neg, sub_neg_eq_add] at h'
  exact h'

/-- Sanity: `(f, g) = (g, f)`. -/
theorem pair_comm (f g : (Fin d → ℤ) → ℝ) : pair f g = pair g f :=
  finsum_congr fun _ => mul_comm _ _

/-! ### `P` is self-adjoint (solution line 3842) -/

/-- `(g, Ph) = (1/2d) ∑_i ((g, h(· + 𝐞_i)) + (g, h(· - 𝐞_i)))` for `g` vanishing off a finite set. -/
theorem pair_stepOp {g : (Fin d → ℤ) → ℝ} (T : Finset (Fin d → ℤ)) (hg : ∀ x ∉ T, g x = 0)
    (h : (Fin d → ℤ) → ℝ) :
    pair g (stepOp h) = 1 / (2 * (d : ℝ)) * ∑ i : Fin d,
      (∑ᶠ x, g x * h (x + Pi.single i 1) + ∑ᶠ x, g x * h (x - Pi.single i 1)) := by
  have e0 : pair g (stepOp h) = ∑ x ∈ T, g x * stepOp h x :=
    finsum_eq_sum_of_zero (F := fun x => g x * stepOp h x) T fun x hx => by rw [hg x hx, zero_mul]
  have e1 : ∀ i : Fin d, ∑ᶠ x, g x * h (x + Pi.single i 1) = ∑ x ∈ T, g x * h (x + Pi.single i 1) := fun i =>
    finsum_eq_sum_of_zero (F := fun x => g x * h (x + Pi.single i 1)) T fun x hx => by rw [hg x hx, zero_mul]
  have e2 : ∀ i : Fin d, ∑ᶠ x, g x * h (x - Pi.single i 1) = ∑ x ∈ T, g x * h (x - Pi.single i 1) := fun i =>
    finsum_eq_sum_of_zero (F := fun x => g x * h (x - Pi.single i 1)) T fun x hx => by rw [hg x hx, zero_mul]
  rw [e0]
  simp only [e1, e2]
  unfold stepOp
  calc ∑ x ∈ T, g x * (1 / (2 * (d : ℝ)) * ∑ i : Fin d, (h (x + Pi.single i 1) + h (x - Pi.single i 1)))
      = ∑ x ∈ T, ∑ i : Fin d, 1 / (2 * (d : ℝ)) *
          (g x * h (x + Pi.single i 1) + g x * h (x - Pi.single i 1)) :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin d, ∑ x ∈ T, 1 / (2 * (d : ℝ)) *
          (g x * h (x + Pi.single i 1) + g x * h (x - Pi.single i 1)) := Finset.sum_comm
    _ = 1 / (2 * (d : ℝ)) * ∑ i : Fin d,
          (∑ x ∈ T, g x * h (x + Pi.single i 1) + ∑ x ∈ T, g x * h (x - Pi.single i 1)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- `(g, Ph) = (Pg, h)` for `g`, `h` vanishing off finite sets (solution line 3842): the translations
`x ↦ x ± 𝐞_i` exchange the two halves of the neighbour sum. -/
theorem pair_stepOp_comm {g h : (Fin d → ℤ) → ℝ} (Tg : Finset (Fin d → ℤ)) (hg : ∀ x ∉ Tg, g x = 0)
    (Th : Finset (Fin d → ℤ)) (hh : ∀ x ∉ Th, h x = 0) : pair g (stepOp h) = pair (stepOp g) h := by
  rw [pair_stepOp Tg hg, pair_comm (stepOp g) h, pair_stepOp Th hh]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [finsum_mul_add_shift g h, finsum_mul_sub_shift g h]
  exact add_comm _ _

/-! ### `2d (f, f + Pf)` as a sum over edges (solution lines 3848-3849) -/

/-- For `g` vanishing off a finite set and a step `e`: `∑_x (g(x) + g(x + e))^2 = 2 (g, g) + 2 ∑_x g(x) g(x + e)`. -/
theorem sq_sum_eq {g : (Fin d → ℤ) → ℝ} (T : Finset (Fin d → ℤ)) (hg : ∀ x ∉ T, g x = 0) (e : Fin d → ℤ) :
    ∑ᶠ x, (g x + g (x + e)) * (g x + g (x + e)) = 2 * pair g g + 2 * ∑ᶠ x, g x * g (x + e) := by
  classical
  set T' := T ∪ T.image (fun z => z - e) with hT'
  have hz : ∀ x ∉ T', g x = 0 ∧ g (x + e) = 0 := fun x hx => by
    rw [hT', Finset.mem_union, not_or] at hx
    exact ⟨hg x hx.1, hg _ fun h => hx.2 (Finset.mem_image.2 ⟨x + e, h, add_sub_cancel_right x e⟩)⟩
  have f1 : ∑ᶠ x, (g x + g (x + e)) * (g x + g (x + e)) = ∑ x ∈ T', (g x + g (x + e)) * (g x + g (x + e)) :=
    finsum_eq_sum_of_zero (F := fun x => (g x + g (x + e)) * (g x + g (x + e))) T' fun x hx => by
      rw [(hz x hx).1, (hz x hx).2, add_zero, mul_zero]
  have f2 : pair g g = ∑ x ∈ T', g x * g x :=
    finsum_eq_sum_of_zero (F := fun x => g x * g x) T' fun x hx => by rw [(hz x hx).1, mul_zero]
  have f3 : pair g g = ∑ x ∈ T', g (x + e) * g (x + e) := by
    rw [← finsum_eq_sum_of_zero (F := fun x => g (x + e) * g (x + e)) T' fun x hx => by
      rw [(hz x hx).2, mul_zero]]
    exact (finsum_shift (fun x => g x * g x) e).symm
  have f4 : ∑ᶠ x, g x * g (x + e) = ∑ x ∈ T', g x * g (x + e) :=
    finsum_eq_sum_of_zero (F := fun x => g x * g (x + e)) T' fun x hx => by rw [(hz x hx).1, zero_mul]
  rw [f1, f4]
  calc ∑ x ∈ T', (g x + g (x + e)) * (g x + g (x + e))
      = ∑ x ∈ T', g x * g x + ∑ x ∈ T', g (x + e) * g (x + e) + 2 * ∑ x ∈ T', g x * g (x + e) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = 2 * pair g g + 2 * ∑ x ∈ T', g x * g (x + e) := by
        rw [← f2, ← f3]
        ring

/-- `(f, f + Pf) ≥ 0` (solution lines 3845-3849): `2d ((f, f) + (f, Pf))` is the sum over `i` and `x` of
`(f(x) + f(x + 𝐞_i))^2`, the sum of `(f(x) + f(y))^2` over the edges `{x, y}` of `ℤ^d`. -/
theorem pair_add_stepOp_nonneg (hd : 1 ≤ d) {g : (Fin d → ℤ) → ℝ} (T : Finset (Fin d → ℤ))
    (hg : ∀ x ∉ T, g x = 0) : 0 ≤ pair g g + pair g (stepOp g) := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  have hstep : pair g (stepOp g) =
      1 / (2 * (d : ℝ)) * ∑ i : Fin d, 2 * ∑ᶠ x, g x * g (x + Pi.single i 1) := by
    rw [pair_stepOp T hg]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [finsum_mul_sub_shift g g, two_mul]
  have hsum : ∑ i : Fin d, ∑ᶠ x, (g x + g (x + Pi.single i 1)) * (g x + g (x + Pi.single i 1)) =
      2 * d * pair g g + ∑ i : Fin d, 2 * ∑ᶠ x, g x * g (x + Pi.single i 1) := by
    simp only [sq_sum_eq T hg]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hc : 1 / (2 * (d : ℝ)) * (2 * d) = 1 := one_div_mul_cancel hd0
  have key : pair g g + pair g (stepOp g) = 1 / (2 * (d : ℝ)) *
      ∑ i : Fin d, ∑ᶠ x, (g x + g (x + Pi.single i 1)) * (g x + g (x + Pi.single i 1)) := by
    rw [hstep, hsum, mul_add, ← mul_assoc, hc, one_mul]
  rw [key]
  have hc0 : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
  exact mul_nonneg hc0 (Finset.sum_nonneg fun i _ => finsum_nonneg fun x => mul_self_nonneg _)

/-! ### The powers `P^n μ` -/

/-- `P^n μ` vanishes outside the finite set of sites within `ℓ¹`-distance `n` of `S` (`KilledGreen.Fker_eq_zero`). -/
theorem walkPow_finite (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) (n : ℕ) :
    (Function.support (walkPow S μ n)).Finite := by
  refine (S.finite_toSet.biUnion fun y _ =>
    (KilledGreen.finite_norm1_le (d := d) n).preimage (Set.injOn_of_injective (sub_left_injective (b := y)))).subset ?_
  intro x hx
  have hx' : ∑ y ∈ S, μ y * Polya.Fker d n (x - y) ≠ 0 := hx
  obtain ⟨y, hy, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx'
  refine Set.mem_biUnion (Finset.mem_coe.2 hy) ?_
  show KilledGreen.norm1 (x - y) ≤ n
  by_contra h
  exact hne (by rw [KilledGreen.Fker_eq_zero n (x - y) (by omega), mul_zero])

/-- `P^n μ` vanishes off the finite set `(walkPow_finite S μ n).toFinset`. -/
theorem walkPow_eq_zero (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) (n : ℕ) :
    ∀ x ∉ (walkPow_finite S μ n).toFinset, walkPow S μ n x = 0 := fun x hx => by
  by_contra h
  exact hx ((walkPow_finite S μ n).mem_toFinset.2 h)

/-- `P^0 μ = μ` for `μ` vanishing off `S` (`Polya.Fker_zero`). -/
theorem walkPow_zero {S : Finset (Fin d → ℤ)} {μ : (Fin d → ℤ) → ℝ} (hS : ∀ x ∉ S, μ x = 0)
    (x : Fin d → ℤ) : walkPow S μ 0 x = μ x := by
  unfold walkPow
  by_cases hx : x ∈ S
  · rw [Finset.sum_eq_single_of_mem (f := fun y => μ y * Polya.Fker d 0 (x - y)) x hx fun y _ hyx => by
      rw [Polya.Fker_zero, if_neg (sub_ne_zero.2 hyx.symm), mul_zero]]
    rw [sub_self, Polya.Fker_zero, if_pos rfl, mul_one]
  · rw [hS x hx]
    exact Finset.sum_eq_zero fun y hy => by
      rw [Polya.Fker_zero, if_neg (sub_ne_zero.2 fun h => hx (by rw [h]; exact hy)), mul_zero]

/-- FILL (with `walkPow`): `P^{n+1} μ = P(P^n μ)` (`Polya.Fker_succ`). -/
theorem walkPow_succ (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) (n : ℕ) :
    walkPow S μ (n + 1) = stepOp (walkPow S μ n) := by
  funext x
  have hF : ∀ y, Polya.Fker d (n + 1) (x - y) = 1 / (2 * (d : ℝ)) * ∑ i : Fin d,
      (Polya.Fker d n (x + Pi.single i 1 - y) + Polya.Fker d n (x - Pi.single i 1 - y)) := fun y => by
    rw [Polya.Fker_succ]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_add_eq_add_sub, sub_right_comm]
  simp only [walkPow, stepOp]
  calc ∑ y ∈ S, μ y * Polya.Fker d (n + 1) (x - y)
      = ∑ y ∈ S, ∑ i : Fin d, 1 / (2 * (d : ℝ)) * (μ y * Polya.Fker d n (x + Pi.single i 1 - y) +
          μ y * Polya.Fker d n (x - Pi.single i 1 - y)) :=
        Finset.sum_congr rfl fun y _ => by
          rw [hF, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin d, ∑ y ∈ S, 1 / (2 * (d : ℝ)) * (μ y * Polya.Fker d n (x + Pi.single i 1 - y) +
          μ y * Polya.Fker d n (x - Pi.single i 1 - y)) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_add_distrib, Finset.mul_sum]

/-- `(P^a μ, P^{b+1} μ) = (P^{a+1} μ, P^b μ)`. -/
theorem walkPow_adjoint (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) (a b : ℕ) :
    pair (walkPow S μ a) (walkPow S μ (b + 1)) = pair (walkPow S μ (a + 1)) (walkPow S μ b) := by
  rw [walkPow_succ S μ b, walkPow_succ S μ a]
  exact pair_stepOp_comm _ (walkPow_eq_zero S μ a) _ (walkPow_eq_zero S μ b)

/-- `(μ, P^{j+m} μ) = (P^j μ, P^m μ)` (solution line 3842, `(f, Pg) = (Pf, g)` applied `j` times). -/
theorem pair_walkPow_shift (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) :
    ∀ j m : ℕ, pair (walkPow S μ 0) (walkPow S μ (j + m)) = pair (walkPow S μ j) (walkPow S μ m)
  | 0, m => by rw [zero_add]
  | j + 1, m => by
    rw [show j + 1 + m = j + (m + 1) by omega, pair_walkPow_shift S μ j (m + 1), walkPow_adjoint]

/-- `(μ, P^n μ) = ∑_{x, y ∈ S} μ(x) F_n(x - y) μ(y)` for `μ` vanishing off `S`. -/
theorem pair_walkPow_zero {S : Finset (Fin d → ℤ)} {μ : (Fin d → ℤ) → ℝ} (hS : ∀ x ∉ S, μ x = 0) (n : ℕ) :
    pair (walkPow S μ 0) (walkPow S μ n) = ∑ x ∈ S, ∑ y ∈ S, μ x * Polya.Fker d n (x - y) * μ y := by
  have h0 : walkPow S μ 0 = μ := funext (walkPow_zero hS)
  rw [h0, pair, finsum_eq_sum_of_zero (F := fun x => μ x * walkPow S μ n x) S fun x hx => by
    rw [hS x hx, zero_mul]]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [walkPow, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

/-! ### `𝓘(μ) ≥ 0` (solution lines 3839-3847) -/

/-- The double sum over `ℤ^d` of `𝓘(μ)` is the sum over a finite set `S` off which `μ` vanishes. -/
theorem energy_sum_eq_sum {S : Finset (Fin d → ℤ)} {μ : (Fin d → ℤ) → ℝ} (hS : ∀ x ∉ S, μ x = 0) :
    ∑ᶠ (x : Fin d → ℤ) (y : Fin d → ℤ), μ x * zdGreen d (x - y) * μ y =
      ∑ x ∈ S, ∑ y ∈ S, μ x * zdGreen d (x - y) * μ y := by
  have hin : ∀ x, ∑ᶠ y, μ x * zdGreen d (x - y) * μ y = ∑ y ∈ S, μ x * zdGreen d (x - y) * μ y := fun x =>
    finsum_eq_sum_of_zero (F := fun y => μ x * zdGreen d (x - y) * μ y) S fun y hy => by rw [hS y hy, mul_zero]
  simp only [hin]
  exact finsum_eq_sum_of_zero (F := fun x => ∑ y ∈ S, μ x * zdGreen d (x - y) * μ y) S fun x hx => by
    simp only [hS x hx, zero_mul, Finset.sum_const_zero]

/-- `𝓘(μ) = ∑_{n ≥ 0} ∑_{x, y} μ(x) F_n(x - y) μ(y)` (solution line 3841), from `2d 𝒢 = ∑_n F_n`. -/
theorem two_d_green_sum_eq_tsum (hd : 3 ≤ d) (S : Finset (Fin d → ℤ)) (μ : (Fin d → ℤ) → ℝ) :
    2 * d * ∑ x ∈ S, ∑ y ∈ S, μ x * zdGreen d (x - y) * μ y =
      ∑' n, ∑ x ∈ S, ∑ y ∈ S, μ x * Polya.Fker d n (x - y) * μ y := by
  have hd0 : (2 * (d : ℝ)) ≠ 0 := by
    have : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hs : ∀ x y : Fin d → ℤ, Summable fun n => μ x * Polya.Fker d n (x - y) * μ y := fun x y =>
    ((KilledGreen.summable_Fker hd (x - y)).mul_left (μ x)).mul_right (μ y)
  have hterm : ∀ x y : Fin d → ℤ, 2 * d * (μ x * zdGreen d (x - y) * μ y) =
      ∑' n, μ x * Polya.Fker d n (x - y) * μ y := fun x y => by
    rw [tsum_mul_right, tsum_mul_left, KilledGreen.zdGreen_eq hd]
    calc 2 * (d : ℝ) * (μ x * (1 / (2 * (d : ℝ)) * ∑' k, Polya.Fker d k (x - y)) * μ y)
        = (2 * (d : ℝ) * (1 / (2 * (d : ℝ)))) * (μ x * (∑' k, Polya.Fker d k (x - y)) * μ y) := by ring
      _ = _ := by rw [mul_one_div_cancel hd0, one_mul]
  simp only [Finset.mul_sum, hterm]
  rw [Summable.tsum_finsetSum (s := S) fun x _ => summable_sum (s := S) fun y _ => hs x y]
  exact Finset.sum_congr rfl fun x _ => (Summable.tsum_finsetSum (s := S) fun y _ => hs x y).symm

/-- `𝓘(μ) ≥ 0` for `μ` vanishing off a finite set `S` (solution lines 3839-3847): grouping the times `2j` and `2j+1`,
`𝓘(μ) = ∑_j ((P^j μ, P^j μ) + (P^j μ, P^{j+1} μ))`, each term nonnegative. -/
theorem energy_sum_nonneg (hd : 3 ≤ d) (S : Finset (Fin d → ℤ)) {μ : (Fin d → ℤ) → ℝ}
    (hS : ∀ x ∉ S, μ x = 0) : 0 ≤ 2 * d * ∑ x ∈ S, ∑ y ∈ S, μ x * zdGreen d (x - y) * μ y := by
  rw [two_d_green_sum_eq_tsum hd S μ]
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, ∀ n, a n = pair (walkPow S μ 0) (walkPow S μ n) := ⟨_, fun _ => rfl⟩
  have hta : ∑' n, ∑ x ∈ S, ∑ y ∈ S, μ x * Polya.Fker d n (x - y) * μ y = ∑' n, a n :=
    tsum_congr fun n => by rw [ha, pair_walkPow_zero hS]
  have hsum : Summable a :=
    (summable_sum (s := S) fun x _ => summable_sum (s := S) fun y _ =>
      ((KilledGreen.summable_Fker hd (x - y)).mul_left (μ x)).mul_right (μ y)).congr fun n => by
        rw [ha, pair_walkPow_zero hS]
  have he : Summable fun k => a (2 * k) := hsum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have ho : Summable fun k => a (2 * k + 1) :=
    hsum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ (two_ne_zero' ℕ)))
  rw [hta, ← tsum_even_add_odd he ho, ← he.tsum_add ho]
  refine tsum_nonneg fun k => ?_
  rw [ha, ha, two_mul, pair_walkPow_shift S μ k k, show k + k + 1 = k + (k + 1) by omega,
    pair_walkPow_shift S μ k (k + 1), walkPow_succ S μ k]
  exact pair_add_stepOp_nonneg (by omega) _ (walkPow_eq_zero S μ k)

/-- `𝓘(μ) ≥ 0` for finitely supported `μ` (`x.minimum-energy-capacity`, first claim). -/
theorem energy_nonneg (hd : 3 ≤ d) (μ : (Fin d → ℤ) → ℝ) (hμ : (Function.support μ).Finite) :
    0 ≤ energy d μ := by
  have hS : ∀ x ∉ hμ.toFinset, μ x = 0 := fun x hx => by
    by_contra h
    exact hx (hμ.mem_toFinset.2 h)
  rw [energy, energy_sum_eq_sum hS]
  exact energy_sum_nonneg hd _ hS

/-! ### The minimum `1/cap(K)` (solution lines 3849-3854) -/

/-- FILL (used silently at solution line 3849, so that `ν` is defined): `cap(K) > 0` for finite nonempty `K`
(`p.hd-harmonic`(a): `cap(K) ≥ 1/(2d 𝒢(0))`, `𝒢(0) > 0`). -/
theorem zdCap_pos (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) : 0 < zdCap d K := by
  have h := one_div_le_zdCap hd K hK
  have hG := (KilledGreen.crude_potential d hd).1 0
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  exact lt_of_lt_of_le (one_div_pos.2 (mul_pos (mul_pos two_pos hd') hG)) h

/-- The cross term (solution lines 3852-3854): if the potential `2d ∑_{y ∈ K} 𝒢(x - y) ν(y)` equals `c` on `K`, then
`2d ∑_{x, y ∈ K} ρ(x) 𝒢(x - y) ν(y) = c ∑_{x ∈ K} ρ(x)`. -/
theorem cross_eq (K : Finset (Fin d → ℤ)) (ρ ν : (Fin d → ℤ) → ℝ) (c : ℝ)
    (hpot : ∀ x ∈ K, 2 * d * ∑ y ∈ K, zdGreen d (x - y) * ν y = c) :
    2 * d * ∑ x ∈ K, ∑ y ∈ K, ρ x * zdGreen d (x - y) * ν y = c * ∑ x ∈ K, ρ x := by
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← hpot x hx]
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `𝒢` is even, so the double sum is symmetric in the two measures. -/
theorem sum_sum_symm (hd : 1 ≤ d) (K : Finset (Fin d → ℤ)) (f g : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ K, ∑ y ∈ K, f x * zdGreen d (x - y) * g y = ∑ x ∈ K, ∑ y ∈ K, g x * zdGreen d (x - y) * f y := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [HighDimHarmonic.zdGreen_sub_comm hd y x]
    ring

/-- The potential of `ν = esc_K/cap(K)` equals `1/cap(K)` on `K` (solution lines 3850-3851, `eq:hd-last-exit`). -/
theorem potential_nu (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) {x : Fin d → ℤ} (hx : x ∈ K) :
    2 * d * ∑ y ∈ K, zdGreen d (x - y) * (zdEsc d K y / zdCap d K) = 1 / zdCap d K := by
  rw [← ExercisesCapacity.potential_zdEsc_eq_one hd K hx]
  simp only [Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- `x.minimum-energy-capacity`, second claim (solution lines 3849-3854): `ν = esc_K/cap(K)` is a probability measure
on `K`, `𝓘(ν) = 1/cap(K)`, and `𝓘(ν) ≤ 𝓘(μ)` for every probability measure `μ` on `K`, since
`𝓘(μ) = 𝓘(ν) + 𝓘(μ - ν) + 2 (cross term)`, the cross term being `0` and `𝓘(μ - ν) ≥ 0`. -/
theorem minimum_energy (hd : 3 ≤ d) (K : Finset (Fin d → ℤ)) (hK : K.Nonempty) :
    IsProbOn K (fun x => zdEsc d K x / zdCap d K) ∧ energy d (fun x => zdEsc d K x / zdCap d K) = 1 / zdCap d K ∧
      ∀ μ, IsProbOn K μ → energy d (fun x => zdEsc d K x / zdCap d K) ≤ energy d μ := by
  set ν : (Fin d → ℤ) → ℝ := fun x => zdEsc d K x / zdCap d K with hν
  have hcap : 0 < zdCap d K := zdCap_pos hd K hK
  have hν0 : ∀ x ∉ K, ν x = 0 := fun x hx => by
    rw [hν]
    show zdEsc d K x / zdCap d K = 0
    rw [zdEsc_of_notMem fun h => hx (Finset.mem_coe.1 h), zero_div]
  have hsum : ∑ x ∈ K, ν x = 1 := by
    rw [hν]
    show ∑ x ∈ K, zdEsc d K x / zdCap d K = 1
    rw [← Finset.sum_div, ← zdCap_coe_finset, div_self hcap.ne']
  have hpot : ∀ x ∈ K, 2 * d * ∑ y ∈ K, zdGreen d (x - y) * ν y = 1 / zdCap d K := fun x hx => by
    rw [hν]
    exact potential_nu hd K hx
  have hE : ∀ μ : (Fin d → ℤ) → ℝ, (∀ x ∉ K, μ x = 0) →
      energy d μ = 2 * d * ∑ x ∈ K, ∑ y ∈ K, μ x * zdGreen d (x - y) * μ y := fun μ h => by
    rw [energy, energy_sum_eq_sum h]
  have hνE : energy d ν = 1 / zdCap d K := by
    rw [hE ν hν0, cross_eq K ν ν _ hpot, hsum, mul_one]
  refine ⟨⟨fun x => ?_, hν0, hsum⟩, hνE, fun μ hμ => ?_⟩
  · rw [hν]
    exact div_nonneg (zdEsc_nonneg _ x) hcap.le
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin d → ℤ) → ℝ, ρ = fun x => μ x - ν x := ⟨_, rfl⟩
  have hρ0 : ∀ x ∉ K, ρ x = 0 := fun x hx => by simp only [hρ, hμ.2.1 x hx, hν0 x hx, sub_zero]
  have hρsum : ∑ x ∈ K, ρ x = 0 := by
    simp only [hρ]
    rw [Finset.sum_sub_distrib, hμ.2.2, hsum, sub_self]
  have key : ∀ x y : Fin d → ℤ, μ x * zdGreen d (x - y) * μ y =
      ν x * zdGreen d (x - y) * ν y + ρ x * zdGreen d (x - y) * ρ y +
        ρ x * zdGreen d (x - y) * ν y + ν x * zdGreen d (x - y) * ρ y := fun x y => by
    simp only [hρ]
    ring
  have hexp : energy d μ = energy d ν + 2 * d * ∑ x ∈ K, ∑ y ∈ K, ρ x * zdGreen d (x - y) * ρ y +
      (2 * d * ∑ x ∈ K, ∑ y ∈ K, ρ x * zdGreen d (x - y) * ν y +
        2 * d * ∑ x ∈ K, ∑ y ∈ K, ν x * zdGreen d (x - y) * ρ y) := by
    rw [hE μ hμ.2.1, hE ν hν0]
    simp only [key, Finset.sum_add_distrib, mul_add]
    ring
  rw [hexp, sum_sum_symm (by omega) K ν ρ, cross_eq K ρ ν _ hpot, hρsum, mul_zero]
  have := energy_sum_nonneg hd K hρ0
  linarith

end LaplacianGrowth.ExternalDLA.ExercisesCapacityEnergy
