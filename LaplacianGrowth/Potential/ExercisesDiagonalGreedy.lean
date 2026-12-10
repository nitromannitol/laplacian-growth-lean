import LaplacianGrowth.Potential.ExternalHarmonicMeasure
import LaplacianGrowth.Potential.DiagonalPotential
import LaplacianGrowth.Walk.HitTime
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Exercise `x.greedy-descent-can-fail`

`chapter-discrete-potential-theory.tex` line 3285; solution `chapter-solutions.tex`, lines 2682-2724. Here
`K = {0, 𝐞₁} ⊂ ℤ²`, `h(y) = P_y{X_{τ_K} = 0}` and `g(y) = 1/2 + 2[a(y - 𝐞₁) - a(y)]`. The proof follows the solution
step by step:

* lines 2683-2685: `g` is bounded (`eq:potential-translates-vanish`) and harmonic off `K` (`Δ a = δ_0`):
  `laplacian_gg`, and the bound inside `hh_eq_gg`;
* lines 2686-2687: `g(0) = 1`, `g(𝐞₁) = 0`, the values of `h` on `K`: `gg_zero`, `gg_e1`, `hh_zero`, `hh_e1`;
* lines 2688-2689: `h - g` is bounded, harmonic off `K` and zero on `K`, so `h = g` by `eq:beurling-optional-stopping`:
  `hh_eq_gg` (FILL: `h` is harmonic off `K`, by conditioning on the first step, `laplacian_hh`);
* lines 2691-2710: `a(𝐞₁ + 𝐞₂) = 1/π` from `l.diagonal-potential`, then `a(2𝐞₁)`, `a(2𝐞₁ + 𝐞₂)`, `a(3𝐞₁)` from the
  harmonicity of `a` at `𝐞₁`, `𝐞₁ + 𝐞₂`, `2𝐞₁` and symmetry: `pk_one_one`, `pk_two_zero`, `pk_two_one`, `pk_three_zero`
  (FILL: the symmetries of `a` under the reflection across the horizontal axis and the exchange of the coordinates, from
  `eq:rotated-walks`: `pk_reflect`, `pk_swap`);
* lines 2711-2723: the three values of `h`, the two inequalities from `π < 16/5` and `π > 3`, and the reflection across
  the horizontal axis: `greedy_descent_can_fail`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace LaplacianGrowth.ExercisesDiagonalGreedy

open LaplacianGrowth.ExternalHarmonicMeasure

local notation "pk" => potentialKernel 2

/-- The set `K = {0, 𝐞₁}`. -/
def KK : Finset Z2 := {0, ![1, 0]}

theorem coe_KK : ((KK : Finset Z2) : Set Z2) = {0, ![1, 0]} := by simp [KK]

theorem mem_KK {z : Z2} : z ∈ KK ↔ z = 0 ∨ z = ![1, 0] := by simp [KK]

theorem zero_mem_KK : (0 : Z2) ∈ KK := mem_KK.2 (Or.inl rfl)

theorem e1_ne_zero : (![1, 0] : Z2) ≠ 0 := fun h => by
  have := congrFun h 0
  simp at this

/-- `h(y) = P_y{X_{τ_K} = 0}`. -/
noncomputable def hh (y : Z2) : ℝ := zdHitProb 2 (KK : Set Z2) y 0

/-- `g(y) = 1/2 + 2[a(y - 𝐞₁) - a(y)]` (solution line 2683). -/
noncomputable def gg (y : Z2) : ℝ := 1 / 2 + 2 * (pk (y - ![1, 0]) - pk y)

/-! ### `g` is harmonic off `K`, with `g(0) = 1` and `g(𝐞₁) = 0` (solution lines 2683-2687) -/

/-- `Δ g = 2(δ_{𝐞₁} - δ_0)`, so `g` is harmonic off `K` (solution line 2685). -/
theorem laplacian_gg (x : Z2) (h0 : x ≠ 0) (h1 : x ≠ ![1, 0]) : (zd 2).laplacian gg x = 0 := by
  have a1 := PotentialKernel.laplacian_potentialKernel (x - ![1, 0])
  have a2 := PotentialKernel.laplacian_potentialKernel x
  rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg (sub_ne_zero.2 h1)] at a1
  rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg h0] at a2
  rw [zd_laplacian_apply, Fin.sum_univ_two]
  simp only [gg]
  rw [show (x + Pi.single 0 1 - ![1, 0] : Z2) = x - ![1, 0] + Pi.single 0 1 by abel,
    show (x - Pi.single 0 1 - ![1, 0] : Z2) = x - ![1, 0] - Pi.single 0 1 by abel,
    show (x + Pi.single 1 1 - ![1, 0] : Z2) = x - ![1, 0] + Pi.single 1 1 by abel,
    show (x - Pi.single 1 1 - ![1, 0] : Z2) = x - ![1, 0] - Pi.single 1 1 by abel]
  linear_combination 2 * a1 - 2 * a2

/-- `g(0) = 1`, from `a(0) = 0` and `a(-𝐞₁) = 1/4` (solution lines 2686-2687). -/
theorem gg_zero : gg 0 = 1 := by
  simp only [gg, zero_sub, PotentialKernel.potentialKernel_neg, PotentialKernel.potentialKernel_basis,
    PotentialKernel.potentialKernel_zero]
  norm_num

/-- `g(𝐞₁) = 0`, from `a(0) = 0` and `a(𝐞₁) = 1/4` (solution lines 2686-2687). -/
theorem gg_e1 : gg ![1, 0] = 0 := by
  simp only [gg, sub_self, PotentialKernel.potentialKernel_basis, PotentialKernel.potentialKernel_zero]
  norm_num

/-! ### The values of `h` on `K`, and `h` is harmonic off `K` -/

theorem hitTime_KK_zero (ω : ℕ → ℝ) : Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath 0 ω) = 0 :=
  Digraph.hitTime_of_mem _ _ (show (zd 2).walkPath 0 ω 0 ∈ (KK : Set Z2) from Finset.mem_coe.2 zero_mem_KK)

theorem hitTime_KK_e1 (ω : ℕ → ℝ) : Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath ![1, 0] ω) = 0 :=
  Digraph.hitTime_of_mem _ _
    (show (zd 2).walkPath ![1, 0] ω 0 ∈ (KK : Set Z2) from Finset.mem_coe.2 (mem_KK.2 (Or.inr rfl)))

/-- `h(0) = 1`: the walk from `0` hits `K` at time `0`, at `0`. -/
theorem hh_zero : hh 0 = 1 := by
  have e : hitEvent (KK : Set Z2) 0 0 = Set.univ := Set.eq_univ_of_forall fun ω => by
    show Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath 0 ω) ≠ ⊤ ∧
      (zd 2).walkPath 0 ω (Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath 0 ω)).toNat = 0
    rw [hitTime_KK_zero ω]
    exact ⟨by simp, by simp [Digraph.walkPath]⟩
  unfold hh
  rw [zdHitProb_eq, e, measure_univ]
  simp

/-- `h(𝐞₁) = 0`: the walk from `𝐞₁` hits `K` at time `0`, at `𝐞₁`. -/
theorem hh_e1 : hh ![1, 0] = 0 := by
  have e : hitEvent (KK : Set Z2) ![1, 0] 0 = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => by
    have h3 : Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath ![1, 0] ω) ≠ ⊤ ∧
        (zd 2).walkPath ![1, 0] ω (Digraph.hitTime (KK : Set Z2) ((zd 2).walkPath ![1, 0] ω)).toNat = 0 := hω
    have h2 := h3.2
    rw [hitTime_KK_e1 ω, ENat.toNat_zero] at h2
    exact e1_ne_zero h2
  unfold hh
  rw [zdHitProb_eq, e, measure_empty]
  simp

/-- The event `{τ_K < ∞, X_{τ_K} = 0}` as a property of a path. -/
def hitP (p : ℕ → Z2) : Prop :=
  Digraph.hitTime (KK : Set Z2) p ≠ ⊤ ∧ p (Digraph.hitTime (KK : Set Z2) p).toNat = 0

/-- For `x ∉ K`, the path `x, q_0, q_1, …` first hits `K` at `0` exactly when `q` does. -/
theorem hitP_seqCons (x : Z2) (hx : x ∉ (KK : Set Z2)) (q : ℕ → Z2) : hitP (seqCons x q) ↔ hitP q := by
  unfold hitP
  rw [Digraph.hitTime_seqCons_of_not_mem _ x _ hx]
  by_cases h : Digraph.hitTime (KK : Set Z2) q = ⊤
  · exact ⟨fun h1 => absurd (by rw [h, top_add]) h1.1, fun h1 => absurd h h1.1⟩
  · obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 h
    rw [← hj, ← Nat.cast_succ (R := ℕ∞) j, ENat.toNat_coe, ENat.toNat_coe]
    exact ⟨fun h1 => ⟨ENat.coe_ne_top j, h1.2⟩, fun h1 => ⟨ENat.coe_ne_top _, h1.2⟩⟩

/-- FILL (solution line 2688, "`h - g` is … harmonic off `K`"): `h` is harmonic off `K`, by conditioning on the first
step of the walk. -/
theorem laplacian_hh (x : Z2) (hx : x ∉ (KK : Set Z2)) : (zd 2).laplacian hh x = 0 := by
  have hdeg : 0 < (zd 2).deg x := by simp [zd]
  have hset : ∀ y : Z2, {ω : ℕ → ℝ | hitP (seqCons x ((zd 2).walkPath y ω))} = hitEvent (KK : Set Z2) y 0 :=
    fun y => Set.ext fun ω => hitP_seqCons x hx _
  have h1 := Digraph.driverLaw_walkPath_firstStep (zd 2) x hdeg hitP (fun y => by
    rw [hset y]
    exact measurableSet_hitEvent _ y 0)
  have h2 : hh x = ((zd 2).deg x : ℝ)⁻¹ * ∑ i : Fin ((zd 2).deg x), hh ((zd 2).head x i) := by
    have hd0 : ((zd 2).deg x : ℝ≥0∞)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (by exact_mod_cast hdeg.ne')
    show (driverLaw {ω : ℕ → ℝ | hitP ((zd 2).walkPath x ω)}).toReal = _
    rw [h1, ENNReal.toReal_sum (fun i _ => ENNReal.mul_ne_top hd0 (measure_ne_top _ _)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hset]
    rfl
  have e1 : ((zd 2).deg x : ℝ) = 4 := by simp [zd]
  rw [DiagonalPotential.sum_head_apply 2 hh x, e1, Fin.sum_univ_two] at h2
  rw [zd_laplacian_apply, Fin.sum_univ_two]
  linear_combination (-4 : ℝ) * h2

/-! ### `h = g` (solution lines 2688-2689) -/

/-- `h = g` (solution lines 2683-2689): `h - g` is bounded, harmonic off `K` and zero on `K`, so it vanishes by
`eq:beurling-optional-stopping`. -/
theorem hh_eq_gg (y : Z2) : hh y = gg y := by
  obtain ⟨C, hC⟩ := bounded_of_tendsto_zero (translates_vanish (![1, 0] : Z2))
  have hbd : ∀ z : Z2, |hh z - gg z| ≤ 1 + (1 / 2 + 2 * C) := fun z => by
    have b1 := hitProb_nonneg (KK : Set Z2) z 0
    have b2 := hitProb_le_one (KK : Set Z2) z 0
    have b3 : |pk (z - ![1, 0]) - pk z| ≤ C := hC z
    have b4 := abs_le.1 b3
    rw [abs_le]
    unfold hh gg
    constructor <;> linarith [b4.1, b4.2]
  have hharm : ∀ x ∉ (KK : Set Z2), (zd 2).laplacian (fun w => hh w - gg w) x = 0 := fun x hx => by
    rw [KilledGreen.laplacian_sub_apply, laplacian_hh x hx,
      laplacian_gg x (fun h => hx (Finset.mem_coe.2 (mem_KK.2 (Or.inl h))))
        (fun h => hx (Finset.mem_coe.2 (mem_KK.2 (Or.inr h)))), sub_zero]
  have h1 := hitExp_eq (KK : Set Z2) ⟨0, Finset.mem_coe.2 zero_mem_KK⟩ (fun w => hh w - gg w) hbd hharm y
  rw [hitExp_eq_sum KK ⟨0, zero_mem_KK⟩ (fun w => hh w - gg w) y] at h1
  refine sub_eq_zero.1 (h1.symm.trans (Finset.sum_eq_zero fun z hz => ?_))
  rcases mem_KK.1 hz with rfl | rfl
  · have e : hh 0 - gg 0 = 0 := by rw [hh_zero, gg_zero]; norm_num
    show (hh 0 - gg 0) * _ = 0
    rw [e, zero_mul]
  · have e : hh ![1, 0] - gg ![1, 0] = 0 := by rw [hh_e1, gg_e1]; norm_num
    show (hh ![1, 0] - gg ![1, 0]) * _ = 0
    rw [e, zero_mul]

/-! ### Symmetries of the potential kernel -/

theorem pk_congr {x y : Z2} (h : ∀ n, zdGreenN 2 n x = zdGreenN 2 n y) : pk x = pk y := by
  unfold potentialKernel
  simp only [h]

/-- FILL ("symmetry", solution lines 2692, 2694): `a(x₂, x₁) = a(x₁, x₂)`. By `eq:rotated-walks` the exchange of the
coordinates keeps `U` and changes the sign of `V`. -/
theorem pk_swap (a b : ℤ) : pk ![b, a] = pk ![a, b] := by
  refine pk_congr fun n => ?_
  unfold zdGreenN
  simp only [DiagonalPotential.walk_prob, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  show DiagonalPotential.srw k (b + a) * DiagonalPotential.srw k (b - a) =
    DiagonalPotential.srw k (a + b) * DiagonalPotential.srw k (a - b)
  rw [show b - a = -(a - b) by ring, DiagonalPotential.srw_neg, add_comm]

/-- FILL ("symmetry", solution lines 2692, 2721): `a(x₁, -x₂) = a(x₁, x₂)`. By `eq:rotated-walks` the reflection across
the horizontal axis exchanges `U` and `V`. -/
theorem pk_reflect (a b : ℤ) : pk ![a, -b] = pk ![a, b] := by
  refine pk_congr fun n => ?_
  unfold zdGreenN
  simp only [DiagonalPotential.walk_prob, sub_zero]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  show DiagonalPotential.srw k (a + -b) * DiagonalPotential.srw k (a - -b) =
    DiagonalPotential.srw k (a + b) * DiagonalPotential.srw k (a - b)
  rw [show a + -b = a - b by ring, show a - -b = a + b by ring, mul_comm]

/-! ### The values of `a` near the origin (solution lines 2691-2710) -/

/-- Harmonicity of `a` at a point `(a, b) ≠ 0`: the four neighbouring values add up to `4 a(a, b)`. -/
theorem lap_pk {a b ap am bp bm : ℤ} (hap : ap = a + 1) (ham : am = a - 1) (hbp : bp = b + 1) (hbm : bm = b - 1)
    (h0 : a ≠ 0 ∨ b ≠ 0) : pk ![ap, b] + pk ![am, b] + pk ![a, bp] + pk ![a, bm] = 4 * pk ![a, b] := by
  subst hap ham hbp hbm
  have hne : (![a, b] : Z2) ≠ 0 := by
    intro h
    have h1 : a = 0 := by simpa using congrFun h 0
    have h2 : b = 0 := by simpa using congrFun h 1
    rcases h0 with h0 | h0
    · exact h0 h1
    · exact h0 h2
  have hΔ := PotentialKernel.laplacian_potentialKernel ![a, b]
  rw [zd_laplacian_apply, Fin.sum_univ_two, if_neg hne] at hΔ
  have e1 : (![a, b] : Z2) + Pi.single 0 1 = ![a + 1, b] := by ext i; fin_cases i <;> simp
  have e2 : (![a, b] : Z2) - Pi.single 0 1 = ![a - 1, b] := by ext i; fin_cases i <;> simp
  have e3 : (![a, b] : Z2) + Pi.single 1 1 = ![a, b + 1] := by ext i; fin_cases i <;> simp
  have e4 : (![a, b] : Z2) - Pi.single 1 1 = ![a, b - 1] := by ext i; fin_cases i <;> simp
  rw [e1, e2, e3, e4] at hΔ
  linarith

theorem vec_zero : (![0, 0] : Z2) = 0 := by ext i; fin_cases i <;> simp

/-- `a(𝐞₁ + 𝐞₂) = 1/π`, by `l.diagonal-potential` (solution line 2691). -/
theorem pk_one_one : pk ![1, 1] = 1 / Real.pi := by
  have h := (DiagonalPotential.diagonal_potential.2 1).2
  simp only [Nat.cast_one, Finset.Icc_self, Finset.sum_singleton] at h
  refine h.trans ?_
  norm_num

/-- `a(2𝐞₁) = 1 - 2/π`: harmonicity of `a` at `𝐞₁` and symmetry (solution lines 2692-2694). -/
theorem pk_two_zero : pk ![2, 0] = 1 - 2 * pk ![1, 1] := by
  have h := lap_pk (a := 1) (b := 0) (ap := 2) (am := 0) (bp := 1) (bm := -1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl one_ne_zero)
  rw [vec_zero, PotentialKernel.potentialKernel_zero, pk_reflect 1 1, PotentialKernel.potentialKernel_basis] at h
  linarith

/-- `a(2𝐞₁ + 𝐞₂) = 2/π - 1/4`: harmonicity of `a` at `𝐞₁ + 𝐞₂` and symmetry (solution lines 2694-2702). -/
theorem pk_two_one : pk ![2, 1] = 2 * pk ![1, 1] - 1 / 4 := by
  have h := lap_pk (a := 1) (b := 1) (ap := 2) (am := 0) (bp := 2) (bm := 0) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl one_ne_zero)
  rw [pk_swap 1 0, pk_swap 2 1, PotentialKernel.potentialKernel_basis] at h
  linarith

/-- `a(3𝐞₁) = 17/4 - 12/π`: harmonicity of `a` at `2𝐞₁` (solution lines 2702-2710). -/
theorem pk_three_zero : pk ![3, 0] = 17 / 4 - 12 * pk ![1, 1] := by
  have h := lap_pk (a := 2) (b := 0) (ap := 3) (am := 1) (bp := 1) (bm := -1) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl two_ne_zero)
  rw [pk_reflect 2 1, PotentialKernel.potentialKernel_basis, pk_two_one, pk_two_zero] at h
  linarith

/-! ### The values of `h` (solution lines 2711-2723) -/

theorem gg_apply {a b a' : ℤ} (h : a' = a - 1) : gg ![a, b] = 1 / 2 + 2 * (pk ![a', b] - pk ![a, b]) := by
  subst h
  have e : (![a, b] : Z2) - ![1, 0] = ![a - 1, b] := by ext i; fin_cases i <;> simp
  unfold gg
  rw [e]

/-- `h(2𝐞₁) = -1 + 4/π` (solution line 2714). -/
theorem hh_two_zero : hh ![2, 0] = -1 + 4 * pk ![1, 1] := by
  rw [hh_eq_gg, gg_apply (a := 2) (b := 0) (a' := 1) (by norm_num), PotentialKernel.potentialKernel_basis,
    pk_two_zero]
  ring

/-- `h(3𝐞₁) = -6 + 20/π` (solution line 2715). -/
theorem hh_three_zero : hh ![3, 0] = -6 + 20 * pk ![1, 1] := by
  rw [hh_eq_gg, gg_apply (a := 3) (b := 0) (a' := 2) (by norm_num), pk_three_zero, pk_two_zero]
  ring

/-- `h(2𝐞₁ + 𝐞₂) = 1 - 2/π` (solution line 2716). -/
theorem hh_two_one : hh ![2, 1] = 1 - 2 * pk ![1, 1] := by
  rw [hh_eq_gg, gg_apply (a := 2) (b := 1) (a' := 1) (by norm_num), pk_two_one]
  ring

/-- `h(2𝐞₁ - 𝐞₂) = h(2𝐞₁ + 𝐞₂)`, by reflection across the horizontal axis (solution lines 2722-2723).
The reflection is applied to the formula for `h` of the substitution step (`h = g`, lines 2710-2719),
through the symmetry `a(x₁, -x₂) = a(x₁, x₂)` of the potential kernel used at line 2692 (`pk_reflect`). -/
theorem hh_two_neg_one : hh ![2, -1] = hh ![2, 1] := by
  rw [hh_eq_gg, hh_eq_gg, gg_apply (a := 2) (b := -1) (a' := 1) (by norm_num),
    gg_apply (a := 2) (b := 1) (a' := 1) (by norm_num), pk_reflect 1 1, pk_reflect 2 1]

/-- Exercise `x.greedy-descent-can-fail` (solution lines 2682-2724), with the body of the statement
`Statement.x_greedy_descent_can_fail` (the library does not import the book layer). -/
theorem greedy_descent_can_fail :
    ∀ h : (Fin 2 → ℤ) → ℝ, (∀ y, h y = zdHitProb 2 {0, ![1, 0]} y 0) →
      h ![2, 0] < h ![3, 0] ∧ h ![2, 0] < h ![2, 1] ∧ h ![2, 1] = h ![2, -1] ∧ h ![1, 0] < h ![2, 0] := by
  intro h hdef
  have key : ∀ y : Z2, h y = hh y := fun y => by
    rw [hdef y]
    unfold hh
    rw [coe_KK]
  have hpi := Real.pi_pos
  have hlo : 5 / 16 < pk ![1, 1] := by
    rw [pk_one_one, lt_div_iff₀ hpi]
    linarith [Real.pi_lt_d2]
  have hhi : pk ![1, 1] < 1 / 3 := by
    rw [pk_one_one]
    exact one_div_lt_one_div_of_lt (by norm_num) Real.pi_gt_three
  rw [key, key, key, key, key, hh_two_zero, hh_three_zero, hh_two_one, hh_two_neg_one, hh_two_one, hh_e1]
  refine ⟨by linarith, by linarith, rfl, by linarith⟩

end LaplacianGrowth.ExercisesDiagonalGreedy
