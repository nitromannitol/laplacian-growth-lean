import LaplacianGrowth.Divisible.Quadrature
import LaplacianGrowth.Lattice.Properties

/-!
# Exercise `x.divisible-quadrature`: the total weight under toppling

`chapter-divisible-zd-scaling.tex` (pin `65beea4`), lines 656-667; solution in `chapter-solutions.tex`, lines 2831-2859
(the line numbers in the docstrings below are lines of the solution).

* Lines 2832-2841: a toppling at `x` that moves mass `t` to each neighbour changes `μ` to `μ + t Δδ_x`, and the total
  weight changes by `t Δh(x)` (the nonzero terms at `x` and its neighbours: `finsum_mul_laplacian_single`; `weight_divTopple`,
  `weight_divTopple_le`).
* Lines 2843-2856: the odometer `u` has finite support by `l.odom-support` (ii), `σ_∞ = σ + Δu`, and by summation by
  parts the total weight changes by `∑ u Δh ≤ 0` (`weight_divFinal`, `weight_divFinal_le`).
* Lines 2857-2858: for a discrete harmonic `h` apply the inequality to `h` and `-h` (`weight_divFinal_eq`).

The first lemmas hold on every undirected graph; the last section specializes to `ℤ^d`.
-/

open scoped ENNReal

namespace LaplacianGrowth.DivisibleScaling.ExQuadrature

open Digraph

section Graph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Solution lines 2833-2839, summing the finitely many nonzero terms: `Δδ_x(y) = adj(y, x) - [y = x] deg(x)` vanishes
off `x` and its neighbours, so `∑_y h(y) Δδ_x(y) = ∑_{y∼x} h(y) - deg(x) h(x) = Δh(x)`. -/
theorem finsum_mul_laplacian_single (hs : G.IsSimple) (hsym : G.IsSymmetric) (h : V → ℝ) (x : V) :
    ∑ᶠ y, h y * G.laplacian (Pi.single x 1) y = G.laplacian h x := by
  -- `F`: the site `x` and its neighbours, where the nonzero terms are
  obtain ⟨F, hF⟩ : ∃ F : Finset V, F = insert x (Finset.univ.image (G.head x)) := ⟨_, rfl⟩
  have hnb : ∀ y, G.Adj x y → y ∈ F := fun y hxy => by
    obtain ⟨j, hj⟩ := hxy
    rw [hF]
    exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩)
  have hxF : x ∈ F := by
    rw [hF]
    exact Finset.mem_insert_self x _
  have hsupp : (Function.support fun y => h y * G.laplacian (Pi.single x 1) y) ⊆ ↑F := by
    intro y hy
    by_contra hyF
    have hyx : y ≠ x := fun e => hyF (Finset.mem_coe.2 (e ▸ hxF))
    have hadj : ¬ G.Adj y x := fun h' => hyF (Finset.mem_coe.2 (hnb y ((hsym y x).1 h')))
    refine Function.mem_support.1 hy ?_
    show h y * G.laplacian (Pi.single x 1) y = 0
    rw [divSupp_lap_single, divSupp_adj_eq_zero G y x hadj, if_neg hyx, Nat.cast_zero, sub_zero, mul_zero]
  -- `∑_{y∼x} h(y)`, as a sum over `F`
  have e2 : ∑ i : Fin (G.deg x), h (G.head x i) = ∑ y ∈ F, h y * (G.adj y x : ℝ) := by
    rw [divHM_sum_head G x (hs.2 x) F h fun y hxy hyF => absurd (hnb y hxy) hyF]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y
    · rw [if_pos hxy, divSupp_adj_eq_one G hs ((hsym x y).1 hxy), Nat.cast_one, mul_one]
    · rw [if_neg hxy, divSupp_adj_eq_zero G y x fun h' => hxy ((hsym y x).1 h'), Nat.cast_zero, mul_zero]
  have e3 : ∀ y, h y * G.laplacian (Pi.single x 1) y =
      h y * (G.adj y x : ℝ) - h y * (if y = x then (G.deg x : ℝ) else 0) := fun y => by
    rw [divSupp_lap_single, mul_sub]
  rw [laplacian_apply_eq, e2, finsum_eq_sum_of_support_subset _ hsupp, Finset.sum_congr rfl fun y _ => e3 y,
    Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem (f := fun y => h y * (if y = x then (G.deg x : ℝ) else 0)) x hxF
      fun y _ hyx => by rw [if_neg hyx, mul_zero], if_pos rfl]
  ring

/-- Solution lines 2832-2839: a toppling at `x`, which moves mass `t = (μ(x) - 1)_+ / deg x` to each neighbour, changes
`μ` to `μ + t Δδ_x`, and the total weight by `t Δh(x)`. -/
theorem weight_divTopple (hs : G.IsSimple) (hsym : G.IsSymmetric) (h μ : V → ℝ) (hμ : (Function.support μ).Finite)
    (x : V) :
    ∑ᶠ y, h y * G.divTopple μ x y = ∑ᶠ y, h y * μ y + max (μ x - 1) 0 / G.deg x * G.laplacian h x := by
  have hfin1 : (Function.support fun y => h y * μ y).Finite := hμ.subset (Function.support_mul_subset_right _ _)
  have hfinL : (Function.support (G.laplacian (Pi.single x (1 : ℝ)))).Finite :=
    quad_support_laplacian G hsym _ ((Set.finite_singleton x).subset Pi.support_single_subset)
  have hfin2 : (Function.support fun y => max (μ x - 1) 0 / G.deg x * (h y * G.laplacian (Pi.single x 1) y)).Finite :=
    hfinL.subset fun y hy => Function.mem_support.2 fun hy0 => Function.mem_support.1 hy (by simp only [hy0, mul_zero])
  have h1 : ∀ y, h y * G.divTopple μ x y =
      h y * μ y + max (μ x - 1) 0 / G.deg x * (h y * G.laplacian (Pi.single x 1) y) := by
    intro y
    have h2 : G.divTopple μ x y = μ y + max (μ x - 1) 0 / G.deg x * G.laplacian (Pi.single x 1) y := rfl
    rw [h2]
    ring
  rw [finsum_congr h1, finsum_add_distrib hfin1 hfin2,
    ← mul_finsum (fun y => h y * G.laplacian (Pi.single x 1) y) (max (μ x - 1) 0 / G.deg x),
    finsum_mul_laplacian_single G hs hsym]

/-- Solution lines 2839-2841: a toppling cannot increase the total weight `∑_y h(y) μ(y)` when `Δh(x) ≤ 0` at the
toppled site. -/
theorem weight_divTopple_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (h μ : V → ℝ) (hμ : (Function.support μ).Finite)
    (x : V) (hx : G.laplacian h x ≤ 0) : ∑ᶠ y, h y * G.divTopple μ x y ≤ ∑ᶠ y, h y * μ y := by
  rw [weight_divTopple G hs hsym h μ hμ x]
  have ht : 0 ≤ max (μ x - 1) 0 / (G.deg x : ℝ) := div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have := mul_nonpos_of_nonneg_of_nonpos ht hx
  linarith

/-- Solution lines 2843-2852: the odometer `u` has finite support (`l.odom-support` (ii)), `σ_∞ = σ + Δu`, and by
summation by parts `∑_x h(x) σ_∞(x) - ∑_x h(x) σ(x) = ∑_x u(x) Δh(x)`. -/
theorem weight_divFinal (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V) (hv : IsThorough v) (h : V → ℝ) :
    ∑ᶠ x, h x * G.divFinal σ v x =
      ∑ᶠ x, h x * σ x + ∑ᶠ x, (G.divOdometerLim σ v x).toReal * G.laplacian h x := by
  have hfinU : (Function.support (fun y => (G.divOdometerLim σ v y).toReal)).Finite := by
    refine ((divStabilizes_of_finite_support G hs hsym hc σ hσ).2 v hv).subset fun x hx => ?_
    have hne : (G.divOdometerLim σ v x).toReal ≠ 0 := Function.mem_support.1 hx
    show 0 < G.divOdometerLim σ v x
    exact pos_iff_ne_zero.2 fun h0 => hne (by simp [h0])
  have hfin1 : (Function.support fun x => h x * σ x).Finite := hσ.subset (Function.support_mul_subset_right _ _)
  have hfin2 : (Function.support fun x =>
      G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) x * h x).Finite :=
    (quad_support_laplacian G hsym _ hfinU).subset (Function.support_mul_subset_left _ _)
  have h1 : ∀ x, h x * G.divFinal σ v x =
      h x * σ x + G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) x * h x := by
    intro x
    have h2 : G.divFinal σ v x = σ x + G.laplacian (fun y => (G.divOdometerLim σ v y).toReal) x := rfl
    rw [h2]
    ring
  rw [finsum_congr h1, finsum_add_distrib hfin1 hfin2, finsum_laplacian_mul_eq G hs hsym _ h hfinU]

/-- Solution lines 2846-2856, the quadrature inequality: since `u ≥ 0` and `Δh ≤ 0`, the total weight of `σ_∞` is at
most that of `σ`. -/
theorem weight_divFinal_le (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V) (hv : IsThorough v) (h : V → ℝ)
    (hh : ∀ x, G.laplacian h x ≤ 0) : ∑ᶠ x, h x * G.divFinal σ v x ≤ ∑ᶠ x, h x * σ x := by
  rw [weight_divFinal G hs hsym hc σ hσ v hv h]
  have hterm : ∀ x, (G.divOdometerLim σ v x).toReal * G.laplacian h x ≤ 0 := fun x =>
    mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg (hh x)
  have : ∑ᶠ x, (G.divOdometerLim σ v x).toReal * G.laplacian h x ≤ 0 :=
    finsum_induction (fun a => a ≤ 0) le_rfl (fun _ _ ha hb => add_nonpos ha hb) hterm
  linarith

/-- Solution lines 2857-2858: if `h` is discrete harmonic, applying the inequality to both `h` and `-h` gives
equality. -/
theorem weight_divFinal_eq (hs : G.IsSimple) (hsym : G.IsSymmetric) (hc : G.IsStronglyConnected) [Infinite V]
    (σ : V → ℝ) (hσ : (Function.support σ).Finite) (v : ℕ → V) (hv : IsThorough v) (h : V → ℝ)
    (hh : ∀ x, G.laplacian h x = 0) : ∑ᶠ x, h x * G.divFinal σ v x = ∑ᶠ x, h x * σ x := by
  have h1 := weight_divFinal_le G hs hsym hc σ hσ v hv h fun x => (hh x).le
  have h2 := weight_divFinal_le G hs hsym hc σ hσ v hv (fun y => -h y) fun x =>
    le_of_eq (by rw [fmax_lap_neg, hh x, neg_zero])
  simp only [neg_mul, finsum_neg_distrib] at h2
  exact le_antisymm h1 (neg_le_neg_iff.1 h2)

end Graph

/-- Exercise `x.divisible-quadrature` on `ℤ^d`, `d ≥ 1` (solution lines 2831-2859): for a finitely supported `σ` and a
discrete superharmonic `h`, a toppling of a finitely supported `μ` does not increase the total weight and the total
weight of `σ_∞` is at most that of `σ`; for a discrete harmonic `h` the last two are equal. -/
theorem divisible_quadrature {d : ℕ} (hd : 1 ≤ d) (σ : (Fin d → ℤ) → ℝ) (hσ : (Function.support σ).Finite) :
    (∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x ≤ 0) →
      (∀ μ : (Fin d → ℤ) → ℝ, (Function.support μ).Finite → ∀ x,
        ∑ᶠ y, h y * (zd d).divTopple μ x y ≤ ∑ᶠ y, h y * μ y) ∧
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → ∑ᶠ x, h x * (zd d).divFinal σ v x ≤ ∑ᶠ x, h x * σ x) ∧
    ∀ h : (Fin d → ℤ) → ℝ, (∀ x, (zd d).laplacian h x = 0) →
      ∀ v : ℕ → (Fin d → ℤ), IsThorough v → ∑ᶠ x, h x * (zd d).divFinal σ v x = ∑ᶠ x, h x * σ x := by
  haveI := zd_infinite d hd
  exact ⟨fun h hh => ⟨fun μ hμ x => weight_divTopple_le (zd d) (zd_isSimple d) (zd_isSymmetric d) h μ hμ x (hh x),
      fun v hv => weight_divFinal_le (zd d) (zd_isSimple d) (zd_isSymmetric d) (zd_isStronglyConnected d) σ hσ v hv h hh⟩,
    fun h hh v hv =>
      weight_divFinal_eq (zd d) (zd_isSimple d) (zd_isSymmetric d) (zd_isStronglyConnected d) σ hσ v hv h hh⟩

end LaplacianGrowth.DivisibleScaling.ExQuadrature
