import LaplacianGrowth.Divisible.LeastAction
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The constant configuration `2` does not stabilize

`chapter-divisible-sandpile.tex`, lines 1600-1614 (exercise `x.2explodes`, parts (a) and (c)), solution in
`chapter-solutions.tex`, lines 4602-4612 and 4632-4638. By the least action principle, if `σ ≡ 2` stabilized there
would be `f ≥ 0` with `Δf ≤ -1`; then each vertex `x` has a neighbour `y` with `f(y) ≤ f(x) - 1/deg(x)`, and choosing
such a neighbour repeatedly produces an infinite path along which `f` falls below `0` when the degrees are bounded
(a), or when the sum of `1/deg` diverges along every infinite path (c).
-/

open Filter

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- Solution lines 4603-4608: if `Δf(x) ≤ -1`, then `x` has a neighbour `y` with `f(y) ≤ f(x) - 1/deg(x)`. FILL:
otherwise each of the `deg(x)` terms of `Δf(x)` exceeds `-1/deg(x)`, and their sum exceeds `-1`. -/
theorem exists_adj_le_sub_inv_deg (f : V → ℝ) (x : V) (hdeg : 1 ≤ G.deg x) (hx : G.laplacian f x ≤ -1) :
    ∃ y, G.Adj x y ∧ f y ≤ f x - (G.deg x : ℝ)⁻¹ := by
  by_contra hcon
  have hpos : (0 : ℝ) < G.deg x := by exact_mod_cast hdeg
  have hlt : ∑ _i : Fin (G.deg x), (-(G.deg x : ℝ)⁻¹) < ∑ i : Fin (G.deg x), (f (G.head x i) - f x) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, hdeg⟩, Finset.mem_univ _⟩ fun i _ => by
      by_contra hi
      exact hcon ⟨G.head x i, ⟨i, rfl⟩, by linarith⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_neg, mul_inv_cancel₀ hpos.ne'] at hlt
  have hx' : ∑ i : Fin (G.deg x), (f (G.head x i) - f x) ≤ -1 := hx
  linarith

omit [DecidableEq V] in
/-- Solution lines 4609-4610 and 4633-4636: starting from `x₀` and choosing such a neighbour repeatedly produces an
infinite path `x₀, x₁, …` with `f(x_k) ≤ f(x₀) - ∑_{j < k} 1/deg(x_j)`. -/
theorem exists_descending_path (hdeg : ∀ x, 1 ≤ G.deg x) (f : V → ℝ) (hf : ∀ x, G.laplacian f x ≤ -1) (x₀ : V) :
    ∃ p : ℕ → V, p 0 = x₀ ∧ (∀ k, G.Adj (p k) (p (k + 1))) ∧
      (∀ k, f (p (k + 1)) ≤ f (p k) - (G.deg (p k) : ℝ)⁻¹) ∧
      ∀ k, f (p k) ≤ f x₀ - ∑ j ∈ Finset.range k, (G.deg (p j) : ℝ)⁻¹ := by
  choose next hadj hle using fun x => G.exists_adj_le_sub_inv_deg f x (hdeg x) (hf x)
  have hsucc : ∀ k, next^[k + 1] x₀ = next (next^[k] x₀) := fun k => Function.iterate_succ_apply' next k x₀
  have hstep : ∀ k, f (next^[k + 1] x₀) ≤ f (next^[k] x₀) - (G.deg (next^[k] x₀) : ℝ)⁻¹ := fun k => by
    rw [hsucc]
    exact hle _
  refine ⟨fun k => next^[k] x₀, rfl, fun k => ?_, hstep, fun k => ?_⟩
  · show G.Adj (next^[k] x₀) (next^[k + 1] x₀)
    rw [hsucc]
    exact hadj _
  · induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have := hstep k
      show f (next^[k + 1] x₀) ≤ f x₀ - (∑ j ∈ Finset.range k, (G.deg (next^[j] x₀) : ℝ)⁻¹
        + (G.deg (next^[k] x₀) : ℝ)⁻¹)
      have ih' : f (next^[k] x₀) ≤ f x₀ - ∑ j ∈ Finset.range k, (G.deg (next^[j] x₀) : ℝ)⁻¹ := ih
      linarith

omit [DecidableEq V] in
/-- The least action principle for `σ ≡ 2` (solution line 4602): a function of `𝓕_σ` has `Δf ≤ -1`. -/
theorem laplacian_le_neg_one_of_mem_divF_two (f : V → ℝ) (hf : f ∈ G.divF (fun _ => 2)) (x : V) :
    G.laplacian f x ≤ -1 := by
  have h : (2 : ℝ) + G.laplacian f x ≤ 1 := hf.2 x
  linarith

/-- Exercise `x.2explodes` (a), solution lines 4602-4612: if all degrees are at most `D`, the `k`th vertex of the path
has value at most `f(x₀) - k/D`, contradicting `f ≥ 0`; so `σ ≡ 2` does not stabilize. -/
theorem not_divStabilizes_two_of_deg_le [Nontrivial V] (hsimple : G.IsSimple) (hc : G.IsStronglyConnected) (D : ℕ)
    (hD : ∀ v, G.deg v ≤ D) : ¬ G.DivStabilizes (fun _ => 2) := by
  rw [G.divStabilizes_iff_nonempty hsimple hc]
  rintro ⟨f, hf⟩
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨x₀⟩ : Nonempty V := inferInstance
  obtain ⟨p, -, -, -, hp⟩ := G.exists_descending_path hdeg f (G.laplacian_le_neg_one_of_mem_divF_two f hf) x₀
  have hDpos : (0 : ℝ) < D := by
    have h1 := hdeg x₀
    have h2 := hD x₀
    exact_mod_cast (by omega : 0 < D)
  obtain ⟨k, hk⟩ := exists_nat_gt (f x₀ * D)
  have hterm : ∀ j ∈ Finset.range k, (D : ℝ)⁻¹ ≤ (G.deg (p j) : ℝ)⁻¹ := fun j _ =>
    inv_anti₀ (by exact_mod_cast hdeg (p j)) (by exact_mod_cast hD (p j))
  have hsum : (k : ℝ) * (D : ℝ)⁻¹ ≤ ∑ j ∈ Finset.range k, (G.deg (p j) : ℝ)⁻¹ := by
    have := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  have hlt : f x₀ < (k : ℝ) * (D : ℝ)⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hDpos]
    exact hk
  have h0 : 0 ≤ f (p k) := hf.1 (p k)
  have := hp k
  linarith

/-- Exercise `x.2explodes` (c), solution lines 4632-4638: the values of `f` decrease strictly along the path, so its
vertices form an infinite simple path; if the sum of `1/deg` diverges along every such path, this contradicts
`f ≥ 0`; so `σ ≡ 2` does not stabilize. -/
theorem not_divStabilizes_two_of_tendsto [Nontrivial V] (hsimple : G.IsSimple) (hc : G.IsStronglyConnected)
    (hpath : ∀ p : ℕ → V, Function.Injective p → (∀ k, G.Adj (p k) (p (k + 1))) →
      Tendsto (fun n => ∑ k ∈ Finset.range n, (G.deg (p k) : ℝ)⁻¹) atTop atTop) :
    ¬ G.DivStabilizes (fun _ => 2) := by
  rw [G.divStabilizes_iff_nonempty hsimple hc]
  rintro ⟨f, hf⟩
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨x₀⟩ : Nonempty V := inferInstance
  obtain ⟨p, -, hadj, hstep, hp⟩ :=
    G.exists_descending_path hdeg f (G.laplacian_le_neg_one_of_mem_divF_two f hf) x₀
  have hanti : StrictAnti (fun k => f (p k)) := strictAnti_nat_of_succ_lt fun k => by
    have hpos : (0 : ℝ) < (G.deg (p k) : ℝ)⁻¹ := inv_pos.2 (by exact_mod_cast hdeg (p k))
    have := hstep k
    show f (p (k + 1)) < f (p k)
    linarith
  have hinj : Function.Injective p := fun a b hab => hanti.injective (congrArg f hab)
  obtain ⟨k, hk⟩ := ((tendsto_atTop.1 (hpath p hinj hadj)) (f x₀ + 1)).exists
  have h0 : 0 ≤ f (p k) := hf.1 (p k)
  have := hp k
  linarith

end LaplacianGrowth.Digraph
