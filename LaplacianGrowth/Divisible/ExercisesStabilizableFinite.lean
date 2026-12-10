import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Potential.FiniteMaximum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Lattice

/-!
# Stabilizable configurations on a finite graph

`chapter-divisible-sandpile.tex`, lines 1545-1558 (exercise `x.finite-stabilizable`), solution in
`chapter-solutions.tex`, lines 4496-4522: on a finite connected graph with at least two vertices, `σ` stabilizes if and
only if `∑_v σ(v) ≤ |V|`.

The solution: if `σ` stabilizes, the least action principle gives `f ≥ 0` with `σ + Δf ≤ 1`, and `∑_v Δf(v) = 0`.
Conversely, the kernel of the Laplacian consists of the constant functions (the maximum principle
`l.finite-graph-maximum`, library `exists_mem_outerBoundary_le`), the Laplacian is
self-adjoint, so its image is the functions with sum zero; solve `Δf = 1 - σ - c` and add a constant.
-/

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Solution lines 4498-4499: pairing the two orientations of each edge gives `∑_v Δf(v) = 0`. This is summation by
parts (`finsum_laplacian_mul_eq`) against the constant `1`, whose Laplacian vanishes. -/
theorem sum_laplacian_eq_zero [Fintype V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (f : V → ℝ) :
    ∑ v, G.laplacian f v = 0 := by
  have h := G.finsum_laplacian_mul_eq hsimple hsymm f (fun _ => 1) (Set.toFinite _)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
  have h1 : ∀ x, G.laplacian (fun _ => (1 : ℝ)) x = 0 := fun x => by simp [laplacian]
  simpa [h1] using h

/-- Solution lines 4497-4503: if `f ≥ 0` and `σ + Δf ≤ 1`, summing over `V` gives `∑_v σ(v) ≤ |V|`. -/
theorem sum_le_card_of_mem_divF [Fintype V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (σ f : V → ℝ)
    (hf : f ∈ G.divF σ) : ∑ v, σ v ≤ (Fintype.card V : ℝ) := by
  have h : ∑ v, (σ v + G.laplacian f v) ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum fun v _ => hf.2 v
  rw [Finset.sum_add_distrib, G.sum_laplacian_eq_zero hsimple hsymm f, add_zero] at h
  simpa using h

omit [DecidableEq V] in
/-- Solution lines 4511-4512: since `G` is finite and connected, by the maximum principle the kernel of the Laplacian
consists of the constant functions. The maximum principle is `l.finite-graph-maximum`
(`exists_mem_outerBoundary_le`), applied to `A = V ∖ {z}` for each `z`: its outer boundary is contained in `{z}`, so
`f x ≤ f z` for every `x`, and `z` is arbitrary. -/
theorem eq_of_laplacian_eq_zero [Finite V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (f : V → ℝ) (hf : G.laplacian f = 0) (x y : V) : f x = f y := by
  have hle : ∀ x z : V, f x ≤ f z := by
    intro x z
    by_cases hxz : x = z
    · exact le_of_eq (congrArg f hxz)
    · have hx : x ∈ ({z}ᶜ : Set V) := hxz
      have hprop : ({z}ᶜ : Set V) ≠ Set.univ := by
        intro h
        have hz : z ∈ ({z}ᶜ : Set V) := by
          rw [h]
          exact Set.mem_univ z
        exact hz rfl
      have hsub : ∀ w ∈ ({z}ᶜ : Set V), 0 ≤ G.laplacian f w := fun w _ => le_of_eq (congrFun hf w).symm
      obtain ⟨w, hw, hfw⟩ := G.exists_mem_outerBoundary_le hsimple hsymm hc ({z}ᶜ : Set V) (Set.toFinite _)
        ⟨x, hx⟩ hprop f hsub x hx
      have hwz : w = z := by
        have hw' : w ∉ ({z}ᶜ : Set V) := hw.1
        simpa using hw'
      rw [← hwz]
      exact hfw
  exact le_antisymm (hle x y) (hle y x)

/-- The Laplacian as a linear map of `ℝ^V`. -/
noncomputable def laplacianLin : (V → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun := G.laplacian
  map_add' := G.laplacian_add
  map_smul' := G.laplacian_smul

omit [DecidableEq V] in
/-- Solution lines 4511-4512 in terms of dimension: the kernel of the Laplacian, being the constants, has dimension at
most one. -/
theorem finrank_ker_laplacianLin_le_one [Finite V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) : Module.finrank ℝ (LinearMap.ker G.laplacianLin) ≤ 1 := by
  obtain ⟨x0⟩ : Nonempty V := inferInstance
  have hle : LinearMap.ker G.laplacianLin ≤ Submodule.span ℝ {(1 : V → ℝ)} := by
    intro f hf
    have hf' : G.laplacian f = 0 := LinearMap.mem_ker.1 hf
    rw [Submodule.mem_span_singleton]
    refine ⟨f x0, funext fun y => ?_⟩
    rw [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact G.eq_of_laplacian_eq_zero hsimple hsymm hc f hf' x0 y
  have hne : (1 : V → ℝ) ≠ 0 := fun h => one_ne_zero (congrFun h x0)
  calc Module.finrank ℝ (LinearMap.ker G.laplacianLin)
      ≤ Module.finrank ℝ (Submodule.span ℝ {(1 : V → ℝ)}) := Submodule.finrank_mono hle
    _ = 1 := finrank_span_singleton hne

/-- Solution lines 4512-4515: the Laplacian is self-adjoint on `ℝ^V`, so its image is the orthogonal complement of
the constants, namely the functions with sum zero; so `Δf = g` can be solved when `∑_v g(v) = 0`. The image is
orthogonal to the constants by `sum_laplacian_eq_zero`, and it is the whole orthogonal complement by counting
dimensions (the kernel has dimension at most one). -/
theorem exists_laplacian_eq_of_sum_eq_zero [Fintype V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (g : V → ℝ) (hg : ∑ v, g v = 0) : ∃ f, G.laplacian f = g := by
  let S : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ v, f v
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.mul_sum] }
  have hrange : LinearMap.range G.laplacianLin ≤ LinearMap.ker S := by
    rintro _ ⟨f, rfl⟩
    exact LinearMap.mem_ker.2 (G.sum_laplacian_eq_zero hsimple hsymm f)
  have hS : LinearMap.range S = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    obtain ⟨x0⟩ : Nonempty V := inferInstance
    refine ⟨Pi.single x0 c, ?_⟩
    show ∑ v, (Pi.single x0 c : V → ℝ) v = c
    simp
  have h1 := G.laplacianLin.finrank_range_add_finrank_ker
  have h2 := S.finrank_range_add_finrank_ker
  have h3 : Module.finrank ℝ (LinearMap.range S) = 1 := by rw [hS, finrank_top, Module.finrank_self]
  have h4 := G.finrank_ker_laplacianLin_le_one hsimple hsymm hc
  have heq : LinearMap.range G.laplacianLin = LinearMap.ker S :=
    Submodule.eq_of_le_of_finrank_le hrange (by omega)
  have hmem : g ∈ LinearMap.range G.laplacianLin := by
    rw [heq]
    exact LinearMap.mem_ker.2 hg
  obtain ⟨f, hf⟩ := hmem
  exact ⟨f, hf⟩

/-- Solution lines 4505-4521: if `∑_v σ(v) ≤ |V|`, let `c = 1 - |V|⁻¹ ∑_v σ(v) ≥ 0`, so that `1 - σ - c` has sum
zero; solve `Δf = 1 - σ - c` and add a constant to make `f ≥ 0`, while `σ + Δf = 1 - c ≤ 1`. So `𝓕_σ` is
nonempty. -/
theorem divF_nonempty_of_sum_le_card [Fintype V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) (hσ : ∑ v, σ v ≤ (Fintype.card V : ℝ)) : (G.divF σ).Nonempty := by
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.2 Fintype.card_pos
  have hn' : (Fintype.card V : ℝ) ≠ 0 := hn.ne'
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℝ, 0 ≤ c ∧ c = 1 - (∑ v, σ v) / Fintype.card V :=
    ⟨_, by rw [sub_nonneg, div_le_one hn]; exact hσ, rfl⟩
  have hkey : (Fintype.card V : ℝ) * c = Fintype.card V - ∑ v, σ v := by
    have hdiv : (∑ v, σ v) / (Fintype.card V : ℝ) * Fintype.card V = ∑ v, σ v := by field_simp
    rw [hcdef]
    linear_combination (-1 : ℝ) * hdiv
  have hsum : ∑ v, (1 - σ v - c) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, hkey]
    ring
  obtain ⟨f0, hf0⟩ := G.exists_laplacian_eq_of_sum_eq_zero hsimple hsymm hc (fun v => 1 - σ v - c) hsum
  obtain ⟨xm, hxm⟩ := Finite.exists_min f0
  refine ⟨fun v => f0 v - f0 xm, ⟨fun v => ?_, fun v => ?_⟩⟩
  · show (0 : ℝ) ≤ f0 v - f0 xm
    exact sub_nonneg.2 (hxm v)
  · have hlap : G.laplacian (fun w => f0 w - f0 xm) v = G.laplacian f0 v := by simp [laplacian]
    have hv : G.laplacian f0 v = 1 - σ v - c := congrFun hf0 v
    show σ v + G.laplacian (fun w => f0 w - f0 xm) v ≤ 1
    rw [hlap, hv]
    linarith

/-- Exercise `x.finite-stabilizable`: on a finite connected graph with at least two vertices, `σ` stabilizes if and
only if `∑_v σ(v) ≤ |V|`. Both directions go through the least action principle `divStabilizes_iff_nonempty`. -/
theorem divStabilizes_iff_sum_le_card [Fintype V] [Nontrivial V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hc : G.IsStronglyConnected) (σ : V → ℝ) : G.DivStabilizes σ ↔ ∑ v, σ v ≤ (Fintype.card V : ℝ) := by
  rw [G.divStabilizes_iff_nonempty hsimple hc σ]
  exact ⟨fun ⟨f, hf⟩ => G.sum_le_card_of_mem_divF hsimple hsymm σ f hf,
    fun h => G.divF_nonempty_of_sum_le_card hsimple hsymm hc σ h⟩

end LaplacianGrowth.Digraph
