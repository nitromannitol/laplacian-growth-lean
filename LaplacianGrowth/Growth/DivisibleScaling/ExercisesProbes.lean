import LaplacianGrowth.Divisible.HarmonicMass
import LaplacianGrowth.Divisible.OdometerSupport
import LaplacianGrowth.Divisible.Toppling
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Exercise `x.divsandprobes`: the least superharmonic majorant without the toppling dynamics

`chapter-divisible-zd-scaling.tex` (pin `65beea4`), lines 730-748; solution in `chapter-solutions.tex`, lines 2923-2956
(the line numbers in the docstrings below are lines of the solution). `𝓢_γ` is `G.superMajorants γ` and `s` is a
function with `s x = ⨅ φ : 𝓢_γ, φ x` (`eq:themajorant`).

* Lines 2924-2926: `𝓢_γ` is nonempty, so `s` is finite, `s ≥ γ` and `s ≤ φ` for `φ ∈ 𝓢_γ` (`bddBelow_range`,
  `majorant_le`, `le_majorant`).
* Lines 2926-2935: `deg(x) φ(x) ≥ ∑_{y∼x} φ(y) ≥ ∑_{y∼x} s(y)`, and the infimum over `φ` gives `Δs(x) ≤ 0`
  (`laplacian_majorant_le`).
* Lines 2936-2949: if `s(x) > γ(x)` and `Δs(x) < 0`, then `s - ε 1_{x}` (its Laplacian at `x`, at the neighbours of
  `x` and elsewhere: `laplacian_lowered_self`, `laplacian_lowered_adj`, `laplacian_lowered_other`) lies in `𝓢_γ` and is
  smaller than `s` at `x` (`lowered_mem`, `laplacian_majorant_eq_zero`).
* Lines 2951-2955: `σ_∞ = σ + Δs - Δγ = 1 + Δs` (`final_eq`, `divsandprobes`).
-/

namespace LaplacianGrowth.DivisibleScaling.ExProbes

open Digraph

variable {V : Type*} (G : Digraph V) {γ s : V → ℝ}

/-- Solution lines 2924-2925: the values `φ(x)`, `φ ∈ 𝓢_γ`, are bounded below by `γ(x)`. -/
theorem bddBelow_range (γ : V → ℝ) (x : V) :
    BddBelow (Set.range fun φ : G.superMajorants γ => (φ : V → ℝ) x) :=
  ⟨γ x, by
    rintro _ ⟨φ, rfl⟩
    exact φ.2.1 x⟩

/-- Solution line 2926: `φ ≥ s` for every `φ ∈ 𝓢_γ`. -/
theorem majorant_le (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) {φ : V → ℝ}
    (hφ : φ ∈ G.superMajorants γ) (x : V) : s x ≤ φ x := by
  rw [hs x]
  exact ciInf_le (bddBelow_range G γ x) ⟨φ, hφ⟩

/-- Solution lines 2924-2925: `𝓢_γ` is nonempty, so `s ≥ γ`. -/
theorem le_majorant (hne : (G.superMajorants γ).Nonempty)
    (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) (x : V) : γ x ≤ s x := by
  haveI : Nonempty (G.superMajorants γ) := hne.to_subtype
  rw [hs x]
  exact le_ciInf fun φ => φ.2.1 x

/-- Solution lines 2926-2935: for `φ ∈ 𝓢_γ`, `deg(x) φ(x) ≥ ∑_{y∼x} φ(y) ≥ ∑_{y∼x} s(y)`, and taking the infimum
over `φ` gives `Δs(x) ≤ 0`. -/
theorem laplacian_majorant_le (hne : (G.superMajorants γ).Nonempty)
    (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) (x : V) : G.laplacian s x ≤ 0 := by
  haveI : Nonempty (G.superMajorants γ) := hne.to_subtype
  have hφ : ∀ φ : G.superMajorants γ,
      ∑ i : Fin (G.deg x), s (G.head x i) ≤ G.deg x * (φ : V → ℝ) x := by
    intro φ
    have h1 : ∑ i : Fin (G.deg x), s (G.head x i) ≤ ∑ i : Fin (G.deg x), (φ : V → ℝ) (G.head x i) :=
      Finset.sum_le_sum fun i _ => majorant_le G hs φ.2 (G.head x i)
    have h2 : G.laplacian (φ : V → ℝ) x ≤ 0 := φ.2.2 x
    rw [laplacian_apply_eq] at h2
    linarith
  rcases Nat.eq_zero_or_pos (G.deg x) with h0 | hpos
  · exact (ExercisesGreenResistance.laplacian_of_deg_eq_zero G s h0).le
  · rw [laplacian_apply_eq]
    have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.2 hpos
    have h3 : (∑ i : Fin (G.deg x), s (G.head x i)) / G.deg x ≤ s x := by
      rw [hs x]
      refine le_ciInf fun φ => ?_
      rw [div_le_iff₀ hD, mul_comm]
      exact hφ φ
    rw [div_le_iff₀ hD] at h3
    linarith

/-- The Laplacian of `s - ε 1_{x}` at `y`: `Δs(y) - ε Δ1_{x}(y)`, with `Δ1_{x}(y) = adj(y, x) - [y = x] deg(x)`. -/
theorem laplacian_lowered [DecidableEq V] (s : V → ℝ) (x y : V) (ε : ℝ) :
    G.laplacian (s - ε • Pi.single x 1) y =
      G.laplacian s y - ε * ((G.adj y x : ℝ) - if y = x then (G.deg x : ℝ) else 0) := by
  rw [divHM_laplacian_sub, laplacian_smul, Pi.smul_apply, smul_eq_mul, divSupp_lap_single]

/-- Solution lines 2944-2945: the Laplacian of `s - ε 1_{x}` at `x` is `Δs(x) + ε deg(x)`. -/
theorem laplacian_lowered_self [DecidableEq V] (hsimple : G.IsSimple) (s : V → ℝ) (x : V) (ε : ℝ) :
    G.laplacian (s - ε • Pi.single x 1) x = G.laplacian s x + G.deg x * ε := by
  rw [laplacian_lowered, if_pos rfl, divSupp_adj_self G hsimple x, Nat.cast_zero]
  ring

/-- Solution lines 2945-2946: the Laplacian of `s - ε 1_{x}` at each neighbour of `x` is smaller than that of `s` by
`ε`. -/
theorem laplacian_lowered_adj [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (s : V → ℝ)
    {x y : V} (hxy : G.Adj x y) (ε : ℝ) : G.laplacian (s - ε • Pi.single x 1) y = G.laplacian s y - ε := by
  have hyx : y ≠ x := by
    obtain ⟨i, hi⟩ := hxy
    rw [← hi]
    exact hsimple.1 x i
  rw [laplacian_lowered, if_neg hyx, divSupp_adj_eq_one G hsimple ((hsymm x y).1 hxy), Nat.cast_one]
  ring

/-- Solution lines 2946-2947: the Laplacian of `s - ε 1_{x}` at every other vertex equals that of `s`. -/
theorem laplacian_lowered_other [DecidableEq V] (hsymm : G.IsSymmetric) (s : V → ℝ) {x y : V} (hyx : y ≠ x)
    (hxy : ¬ G.Adj x y) (ε : ℝ) : G.laplacian (s - ε • Pi.single x 1) y = G.laplacian s y := by
  rw [laplacian_lowered, if_neg hyx, divSupp_adj_eq_zero G y x fun h => hxy ((hsymm y x).1 h), Nat.cast_zero]
  ring

/-- Solution lines 2944-2947: for `0 ≤ ε ≤ s(x) - γ(x)` with `ε deg(x) ≤ -Δs(x)`, the function `s - ε 1_{x}` is at least
`γ`, its Laplacian at `x` is `Δs(x) + ε deg(x) ≤ 0`, its Laplacian at each neighbour of `x` is smaller than that of `s`
by `ε`, and its Laplacian at every other vertex equals that of `s`. So `s - ε 1_{x}` lies in `𝓢_γ`. -/
theorem lowered_mem [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hne : (G.superMajorants γ).Nonempty) (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) (x : V)
    {ε : ℝ} (hε : 0 ≤ ε) (hεγ : ε ≤ s x - γ x) (hεΔ : G.deg x * ε ≤ -G.laplacian s x) :
    s - ε • Pi.single x 1 ∈ G.superMajorants γ := by
  refine ⟨fun y => ?_, fun y => ?_⟩
  · show γ y ≤ (s - ε • Pi.single x 1 : V → ℝ) y
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hy : y = x
    · rw [hy, Pi.single_eq_same, mul_one]
      linarith
    · rw [Pi.single_eq_of_ne hy, mul_zero, sub_zero]
      exact le_majorant G hne hs y
  · show G.laplacian (s - ε • Pi.single x 1) y ≤ 0
    by_cases hy : y = x
    · rw [hy, laplacian_lowered_self G hsimple]
      linarith
    · by_cases hxy : G.Adj x y
      · rw [laplacian_lowered_adj G hsimple hsymm s hxy]
        linarith [laplacian_majorant_le G hne hs y]
      · rw [laplacian_lowered_other G hsymm s hy hxy]
        exact laplacian_majorant_le G hne hs y

/-- Solution lines 2935-2948: if `s(x) > γ(x)` and `Δs(x) < 0`, then with
`ε = min {s(x) - γ(x), -Δs(x)/deg(x)} > 0` the function `s - ε 1_{x}` lies in `𝓢_γ` and is smaller than `s` at `x`,
contradicting the definition of `s`. Hence `Δs(x) = 0` whenever `s(x) > γ(x)`. -/
theorem laplacian_majorant_eq_zero [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric)
    (hne : (G.superMajorants γ).Nonempty) (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) (x : V)
    (hx : γ x < s x) : G.laplacian s x = 0 := by
  by_contra hne0
  have hneg : G.laplacian s x < 0 := lt_of_le_of_ne (laplacian_majorant_le G hne hs x) hne0
  have hpos : 0 < G.deg x := by
    rcases Nat.eq_zero_or_pos (G.deg x) with h0 | hpos
    · exact absurd (ExercisesGreenResistance.laplacian_of_deg_eq_zero G s h0) hne0
    · exact hpos
  have hD : (0 : ℝ) < G.deg x := Nat.cast_pos.2 hpos
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (s x - γ x) (-G.laplacian s x / G.deg x) := ⟨_, rfl⟩
  have hεpos : 0 < ε := by
    rw [hε]
    exact lt_min (by linarith) (div_pos (by linarith) hD)
  have hεγ : ε ≤ s x - γ x := by rw [hε]; exact min_le_left _ _
  have hεΔ : G.deg x * ε ≤ -G.laplacian s x := by
    have h1 : ε ≤ -G.laplacian s x / G.deg x := by rw [hε]; exact min_le_right _ _
    rw [le_div_iff₀ hD] at h1
    linarith
  have hmem := lowered_mem G hsimple hsymm hne hs x hεpos.le hεγ hεΔ
  have h2 : s x ≤ (s - ε • Pi.single x 1 : V → ℝ) x := majorant_le G hs hmem x
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h2
  linarith

/-- Solution lines 2951-2952: since `Δγ = σ - 1`, `σ_∞ = σ + Δs - Δγ = 1 + Δs`. -/
theorem final_eq [DecidableEq V] {σ : V → ℝ} (hγ : G.laplacian γ = σ - 1) (s : V → ℝ) (x : V) :
    σ x + G.laplacian (s - γ) x = 1 + G.laplacian s x := by
  have h1 : G.laplacian γ x = σ x - 1 := by rw [hγ]; rfl
  rw [divHM_laplacian_sub, h1]
  ring

/-- Exercise `x.divsandprobes` (solution lines 2923-2956): (a) `s` is superharmonic and `Δs(x) = 0` whenever
`s(x) > γ(x)`; (b) `σ_∞ = σ + Δ(s - γ) ≤ 1`, with equality on `{s - γ > 0}`. -/
theorem divsandprobes [DecidableEq V] (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) {σ : V → ℝ} (hγ : G.laplacian γ = σ - 1)
    (hne : (G.superMajorants γ).Nonempty) (hs : ∀ x, s x = ⨅ φ : G.superMajorants γ, (φ : V → ℝ) x) :
    ((∀ x, G.laplacian s x ≤ 0) ∧ ∀ x, γ x < s x → G.laplacian s x = 0) ∧
      ((∀ x, σ x + G.laplacian (s - γ) x ≤ 1) ∧ ∀ x, 0 < (s - γ) x → σ x + G.laplacian (s - γ) x = 1) := by
  refine ⟨⟨laplacian_majorant_le G hne hs, laplacian_majorant_eq_zero G hsimple hsymm hne hs⟩, fun x => ?_, fun x hx => ?_⟩
  · rw [final_eq G hγ s x]
    linarith [laplacian_majorant_le G hne hs x]
  · have hx' : γ x < s x := by
      have : 0 < s x - γ x := hx
      linarith
    rw [final_eq G hγ s x, laplacian_majorant_eq_zero G hsimple hsymm hne hs x hx', add_zero]

end LaplacianGrowth.DivisibleScaling.ExProbes
