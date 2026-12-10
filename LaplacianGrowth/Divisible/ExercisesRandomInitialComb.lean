import LaplacianGrowth.Divisible.RandomInitial
import LaplacianGrowth.Graph.Laplacian
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Probability.ProductMeasure

/-!
# The comb (`chapter-divisible-sandpile.tex`, exercise `x.comb`, book pin `65beea4`)

The comb `𝒞` of `x.comb` (lines 1802-1812): vertex set `ℤ^2`, read as `ℤ × ℤ`, with edges `(x, 0) ∼ (x ± 1, 0)` and
`(x, y) ∼ (x, y ± 1)`. As a `Digraph`, the out-edges of `(x, 0)` go to `(x + 1, 0)`, `(x - 1, 0)`, `(x, 1)`, `(x, -1)`
(degree `4`) and those of `(x, y)`, `y ≠ 0`, to `(x, y + 1)`, `(x, y - 1)` (degree `2`).

The solution of `x.comb` (`chapter-solutions.tex` lines 5020-5033), for i.i.d. masses `σ(v)` of law `ν` with mean `μ`
and `q = E[(σ(v) - 1)_+]`:

* `E U_1^σ(v) = q/deg(v)` and `E σ(v) = μ` (`integral_U`, `integral_coord`), from the marginals of the product law;
* `E σ^U_1(v) = μ + ∑_{w ∼ v} (q/deg(w) - q/deg(v))`, the mass received minus the mass emitted (`integral_sigmaU`);
* the three cases (`integral_sigmaU_spine`, `integral_sigmaU_one`, `integral_sigmaU_neg_one`, `integral_sigmaU_far`):
  at `(x, 0)` the change is `2(q/4) + 2(q/2) - 4(q/4) = q/2`, at `(x, ±1)` it is `q/4 + q/2 - 2(q/2) = -q/4`, farther
  along a tooth it is `q - q = 0`;
* part (b): at a spine vertex `E σ^U_1 = μ + q/2 ≠ μ` and `E σ^U_1/4 = μ/4 + q/8 ≠ μ/4` since `q > 0`
  (`exists_ne`).
-/

open MeasureTheory

namespace LaplacianGrowth

/-- The out-neighbours of a vertex of the comb, in order: `(x ± 1, 0)`, `(x, ±1)` on the spine, `(x, y ± 1)` on a tooth. -/
def combNbrs (v : ℤ × ℤ) : List (ℤ × ℤ) :=
  if v.2 = 0 then [(v.1 + 1, 0), (v.1 - 1, 0), (v.1, 1), (v.1, -1)] else [(v.1, v.2 + 1), (v.1, v.2 - 1)]

/-- The comb `𝒞` of `x.comb` (lines 1802-1812) as a digraph on `ℤ × ℤ`: one out-edge to each neighbour. -/
def combGraph : Digraph (ℤ × ℤ) where
  deg v := (combNbrs v).length
  head v i := (combNbrs v)[i.1]

/-- Sanity: the spine vertices `(x, 0)` have degree `4` (line 1812). -/
theorem combGraph_deg_spine (x : ℤ) : combGraph.deg (x, 0) = 4 := by
  simp [combGraph, combNbrs]

/-- Sanity: the tooth vertices `(x, y)`, `y ≠ 0`, have degree `2` (lines 1812-1813). -/
theorem combGraph_deg_tooth (x : ℤ) {y : ℤ} (hy : y ≠ 0) : combGraph.deg (x, y) = 2 := by
  simp [combGraph, combNbrs, hy]

namespace ExercisesRandomInitialComb

variable (ν : Measure ℝ) [IsProbabilityMeasure ν]

/-- `U_1^σ(v) = (σ(v) - 1)_+/deg(v)`, the first round of parallel toppling (line 1824). -/
noncomputable def U (σ : ℤ × ℤ → ℝ) (v : ℤ × ℤ) : ℝ := max (σ v - 1) 0 / combGraph.deg v

/-- `σ^U_1 = σ + ΔU_1^σ` (line 1823). -/
noncomputable def sigmaU (σ : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ := σ + combGraph.laplacian (U σ)

/-- Under the product law, `σ(v)` has law `ν`: `E f(σ(v)) = ∫ f dν`. -/
theorem integral_comp_coord (f : ℝ → ℝ) (hf : Measurable f) (v : ℤ × ℤ) :
    ∫ σ, f (σ v) ∂iidLaw (ℤ × ℤ) ν = ∫ s, f s ∂ν := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ => ν) v).map_eq
  rw [iidLaw, ← integral_map (measurable_pi_apply v).aemeasurable hf.aestronglyMeasurable]
  exact congrArg (fun m => ∫ s, f s ∂m) h

/-- Under the product law, `f(σ(v))` is integrable when `f` is `ν`-integrable. -/
theorem integrable_comp_coord {f : ℝ → ℝ} (hf : Measurable f) (hfi : Integrable f ν) (v : ℤ × ℤ) :
    Integrable (fun σ => f (σ v)) (iidLaw (ℤ × ℤ) ν) := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℤ × ℤ => ν) v).map_eq
  have hfi' : Integrable f ((iidLaw (ℤ × ℤ) ν).map (Function.eval v)) := by rw [iidLaw, h]; exact hfi
  exact (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply v).aemeasurable).1 hfi'

theorem measurable_posPart_sub_one : Measurable fun s : ℝ => max (s - 1) 0 :=
  (measurable_id.sub_const 1).max measurable_const

/-- `E U_1^σ(v) = q/deg(v)` (solution line 5021). -/
theorem integral_U (v : ℤ × ℤ) :
    ∫ σ, U σ v ∂iidLaw (ℤ × ℤ) ν = (∫ s, max (s - 1) 0 ∂ν) / combGraph.deg v := by
  rw [← integral_comp_coord ν _ measurable_posPart_sub_one v, ← integral_div]
  rfl

theorem integrable_U (hν : Integrable id ν) (v : ℤ × ℤ) : Integrable (fun σ => U σ v) (iidLaw (ℤ × ℤ) ν) := by
  have hq : Integrable (fun s : ℝ => max (s - 1) 0) ν :=
    ((hν.sub (integrable_const 1)).sup (integrable_const 0)).congr (ae_of_all _ fun s => rfl)
  exact (integrable_comp_coord ν measurable_posPart_sub_one hq v).div_const _

/-- `E σ^U_1(v) = μ + ∑_{w ∼ v} (q/deg(w) - q/deg(v))` (solution lines 5021-5026): the expected mass received from
the neighbours minus the expected mass emitted. -/
theorem integral_sigmaU (hν : Integrable id ν) (v : ℤ × ℤ) :
    ∫ σ, sigmaU σ v ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) + ∑ i : Fin (combGraph.deg v),
      ((∫ s, max (s - 1) 0 ∂ν) / combGraph.deg (combGraph.head v i) - (∫ s, max (s - 1) 0 ∂ν) / combGraph.deg v) := by
  have hc : Integrable (fun σ : ℤ × ℤ → ℝ => σ v) (iidLaw (ℤ × ℤ) ν) :=
    integrable_comp_coord ν measurable_id hν v
  have hi : ∀ i : Fin (combGraph.deg v),
      Integrable (fun σ => U σ (combGraph.head v i) - U σ v) (iidLaw (ℤ × ℤ) ν) := fun i =>
    (integrable_U ν hν _).sub (integrable_U ν hν v)
  simp only [sigmaU, Pi.add_apply, Digraph.laplacian]
  rw [integral_add hc (integrable_finsetSum _ fun i _ => hi i), integral_finsetSum _ fun i _ => hi i]
  congr 1
  · exact integral_comp_coord ν id measurable_id v
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_sub (integrable_U ν hν _) (integrable_U ν hν v), integral_U, integral_U]

theorem integrable_sigmaU (hν : Integrable id ν) (v : ℤ × ℤ) :
    Integrable (fun σ => sigmaU σ v) (iidLaw (ℤ × ℤ) ν) := by
  simp only [sigmaU, Pi.add_apply, Digraph.laplacian]
  exact (integrable_comp_coord ν measurable_id hν v).add
    (integrable_finsetSum _ fun i _ => (integrable_U ν hν _).sub (integrable_U ν hν v))

/-- `E σ^U_1(v)` as a sum over the listed neighbours of `v`. -/
theorem integral_sigmaU_list (hν : Integrable id ν) (v : ℤ × ℤ) :
    ∫ σ, sigmaU σ v ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) + ((combNbrs v).map fun w =>
      (∫ s, max (s - 1) 0 ∂ν) / (combGraph.deg w : ℝ) - (∫ s, max (s - 1) 0 ∂ν) / combGraph.deg v).sum := by
  rw [integral_sigmaU ν hν v]
  congr 1
  exact Fin.sum_univ_fun_getElem (combNbrs v) fun w =>
    (∫ s, max (s - 1) 0 ∂ν) / (combGraph.deg w : ℝ) - (∫ s, max (s - 1) 0 ∂ν) / combGraph.deg v

/-- At a spine vertex `E σ^U_1(x, 0) = μ + q/2` (solution lines 5022-5024). -/
theorem integral_sigmaU_spine (hν : Integrable id ν) (x : ℤ) :
    ∫ σ, sigmaU σ (x, 0) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) + (∫ s, max (s - 1) 0 ∂ν) / 2 := by
  have hn : combNbrs (x, 0) = [(x + 1, 0), (x - 1, 0), (x, 1), (x, -1)] := by simp [combNbrs]
  rw [integral_sigmaU_list ν hν, hn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, combGraph_deg_spine,
    combGraph_deg_tooth x one_ne_zero, combGraph_deg_tooth x (show (-1 : ℤ) ≠ 0 by norm_num)]
  push_cast
  ring

/-- At `(x, 1)`, `E σ^U_1(x, 1) = μ - q/4` (solution lines 5024-5026). -/
theorem integral_sigmaU_one (hν : Integrable id ν) (x : ℤ) :
    ∫ σ, sigmaU σ (x, 1) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) - (∫ s, max (s - 1) 0 ∂ν) / 4 := by
  have hn : combNbrs (x, 1) = [(x, 2), (x, 0)] := by simp [combNbrs]
  rw [integral_sigmaU_list ν hν, hn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, combGraph_deg_spine,
    combGraph_deg_tooth x one_ne_zero, combGraph_deg_tooth x (show (2 : ℤ) ≠ 0 by norm_num)]
  push_cast
  ring

/-- At `(x, -1)`, `E σ^U_1(x, -1) = μ - q/4` (solution lines 5024-5026). -/
theorem integral_sigmaU_neg_one (hν : Integrable id ν) (x : ℤ) :
    ∫ σ, sigmaU σ (x, -1) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) - (∫ s, max (s - 1) 0 ∂ν) / 4 := by
  have hn : combNbrs (x, -1) = [(x, 0), (x, -2)] := by simp [combNbrs]
  rw [integral_sigmaU_list ν hν, hn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, combGraph_deg_spine,
    combGraph_deg_tooth x (show (-1 : ℤ) ≠ 0 by norm_num), combGraph_deg_tooth x (show (-2 : ℤ) ≠ 0 by norm_num)]
  push_cast
  ring

/-- Farther along a tooth, `|y| ≥ 2`, `E σ^U_1(x, y) = μ` (solution lines 5026-5027). -/
theorem integral_sigmaU_far (hν : Integrable id ν) (x : ℤ) {y : ℤ} (hy : 2 ≤ |y|) :
    ∫ σ, sigmaU σ (x, y) ∂iidLaw (ℤ × ℤ) ν = ∫ s, s ∂ν := by
  have hy' : y ≤ -2 ∨ 2 ≤ y := le_abs'.1 hy
  have h0 : y ≠ 0 := by omega
  have h1 : y + 1 ≠ 0 := by omega
  have h2 : y - 1 ≠ 0 := by omega
  have hn : combNbrs (x, y) = [(x, y + 1), (x, y - 1)] := by simp [combNbrs, h0]
  rw [integral_sigmaU_list ν hν, hn]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, combGraph_deg_tooth x h0,
    combGraph_deg_tooth x h1, combGraph_deg_tooth x h2]
  ring

/-- Part (b) (solution lines 5029-5032): at the spine vertex `(0, 0)`, `E σ^U_1 = μ + q/2 ≠ μ = E σ` and
`E σ^U_1/4 = μ/4 + q/8 ≠ μ/4 = E σ/4`, since `q > 0`. -/
theorem exists_ne (hν : Integrable id ν) (hq : 0 < ∫ s, max (s - 1) 0 ∂ν) :
    (∃ v, ∫ σ, sigmaU σ v ∂iidLaw (ℤ × ℤ) ν ≠ ∫ σ, σ v ∂iidLaw (ℤ × ℤ) ν) ∧
      ∃ v, ∫ σ, sigmaU σ v / combGraph.deg v ∂iidLaw (ℤ × ℤ) ν ≠
        ∫ σ, σ v / combGraph.deg v ∂iidLaw (ℤ × ℤ) ν := by
  have hc : ∫ σ, σ (0, 0) ∂iidLaw (ℤ × ℤ) ν = ∫ s, s ∂ν := integral_comp_coord ν id measurable_id (0, 0)
  have hs := integral_sigmaU_spine ν hν 0
  refine ⟨⟨(0, 0), ?_⟩, ⟨(0, 0), ?_⟩⟩
  · rw [hs, hc]
    intro h
    linarith
  · rw [integral_div, integral_div, hs, hc, combGraph_deg_spine]
    intro h
    push_cast at h
    linarith

/-- `x.comb` (solution lines 5020-5033), parts (a) and (b), with the integrability of every `σ^U_1(v)`. -/
theorem comb (hν : Integrable id ν) (hq : 0 < ∫ s, max (s - 1) 0 ∂ν) :
    (∀ v, Integrable (fun σ => sigmaU σ v) (iidLaw (ℤ × ℤ) ν)) ∧
      ((∀ x : ℤ, ∫ σ, sigmaU σ (x, 0) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) + (∫ s, max (s - 1) 0 ∂ν) / 2 ∧
          ∫ σ, sigmaU σ (x, 1) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) - (∫ s, max (s - 1) 0 ∂ν) / 4 ∧
          ∫ σ, sigmaU σ (x, -1) ∂iidLaw (ℤ × ℤ) ν = (∫ s, s ∂ν) - (∫ s, max (s - 1) 0 ∂ν) / 4) ∧
        ∀ x y : ℤ, 2 ≤ |y| → ∫ σ, sigmaU σ (x, y) ∂iidLaw (ℤ × ℤ) ν = ∫ s, s ∂ν) ∧
      (∃ v, ∫ σ, sigmaU σ v ∂iidLaw (ℤ × ℤ) ν ≠ ∫ σ, σ v ∂iidLaw (ℤ × ℤ) ν) ∧
        ∃ v, ∫ σ, sigmaU σ v / combGraph.deg v ∂iidLaw (ℤ × ℤ) ν ≠
          ∫ σ, σ v / combGraph.deg v ∂iidLaw (ℤ × ℤ) ν :=
  ⟨integrable_sigmaU ν hν, ⟨fun x => ⟨integral_sigmaU_spine ν hν x, integral_sigmaU_one ν hν x,
    integral_sigmaU_neg_one ν hν x⟩, fun x _ hy => integral_sigmaU_far ν hν x hy⟩, exists_ne ν hν hq⟩

end ExercisesRandomInitialComb

end LaplacianGrowth
