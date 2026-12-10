import LaplacianGrowth.Divisible.Procedure

/-!
# The procedure of `E.nest`: toppling in nested volumes

`chapter-divisible-sandpile.tex` (book pin `65beea4`), `E.nest`, lines 441-455. The example defines a toppling
procedure by a displayed formula; it is written here as `Nest.insideOdometer` (the rounds of parallel toppling inside a
set `A`, lines 444-447 and 453-455), `Nest.stageOdometer` (the odometer at the integer times, line 450) and
`Nest.nestProc` (the procedure, lines 441-451). These are the objects of the statement `E_nest`
(`Book/Statements/DivisibleSandpileExamples.lean`). The lemmas at the end are sanity instances of the definitions.
-/

universe u

open scoped ENNReal NNReal

namespace LaplacianGrowth.Digraph.Nest

variable {V : Type u} [DecidableEq V] (G : Digraph V)

/-- `E.nest` (65beea4 lines 444-447 and 453-455), toppling in parallel inside `A`: the odometer after `k` rounds
started from the odometer `w`, `W_0 = w` and `W_{k+1}(v) = W_k(v) + (σ^W_k(v) - 1)_+ 1_A(v) / deg v` with
`σ^W_k = σ + ΔW_k`. -/
noncomputable def insideOdometer (A : Set V) (σ w : V → ℝ) : ℕ → V → ℝ
  | 0 => w
  | k + 1 => fun v => insideOdometer A σ w k v +
      A.indicator (fun x => max (σ x + G.laplacian (insideOdometer A σ w k) x - 1) 0 / G.deg x) v

/-- `E.nest` (65beea4 line 450): the odometer `U_n^σ = lim_k U^σ_{n-1/k}` at the integer time `n`, with `U_0 = 0`;
between times `n` and `n + 1` the rounds are inside `V_{n+1}`, started from `U_n`. The limit of the increasing sequence
is written as a supremum (value `0` if the sequence is unbounded, which `E.nest` excludes). -/
noncomputable def stageOdometer (Vn : ℕ → Set V) (σ : V → ℝ) : ℕ → V → ℝ
  | 0 => 0
  | n + 1 => fun v => ⨆ k, insideOdometer G (Vn (n + 1)) σ (stageOdometer Vn σ n) k v

/-- `E.nest` (65beea4 lines 441-451), toppling in nested volumes `V_1 ⊂ V_2 ⊂ ⋯` (`V_n = Vn n`; `Vn 0` is not used):
for `n - 1 ≤ t < n`, with `j ≥ 1` such that `n - 1/j ≤ t < n - 1/(j+1)`, the odometer `U_t` is `U_{n-1/j}`, that is
`j - 1` rounds inside `V_n` started from `U_{n-1}`; here `n - 1 = ⌊t⌋` and `j = ⌊1/(1 - (t - ⌊t⌋))⌋`. -/
noncomputable def nestProc (Vn : ℕ → Set V) : ℝ≥0 → V → (V → ℝ) → ℝ := fun t v σ =>
  insideOdometer G (Vn (⌊t⌋₊ + 1)) σ (stageOdometer G Vn σ ⌊t⌋₊) (⌊(1 - Int.fract (t : ℝ))⁻¹⌋₊ - 1) v

/-! ### Sanity instances -/

omit [DecidableEq V] in
/-- At time `0` the odometer of toppling in nested volumes is `0`. -/
theorem nestProc_zero (Vn : ℕ → Set V) (σ : V → ℝ) (v : V) : nestProc G Vn 0 v σ = 0 := by
  simp [nestProc, insideOdometer, stageOdometer]

end LaplacianGrowth.Digraph.Nest
