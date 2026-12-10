import LaplacianGrowth.Divisible.Procedure
import LaplacianGrowth.Rotor.Recurrence

/-!
# Identification statements: definitions of the divisible sandpile (book pin `65beea4`)

One `Prop` per definition row: the library declaration is the book's definition, written in the book's words. Rows
`d.def:stabilizable` (`divisible-foundations.tex`), `d.toppling`, the odometer of a toppling procedure, `d.defstab` and
`d.legal-toppling` (`chapter-divisible-sandpile.tex`). Standing assumptions (`divisible-foundations.tex` lines 4-5 for
the first row, `chapter-divisible-sandpile.tex` lines 9-11 for the other four rows, with the same content):
`G` undirected (simple and symmetric), locally finite (built into `Digraph`), connected, with at least two vertices.
The graph Laplacian `Δf(v) = ∑_{w ∼ v} (f(w) - f(v))` is `G.laplacian`, the degree `deg(v)` is `G.deg v`, the
neighbour relation `w ∼ v` is `G.Adj`, and `δ_x` is `Pi.single x 1`.
-/

open Filter Topology
open scoped ENNReal NNReal

universe u

namespace LaplacianGrowth.Book.Statement

open LaplacianGrowth Digraph

/-- `d.def:stabilizable` (`divisible-foundations.tex`, 65beea4 lines 105-111). Printed: "We say that a configuration
`σ` on `V` stabilizes (or is stabilizable) if there exists a thorough toppling sequence such that `u_∞(v) < ∞` for
all `v ∈ V`; otherwise we say that `σ` explodes." The objects are those of lines 28-81: the configurations
`σ_0 = σ`, `σ_k = σ_{k-1} + ((σ_{k-1}(v_k) - 1)_+ / deg(v_k)) Δδ_{v_k}` (eq. `defsigmak`, lines 32-36), the odometer
`u_k = ∑_{j=1}^k ((σ_{j-1}(v_j) - 1)_+ / deg(v_j)) δ_{v_j}` (lines 37-40), `u_k ↑ u_∞` (lines 72-74), and a
thorough sequence is one in which every vertex occurs infinitely often (lines 79-81).
Differences of form: the sequence is indexed from `0` (the book's `v_k` is `v (k - 1)`, so the recursion reads
`σ_{k+1}` from `σ_k` and `v k`); `u_∞(x) < ∞` is written as: `u_k(x)` converges to a real number as `k → ∞`. -/
def d_def_stabilizable : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ σ : V → ℝ, G.DivStabilizes σ ↔
      ∃ (v : ℕ → V) (σ' : ℕ → V → ℝ) (u : ℕ → V → ℝ),
        (∀ x : V, {k : ℕ | v k = x}.Infinite) ∧
        σ' 0 = σ ∧
        (∀ k x, σ' (k + 1) x =
          σ' k x + max (σ' k (v k) - 1) 0 / G.deg (v k) * G.laplacian (Pi.single (v k) 1) x) ∧
        (∀ k x, u k x =
          ∑ j ∈ Finset.range k, max (σ' j (v j) - 1) 0 / G.deg (v j) * (Pi.single (v j) 1 : V → ℝ) x) ∧
        ∀ x : V, ∃ c : ℝ, Tendsto (fun k => u k x) atTop (𝓝 c)

/-- `d.toppling` (`chapter-divisible-sandpile.tex`, 65beea4 lines 189-211). Printed: "Let `G = (V, E)` be a locally
finite connected graph. A toppling procedure is a Borel function `U : [0,∞) × V × ℝ^V → [0,∞)`. We write its value at
`(t, v, σ)` as `U_t^σ(v)`. We require that `U_0^σ(v) = 0` and that the following conditions hold for every `v ∈ V` and
`σ ∈ ℝ^V`. (i) The function `t ↦ U_t^σ(v)` is right-continuous and nondecreasing. (ii) If `0 ≤ s < r` and
`U_r^σ(v) > U_s^σ(v)`, then the function `t ↦ U_t^σ(v)` is discontinuous at a time in `(s, r]`. (iii) There do not
exist vertices `(v_i)_{i≥1}` and strictly decreasing times `(t_i)_{i≥1}` such that `t ↦ U_t^σ(v_i)` is discontinuous
at `t_i`; `v_{i+1} = v_i` or `v_{i+1} ∼ v_i`."
Differences of form: `U` is a real function of `(t, v, σ)` with `t ∈ ℝ≥0 = [0,∞)` and the condition `U ≥ 0` (the
codomain `[0,∞)`); Borel is measurability for the Borel σ-algebra of the product topology on `[0,∞) × V × ℝ^V`, `V`
discrete; the sequences `(v_i)`, `(t_i)` are indexed from `0`; the edge `v_i ∼ v_{i+1}` is `G.Adj (v_i) (v_{i+1})`
(the same relation as `G.Adj (v_{i+1}) (v_i)` for a symmetric graph). -/
def d_toppling : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U ↔
      (letI : TopologicalSpace V := ⊥; @Measurable (ℝ≥0 × V × (V → ℝ)) ℝ (borel _) _
        (fun p => U p.1 p.2.1 p.2.2)) ∧
      (∀ t v σ, 0 ≤ U t v σ) ∧
      (∀ v σ, U 0 v σ = 0) ∧
      (∀ v σ, (∀ t, ContinuousWithinAt (fun t => U t v σ) (Set.Ici t) t) ∧ ∀ s t, s ≤ t → U s v σ ≤ U t v σ) ∧
      (∀ v σ (s r : ℝ≥0), s < r → U s v σ < U r v σ →
        ∃ t ∈ Set.Ioc s r, ¬ ContinuousAt (fun t => U t v σ) t) ∧
      (∀ σ, ¬ ∃ (w : ℕ → V) (τ : ℕ → ℝ≥0), (∀ i, τ (i + 1) < τ i) ∧
        (∀ i, ¬ ContinuousAt (fun t => U t (w i) σ) (τ i)) ∧ ∀ i, w (i + 1) = w i ∨ G.Adj (w i) (w (i + 1)))

/-- `anchor:Its \defn{odometer} is` (`chapter-divisible-sandpile.tex`, 65beea4 lines 234-244), the odometer of a
toppling procedure (an unlabelled definition). Printed: "Let `U` be a toppling procedure and let `σ : V → ℝ`. Its
odometer is `U_∞^σ(v) := lim_{t→∞} U_t^σ(v)` for `v ∈ V`,  where the limit exists in `[0,∞]` since `U_t^σ(v)` is
nondecreasing in `t`." Stated: `U_t^σ(v)`, as an element of `[0,∞]`, tends to `U_∞^σ(v)` as `t → ∞`. -/
def d_procedure_odometer : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U → ∀ (σ : V → ℝ) (v : V),
      Tendsto (fun t => ENNReal.ofReal (U t v σ)) atTop (𝓝 (procOdometer U σ v))

/-- `d.defstab` (`chapter-divisible-sandpile.tex`, 65beea4 lines 253-257). Printed: "A toppling procedure `U` is
called stabilizing for `σ : V → ℝ` if `U_∞^σ` is finite and `σ^U_∞ ≤ 1` pointwise." Here (lines 228-232 and
245-251) `σ^U_t = σ + ΔU_t^σ` and `σ^U_∞ := lim_{t→∞} σ^U_t`. Difference of form: "`U_∞^σ` is finite" is written as:
`U_t^σ(v)` converges to a real number as `t → ∞`, for every `v`; and "`σ^U_∞ ≤ 1`" as: for every `v`, `σ^U_t(v)`
converges as `t → ∞` to a limit at most `1`. -/
def d_defstab : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U → ∀ σ : V → ℝ, G.IsStabilizing U σ ↔
      (∀ v, ∃ c : ℝ, Tendsto (fun t => U t v σ) atTop (𝓝 c)) ∧
      ∀ v, ∃ l : ℝ, l ≤ 1 ∧ Tendsto (fun t => σ v + G.laplacian (fun w => U t w σ) v) atTop (𝓝 l)

/-- `d.legal-toppling` (`chapter-divisible-sandpile.tex`, 65beea4 lines 288-298). Printed: "Let `U` be a toppling
procedure and let `σ : V → ℝ`. We call `U` legal for `σ` if, for all `v ∈ V` and all `t > 0`,
`U_t^σ(v) - U_{t^-}^σ(v) ≤ (σ^U_{t^-}(v) - 1)_+ / deg(v)`, where `σ^U_t = σ + ΔU_t^σ` and `U_{t^-}^σ(v)` denotes the
left limit at `t`." Difference of form: the left limits are named `a(w) = U_{t^-}^σ(w)` (the limits of `U_s^σ(w)` as
`s ↑ t`, `s < t`), and `σ^U_{t^-}(v)` is read as `σ(v) + Δa(v)`. The left limits exist and are unique, since
`s ↦ U_s^σ(w)` is nondecreasing and bounded by `U_t^σ(w)` on `[0, t)`, so the quantified `a` is exactly `U_{t^-}^σ`. -/
def d_legal_toppling : Prop :=
  ∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected → Nontrivial V →
    ∀ U : ℝ≥0 → V → (V → ℝ) → ℝ, G.IsTopplingProcedure U → ∀ σ : V → ℝ, G.IsLegalProc U σ ↔
      ∀ (v : V) (t : ℝ≥0), 0 < t → ∀ a : V → ℝ, (∀ w, Tendsto (fun s => U s w σ) (𝓝[<] t) (𝓝 (a w))) →
        U t v σ - a v ≤ max (σ v + G.laplacian a v - 1) 0 / G.deg v

end LaplacianGrowth.Book.Statement
