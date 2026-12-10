import LaplacianGrowth.Growth.IDLA.Defs
import LaplacianGrowth.Growth.IDLA.Product
import LaplacianGrowth.Growth.IDLA.CubeDeath
import LaplacianGrowth.Growth.IDLA.StackWalk
import LaplacianGrowth.Potential.DiscreteDirichlet
import LaplacianGrowth.Potential.ExitDistribution
import LaplacianGrowth.Lattice.Properties
import Mathlib.Probability.ConditionalProbability

/-!
# Internal DLA on `ℤ` from the origin

Library lemmas for the exercise `x.idla-line` of `chapter-guided-tour.tex` (book pin `65beea4`, lines 552-566). The
solution is `chapter-solutions.tex`, lines 73-110, cited below as "solution".

`ℤ` is `ℤ^1 = Fin 1 → ℤ` with the lattice digraph `zd 1`; the cluster `A_n` is `idlaCluster 1 (fun _ => 0) ω n` under
`walksLaw`, particle `n` (numbered from `0`) walking `(zd 1).walkPath 0 (ω n)`.

* `lineInterval a b` is the interval `{-a, …, b}`; `clusterEvent n a b` is the event `A_n = {-a, …, b}`.
* Part (a) (solution lines 74-85). `lineExit a b u` is the site where the walk `u` from `0` first leaves
  `{-a, …, b}`. The probability of visiting `-a - 1` first, `x ↦ zdExitExp 1 {-a, …, b} (leftData a) x` with the
  boundary data `leftData a` (`1` at `-a - 1`, `0` elsewhere), is discrete harmonic on the interval, `1` at `-a - 1`
  and `0` at `b + 1` (`l.exitharmonic`); on the interval it is the linear function `y ↦ (b + 1 - y)/(a + b + 2)`
  (uniqueness for the discrete Dirichlet problem), so from `0` it is `(b + 1)/(a + b + 2)`
  (`driverLaw_lineExit_left`). "Given `A_n`" (line 74) is the independence of the walk of the next particle from the
  earlier walks (`walksLaw_inter_coord`), giving the conditional probability `cond_left`.
* Part (b) (solution lines 87-109). `sqOffset n` is the random variable `Y_n² = (a_n - b_n)²`. Given
  `A_n = {-a, …, b}` (the conditional probability `ProbabilityTheory.cond walksLaw (clusterEvent n a b)`), part (a)
  gives `Y_{n+1} = Y_n + 1` with probability `(b + 1)/(n + 1)` and otherwise `Y_{n+1} = Y_n - 1`
  (`ae_sqOffset_succ`), so `E[Y_{n+1}² | A_n] = (n-1)/(n+1) Y_n² + 1` (`integral_cond_sqOffset_succ`,
  `condSqOffset_ae_eq`, lines 87-105); taking expectations, `V_{n+1} = (n-1)/(n+1) V_n + 1`
  (`integral_sqOffset_succ`, line 106), and `V_n = (n+1)/3` for `n ≥ 2` by induction from `V_1 = 0`, since
  `A_1 = {0}` (`integral_sqOffset`, lines 106-109).

FILL (steps the solution leaves out):

* the cluster is almost surely an interval `{-a, …, b}` with `a + b = n - 1` (stated in the exercise, line 555):
  `ae_exists_interval`, from the fact that almost surely every walk leaves every finite set (`ae_walksExit`);
* the site where a walk from `0` leaves `{-a, …, b}` is `-a - 1` or `b + 1` (line 75), `lineExit_eq_or`;
* the independence of the walks, in the form of integrating out the walk of particle `n`
  (`IDLA.lintegral_walksLaw_eq_update`), for "given `A_n`" in part (a);
* taking expectations of the conditional expectation given `A_n` (line 106): the total expectation over the
  disjoint events `A_n = {-a, …, b}`, which almost surely cover (`integral_condSqOffset`).
-/

open MeasureTheory
open scoped ENNReal

namespace LaplacianGrowth.IDLA.Line

open LaplacianGrowth

/-! ### Intervals of `ℤ` -/

/-- The interval `{-a, …, b}` of `ℤ = Fin 1 → ℤ` (exercise, line 555). -/
def lineInterval (a b : ℕ) : Set (Fin 1 → ℤ) := {x | -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ)}

theorem mem_lineInterval {a b : ℕ} {x : Fin 1 → ℤ} : x ∈ lineInterval a b ↔ -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ) :=
  Iff.rfl

theorem lineInterval_finite (a b : ℕ) : (lineInterval a b).Finite := by
  refine ((Set.finite_Icc (-(a : ℤ)) (b : ℤ)).image fun k (_ : Fin 1) => k).subset fun x hx => ⟨x 0, hx, ?_⟩
  funext i
  rw [Subsingleton.elim i 0]

theorem zero_mem_lineInterval (a b : ℕ) : (0 : Fin 1 → ℤ) ∈ lineInterval a b := by
  show -(a : ℤ) ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ (b : ℤ)
  exact ⟨by omega, by omega⟩

/-- The interval determines its left end. -/
theorem lineInterval_left_inj {a b a' b' : ℕ} (h : lineInterval a b = lineInterval a' b') : a = a' := by
  have h1 : (fun _ => -(a : ℤ)) ∈ lineInterval a b := by
    show -(a : ℤ) ≤ -(a : ℤ) ∧ -(a : ℤ) ≤ (b : ℤ)
    exact ⟨le_rfl, by omega⟩
  have h2 : (fun _ => -(a' : ℤ)) ∈ lineInterval a' b' := by
    show -(a' : ℤ) ≤ -(a' : ℤ) ∧ -(a' : ℤ) ≤ (b' : ℤ)
    exact ⟨le_rfl, by omega⟩
  rw [h] at h1
  rw [← h] at h2
  have h3 : -(a' : ℤ) ≤ -(a : ℤ) := h1.1
  have h4 : -(a : ℤ) ≤ -(a' : ℤ) := h2.1
  omega

theorem left_notMem (a b : ℕ) : (fun _ => -(a : ℤ) - 1) ∉ lineInterval a b := by
  intro h
  have h1 : -(a : ℤ) ≤ -(a : ℤ) - 1 := h.1
  omega

theorem left_ne_right (a b : ℕ) : (fun _ : Fin 1 => -(a : ℤ) - 1) ≠ fun _ => (b : ℤ) + 1 := by
  intro h
  have h0 : -(a : ℤ) - 1 = (b : ℤ) + 1 := congrFun h 0
  omega

/-- Adding the site `-a - 1` to `{-a, …, b}` gives `{-(a + 1), …, b}`. -/
theorem insert_left (a b : ℕ) : insert (fun _ => -(a : ℤ) - 1) (lineInterval a b) = lineInterval (a + 1) b := by
  ext x
  simp only [Set.mem_insert_iff, mem_lineInterval]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · have h0 : x 0 = -(a : ℤ) - 1 := by rw [h]
      constructor <;> omega
    · constructor <;> omega
  · rintro ⟨h1, h2⟩
    by_cases h : x 0 = -(a : ℤ) - 1
    · left
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · right
      constructor <;> omega

/-- Adding the site `b + 1` to `{-a, …, b}` gives `{-a, …, b + 1}`. -/
theorem insert_right (a b : ℕ) : insert (fun _ => (b : ℤ) + 1) (lineInterval a b) = lineInterval a (b + 1) := by
  ext x
  simp only [Set.mem_insert_iff, mem_lineInterval]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · have h0 : x 0 = (b : ℤ) + 1 := by rw [h]
      constructor <;> omega
    · constructor <;> omega
  · rintro ⟨h1, h2⟩
    by_cases h : x 0 = (b : ℤ) + 1
    · left
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · right
      constructor <;> omega

/-- The outer boundary of `{-a, …, b}` in `ℤ` consists of the sites `-a - 1` and `b + 1` (solution line 75). -/
theorem eq_of_mem_outerBoundary {a b : ℕ} {y : Fin 1 → ℤ} (hy : y ∈ (zd 1).outerBoundary (lineInterval a b)) :
    y = (fun _ => -(a : ℤ) - 1) ∨ y = fun _ => (b : ℤ) + 1 := by
  obtain ⟨hyI, x, hx, hadj⟩ := hy
  rw [zd_adj_iff, Fin.sum_univ_one] at hadj
  have hx' : -(a : ℤ) ≤ x 0 ∧ x 0 ≤ (b : ℤ) := hx
  have hy' : ¬ (-(a : ℤ) ≤ y 0 ∧ y 0 ≤ (b : ℤ)) := hyI
  have hy0 : y 0 = -(a : ℤ) - 1 ∨ y 0 = (b : ℤ) + 1 := by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hadj with h | h <;> omega
  rcases hy0 with h | h
  · left
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · right
    funext i
    rw [Subsingleton.elim i 0]
    exact h

/-! ### Part (a): the walk of one particle (solution lines 74-85) -/

/-- The site where the walk from `0` with drivers `u` first leaves `{-a, …, b}` (solution lines 74-76; the junk value
`0` if it never leaves, an event of probability zero). -/
noncomputable def lineExit (a b : ℕ) (u : ℕ → ℝ) : Fin 1 → ℤ :=
  exitSite (lineInterval a b) ((zd 1).walkPath 0 u)

theorem measurableSet_lineExit (a b : ℕ) (v : Fin 1 → ℤ) : MeasurableSet {u : ℕ → ℝ | lineExit a b u = v} :=
  ((measurable_exitSite (lineInterval a b)).comp (Digraph.measurable_walkPath (zd 1) (0 : Fin 1 → ℤ)))
    (measurableSet_singleton v)

/-- Solution lines 74-76: a walk from `0` that leaves `{-a, …, b}` first visits `-a - 1` or `b + 1` (FILL: the first
site outside the interval lies on its outer boundary). -/
theorem lineExit_eq_or {a b : ℕ} {u : ℕ → ℝ}
    (hu : Digraph.hitTime (lineInterval a b)ᶜ ((zd 1).walkPath (0 : Fin 1 → ℤ) u) ≠ ⊤) :
    lineExit a b u = (fun _ => -(a : ℤ) - 1) ∨ lineExit a b u = fun _ => (b : ℤ) + 1 := by
  have hb := ExitDistribution.hitTime_bdry_eq_compl le_rfl (lineInterval a b) (zero_mem_lineInterval a b) u
  rw [← hb] at hu
  obtain ⟨j, hj, hjeq⟩ := Digraph.hitT_attain _ _ hu
  have hX : lineExit a b u = (zd 1).walkPath 0 u j := by
    unfold lineExit exitSite
    rw [← hb, hjeq, ENat.toNat_coe]
  rw [hX]
  exact eq_of_mem_outerBoundary hj

/-- A function `y ↦ c + m y` on `ℤ` is discrete harmonic (solution lines 78-79: "on an interval of `ℤ` such a
function is linear"). -/
theorem laplacian_affine (c m : ℝ) (x : Fin 1 → ℤ) :
    (zd 1).laplacian (fun y => c + m * ((y 0 : ℤ) : ℝ)) x = 0 := by
  rw [zd_laplacian_apply, Fin.sum_univ_one]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same, Int.cast_add, Int.cast_sub, Int.cast_one]
  ring

/-- The boundary data of solution lines 76-78: `1` at `-a - 1` and `0` at every other site of `ℤ` (the indicator of
`{-a - 1}`), so that `zdExitExp 1 (lineInterval a b) (leftData a) x` is the probability that the walk from `x` visits
`-a - 1` first. -/
noncomputable def leftData (a : ℕ) : (Fin 1 → ℤ) → ℝ :=
  ({fun _ => -(a : ℤ) - 1} : Set (Fin 1 → ℤ)).indicator fun _ => 1

/-- Sanity (`leftData`): the value `1` at `-a - 1` (solution line 77). -/
theorem leftData_left (a : ℕ) : leftData a (fun _ => -(a : ℤ) - 1) = 1 := by
  unfold leftData
  exact Set.indicator_of_mem (Set.mem_singleton _) _

/-- The value `0` at `b + 1` (solution line 78). -/
theorem leftData_right (a b : ℕ) : leftData a (fun _ => (b : ℤ) + 1) = 0 := by
  unfold leftData
  exact Set.indicator_of_notMem (fun h => left_ne_right a b (Set.mem_singleton_iff.1 h).symm) _

/-- Solution lines 76-77: from `0`, the exit expectation `E_0 leftData a (X_{τ_{∂A}})` is the probability that the
walk from `0` visits `-a - 1` first (an identity for every walk: the stopped walk is at `lineExit a b u`). -/
theorem zdExitExp_leftData_zero (a b : ℕ) :
    zdExitExp 1 (lineInterval a b) (leftData a) 0 =
      (driverLaw {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1}).toReal := by
  have hY : ∀ u, (zd 1).walkPath 0 u
      (Digraph.hitTime ((zd 1).outerBoundary (lineInterval a b)) ((zd 1).walkPath 0 u)).toNat = lineExit a b u :=
    fun u => by
      unfold lineExit exitSite
      rw [ExitDistribution.hitTime_bdry_eq_compl le_rfl (lineInterval a b) (zero_mem_lineInterval a b) u]
  have hind : ∀ u, leftData a (lineExit a b u) =
      {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1}.indicator (fun _ => (1 : ℝ)) u := fun u => by
    unfold leftData
    by_cases h : lineExit a b u = fun _ => -(a : ℤ) - 1
    · rw [Set.indicator_of_mem (Set.mem_singleton_iff.2 h),
        Set.indicator_of_mem (show u ∈ {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1} from h)]
    · rw [Set.indicator_of_notMem (fun h' => h (Set.mem_singleton_iff.1 h')),
        Set.indicator_of_notMem (show u ∉ {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1} from h)]
  have h1 : zdExitExp 1 (lineInterval a b) (leftData a) 0 =
      ∫ u, {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1}.indicator (fun _ => (1 : ℝ)) u ∂driverLaw := by
    unfold zdExitExp
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => (congrArg (leftData a) (hY u)).trans (hind u))
  rw [h1, integral_indicator_const (1 : ℝ) (measurableSet_lineExit a b _), smul_eq_mul, mul_one, measureReal_def]

/-- Solution lines 76-85: the walk from `0` visits `-a - 1` before `b + 1` with probability `(b + 1)/(a + b + 2)`.
Lines 76-78: the probability `x ↦ zdExitExp 1 {-a, …, b} (leftData a) x` of visiting `-a - 1` first is a discrete
harmonic function of the starting point on the interval, equal to `1` at `-a - 1` and to `0` at `b + 1`
(`l.exitharmonic`, `BallExit.exitharmonic` with the boundary data `leftData a`). Lines 78-79: on an interval of `ℤ`
such a function is linear: it is the linear function `y ↦ (b + 1)/(a + b + 2) - y/(a + b + 2)`, which is discrete
harmonic (`laplacian_affine`) with the same values at `-a - 1` and `b + 1` (FILL: by uniqueness for the discrete
Dirichlet problem, `DiscreteHarnack.dirichlet_unique`). Lines 79-85: so from `0` this probability is
`(b + 1)/(a + b + 2)` (`zdExitExp_leftData_zero`). -/
theorem driverLaw_lineExit_left (a b : ℕ) :
    (driverLaw {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1}).toReal = ((b : ℝ) + 1) / ((a : ℝ) + b + 2) := by
  have hN : (a : ℝ) + b + 2 ≠ 0 := by positivity
  have h1 : ((a : ℝ) + b + 2) * ((a : ℝ) + b + 2)⁻¹ = 1 := mul_inv_cancel₀ hN
  -- lines 76-78: the probability of visiting `-a - 1` first is harmonic on `A_n`, `1` at `-a - 1`, `0` at `b + 1`
  obtain ⟨hbd, hhar⟩ := BallExit.exitharmonic 1 le_rfl (lineInterval a b) (lineInterval_finite a b) (leftData a)
    (zdExitExp 1 (lineInterval a b) (leftData a)) (fun _ => rfl)
  -- lines 78-79: on the interval it is the linear function with these values at `-a - 1` and `b + 1`
  have hgbd : ∀ y ∈ (zd 1).outerBoundary (lineInterval a b),
      ((b : ℝ) + 1) / ((a : ℝ) + b + 2) + -((a : ℝ) + b + 2)⁻¹ * ((y 0 : ℤ) : ℝ) =
        zdExitExp 1 (lineInterval a b) (leftData a) y := by
    intro y hy
    rw [hbd y hy]
    rcases eq_of_mem_outerBoundary hy with rfl | rfl
    · rw [leftData_left]
      show ((b : ℝ) + 1) / ((a : ℝ) + b + 2) + -((a : ℝ) + b + 2)⁻¹ * ((-(a : ℤ) - 1 : ℤ) : ℝ) = 1
      rw [div_eq_mul_inv]
      push_cast
      linear_combination h1
    · rw [leftData_right]
      show ((b : ℝ) + 1) / ((a : ℝ) + b + 2) + -((a : ℝ) + b + 2)⁻¹ * (((b : ℤ) + 1 : ℤ) : ℝ) = 0
      rw [div_eq_mul_inv]
      push_cast
      ring
  have hlin := DiscreteHarnack.dirichlet_unique le_rfl (lineInterval a b) (lineInterval_finite a b)
    ⟨0, zero_mem_lineInterval a b⟩
    (fun y => ((b : ℝ) + 1) / ((a : ℝ) + b + 2) + -((a : ℝ) + b + 2)⁻¹ * ((y 0 : ℤ) : ℝ))
    (zdExitExp 1 (lineInterval a b) (leftData a)) (fun x _ => laplacian_affine _ _ x) hhar hgbd 0
    (Or.inl (zero_mem_lineInterval a b))
  -- lines 79-85: so from `0` this probability is the value of the linear function at `0`
  rw [← zdExitExp_leftData_zero a b, ← hlin]
  simp

/-! ### The cluster, and the independence of the next walk (solution line 74, "given `A_n`") -/

/-- The cluster `A_n` is a function of the walks of the first `n` particles. -/
theorem idlaCluster_congr {d : ℕ} (s : ℕ → Fin d → ℤ) {ω ω' : ℕ → ℕ → ℝ} :
    ∀ n, (∀ j < n, ω j = ω' j) → idlaCluster d s ω n = idlaCluster d s ω' n
  | 0, _ => rfl
  | n + 1, h => by
    have ih := idlaCluster_congr s n fun j hj => h j (by omega)
    simp only [idlaCluster]
    rw [ih, h n (by omega)]

/-- Replacing the walk of particle `n` does not change `A_n`. -/
theorem idlaCluster_update_self {d : ℕ} (s : ℕ → Fin d → ℤ) (ω : ℕ → ℕ → ℝ) (n : ℕ) (u : ℕ → ℝ) :
    idlaCluster d s (Function.update ω n u) n = idlaCluster d s ω n :=
  idlaCluster_congr s n fun _ hj => Function.update_of_ne (Nat.ne_of_lt hj) u ω

/-- The independence of the walks: an event `A` that does not depend on the walk of particle `n` is independent of
every event `{ω n ∈ B}` about that walk (FILL for "given `A_n`, the next particle performs simple random walk from
`0`", solution line 74). -/
theorem walksLaw_inter_coord (n : ℕ) {A : Set (ℕ → ℕ → ℝ)} (hA : MeasurableSet A)
    (hdep : ∀ ω u, Function.update ω n u ∈ A ↔ ω ∈ A) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    walksLaw (A ∩ {ω | ω n ∈ B}) = walksLaw A * driverLaw B := by
  have hAB : MeasurableSet (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}) := hA.inter (hB.preimage (measurable_pi_apply n))
  have key : ∀ ω, ∫⁻ u, (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) (Function.update ω n u)
      ∂driverLaw = A.indicator (fun _ => driverLaw B) ω := by
    intro ω
    by_cases hω : ω ∈ A
    · have h1 : ∀ u, (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) (Function.update ω n u) =
          B.indicator (fun _ => (1 : ℝ≥0∞)) u := by
        intro u
        by_cases hu : u ∈ B
        · rw [Set.indicator_of_mem (show Function.update ω n u ∈ A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B} from
            ⟨(hdep ω u).2 hω, by simpa using hu⟩), Set.indicator_of_mem hu]
        · rw [Set.indicator_of_notMem (show Function.update ω n u ∉ A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B} from
            fun h => hu (by simpa using h.2)), Set.indicator_of_notMem hu]
      rw [lintegral_congr h1, lintegral_indicator_const hB, one_mul, Set.indicator_of_mem hω]
    · have h1 : ∀ u, (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) (Function.update ω n u) =
          0 := fun u => Set.indicator_of_notMem (fun h => hω ((hdep ω u).1 h.1)) _
      rw [lintegral_congr h1, lintegral_zero, Set.indicator_of_notMem hω]
  calc walksLaw (A ∩ {ω | ω n ∈ B})
      = ∫⁻ ω, (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂walksLaw := by
        rw [lintegral_indicator_const hAB, one_mul]
    _ = ∫⁻ ω, ∫⁻ u, (A ∩ {ω : ℕ → ℕ → ℝ | ω n ∈ B}).indicator (fun _ => (1 : ℝ≥0∞)) (Function.update ω n u)
          ∂driverLaw ∂walksLaw := lintegral_walksLaw_eq_update n (measurable_const.indicator hAB)
    _ = ∫⁻ ω, A.indicator (fun _ => driverLaw B) ω ∂walksLaw := lintegral_congr key
    _ = walksLaw A * driverLaw B := by rw [lintegral_indicator_const hA, mul_comm]

/-- The event `A_n = {-a, …, b}` (exercise, line 555). -/
def clusterEvent (n a b : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {ω | (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = lineInterval a b}

theorem mem_clusterEvent {n a b : ℕ} {ω : ℕ → ℕ → ℝ} :
    ω ∈ clusterEvent n a b ↔ (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = lineInterval a b :=
  Iff.rfl

theorem measurableSet_clusterEvent (n a b : ℕ) : MeasurableSet (clusterEvent n a b) :=
  measurable_idlaCluster (d := 1) (fun _ => 0) n
    (Set.to_countable {F : Finset (Fin 1 → ℤ) | (↑F : Set (Fin 1 → ℤ)) = lineInterval a b}).measurableSet

/-- The event `A_n = {-a, …, b}` does not depend on the walk of particle `n`. -/
theorem clusterEvent_update (n a b : ℕ) (ω : ℕ → ℕ → ℝ) (u : ℕ → ℝ) :
    Function.update ω n u ∈ clusterEvent n a b ↔ ω ∈ clusterEvent n a b := by
  rw [mem_clusterEvent, mem_clusterEvent, idlaCluster_update_self]

/-- On the event `A_n = {-a, …, b}`, the cluster `A_{n+1}` is `A_n` with the site where the walk of particle `n` leaves
`{-a, …, b}`. -/
theorem cluster_succ {n a b : ℕ} {ω : ℕ → ℕ → ℝ} (hω : ω ∈ clusterEvent n a b) :
    (↑(idlaCluster 1 (fun _ => 0) ω (n + 1)) : Set (Fin 1 → ℤ)) =
      insert (lineExit a b (ω n)) (lineInterval a b) := by
  have hI : (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = lineInterval a b := hω
  show (↑(insert (exitSite (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) ((zd 1).walkPath 0 (ω n)))
    (idlaCluster 1 (fun _ => 0) ω n)) : Set (Fin 1 → ℤ)) = _
  rw [Finset.coe_insert, hI]
  rfl

/-- If every walk leaves every finite set, then on `A_n = {-a, …, b}` the next particle stops at `-a - 1` or at `b + 1`
(solution lines 74-76, `lineExit_eq_or`). -/
theorem lineExit_eq_or_of_walksExit {ω : ℕ → ℕ → ℝ} (h : WalksExit (fun _ => (0 : Fin 1 → ℤ)) ω) {n a b : ℕ}
    (hω : ω ∈ clusterEvent n a b) :
    lineExit a b (ω n) = (fun _ => -(a : ℤ) - 1) ∨ lineExit a b (ω n) = fun _ => (b : ℤ) + 1 := by
  refine lineExit_eq_or ?_
  have h1 := h n 0 (idlaCluster 1 (fun _ => 0) ω n)
  rw [show (↑(idlaCluster 1 (fun _ => 0) ω n) : Set (Fin 1 → ℤ)) = lineInterval a b from hω] at h1
  simpa using h1

/-- `A_1 = {0}` (`idlaCluster_one`) is the interval `{-0, …, 0}`. -/
theorem mem_clusterEvent_one (ω : ℕ → ℕ → ℝ) : ω ∈ clusterEvent 1 0 0 := by
  refine mem_clusterEvent.2 ?_
  rw [idlaCluster_one]
  ext x
  simp only [Finset.coe_singleton, Set.mem_singleton_iff, mem_lineInterval]
  constructor
  · intro hx
    have hx0 : x 0 = 0 := by simp [hx]
    constructor <;> omega
  · rintro ⟨h1, h2⟩
    funext i
    rw [Subsingleton.elim i 0]
    show x 0 = 0
    omega

/-- FILL (exercise, lines 554-555): if every walk leaves every finite set, then after `n ≥ 1` particles the cluster is
an interval `{-a, …, b}` with `a + b = n - 1`. By induction: `A_1 = {0}`, and the next particle stops at `-a - 1` or at
`b + 1`. -/
theorem exists_interval_of_walksExit {ω : ℕ → ℕ → ℝ} (h : WalksExit (fun _ => (0 : Fin 1 → ℤ)) ω) (n : ℕ)
    (hn : 1 ≤ n) : ∃ a b : ℕ, a + b = n - 1 ∧ ω ∈ clusterEvent n a b := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, 0, rfl, mem_clusterEvent_one ω⟩
  | succ n hn ih =>
    obtain ⟨a, b, hab, hω⟩ := ih
    have hsucc := cluster_succ hω
    rcases lineExit_eq_or_of_walksExit h hω with hu | hu
    · refine ⟨a + 1, b, by omega, mem_clusterEvent.2 ?_⟩
      rw [hsucc, hu, insert_left]
    · refine ⟨a, b + 1, by omega, mem_clusterEvent.2 ?_⟩
      rw [hsucc, hu, insert_right]

/-- FILL (exercise, lines 554-555): after `n ≥ 1` particles have stopped, the cluster is almost surely an interval
`{-a, …, b}` with `a + b = n - 1` (almost surely every walk leaves every finite set, `ae_walksExit`). -/
theorem ae_exists_interval (n : ℕ) (hn : 1 ≤ n) :
    ∀ᵐ ω ∂walksLaw, ∃ a b : ℕ, a + b = n - 1 ∧ ω ∈ clusterEvent n a b := by
  filter_upwards [ae_walksExit le_rfl (fun _ => (0 : Fin 1 → ℤ))] with ω h
  exact exists_interval_of_walksExit h n hn

/-- Part (a) (solution lines 74-85): given `A_n = {-a, …, b}` with `a + b = n - 1`, an event of positive probability,
the conditional probability that the site `-a - 1` belongs to `A_{n+1}` (the next particle stops there) is
`(b + 1)/(n + 1)`. Given `A_n`, the next particle performs simple random walk from `0` until it first leaves `A_n`
(`walksLaw_inter_coord`), and visits `-a - 1` first with probability `(b + 1)/(a + b + 2)`
(`driverLaw_lineExit_left`). -/
theorem cond_left {n a b : ℕ} (hn : 1 ≤ n) (hab : a + b = n - 1) (hpos : walksLaw (clusterEvent n a b) ≠ 0) :
    (ProbabilityTheory.cond walksLaw (clusterEvent n a b)
      {ω | (fun _ => -(a : ℤ) - 1) ∈ idlaCluster 1 (fun _ => 0) ω (n + 1)}).toReal =
        ((b : ℝ) + 1) / ((n : ℝ) + 1) := by
  have hE := measurableSet_clusterEvent n a b
  have hB := measurableSet_lineExit a b (fun _ => -(a : ℤ) - 1)
  have hset : clusterEvent n a b ∩ {ω | (fun _ => -(a : ℤ) - 1) ∈ idlaCluster 1 (fun _ => 0) ω (n + 1)} =
      clusterEvent n a b ∩ {ω | ω n ∈ {u : ℕ → ℝ | lineExit a b u = fun _ => -(a : ℤ) - 1}} :=
    Set.ext fun ω => and_congr_right fun hω => by
      have h1 := cluster_succ hω
      constructor
      · intro h
        have h2 : (fun _ => -(a : ℤ) - 1) ∈ (↑(idlaCluster 1 (fun _ => 0) ω (n + 1)) : Set (Fin 1 → ℤ)) :=
          Finset.mem_coe.2 h
        rw [h1] at h2
        rcases Set.mem_insert_iff.1 h2 with h3 | h3
        · exact h3.symm
        · exact absurd h3 (left_notMem a b)
      · intro h
        have h' : lineExit a b (ω n) = fun _ => -(a : ℤ) - 1 := h
        have h2 : (fun _ => -(a : ℤ) - 1) ∈ (↑(idlaCluster 1 (fun _ => 0) ω (n + 1)) : Set (Fin 1 → ℤ)) := by
          rw [h1]
          exact Set.mem_insert_iff.2 (Or.inl h'.symm)
        exact Finset.mem_coe.1 h2
  rw [ProbabilityTheory.cond_apply hE, hset, walksLaw_inter_coord n hE (clusterEvent_update n a b) hB,
    ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _), one_mul, driverLaw_lineExit_left]
  have hnab : n = a + b + 1 := by omega
  rw [hnab]
  push_cast
  ring

/-! ### Part (b): the second moment of `Y_n = a_n - b_n` (solution lines 87-109) -/

/-- The random variable `Y_n² = (a_n - b_n)²` (solution line 87), with `a_n`, `b_n` determined by
`A_n = {-a_n, …, b_n}`: the sum over `a < n`, `b = n - 1 - a`, of `(a - b)²` on the event `A_n = {-a, …, b}` (these
events are disjoint; the value is `0` when the cluster is not such an interval, an event of probability zero).
DIFFERENCE OF FORM (E-058): line 87, "Let `Y_n = a_n − b_n`": the library has no
`a_n`, `b_n`; the statement's integrand is `Y_n² = Σ 1{A_n = {−a…n−1−a}} (a − (n−1−a))²`, and every use of
`Y_n` in lines 87-105 is its value `a − b` on `{A_n = {−a…b}}`. -/
noncomputable def sqOffset (n : ℕ) (ω : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range n, (clusterEvent n a (n - 1 - a)).indicator
    (fun _ => ((a : ℝ) - ((n - 1 - a : ℕ) : ℝ)) ^ 2) ω

/-- On the event `A_n = {-a, …, b}` with `a + b = n - 1`, `Y_n² = (a - b)²`. -/
theorem sqOffset_of_mem {n a b : ℕ} (hn : 1 ≤ n) (hab : a + b = n - 1) {ω : ℕ → ℕ → ℝ}
    (hω : ω ∈ clusterEvent n a b) : sqOffset n ω = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  obtain rfl : b = n - 1 - a := by omega
  have ha : a ∈ Finset.range n := Finset.mem_range.2 (by omega)
  unfold sqOffset
  rw [Finset.sum_eq_single a
    (fun a' _ hne => Set.indicator_of_notMem (fun h' => hne (lineInterval_left_inj
      ((mem_clusterEvent.1 h').symm.trans (mem_clusterEvent.1 hω)))) _)
    (fun h => absurd ha h), Set.indicator_of_mem hω]

theorem integrable_sqOffset (n : ℕ) : Integrable (sqOffset n) walksLaw := by
  show Integrable (fun ω => ∑ a ∈ Finset.range n, (clusterEvent n a (n - 1 - a)).indicator
    (fun _ => ((a : ℝ) - ((n - 1 - a : ℕ) : ℝ)) ^ 2) ω) walksLaw
  exact integrable_finsetSum _ fun a _ => (integrable_const _).indicator (measurableSet_clusterEvent n a _)

/-- `E[Y_n²]` is the sum over the intervals `{-a, …, b}`, `a + b = n - 1`, of `(a - b)²` times the probability of
`A_n = {-a, …, b}`. -/
theorem integral_sqOffset_eq_sum (n : ℕ) :
    ∫ ω, sqOffset n ω ∂walksLaw =
      ∑ a ∈ Finset.range n, ((a : ℝ) - ((n - 1 - a : ℕ) : ℝ)) ^ 2 *
        (walksLaw (clusterEvent n a (n - 1 - a))).toReal := by
  show ∫ ω, ∑ a ∈ Finset.range n, (clusterEvent n a (n - 1 - a)).indicator
    (fun _ => ((a : ℝ) - ((n - 1 - a : ℕ) : ℝ)) ^ 2) ω ∂walksLaw = _
  rw [integral_finsetSum _ fun a _ => (integrable_const _).indicator (measurableSet_clusterEvent n a _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_indicator_const _ (measurableSet_clusterEvent n a _), smul_eq_mul, mul_comm, measureReal_def]

/-- The event of part (a), that the site `-a - 1` belongs to `A_{n+1}`; on `A_n = {-a, …, b}` it is the event
`Y_{n+1} = Y_n + 1` (solution lines 87-94). -/
def leftEvent (n a : ℕ) : Set (ℕ → ℕ → ℝ) :=
  {ω | (fun _ => -(a : ℤ) - 1) ∈ idlaCluster 1 (fun _ => 0) ω (n + 1)}

theorem measurableSet_leftEvent (n a : ℕ) : MeasurableSet (leftEvent n a) :=
  measurable_idlaCluster (d := 1) (fun _ => 0) (n + 1)
    (Set.to_countable {F : Finset (Fin 1 → ℤ) | (fun _ => -(a : ℤ) - 1) ∈ F}).measurableSet

/-- Solution lines 87-96: almost surely, on `A_n = {-a, …, b}` with `a + b = n - 1`, `Y_{n+1} = Y_n + 1` when the
next particle stops at `-a - 1` (the event `leftEvent n a` of part (a)), and otherwise `Y_{n+1} = Y_n - 1`:
`Y_{n+1}²` is `(a + 1 - b)²` on `leftEvent n a` and `(a - (b + 1))²` off it. FILL: the next particle stops at
`-a - 1` or at `b + 1` (`lineExit_eq_or_of_walksExit`; almost surely every walk leaves every finite set,
`ae_walksExit`). -/
theorem ae_sqOffset_succ {n a b : ℕ} (hn : 1 ≤ n) (hab : a + b = n - 1) :
    ∀ᵐ ω ∂walksLaw, ω ∈ clusterEvent n a b → sqOffset (n + 1) ω =
      (leftEvent n a).indicator (fun _ => (((a + 1 : ℕ) : ℝ) - (b : ℝ)) ^ 2) ω +
        (leftEvent n a)ᶜ.indicator (fun _ => ((a : ℝ) - ((b + 1 : ℕ) : ℝ)) ^ 2) ω := by
  filter_upwards [ae_walksExit le_rfl (fun _ => (0 : Fin 1 → ℤ))] with ω h hω
  have hsucc := cluster_succ hω
  rcases lineExit_eq_or_of_walksExit h hω with hu | hu
  · -- the next particle stops at `-a - 1`: `Y_{n+1} = Y_n + 1`
    have hL : ω ∈ leftEvent n a := by
      have h2 : (fun _ => -(a : ℤ) - 1) ∈ (↑(idlaCluster 1 (fun _ => 0) ω (n + 1)) : Set (Fin 1 → ℤ)) := by
        rw [hsucc, hu]
        exact Set.mem_insert _ _
      exact Finset.mem_coe.1 h2
    rw [hu, insert_left] at hsucc
    rw [sqOffset_of_mem (by omega) (by omega) (mem_clusterEvent.2 hsucc), Set.indicator_of_mem hL,
      Set.indicator_of_notMem (Set.notMem_compl_iff.2 hL), add_zero]
  · -- otherwise it stops at `b + 1`: `Y_{n+1} = Y_n - 1`
    rw [hu, insert_right] at hsucc
    have hL : ω ∉ leftEvent n a := fun h' => left_notMem a (b + 1) (by
      have h2 : (fun _ => -(a : ℤ) - 1) ∈ (↑(idlaCluster 1 (fun _ => 0) ω (n + 1)) : Set (Fin 1 → ℤ)) :=
        Finset.mem_coe.2 h'
      rwa [hsucc] at h2)
    rw [sqOffset_of_mem (by omega) (by omega) (mem_clusterEvent.2 hsucc), Set.indicator_of_notMem hL,
      Set.indicator_of_mem (Set.mem_compl hL), zero_add]

/-- Solution lines 87-105: given `A_n = {-a, …, b}` with `a + b = n - 1`, an event of positive probability, the
conditional expectation of `Y_{n+1}²` (the integral under `ProbabilityTheory.cond walksLaw (clusterEvent n a b)`) is
`(n-1)/(n+1) Y_n² + 1` with `Y_n = a - b`. Since `a + b = n - 1`, part (a) (`cond_left`) gives
`P{Y_{n+1} = Y_n + 1 | A_n} = (b + 1)/(n + 1) = 1/2 - Y_n/(2(n + 1))` (lines 87-94), and otherwise
`Y_{n+1} = Y_n - 1` (line 96, `ae_sqOffset_succ`), an event of probability `1 - (b + 1)/(n + 1)`, the complement.
The conditional mean of `Y_{n+1} - Y_n` is therefore `-Y_n/(n + 1)` (lines 96-97), and
`E[Y_{n+1}² | A_n] = Y_n² - 2Y_n²/(n + 1) + 1 = (n-1)/(n+1) Y_n² + 1` (lines 97-105). -/
theorem integral_cond_sqOffset_succ {n a b : ℕ} (hn : 1 ≤ n) (hab : a + b = n - 1)
    (hpos : walksLaw (clusterEvent n a b) ≠ 0) :
    ∫ ω, sqOffset (n + 1) ω ∂(ProbabilityTheory.cond walksLaw (clusterEvent n a b)) =
      ((n : ℝ) - 1) / ((n : ℝ) + 1) * ((a : ℝ) - b) ^ 2 + 1 := by
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond walksLaw (clusterEvent n a b)) :=
    ProbabilityTheory.cond_isProbabilityMeasure (μ := walksLaw) hpos
  have hE := measurableSet_clusterEvent n a b
  have hL := measurableSet_leftEvent n a
  have hae : (fun ω => sqOffset (n + 1) ω) =ᵐ[ProbabilityTheory.cond walksLaw (clusterEvent n a b)] fun ω =>
      (leftEvent n a).indicator (fun _ => (((a + 1 : ℕ) : ℝ) - (b : ℝ)) ^ 2) ω +
        (leftEvent n a)ᶜ.indicator (fun _ => ((a : ℝ) - ((b + 1 : ℕ) : ℝ)) ^ 2) ω := by
    filter_upwards [(ProbabilityTheory.cond_absolutelyContinuous (μ := walksLaw)
        (s := clusterEvent n a b)).ae_le (ae_sqOffset_succ hn hab),
      ProbabilityTheory.ae_cond_mem (μ := walksLaw) hE] with ω h hω
    exact h hω
  -- lines 87-94: part (a), `P{Y_{n+1} = Y_n + 1 | A_n} = (b + 1)/(n + 1)`
  have hp : (ProbabilityTheory.cond walksLaw (clusterEvent n a b)).real (leftEvent n a) =
      ((b : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [measureReal_def]
    exact cond_left hn hab hpos
  -- line 96: and otherwise `Y_{n+1} = Y_n - 1`, with the complementary probability
  have hq : (ProbabilityTheory.cond walksLaw (clusterEvent n a b)).real (leftEvent n a)ᶜ =
      1 - ((b : ℝ) + 1) / ((n : ℝ) + 1) := by
    rw [probReal_compl_eq_one_sub hL, hp]
  rw [integral_congr_ae hae, integral_add ((integrable_const _).indicator hL) ((integrable_const _).indicator hL.compl),
    integral_indicator_const _ hL, integral_indicator_const _ hL.compl, hp, hq]
  have hnr : (n : ℝ) = (a : ℝ) + b + 1 := by
    have hnab : n = a + b + 1 := by omega
    rw [hnab]
    push_cast
    ring
  have hN' : (n : ℝ) + 1 ≠ 0 := by positivity
  -- lines 87-94: since `a + b = n - 1`, `(b + 1)/(n + 1) = 1/2 - Y_n/(2(n + 1))`
  have hp' : ((b : ℝ) + 1) / ((n : ℝ) + 1) = 1 / 2 - ((a : ℝ) - b) / (2 * ((n : ℝ) + 1)) := by
    have hN2 : (a : ℝ) + b + 1 + 1 ≠ 0 := by positivity
    rw [hnr]
    field_simp
    ring
  -- lines 96-97: the conditional mean of `Y_{n+1} - Y_n` is `-Y_n/(n + 1)`
  have hmean : ((b : ℝ) + 1) / ((n : ℝ) + 1) * 1 + (1 - ((b : ℝ) + 1) / ((n : ℝ) + 1)) * (-1) =
      -((a : ℝ) - b) / ((n : ℝ) + 1) := by
    rw [hp']
    field_simp
    ring
  -- lines 97-105: `E[Y_{n+1}² | A_n] = Y_n² - 2Y_n²/(n + 1) + 1 = (n - 1)/(n + 1) Y_n² + 1`
  have key : ((b : ℝ) + 1) / ((n : ℝ) + 1) * ((a : ℝ) + 1 - b) ^ 2 +
        (1 - ((b : ℝ) + 1) / ((n : ℝ) + 1)) * ((a : ℝ) - (b + 1)) ^ 2 =
      ((n : ℝ) - 1) / ((n : ℝ) + 1) * ((a : ℝ) - b) ^ 2 + 1 :=
    calc ((b : ℝ) + 1) / ((n : ℝ) + 1) * ((a : ℝ) + 1 - b) ^ 2 +
        (1 - ((b : ℝ) + 1) / ((n : ℝ) + 1)) * ((a : ℝ) - (b + 1)) ^ 2
      = ((a : ℝ) - b) ^ 2 + 2 * ((a : ℝ) - b) *
          (((b : ℝ) + 1) / ((n : ℝ) + 1) * 1 + (1 - ((b : ℝ) + 1) / ((n : ℝ) + 1)) * (-1)) + 1 := by
            ring
    _ = ((a : ℝ) - b) ^ 2 - 2 * ((a : ℝ) - b) ^ 2 / ((n : ℝ) + 1) + 1 := by
            rw [hmean]
            ring
    _ = ((n : ℝ) - 1) / ((n : ℝ) + 1) * ((a : ℝ) - b) ^ 2 + 1 := by
            field_simp
            ring
  simp only [smul_eq_mul]
  push_cast
  linear_combination key

/-- `E[Y_{n+1}² | A_n]` (solution lines 97-105): the random variable equal, on each event `A_n = {-a, …, b}` with
`a + b = n - 1`, to the conditional expectation of `Y_{n+1}²` given that event (`0` off these events). -/
noncomputable def condSqOffset (n : ℕ) (ω : ℕ → ℕ → ℝ) : ℝ :=
  ∑ a ∈ Finset.range n, (clusterEvent n a (n - 1 - a)).indicator
    (fun _ => ∫ ω', sqOffset (n + 1) ω' ∂(ProbabilityTheory.cond walksLaw (clusterEvent n a (n - 1 - a)))) ω

/-- Solution lines 97-105, as an identity of random variables: almost surely
`E[Y_{n+1}² | A_n] = (n-1)/(n+1) Y_n² + 1` (`integral_cond_sqOffset_succ` on the event `A_n = {-a, …, b}` that
occurs; almost surely it has positive probability). -/
theorem condSqOffset_ae_eq {n : ℕ} (hn : 1 ≤ n) :
    condSqOffset n =ᵐ[walksLaw] fun ω => ((n : ℝ) - 1) / ((n : ℝ) + 1) * sqOffset n ω + 1 := by
  have hnull : ∀ᵐ ω ∂walksLaw, ∀ a : ℕ,
      walksLaw (clusterEvent n a (n - 1 - a)) = 0 → ω ∉ clusterEvent n a (n - 1 - a) := by
    rw [ae_all_iff]
    intro a
    by_cases h : walksLaw (clusterEvent n a (n - 1 - a)) = 0
    · exact (measure_eq_zero_iff_ae_notMem.1 h).mono fun ω hω _ => hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [ae_exists_interval n hn, hnull] with ω hω h0
  obtain ⟨a, b, hab, hmem⟩ := hω
  obtain rfl : b = n - 1 - a := by omega
  have hpos : walksLaw (clusterEvent n a (n - 1 - a)) ≠ 0 := fun h => h0 a h hmem
  have ha : a ∈ Finset.range n := Finset.mem_range.2 (by omega)
  unfold condSqOffset
  rw [Finset.sum_eq_single a
    (fun a' _ hne => Set.indicator_of_notMem (fun h' => hne (lineInterval_left_inj
      ((mem_clusterEvent.1 h').symm.trans (mem_clusterEvent.1 hmem)))) _)
    (fun h => absurd ha h), Set.indicator_of_mem hmem, integral_cond_sqOffset_succ hn hab hpos,
    sqOffset_of_mem hn hab hmem]

/-- `P(A_n = I) · E[Y_{n+1}² | A_n = I] = E[Y_{n+1}²; A_n = I]` (the definition of the conditional probability). -/
theorem integral_indicator_condSqOffset (n a : ℕ) :
    ∫ ω, (clusterEvent n a (n - 1 - a)).indicator
      (fun _ => ∫ ω', sqOffset (n + 1) ω' ∂(ProbabilityTheory.cond walksLaw (clusterEvent n a (n - 1 - a)))) ω
        ∂walksLaw =
      ∫ ω, (clusterEvent n a (n - 1 - a)).indicator (sqOffset (n + 1)) ω ∂walksLaw := by
  have hE := measurableSet_clusterEvent n a (n - 1 - a)
  rw [integral_indicator_const _ hE, integral_indicator hE, smul_eq_mul]
  by_cases h0 : walksLaw (clusterEvent n a (n - 1 - a)) = 0
  · rw [Measure.restrict_eq_zero.2 h0, integral_zero_measure, measureReal_def, h0, ENNReal.toReal_zero, zero_mul]
  · unfold ProbabilityTheory.cond
    rw [integral_smul_measure, smul_eq_mul, ← mul_assoc, measureReal_def, ENNReal.toReal_inv,
      mul_inv_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨h0, measure_ne_top _ _⟩), one_mul]

/-- FILL for "taking expectations" (solution line 106): `E[E[Y_{n+1}² | A_n]] = E[Y_{n+1}²]`, the total expectation
over the events `A_n = {-a, …, b}`, `a + b = n - 1`, which are disjoint and almost surely cover
(`ae_exists_interval`). -/
theorem integral_condSqOffset {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, condSqOffset n ω ∂walksLaw = ∫ ω, sqOffset (n + 1) ω ∂walksLaw := by
  have hsum : (fun ω => sqOffset (n + 1) ω) =ᵐ[walksLaw]
      fun ω => ∑ a ∈ Finset.range n, (clusterEvent n a (n - 1 - a)).indicator (sqOffset (n + 1)) ω := by
    filter_upwards [ae_exists_interval n hn] with ω hω
    obtain ⟨a, b, hab, hmem⟩ := hω
    obtain rfl : b = n - 1 - a := by omega
    have ha : a ∈ Finset.range n := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single a
      (fun a' _ hne => Set.indicator_of_notMem (fun h' => hne (lineInterval_left_inj
        ((mem_clusterEvent.1 h').symm.trans (mem_clusterEvent.1 hmem)))) _)
      (fun h => absurd ha h), Set.indicator_of_mem hmem]
  have h1 : ∫ ω, condSqOffset n ω ∂walksLaw = ∑ a ∈ Finset.range n, ∫ ω, (clusterEvent n a (n - 1 - a)).indicator
      (fun _ => ∫ ω', sqOffset (n + 1) ω' ∂(ProbabilityTheory.cond walksLaw (clusterEvent n a (n - 1 - a)))) ω
        ∂walksLaw := by
    unfold condSqOffset
    exact integral_finsetSum _ fun a _ => (integrable_const _).indicator (measurableSet_clusterEvent n a _)
  rw [h1, integral_congr_ae hsum, integral_finsetSum _ fun a _ =>
    (integrable_sqOffset (n + 1)).indicator (measurableSet_clusterEvent n a _)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_condSqOffset n a

/-- Solution line 106: `V_n = E[Y_n²]` satisfies `V_{n+1} = (n-1)/(n+1) V_n + 1`, for `n ≥ 1`: taking expectations
(`integral_condSqOffset`) in `E[Y_{n+1}² | A_n] = (n-1)/(n+1) Y_n² + 1` (`condSqOffset_ae_eq`). -/
theorem integral_sqOffset_succ {n : ℕ} (hn : 1 ≤ n) :
    ∫ ω, sqOffset (n + 1) ω ∂walksLaw = ((n : ℝ) - 1) / ((n : ℝ) + 1) * ∫ ω, sqOffset n ω ∂walksLaw + 1 := by
  rw [← integral_condSqOffset hn, integral_congr_ae (condSqOffset_ae_eq hn),
    integral_add ((integrable_sqOffset n).const_mul _) (integrable_const _), integral_const_mul]
  simp

/-- Solution lines 106-107: since `A_1 = {0}` (`mem_clusterEvent_one`, from `idlaCluster_one`), `Y_1 = 0 - 0 = 0`.
DIFFERENCE OF FORM (E-058): line 106, "Since `A_1 = {0}`": `A_1 = {0}`
(`idlaCluster_one`) is what makes `sqOffset 1 = Y_1²`; `sqOffset 1 = 0`. -/
theorem sqOffset_one (ω : ℕ → ℕ → ℝ) : sqOffset 1 ω = 0 := by
  rw [sqOffset_of_mem le_rfl (by norm_num) (mem_clusterEvent_one ω)]
  simp

/-- Solution lines 106-109: `V_n = (n + 1)/3` for all `n ≥ 2`. Since `A_1 = {0}` we have `V_1 = 0` (`sqOffset_one`)
and hence `V_2 = 1 = (2 + 1)/3` by the recursion, and if `V_n = (n + 1)/3` for some `n ≥ 2` then
`V_{n+1} = (n - 1)/3 + 1 = (n + 2)/3`. -/
theorem integral_sqOffset {n : ℕ} (hn : 2 ≤ n) : ∫ ω, sqOffset n ω ∂walksLaw = ((n : ℝ) + 1) / 3 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hV1 : ∫ ω, sqOffset 1 ω ∂walksLaw = 0 := by simp [sqOffset_one]
    show ∫ ω, sqOffset (1 + 1) ω ∂walksLaw = (((2 : ℕ) : ℝ) + 1) / 3
    rw [integral_sqOffset_succ le_rfl, hV1]
    norm_num
  | succ n hn ih =>
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [integral_sqOffset_succ (by omega), ih]
    push_cast
    field_simp
    ring

end LaplacianGrowth.IDLA.Line
