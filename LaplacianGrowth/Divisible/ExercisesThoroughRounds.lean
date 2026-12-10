import LaplacianGrowth.Divisible.NestProc
import LaplacianGrowth.Divisible.Toppling
import Mathlib.Algebra.Order.Group.Indicator

/-!
# Rounds of parallel toppling of sets of vertices

`chapter-divisible-sandpile.tex` (book pin `65beea4`), exercise `x.subset-thorough`, lines 1631-1634: "each round topples
a set of vertices in parallel". The round `k` topples the set `A k`: every vertex of `A k` emits its whole excess at the
same time. `Rounds.roundOdometer` is the odometer after `k` rounds and `Rounds.roundConfig` the configuration
`σ_k = σ + Δu_k`. Rounds with a constant set are the rounds of parallel toppling inside that set
(`Nest.insideOdometer`), and rounds of single vertices are a toppling sequence (`divOdometer`).
-/

universe u

namespace LaplacianGrowth.Digraph.Rounds

variable {V : Type u} (G : Digraph V)

/-- `x.subset-thorough` (65beea4 lines 1631-1634), rounds of parallel toppling: the odometer after `k` rounds when the
round `k` topples the set `A k` in parallel, `u_0 = 0` and `u_{k+1}(v) = u_k(v) + (σ_k(v) - 1)_+ 1_{A_k}(v) / deg v`
with `σ_k = σ + Δu_k`. -/
noncomputable def roundOdometer (σ : V → ℝ) (A : ℕ → Set V) : ℕ → V → ℝ
  | 0 => 0
  | k + 1 => fun v => roundOdometer σ A k v +
      (A k).indicator (fun x => max (σ x + G.laplacian (roundOdometer σ A k) x - 1) 0 / G.deg x) v

/-- The configuration `σ_k = σ + Δu_k` after `k` rounds. -/
noncomputable def roundConfig (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) : ℝ :=
  σ x + G.laplacian (roundOdometer G σ A k) x

theorem roundConfig_apply (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    roundConfig G σ A k x = σ x + G.laplacian (roundOdometer G σ A k) x := rfl

theorem roundOdometer_zero (σ : V → ℝ) (A : ℕ → Set V) (x : V) : roundOdometer G σ A 0 x = 0 := rfl

theorem roundOdometer_succ (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    roundOdometer G σ A (k + 1) x = roundOdometer G σ A k x +
      (A k).indicator (fun y => max (roundConfig G σ A k y - 1) 0 / G.deg y) x := rfl

/-- A vertex of the round `k` emits its excess `(σ_k(x) - 1)_+`. -/
theorem roundOdometer_succ_of_mem (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) {x : V} (hx : x ∈ A k) :
    roundOdometer G σ A (k + 1) x = roundOdometer G σ A k x + max (roundConfig G σ A k x - 1) 0 / G.deg x := by
  have h := roundOdometer_succ G σ A k x
  rw [Set.indicator_of_mem hx] at h
  exact h

/-- A vertex outside the round `k` emits nothing. -/
theorem roundOdometer_succ_of_notMem (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) {x : V} (hx : x ∉ A k) :
    roundOdometer G σ A (k + 1) x = roundOdometer G σ A k x := by
  have h := roundOdometer_succ G σ A k x
  rw [Set.indicator_of_notMem hx, add_zero] at h
  exact h

/-- The mass emitted in one round is nonnegative. -/
theorem roundInc_nonneg (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    0 ≤ (A k).indicator (fun y => max (roundConfig G σ A k y - 1) 0 / G.deg y) x :=
  Set.indicator_nonneg (fun _ _ => div_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) x

theorem roundOdometer_le_succ (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) :
    roundOdometer G σ A k x ≤ roundOdometer G σ A (k + 1) x := by
  rw [roundOdometer_succ]
  exact le_add_of_nonneg_right (roundInc_nonneg G σ A k x)

theorem roundOdometer_mono (σ : V → ℝ) (A : ℕ → Set V) (x : V) : Monotone fun k => roundOdometer G σ A k x :=
  monotone_nat_of_le_succ fun k => roundOdometer_le_succ G σ A k x

theorem roundOdometer_nonneg (σ : V → ℝ) (A : ℕ → Set V) (k : ℕ) (x : V) : 0 ≤ roundOdometer G σ A k x := by
  have h := roundOdometer_mono G σ A x (Nat.zero_le k)
  exact h

/-! ### Sanity instances -/

/-- Rounds that all topple the same set `S` are the rounds of parallel toppling inside `S` (`E.nest`). -/
theorem roundOdometer_const (σ : V → ℝ) (S : Set V) (k : ℕ) :
    roundOdometer G σ (fun _ => S) k = Nest.insideOdometer G S σ 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    show roundOdometer G σ (fun _ => S) k v +
        S.indicator (fun x => max (σ x + G.laplacian (roundOdometer G σ (fun _ => S) k) x - 1) 0 / G.deg x) v =
      Nest.insideOdometer G S σ 0 k v +
        S.indicator (fun x => max (σ x + G.laplacian (Nest.insideOdometer G S σ 0 k) x - 1) 0 / G.deg x) v
    rw [ih]

/-- Rounds that topple one vertex each are a toppling sequence: the odometers are those of eq. `defsigmak`. -/
theorem roundOdometer_singleton [DecidableEq V] (σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    roundOdometer G σ (fun j => {v j}) k = G.divOdometer σ v k := by
  induction k with
  | zero =>
    funext x
    show (0 : ℝ) = G.divOdometer σ v 0 x
    simp [divOdometer]
  | succ k ih =>
    funext x
    have hcfg : ∀ y, roundConfig G σ (fun j => {v j}) k y = G.divConfig σ v k y := by
      intro y
      rw [G.divConfig_eq, roundConfig_apply, ih]
      rfl
    by_cases hx : x = v k
    · have hmem : x ∈ (fun j => ({v j} : Set V)) k := hx
      have h1 : G.divOdometer σ v (k + 1) x =
          G.divOdometer σ v k x + max (G.divConfig σ v k x - 1) 0 / G.deg x := by
        rw [G.divOdometer_succ, hx]
        simp
      rw [roundOdometer_succ_of_mem G σ _ k hmem, h1, hcfg, ih]
    · have hmem : x ∉ (fun j => ({v j} : Set V)) k := hx
      rw [roundOdometer_succ_of_notMem G σ _ k hmem, G.divOdometer_succ_of_ne σ v k x hx, ih]

/-- The configurations of rounds that topple one vertex each are the `σ_k` of eq. `defsigmak`. -/
theorem roundConfig_singleton [DecidableEq V] (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (x : V) :
    roundConfig G σ (fun j => {v j}) k x = G.divConfig σ v k x := by
  rw [G.divConfig_eq, roundConfig_apply, roundOdometer_singleton]
  rfl

end LaplacianGrowth.Digraph.Rounds
