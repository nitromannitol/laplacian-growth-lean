import LaplacianGrowth.Divisible.Basic

/-!
# The divisible sandpile with thresholds

`chapter-divisible-sandpile.tex`, lines 1560-1569 (exercise `x.divsandwithcapacity`), solution in
`chapter-solutions.tex`, lines 4524-4537. Each vertex `v` has a threshold `θ(v)` and distributes all mass in excess of
`θ(v)` equally among its neighbours. The definitions repeat `divTopple`, `divConfig`, `divOdometer`, `divOdometerLim`
and `DivStabilizes` of `Divisible/Basic.lean` with `θ` in place of `1`; the usual divisible sandpile is the case
`θ ≡ 1` (`thresholdStabilizes_one`).

The solution: with `σ̃ = σ - θ + 1`, the two sandpiles emit the same mass under the same toppling sequence, their
configurations differ by `θ - 1`, and their odometers are identical.
-/

open scoped ENNReal

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling `x` with thresholds `θ` (book line 1564): `x` distributes the excess `(σ(x) - θ(x))_+` equally among its
neighbours, `σ + ((σ(x) - θ(x))_+ / deg x) Δ δ_x`. -/
noncomputable def thresholdTopple (θ σ : V → ℝ) (x : V) : V → ℝ :=
  σ + (max (σ x - θ x) 0 / G.deg x) • G.laplacian (Pi.single x 1)

/-- The configurations `σ_k` of the toppling sequence `v` with thresholds `θ`. -/
noncomputable def thresholdConfig (θ σ : V → ℝ) (v : ℕ → V) : ℕ → V → ℝ
  | 0 => σ
  | k + 1 => G.thresholdTopple θ (thresholdConfig θ σ v k) (v k)

/-- The odometer after `k` topplings with thresholds `θ`: `∑_{j < k} ((σ_j(v_j) - θ(v_j))_+ / deg(v_j)) δ_{v_j}`. -/
noncomputable def thresholdOdometer (θ σ : V → ℝ) (v : ℕ → V) (k : ℕ) : V → ℝ :=
  ∑ j ∈ Finset.range k, (max (G.thresholdConfig θ σ v j (v j) - θ (v j)) 0 / G.deg (v j)) • Pi.single (v j) 1

/-- The limit in `[0, ∞]` of the odometers with thresholds `θ`. -/
noncomputable def thresholdOdometerLim (θ σ : V → ℝ) (v : ℕ → V) (x : V) : ℝ≥0∞ :=
  ⨆ k, ENNReal.ofReal (G.thresholdOdometer θ σ v k x)

/-- `σ` stabilizes for the divisible sandpile with thresholds `θ`: some thorough toppling sequence has a finite
odometer (book `d.def:stabilizable` with `θ` in place of `1`). -/
def ThresholdStabilizes (θ σ : V → ℝ) : Prop :=
  ∃ v, IsThorough v ∧ ∀ x, G.thresholdOdometerLim θ σ v x < ⊤

/-- Solution lines 4525-4533: the excess of `σ` above the threshold at `x` equals the excess of `σ̃` above `1`, so
the two sandpiles emit the same mass, and configurations that differ by `θ - 1` still differ by `θ - 1` after toppling
`x`. -/
theorem thresholdTopple_add_sub (θ c : V → ℝ) (x : V) :
    G.thresholdTopple θ (c + (θ - 1)) x = G.divTopple c x + (θ - 1) := by
  have h : (c + (θ - 1)) x - θ x = c x - 1 := by
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    ring
  unfold thresholdTopple divTopple
  rw [h]
  exact add_right_comm _ _ _

/-- Solution lines 4533-4534: under the same toppling sequence the configurations of `σ` with thresholds `θ` and of
`σ - θ + 1` with thresholds `1` continue to differ by `θ - 1`. -/
theorem thresholdConfig_eq (θ σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    G.thresholdConfig θ σ v k = G.divConfig (σ - θ + 1) v k + (θ - 1) := by
  induction k with
  | zero =>
    show σ = σ - θ + 1 + (θ - 1)
    abel
  | succ k ih =>
    show G.thresholdTopple θ (G.thresholdConfig θ σ v k) (v k)
      = G.divTopple (G.divConfig (σ - θ + 1) v k) (v k) + (θ - 1)
    rw [ih, thresholdTopple_add_sub]

/-- Solution line 4535: the odometers are identical. -/
theorem thresholdOdometer_eq (θ σ : V → ℝ) (v : ℕ → V) (k : ℕ) :
    G.thresholdOdometer θ σ v k = G.divOdometer (σ - θ + 1) v k := by
  unfold thresholdOdometer divOdometer
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : G.thresholdConfig θ σ v j (v j) - θ (v j) = G.divConfig (σ - θ + 1) v j (v j) - 1 := by
    rw [thresholdConfig_eq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply]
    ring
  rw [h]

/-- Solution line 4535, in the limit: the odometers `u_∞` are identical. -/
theorem thresholdOdometerLim_eq (θ σ : V → ℝ) (v : ℕ → V) (x : V) :
    G.thresholdOdometerLim θ σ v x = G.divOdometerLim (σ - θ + 1) v x := by
  unfold thresholdOdometerLim divOdometerLim
  simp only [thresholdOdometer_eq]

/-- Exercise `x.divsandwithcapacity` (solution lines 4535-4536): `σ` has a thorough toppling sequence with finite
odometer for the thresholds `θ` if and only if `σ - θ + 1` does for the usual divisible sandpile. -/
theorem thresholdStabilizes_iff (θ σ : V → ℝ) :
    G.ThresholdStabilizes θ σ ↔ G.DivStabilizes (σ - θ + 1) := by
  unfold ThresholdStabilizes DivStabilizes
  simp only [thresholdOdometerLim_eq]

/-- The usual divisible sandpile is the case `θ ≡ 1` (book line 1566). -/
theorem thresholdStabilizes_one (σ : V → ℝ) : G.ThresholdStabilizes 1 σ ↔ G.DivStabilizes σ := by
  rw [thresholdStabilizes_iff, sub_add_cancel]

end LaplacianGrowth.Digraph
