import LaplacianGrowth.Divisible.LeastAction
import Mathlib.Topology.Order.Basic

/-!
# Exploding configurations whose `σ_k` converge (`x.explodesbutlimitexists` (a))

`chapter-divisible-sandpile.tex` (pin `65beea4`), exercise lines 1571-1598; solution `chapter-solutions.tex` lines
4539-4546 for (a): "Since `σ` does not stabilize, by `l.dichot-odometer` we have `u_∞ ≡ ∞`" (`divOdometerLim_lt_top_or_eq_top`),
"so each vertex has infinitely many topplings that emit positive mass" (`expl_exists_topple`), "and its mass equals `1`
immediately after each of these topplings" (`expl_config_succ_self`). "Hence if `σ_k(v)` converges, its limit is `1`"
(`expl_limit_eq_one`).
-/

open Filter Topology

namespace LaplacianGrowth.Digraph

variable {V : Type*} [DecidableEq V] (G : Digraph V)

/-- Toppling `x = v k` with mass at least `1` leaves mass exactly `1` at `x` (solution line 4543). -/
theorem expl_config_succ_self (hsimple : G.IsSimple) (σ : V → ℝ) (v : ℕ → V) (k : ℕ) (hdeg : 1 ≤ G.deg (v k))
    (h : 1 ≤ G.divConfig σ v k (v k)) : G.divConfig σ v (k + 1) (v k) = 1 := by
  have hD : (0 : ℝ) < G.deg (v k) := Nat.cast_pos.mpr (by omega)
  have hz : ∀ i : Fin (G.deg (v k)), (Pi.single (v k) (1 : ℝ) : V → ℝ) (G.head (v k) i) = 0 :=
    fun i => Pi.single_eq_of_ne (hsimple.1 (v k) i) _
  have hL : G.laplacian (Pi.single (v k) (1 : ℝ) : V → ℝ) (v k) = -(G.deg (v k) : ℝ) := by
    rw [laplacian_apply_eq]
    simp only [hz, Finset.sum_const_zero, Pi.single_eq_same]
    ring
  have h0 : 0 ≤ G.divConfig σ v k (v k) - 1 := by linarith
  simp only [divConfig, divTopple, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hL, max_eq_left h0, mul_neg, div_mul_cancel₀ _ hD.ne']
  ring

/-- An infinite odometer at `x`: after every time `N`, `x` topples with mass above `1` (solution line 4542). -/
theorem expl_exists_topple (σ : V → ℝ) (v : ℕ → V) (x : V) (htop : G.divOdometerLim σ v x = ⊤) (N : ℕ) :
    ∃ k, N ≤ k ∧ v k = x ∧ 1 < G.divConfig σ v k x := by
  by_contra hno
  push Not at hno
  have hconst : ∀ k, N ≤ k → G.divOdometer σ v k x = G.divOdometer σ v N x := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      by_cases hvk : v k = x
      · have hle : G.divConfig σ v k (v k) - 1 ≤ 0 := by
          have := hno k hk hvk
          rw [hvk]
          linarith
        rw [divOdometer_succ, Pi.add_apply, max_eq_right hle, zero_div, zero_smul, Pi.zero_apply,
          add_zero, ih]
      · rw [G.divOdometer_succ_of_ne σ v k x (Ne.symm hvk), ih]
  have hbound : ∀ k, G.divOdometer σ v k x ≤ G.divOdometer σ v N x := by
    intro k
    rcases le_total k N with h | h
    · exact G.divOdometer_mono σ v h x
    · exact (hconst k h).le
  have hlt : G.divOdometerLim σ v x < ⊤ :=
    lt_of_le_of_lt (iSup_le fun k => ENNReal.ofReal_le_ofReal (hbound k)) ENNReal.ofReal_lt_top
  rw [htop] at hlt
  exact lt_irrefl _ hlt

/-- (a): if `σ` does not stabilize and `σ_k` converges pointwise along a thorough toppling sequence, the limit is
identically `1` (solution lines 4540-4546). -/
theorem expl_limit_eq_one (hsimple : G.IsSimple) (hsymm : G.IsSymmetric) (hc : G.IsStronglyConnected) [Nontrivial V]
    (σ : V → ℝ) (hns : ¬ G.DivStabilizes σ) (v : ℕ → V) (hv : IsThorough v) (L : V → ℝ)
    (hL : ∀ x, Tendsto (fun k => G.divConfig σ v k x) atTop (𝓝 (L x))) : L = 1 := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  have htop : ∀ x, G.divOdometerLim σ v x = ⊤ := by
    rcases G.divOdometerLim_lt_top_or_eq_top hsimple hsymm hc hdeg σ v hv with h | h
    · exact absurd ⟨v, hv, h⟩ hns
    · exact h
  funext x
  have hfreq : ∃ᶠ k in atTop, G.divConfig σ v k x = (fun _ => (1 : ℝ)) k := by
    refine Filter.frequently_atTop.2 fun N => ?_
    obtain ⟨k, hk, hvk, hgt⟩ := G.expl_exists_topple σ v x (htop x) N
    refine ⟨k + 1, by omega, ?_⟩
    have h1 : 1 ≤ G.divConfig σ v k (v k) := by rw [hvk]; exact hgt.le
    have := G.expl_config_succ_self hsimple σ v k (hdeg _) h1
    rw [hvk] at this
    exact this
  exact tendsto_nhds_unique_of_frequently_eq (hL x) tendsto_const_nhds hfreq


end LaplacianGrowth.Digraph
