import LaplacianGrowth.Divisible.CriticalDensity
import LaplacianGrowth.Divisible.DiracPlusOne
import LaplacianGrowth.Divisible.LeastAction
import LaplacianGrowth.Potential.Polya
import LaplacianGrowth.Lattice.Properties

/-!
# The infimum of the odometer is zero (`x.infzero`)

`chapter-solutions.tex`, lines 4641-4666 (the solution of `x.infzero`, chapter lines 1612-1618).
-/

open scoped ENNReal

universe u

namespace LaplacianGrowth.Digraph.InfZero

variable {V : Type*} [DecidableEq V] (G : Digraph V)

omit [DecidableEq V] in
/-- Constants are harmonic (solution line 4645): `Δ(f - m) = Δf`. -/
theorem laplacian_sub_const (f : V → ℝ) (m : ℝ) (x : V) : G.laplacian (fun y => f y - m) x = G.laplacian f x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  show f (G.head x i) - m - (f x - m) = f (G.head x i) - f x
  ring

omit [DecidableEq V] in
/-- If `u ∈ 𝓕_σ` and `m ≤ u`, then `u - m ∈ 𝓕_σ` (solution lines 4644-4649): it is nonnegative and
`σ + Δ(u - m) = σ + Δu ≤ 1`. -/
theorem sub_const_mem_divF (σ u : V → ℝ) (m : ℝ) (hu : u ∈ G.divF σ) (hm : ∀ x, m ≤ u x) :
    (fun x => u x - m) ∈ G.divF σ := by
  refine ⟨fun x => sub_nonneg.2 (hm x), fun x => ?_⟩
  have h : σ x + G.laplacian u x ≤ 1 := hu.2 x
  show σ x + G.laplacian (fun y => u y - m) x ≤ 1
  rw [laplacian_sub_const]
  exact h

/-- First part of `x.infzero` (solution lines 4642-4652): if `σ` stabilizes, then `m = inf_V u_∞^σ` is `0`. The
odometer is finite and belongs to `𝓕_σ` (`t.LAP` (ii)), so `u_∞^σ - m ∈ 𝓕_σ`, and by `t.LAP` (i)
(`divOdometerLim_le_of_mem_divF`) `u_∞^σ ≤ u_∞^σ - m`. The odometer `inf 𝓕_σ` is the odometer of a thorough toppling
sequence by `CriticalDensity.lim_eq_inf` (FILL). -/
theorem iInf_divOdometerInf_eq_zero (hs : G.IsSimple) (hc : G.IsStronglyConnected) [Nontrivial V] (σ : V → ℝ)
    (hσ : G.DivStabilizes σ) : (⨅ x, G.divOdometerInf σ x) = 0 := by
  have hdeg := G.one_le_deg_of_isStronglyConnected hc
  obtain ⟨v, hv, -⟩ := id hσ
  obtain ⟨hfin, hmem, -⟩ := G.divOdometerLim_isLeast hs hdeg σ hσ v hv
  have heq : ∀ x, G.divOdometerLim σ v x = G.divOdometerInf σ x := fun x =>
    CriticalDensity.lim_eq_inf G hs hc hσ hv x
  have hfin' : ∀ x, G.divOdometerInf σ x < ⊤ := fun x => by rw [← heq x]; exact hfin x
  have hmem' : (fun x => (G.divOdometerInf σ x).toReal) ∈ G.divF σ := by
    have e : (fun x => (G.divOdometerInf σ x).toReal) = fun x => (G.divOdometerLim σ v x).toReal :=
      funext fun x => by rw [heq x]
    rw [e]
    exact hmem
  obtain ⟨x0⟩ : Nonempty V := inferInstance
  have hMtop : (⨅ x, G.divOdometerInf σ x) ≠ ⊤ := ((iInf_le _ x0).trans_lt (hfin' x0)).ne
  have hm : ∀ x, (⨅ x, G.divOdometerInf σ x).toReal ≤ (G.divOdometerInf σ x).toReal := fun x =>
    ENNReal.toReal_mono (hfin' x).ne (iInf_le _ x)
  have hsub := sub_const_mem_divF G σ _ _ hmem' hm
  have h1 : G.divOdometerInf σ x0 ≤
      ENNReal.ofReal ((G.divOdometerInf σ x0).toReal - (⨅ x, G.divOdometerInf σ x).toReal) :=
    (heq x0).symm.le.trans (G.divOdometerLim_le_of_mem_divF hdeg σ _ hsub v x0)
  have h2 : (G.divOdometerInf σ x0).toReal ≤
      (G.divOdometerInf σ x0).toReal - (⨅ x, G.divOdometerInf σ x).toReal :=
    ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (hm x0)) h1
  have h3 : (⨅ x, G.divOdometerInf σ x).toReal = 0 := le_antisymm (by linarith) ENNReal.toReal_nonneg
  rcases (ENNReal.toReal_eq_zero_iff _).1 h3 with h | h
  · exact h
  · exact absurd h hMtop

/-- The Green function is positive on a connected graph (solution lines 4660-4664): a finite path from `o` to `v`
has positive probability, so one term of the series `eq:green-normalized` is positive. -/
theorem green_pos (hdeg : ∀ x, 0 < G.deg x) (hc : G.IsStronglyConnected) (o v : V) : 0 < G.green o v := by
  obtain ⟨m, hm⟩ := DiracPlusOne.exists_pj_ne_zero G hdeg hc o v
  unfold Digraph.green
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)) fun h0 => ?_
  exact hm (ENNReal.tsum_eq_zero.1 h0 m)

/-- `x.infzero`. The first part is `InfZero.iInf_divOdometerInf_eq_zero` (solution lines 4642-4652). The infimum need
not be attained (solution lines 4654-4664): take `σ = 1 + δ_0` in `ℤ^3`; simple random walk is transient (`l.polya`),
so by `p.diracplusone` (a) `σ` stabilizes with odometer `𝒢(0, ·)`, which is positive at every vertex
(`InfZero.green_pos`). -/
theorem x_infzero :
    (∀ {V : Type u} [DecidableEq V] (G : Digraph V), G.IsSimple → G.IsSymmetric → G.IsStronglyConnected →
      Nontrivial V → ∀ σ : V → ℝ, G.DivStabilizes σ → (⨅ x, G.divOdometerInf σ x) = 0) ∧
    ∃ (V : Type) (_ : DecidableEq V) (G : Digraph V), G.IsSimple ∧ G.IsSymmetric ∧ G.IsStronglyConnected ∧
      Nontrivial V ∧ ∃ σ : V → ℝ, G.DivStabilizes σ ∧ ∀ x, 0 < G.divOdometerInf σ x := by
  refine ⟨?_, ?_⟩
  · intro V _ G hs _ hc _ σ hσ
    exact InfZero.iInf_divOdometerInf_eq_zero G hs hc σ hσ
  · have hdeg : ∀ x, 0 < (zd 3).deg x := fun x => by show 0 < 2 * 3; omega
    obtain ⟨hstab, hodo⟩ := (DiracPlusOne.p_diracplusone (zd 3) (zd_isSimple 3) (zd_isSymmetric 3)
      (zd_isStronglyConnected 3) inferInstance 0 1 one_pos).1 (Polya.not_recurrent_of_three_le le_rfl 0)
    refine ⟨Fin 3 → ℤ, inferInstance, zd 3, zd_isSimple 3, zd_isSymmetric 3, zd_isStronglyConnected 3, inferInstance,
      diracPlusOne 0 1, hstab, fun x => ?_⟩
    exact lt_of_lt_of_eq (ENNReal.mul_pos (by simp) (InfZero.green_pos (zd 3) hdeg (zd_isStronglyConnected 3) 0 x).ne')
      (hodo x).symm

end LaplacianGrowth.Digraph.InfZero
